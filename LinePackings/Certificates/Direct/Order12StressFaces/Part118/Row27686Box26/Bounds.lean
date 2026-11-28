module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_26_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (208590549928640, 208775267882106)))).map Grid.toRows)
def box27686_26_start : Option (Grid 12) := box27686_26_startRows.map Grid.ofRows
theorem box27686_26_start_eq : (some (angleStart row27686Pattern row27686Cuts (208590549928640, 208775267882106))) = box27686_26_start := by decide +kernel

def box27686_26_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_start.bind (run row27686Orientation.signs 4 0xb762439091403210))).map Grid.toRows)
def box27686_26_gram0_run0 : Option (Grid 12) := box27686_26_gram0_run0Rows.map Grid.ofRows
theorem box27686_26_gram0_run0_eq : (box27686_26_start.bind (run row27686Orientation.signs 4 0xb762439091403210)) = box27686_26_gram0_run0 := by decide +kernel

theorem box27686_26_gram0_run : box27686_26_start.bind (run row27686Orientation.signs 4 0xb762439091403210) = box27686_26_gram0_run0 :=
  box27686_26_gram0_run0_eq

def box27686_26_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram0_run0 0 0 3 7 (20107082343317) false).map Grid.toRows)
def box27686_26_gram0_left : Option (Grid 12) := box27686_26_gram0_leftRows.map Grid.ofRows
theorem box27686_26_gram0_left_eq : splitChild? row27686Orientation.signs box27686_26_gram0_run0 0 0 3 7 (20107082343317) false = box27686_26_gram0_left := by decide +kernel

def box27686_26_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram0_run0 0 0 3 7 (20107082343317) true).map Grid.toRows)
def box27686_26_gram0_right : Option (Grid 12) := box27686_26_gram0_rightRows.map Grid.ofRows
theorem box27686_26_gram0_right_eq : splitChild? row27686Orientation.signs box27686_26_gram0_run0 0 0 3 7 (20107082343317) true = box27686_26_gram0_right := by decide +kernel

theorem box27686_26_gram1_run : box27686_26_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram0_left

def box27686_26_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram0_left 0 0 3 7 (-74227010426078) false).map Grid.toRows)
def box27686_26_gram1_left : Option (Grid 12) := box27686_26_gram1_leftRows.map Grid.ofRows
theorem box27686_26_gram1_left_eq : splitChild? row27686Orientation.signs box27686_26_gram0_left 0 0 3 7 (-74227010426078) false = box27686_26_gram1_left := by decide +kernel

def box27686_26_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram0_left 0 0 3 7 (-74227010426078) true).map Grid.toRows)
def box27686_26_gram1_right : Option (Grid 12) := box27686_26_gram1_rightRows.map Grid.ofRows
theorem box27686_26_gram1_right_eq : splitChild? row27686Orientation.signs box27686_26_gram0_left 0 0 3 7 (-74227010426078) true = box27686_26_gram1_right := by decide +kernel

theorem box27686_26_gram31_run : box27686_26_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1_right

def box27686_26_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1_right 0 0 1 7 (-118228779992217) false).map Grid.toRows)
def box27686_26_gram31_left : Option (Grid 12) := box27686_26_gram31_leftRows.map Grid.ofRows
theorem box27686_26_gram31_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1_right 0 0 1 7 (-118228779992217) false = box27686_26_gram31_left := by decide +kernel

def box27686_26_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1_right 0 0 1 7 (-118228779992217) true).map Grid.toRows)
def box27686_26_gram31_right : Option (Grid 12) := box27686_26_gram31_rightRows.map Grid.ofRows
theorem box27686_26_gram31_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1_right 0 0 1 7 (-118228779992217) true = box27686_26_gram31_right := by decide +kernel

theorem box27686_26_gram32_run : box27686_26_gram31_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram31_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram31_left

def box27686_26_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram31_left 0 0 1 10 (118228779992217) false).map Grid.toRows)
def box27686_26_gram32_left : Option (Grid 12) := box27686_26_gram32_leftRows.map Grid.ofRows
theorem box27686_26_gram32_left_eq : splitChild? row27686Orientation.signs box27686_26_gram31_left 0 0 1 10 (118228779992217) false = box27686_26_gram32_left := by decide +kernel

def box27686_26_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram31_left 0 0 1 10 (118228779992217) true).map Grid.toRows)
def box27686_26_gram32_right : Option (Grid 12) := box27686_26_gram32_rightRows.map Grid.ofRows
theorem box27686_26_gram32_right_eq : splitChild? row27686Orientation.signs box27686_26_gram31_left 0 0 1 10 (118228779992217) true = box27686_26_gram32_right := by decide +kernel

theorem box27686_26_gram33_run : box27686_26_gram32_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram32_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram32_left

def box27686_26_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram32_left 0 0 3 7 (-27059964041381) false).map Grid.toRows)
def box27686_26_gram33_left : Option (Grid 12) := box27686_26_gram33_leftRows.map Grid.ofRows
theorem box27686_26_gram33_left_eq : splitChild? row27686Orientation.signs box27686_26_gram32_left 0 0 3 7 (-27059964041381) false = box27686_26_gram33_left := by decide +kernel

def box27686_26_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram32_left 0 0 3 7 (-27059964041381) true).map Grid.toRows)
def box27686_26_gram33_right : Option (Grid 12) := box27686_26_gram33_rightRows.map Grid.ofRows
theorem box27686_26_gram33_right_eq : splitChild? row27686Orientation.signs box27686_26_gram32_left 0 0 3 7 (-27059964041381) true = box27686_26_gram33_right := by decide +kernel

def box27686_26_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram32_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_26_gram118_run0 : Option (Grid 12) := box27686_26_gram118_run0Rows.map Grid.ofRows
theorem box27686_26_gram118_run0_eq : (box27686_26_gram32_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_26_gram118_run0 := by decide +kernel

theorem box27686_26_gram118_run : box27686_26_gram32_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_26_gram118_run0 :=
  box27686_26_gram118_run0_eq

def box27686_26_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram118_run0 0 0 3 7 (-27059964041381) false).map Grid.toRows)
def box27686_26_gram118_left : Option (Grid 12) := box27686_26_gram118_leftRows.map Grid.ofRows
theorem box27686_26_gram118_left_eq : splitChild? row27686Orientation.signs box27686_26_gram118_run0 0 0 3 7 (-27059964041381) false = box27686_26_gram118_left := by decide +kernel

def box27686_26_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram118_run0 0 0 3 7 (-27059964041381) true).map Grid.toRows)
def box27686_26_gram118_right : Option (Grid 12) := box27686_26_gram118_rightRows.map Grid.ofRows
theorem box27686_26_gram118_right_eq : splitChild? row27686Orientation.signs box27686_26_gram118_run0 0 0 3 7 (-27059964041381) true = box27686_26_gram118_right := by decide +kernel

def box27686_26_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram118_right.bind (run row27686Orientation.signs 2 0x71307031))).map Grid.toRows)
def box27686_26_gram166_run0 : Option (Grid 12) := box27686_26_gram166_run0Rows.map Grid.ofRows
theorem box27686_26_gram166_run0_eq : (box27686_26_gram118_right.bind (run row27686Orientation.signs 2 0x71307031)) = box27686_26_gram166_run0 := by decide +kernel

theorem box27686_26_gram166_run : box27686_26_gram118_right.bind (run row27686Orientation.signs 2 0x71307031) = box27686_26_gram166_run0 :=
  box27686_26_gram166_run0_eq

def box27686_26_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram166_run0 0 0 1 10 (163502023937161) false).map Grid.toRows)
def box27686_26_gram166_left : Option (Grid 12) := box27686_26_gram166_leftRows.map Grid.ofRows
theorem box27686_26_gram166_left_eq : splitChild? row27686Orientation.signs box27686_26_gram166_run0 0 0 1 10 (163502023937161) false = box27686_26_gram166_left := by decide +kernel

def box27686_26_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram166_run0 0 0 1 10 (163502023937161) true).map Grid.toRows)
def box27686_26_gram166_right : Option (Grid 12) := box27686_26_gram166_rightRows.map Grid.ofRows
theorem box27686_26_gram166_right_eq : splitChild? row27686Orientation.signs box27686_26_gram166_run0 0 0 1 10 (163502023937161) true = box27686_26_gram166_right := by decide +kernel

theorem box27686_26_gram167_run : box27686_26_gram166_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram166_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram166_left

def box27686_26_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram166_left 0 0 1 7 (-160859968683999) false).map Grid.toRows)
def box27686_26_gram167_left : Option (Grid 12) := box27686_26_gram167_leftRows.map Grid.ofRows
theorem box27686_26_gram167_left_eq : splitChild? row27686Orientation.signs box27686_26_gram166_left 0 0 1 7 (-160859968683999) false = box27686_26_gram167_left := by decide +kernel

def box27686_26_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram166_left 0 0 1 7 (-160859968683999) true).map Grid.toRows)
def box27686_26_gram167_right : Option (Grid 12) := box27686_26_gram167_rightRows.map Grid.ofRows
theorem box27686_26_gram167_right_eq : splitChild? row27686Orientation.signs box27686_26_gram166_left 0 0 1 7 (-160859968683999) true = box27686_26_gram167_right := by decide +kernel

def box27686_26_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram167_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_26_gram169_run0 : Option (Grid 12) := box27686_26_gram169_run0Rows.map Grid.ofRows
theorem box27686_26_gram169_run0_eq : (box27686_26_gram167_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_26_gram169_run0 := by decide +kernel

theorem box27686_26_gram169_run : box27686_26_gram167_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_26_gram169_run0 :=
  box27686_26_gram169_run0_eq

def box27686_26_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram169_run0 0 0 3 7 (-3476440849032) false).map Grid.toRows)
def box27686_26_gram169_left : Option (Grid 12) := box27686_26_gram169_leftRows.map Grid.ofRows
theorem box27686_26_gram169_left_eq : splitChild? row27686Orientation.signs box27686_26_gram169_run0 0 0 3 7 (-3476440849032) false = box27686_26_gram169_left := by decide +kernel

def box27686_26_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram169_run0 0 0 3 7 (-3476440849032) true).map Grid.toRows)
def box27686_26_gram169_right : Option (Grid 12) := box27686_26_gram169_rightRows.map Grid.ofRows
theorem box27686_26_gram169_right_eq : splitChild? row27686Orientation.signs box27686_26_gram169_run0 0 0 3 7 (-3476440849032) true = box27686_26_gram169_right := by decide +kernel

theorem box27686_26_gram170_run : box27686_26_gram169_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram169_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram169_left

def box27686_26_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram169_left 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram170_left : Option (Grid 12) := box27686_26_gram170_leftRows.map Grid.ofRows
theorem box27686_26_gram170_left_eq : splitChild? row27686Orientation.signs box27686_26_gram169_left 0 0 1 10 (140865401964689) false = box27686_26_gram170_left := by decide +kernel

def box27686_26_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram169_left 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram170_right : Option (Grid 12) := box27686_26_gram170_rightRows.map Grid.ofRows
theorem box27686_26_gram170_right_eq : splitChild? row27686Orientation.signs box27686_26_gram169_left 0 0 1 10 (140865401964689) true = box27686_26_gram170_right := by decide +kernel

theorem box27686_26_gram301_run : box27686_26_gram31_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram31_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram31_right

def box27686_26_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram31_right 0 0 1 10 (118228779992217) false).map Grid.toRows)
def box27686_26_gram301_left : Option (Grid 12) := box27686_26_gram301_leftRows.map Grid.ofRows
theorem box27686_26_gram301_left_eq : splitChild? row27686Orientation.signs box27686_26_gram31_right 0 0 1 10 (118228779992217) false = box27686_26_gram301_left := by decide +kernel

def box27686_26_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram31_right 0 0 1 10 (118228779992217) true).map Grid.toRows)
def box27686_26_gram301_right : Option (Grid 12) := box27686_26_gram301_rightRows.map Grid.ofRows
theorem box27686_26_gram301_right_eq : splitChild? row27686Orientation.signs box27686_26_gram31_right 0 0 1 10 (118228779992217) true = box27686_26_gram301_right := by decide +kernel

theorem box27686_26_gram302_run : box27686_26_gram301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram301_left

def box27686_26_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram301_left 0 0 3 7 (-27059964041381) false).map Grid.toRows)
def box27686_26_gram302_left : Option (Grid 12) := box27686_26_gram302_leftRows.map Grid.ofRows
theorem box27686_26_gram302_left_eq : splitChild? row27686Orientation.signs box27686_26_gram301_left 0 0 3 7 (-27059964041381) false = box27686_26_gram302_left := by decide +kernel

def box27686_26_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram301_left 0 0 3 7 (-27059964041381) true).map Grid.toRows)
def box27686_26_gram302_right : Option (Grid 12) := box27686_26_gram302_rightRows.map Grid.ofRows
theorem box27686_26_gram302_right_eq : splitChild? row27686Orientation.signs box27686_26_gram301_left 0 0 3 7 (-27059964041381) true = box27686_26_gram302_right := by decide +kernel

def box27686_26_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram302_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_26_gram303_run0 : Option (Grid 12) := box27686_26_gram303_run0Rows.map Grid.ofRows
theorem box27686_26_gram303_run0_eq : (box27686_26_gram302_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_26_gram303_run0 := by decide +kernel

theorem box27686_26_gram303_run : box27686_26_gram302_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_26_gram303_run0 :=
  box27686_26_gram303_run0_eq

def box27686_26_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram303_run0 0 0 1 7 (-72955536047273) false).map Grid.toRows)
def box27686_26_gram303_left : Option (Grid 12) := box27686_26_gram303_leftRows.map Grid.ofRows
theorem box27686_26_gram303_left_eq : splitChild? row27686Orientation.signs box27686_26_gram303_run0 0 0 1 7 (-72955536047273) false = box27686_26_gram303_left := by decide +kernel

def box27686_26_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram303_run0 0 0 1 7 (-72955536047273) true).map Grid.toRows)
def box27686_26_gram303_right : Option (Grid 12) := box27686_26_gram303_rightRows.map Grid.ofRows
theorem box27686_26_gram303_right_eq : splitChild? row27686Orientation.signs box27686_26_gram303_run0 0 0 1 7 (-72955536047273) true = box27686_26_gram303_right := by decide +kernel

theorem box27686_26_gram304_run : box27686_26_gram303_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram303_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram303_left

def box27686_26_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram303_left 0 0 1 10 (72955536047272) false).map Grid.toRows)
def box27686_26_gram304_left : Option (Grid 12) := box27686_26_gram304_leftRows.map Grid.ofRows
theorem box27686_26_gram304_left_eq : splitChild? row27686Orientation.signs box27686_26_gram303_left 0 0 1 10 (72955536047272) false = box27686_26_gram304_left := by decide +kernel

def box27686_26_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram303_left 0 0 1 10 (72955536047272) true).map Grid.toRows)
def box27686_26_gram304_right : Option (Grid 12) := box27686_26_gram304_rightRows.map Grid.ofRows
theorem box27686_26_gram304_right_eq : splitChild? row27686Orientation.signs box27686_26_gram303_left 0 0 1 10 (72955536047272) true = box27686_26_gram304_right := by decide +kernel

theorem box27686_26_gram356_run : box27686_26_gram302_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram302_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram302_right

def box27686_26_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram302_right 0 0 1 7 (-72955536047273) false).map Grid.toRows)
def box27686_26_gram356_left : Option (Grid 12) := box27686_26_gram356_leftRows.map Grid.ofRows
theorem box27686_26_gram356_left_eq : splitChild? row27686Orientation.signs box27686_26_gram302_right 0 0 1 7 (-72955536047273) false = box27686_26_gram356_left := by decide +kernel

def box27686_26_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram302_right 0 0 1 7 (-72955536047273) true).map Grid.toRows)
def box27686_26_gram356_right : Option (Grid 12) := box27686_26_gram356_rightRows.map Grid.ofRows
theorem box27686_26_gram356_right_eq : splitChild? row27686Orientation.signs box27686_26_gram302_right 0 0 1 7 (-72955536047273) true = box27686_26_gram356_right := by decide +kernel

theorem box27686_26_gram357_run : box27686_26_gram356_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram356_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram356_left

def box27686_26_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram356_left 0 0 1 10 (72955536047272) false).map Grid.toRows)
def box27686_26_gram357_left : Option (Grid 12) := box27686_26_gram357_leftRows.map Grid.ofRows
theorem box27686_26_gram357_left_eq : splitChild? row27686Orientation.signs box27686_26_gram356_left 0 0 1 10 (72955536047272) false = box27686_26_gram357_left := by decide +kernel

def box27686_26_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram356_left 0 0 1 10 (72955536047272) true).map Grid.toRows)
def box27686_26_gram357_right : Option (Grid 12) := box27686_26_gram357_rightRows.map Grid.ofRows
theorem box27686_26_gram357_right_eq : splitChild? row27686Orientation.signs box27686_26_gram356_left 0 0 1 10 (72955536047272) true = box27686_26_gram357_right := by decide +kernel

theorem box27686_26_gram375_run : box27686_26_gram357_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram357_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram357_right

def box27686_26_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram357_right 0 0 3 7 (-3476440849032) false).map Grid.toRows)
def box27686_26_gram375_left : Option (Grid 12) := box27686_26_gram375_leftRows.map Grid.ofRows
theorem box27686_26_gram375_left_eq : splitChild? row27686Orientation.signs box27686_26_gram357_right 0 0 3 7 (-3476440849032) false = box27686_26_gram375_left := by decide +kernel

def box27686_26_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram357_right 0 0 3 7 (-3476440849032) true).map Grid.toRows)
def box27686_26_gram375_right : Option (Grid 12) := box27686_26_gram375_rightRows.map Grid.ofRows
theorem box27686_26_gram375_right_eq : splitChild? row27686Orientation.signs box27686_26_gram357_right 0 0 3 7 (-3476440849032) true = box27686_26_gram375_right := by decide +kernel

theorem box27686_26_gram376_run : box27686_26_gram375_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram375_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram375_left

def box27686_26_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram375_left 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram376_left : Option (Grid 12) := box27686_26_gram376_leftRows.map Grid.ofRows
theorem box27686_26_gram376_left_eq : splitChild? row27686Orientation.signs box27686_26_gram375_left 0 0 1 10 (95592158019744) false = box27686_26_gram376_left := by decide +kernel

def box27686_26_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram375_left 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram376_right : Option (Grid 12) := box27686_26_gram376_rightRows.map Grid.ofRows
theorem box27686_26_gram376_right_eq : splitChild? row27686Orientation.signs box27686_26_gram375_left 0 0 1 10 (95592158019744) true = box27686_26_gram376_right := by decide +kernel

def box27686_26_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram376_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
def box27686_26_gram382_run0 : Option (Grid 12) := box27686_26_gram382_run0Rows.map Grid.ofRows
theorem box27686_26_gram382_run0_eq : (box27686_26_gram376_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_26_gram382_run0 := by decide +kernel

theorem box27686_26_gram382_run : box27686_26_gram376_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_26_gram382_run0 :=
  box27686_26_gram382_run0_eq

def box27686_26_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram382_run0 0 0 1 7 (-95592158019745) false).map Grid.toRows)
def box27686_26_gram382_left : Option (Grid 12) := box27686_26_gram382_leftRows.map Grid.ofRows
theorem box27686_26_gram382_left_eq : splitChild? row27686Orientation.signs box27686_26_gram382_run0 0 0 1 7 (-95592158019745) false = box27686_26_gram382_left := by decide +kernel

def box27686_26_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram382_run0 0 0 1 7 (-95592158019745) true).map Grid.toRows)
def box27686_26_gram382_right : Option (Grid 12) := box27686_26_gram382_rightRows.map Grid.ofRows
theorem box27686_26_gram382_right_eq : splitChild? row27686Orientation.signs box27686_26_gram382_run0 0 0 1 7 (-95592158019745) true = box27686_26_gram382_right := by decide +kernel

def box27686_26_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram382_right.bind (run row27686Orientation.signs 6 0x9230a9419541327054714371))).map Grid.toRows)
def box27686_26_gram394_run0 : Option (Grid 12) := box27686_26_gram394_run0Rows.map Grid.ofRows
theorem box27686_26_gram394_run0_eq : (box27686_26_gram382_right.bind (run row27686Orientation.signs 6 0x9230a9419541327054714371)) = box27686_26_gram394_run0 := by decide +kernel

theorem box27686_26_gram394_run : box27686_26_gram382_right.bind (run row27686Orientation.signs 6 0x9230a9419541327054714371) = box27686_26_gram394_run0 :=
  box27686_26_gram394_run0_eq

def box27686_26_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram394_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
def box27686_26_gram394_left : Option (Grid 12) := box27686_26_gram394_leftRows.map Grid.ofRows
theorem box27686_26_gram394_left_eq : splitChild? row27686Orientation.signs box27686_26_gram394_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram394_left := by decide +kernel

def box27686_26_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram394_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
def box27686_26_gram394_right : Option (Grid 12) := box27686_26_gram394_rightRows.map Grid.ofRows
theorem box27686_26_gram394_right_eq : splitChild? row27686Orientation.signs box27686_26_gram394_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram394_right := by decide +kernel

def box27686_26_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram356_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_26_gram436_run0 : Option (Grid 12) := box27686_26_gram436_run0Rows.map Grid.ofRows
theorem box27686_26_gram436_run0_eq : (box27686_26_gram356_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram436_run0 := by decide +kernel

theorem box27686_26_gram436_run : box27686_26_gram356_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram436_run0 :=
  box27686_26_gram436_run0_eq

def box27686_26_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram436_run0 0 0 1 10 (72955536047272) false).map Grid.toRows)
def box27686_26_gram436_left : Option (Grid 12) := box27686_26_gram436_leftRows.map Grid.ofRows
theorem box27686_26_gram436_left_eq : splitChild? row27686Orientation.signs box27686_26_gram436_run0 0 0 1 10 (72955536047272) false = box27686_26_gram436_left := by decide +kernel

def box27686_26_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram436_run0 0 0 1 10 (72955536047272) true).map Grid.toRows)
def box27686_26_gram436_right : Option (Grid 12) := box27686_26_gram436_rightRows.map Grid.ofRows
theorem box27686_26_gram436_right_eq : splitChild? row27686Orientation.signs box27686_26_gram436_run0 0 0 1 10 (72955536047272) true = box27686_26_gram436_right := by decide +kernel

theorem box27686_26_gram437_run : box27686_26_gram436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram436_left

def box27686_26_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram436_left 0 0 3 7 (-3476440849032) false).map Grid.toRows)
def box27686_26_gram437_left : Option (Grid 12) := box27686_26_gram437_leftRows.map Grid.ofRows
theorem box27686_26_gram437_left_eq : splitChild? row27686Orientation.signs box27686_26_gram436_left 0 0 3 7 (-3476440849032) false = box27686_26_gram437_left := by decide +kernel

def box27686_26_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram436_left 0 0 3 7 (-3476440849032) true).map Grid.toRows)
def box27686_26_gram437_right : Option (Grid 12) := box27686_26_gram437_rightRows.map Grid.ofRows
theorem box27686_26_gram437_right_eq : splitChild? row27686Orientation.signs box27686_26_gram436_left 0 0 3 7 (-3476440849032) true = box27686_26_gram437_right := by decide +kernel

theorem box27686_26_gram460_run : box27686_26_gram436_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram436_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram436_right

def box27686_26_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram436_right 0 0 3 7 (-3476440849032) false).map Grid.toRows)
def box27686_26_gram460_left : Option (Grid 12) := box27686_26_gram460_leftRows.map Grid.ofRows
theorem box27686_26_gram460_left_eq : splitChild? row27686Orientation.signs box27686_26_gram436_right 0 0 3 7 (-3476440849032) false = box27686_26_gram460_left := by decide +kernel

def box27686_26_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram436_right 0 0 3 7 (-3476440849032) true).map Grid.toRows)
def box27686_26_gram460_right : Option (Grid 12) := box27686_26_gram460_rightRows.map Grid.ofRows
theorem box27686_26_gram460_right_eq : splitChild? row27686Orientation.signs box27686_26_gram436_right 0 0 3 7 (-3476440849032) true = box27686_26_gram460_right := by decide +kernel

def box27686_26_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram460_left.bind (run row27686Orientation.signs 12 0x2173321087a32173213032102173321021732130a3713270))).map Grid.toRows)
def box27686_26_gram461_run0 : Option (Grid 12) := box27686_26_gram461_run0Rows.map Grid.ofRows
theorem box27686_26_gram461_run0_eq : (box27686_26_gram460_left.bind (run row27686Orientation.signs 12 0x2173321087a32173213032102173321021732130a3713270)) = box27686_26_gram461_run0 := by decide +kernel

theorem box27686_26_gram461_run : box27686_26_gram460_left.bind (run row27686Orientation.signs 12 0x2173321087a32173213032102173321021732130a3713270) = box27686_26_gram461_run0 :=
  box27686_26_gram461_run0_eq

def box27686_26_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram461_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram461_left : Option (Grid 12) := box27686_26_gram461_leftRows.map Grid.ofRows
theorem box27686_26_gram461_left_eq : splitChild? row27686Orientation.signs box27686_26_gram461_run0 0 0 1 10 (95592158019744) false = box27686_26_gram461_left := by decide +kernel

def box27686_26_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram461_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram461_right : Option (Grid 12) := box27686_26_gram461_rightRows.map Grid.ofRows
theorem box27686_26_gram461_right_eq : splitChild? row27686Orientation.signs box27686_26_gram461_run0 0 0 1 10 (95592158019744) true = box27686_26_gram461_right := by decide +kernel

def box27686_26_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram460_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_26_gram482_run0 : Option (Grid 12) := box27686_26_gram482_run0Rows.map Grid.ofRows
theorem box27686_26_gram482_run0_eq : (box27686_26_gram460_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_26_gram482_run0 := by decide +kernel

theorem box27686_26_gram482_run : box27686_26_gram460_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_26_gram482_run0 :=
  box27686_26_gram482_run0_eq

def box27686_26_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram482_run0 0 0 1 7 (-50318914074801) false).map Grid.toRows)
def box27686_26_gram482_left : Option (Grid 12) := box27686_26_gram482_leftRows.map Grid.ofRows
theorem box27686_26_gram482_left_eq : splitChild? row27686Orientation.signs box27686_26_gram482_run0 0 0 1 7 (-50318914074801) false = box27686_26_gram482_left := by decide +kernel

def box27686_26_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram482_run0 0 0 1 7 (-50318914074801) true).map Grid.toRows)
def box27686_26_gram482_right : Option (Grid 12) := box27686_26_gram482_rightRows.map Grid.ofRows
theorem box27686_26_gram482_right_eq : splitChild? row27686Orientation.signs box27686_26_gram482_run0 0 0 1 7 (-50318914074801) true = box27686_26_gram482_right := by decide +kernel

def box27686_26_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram482_left.bind (run row27686Orientation.signs 3 0x87a3a3719230))).map Grid.toRows)
def box27686_26_gram483_run0 : Option (Grid 12) := box27686_26_gram483_run0Rows.map Grid.ofRows
theorem box27686_26_gram483_run0_eq : (box27686_26_gram482_left.bind (run row27686Orientation.signs 3 0x87a3a3719230)) = box27686_26_gram483_run0 := by decide +kernel

theorem box27686_26_gram483_run : box27686_26_gram482_left.bind (run row27686Orientation.signs 3 0x87a3a3719230) = box27686_26_gram483_run0 :=
  box27686_26_gram483_run0_eq

def box27686_26_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram483_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram483_left : Option (Grid 12) := box27686_26_gram483_leftRows.map Grid.ofRows
theorem box27686_26_gram483_left_eq : splitChild? row27686Orientation.signs box27686_26_gram483_run0 0 0 1 10 (95592158019744) false = box27686_26_gram483_left := by decide +kernel

def box27686_26_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram483_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram483_right : Option (Grid 12) := box27686_26_gram483_rightRows.map Grid.ofRows
theorem box27686_26_gram483_right_eq : splitChild? row27686Orientation.signs box27686_26_gram483_run0 0 0 1 10 (95592158019744) true = box27686_26_gram483_right := by decide +kernel

theorem box27686_26_gram519_run : box27686_26_gram301_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram301_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram301_right

def box27686_26_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram301_right 0 0 3 7 (-27059964041381) false).map Grid.toRows)
def box27686_26_gram519_left : Option (Grid 12) := box27686_26_gram519_leftRows.map Grid.ofRows
theorem box27686_26_gram519_left_eq : splitChild? row27686Orientation.signs box27686_26_gram301_right 0 0 3 7 (-27059964041381) false = box27686_26_gram519_left := by decide +kernel

def box27686_26_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram301_right 0 0 3 7 (-27059964041381) true).map Grid.toRows)
def box27686_26_gram519_right : Option (Grid 12) := box27686_26_gram519_rightRows.map Grid.ofRows
theorem box27686_26_gram519_right_eq : splitChild? row27686Orientation.signs box27686_26_gram301_right 0 0 3 7 (-27059964041381) true = box27686_26_gram519_right := by decide +kernel

def box27686_26_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram519_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_26_gram520_run0 : Option (Grid 12) := box27686_26_gram520_run0Rows.map Grid.ofRows
theorem box27686_26_gram520_run0_eq : (box27686_26_gram519_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_26_gram520_run0 := by decide +kernel

theorem box27686_26_gram520_run : box27686_26_gram519_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_26_gram520_run0 :=
  box27686_26_gram520_run0_eq

def box27686_26_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram520_run0 0 0 1 10 (158818680696122) false).map Grid.toRows)
def box27686_26_gram520_left : Option (Grid 12) := box27686_26_gram520_leftRows.map Grid.ofRows
theorem box27686_26_gram520_left_eq : splitChild? row27686Orientation.signs box27686_26_gram520_run0 0 0 1 10 (158818680696122) false = box27686_26_gram520_left := by decide +kernel

def box27686_26_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram520_run0 0 0 1 10 (158818680696122) true).map Grid.toRows)
def box27686_26_gram520_right : Option (Grid 12) := box27686_26_gram520_rightRows.map Grid.ofRows
theorem box27686_26_gram520_right_eq : splitChild? row27686Orientation.signs box27686_26_gram520_run0 0 0 1 10 (158818680696122) true = box27686_26_gram520_right := by decide +kernel

theorem box27686_26_gram521_run : box27686_26_gram520_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram520_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram520_left

def box27686_26_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram520_left 0 0 1 7 (-80271107485356) false).map Grid.toRows)
def box27686_26_gram521_left : Option (Grid 12) := box27686_26_gram521_leftRows.map Grid.ofRows
theorem box27686_26_gram521_left_eq : splitChild? row27686Orientation.signs box27686_26_gram520_left 0 0 1 7 (-80271107485356) false = box27686_26_gram521_left := by decide +kernel

def box27686_26_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram520_left 0 0 1 7 (-80271107485356) true).map Grid.toRows)
def box27686_26_gram521_right : Option (Grid 12) := box27686_26_gram521_rightRows.map Grid.ofRows
theorem box27686_26_gram521_right_eq : splitChild? row27686Orientation.signs box27686_26_gram520_left 0 0 1 7 (-80271107485356) true = box27686_26_gram521_right := by decide +kernel

def box27686_26_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram521_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471))).map Grid.toRows)
def box27686_26_gram522_run0 : Option (Grid 12) := box27686_26_gram522_run0Rows.map Grid.ofRows
theorem box27686_26_gram522_run0_eq : (box27686_26_gram521_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471)) = box27686_26_gram522_run0 := by decide +kernel

theorem box27686_26_gram522_run : box27686_26_gram521_left.bind (run row27686Orientation.signs 8 0x9143437195417341437575a154a1a471) = box27686_26_gram522_run0 :=
  box27686_26_gram522_run0_eq

def box27686_26_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram522_run0 0 0 1 10 (138523730344169) false).map Grid.toRows)
def box27686_26_gram522_left : Option (Grid 12) := box27686_26_gram522_leftRows.map Grid.ofRows
theorem box27686_26_gram522_left_eq : splitChild? row27686Orientation.signs box27686_26_gram522_run0 0 0 1 10 (138523730344169) false = box27686_26_gram522_left := by decide +kernel

def box27686_26_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram522_run0 0 0 1 10 (138523730344169) true).map Grid.toRows)
def box27686_26_gram522_right : Option (Grid 12) := box27686_26_gram522_rightRows.map Grid.ofRows
theorem box27686_26_gram522_right_eq : splitChild? row27686Orientation.signs box27686_26_gram522_run0 0 0 1 10 (138523730344169) true = box27686_26_gram522_right := by decide +kernel

theorem box27686_26_gram567_run : box27686_26_gram519_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram519_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram519_right

def box27686_26_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram519_right 0 0 1 7 (-72955536047273) false).map Grid.toRows)
def box27686_26_gram567_left : Option (Grid 12) := box27686_26_gram567_leftRows.map Grid.ofRows
theorem box27686_26_gram567_left_eq : splitChild? row27686Orientation.signs box27686_26_gram519_right 0 0 1 7 (-72955536047273) false = box27686_26_gram567_left := by decide +kernel

def box27686_26_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram519_right 0 0 1 7 (-72955536047273) true).map Grid.toRows)
def box27686_26_gram567_right : Option (Grid 12) := box27686_26_gram567_rightRows.map Grid.ofRows
theorem box27686_26_gram567_right_eq : splitChild? row27686Orientation.signs box27686_26_gram519_right 0 0 1 7 (-72955536047273) true = box27686_26_gram567_right := by decide +kernel

theorem box27686_26_gram568_run : box27686_26_gram567_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram567_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram567_left

def box27686_26_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram567_left 0 0 1 10 (163075651333477) false).map Grid.toRows)
def box27686_26_gram568_left : Option (Grid 12) := box27686_26_gram568_leftRows.map Grid.ofRows
theorem box27686_26_gram568_left_eq : splitChild? row27686Orientation.signs box27686_26_gram567_left 0 0 1 10 (163075651333477) false = box27686_26_gram568_left := by decide +kernel

def box27686_26_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram567_left 0 0 1 10 (163075651333477) true).map Grid.toRows)
def box27686_26_gram568_right : Option (Grid 12) := box27686_26_gram568_rightRows.map Grid.ofRows
theorem box27686_26_gram568_right_eq : splitChild? row27686Orientation.signs box27686_26_gram567_left 0 0 1 10 (163075651333477) true = box27686_26_gram568_right := by decide +kernel

def box27686_26_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram568_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_26_gram569_run0 : Option (Grid 12) := box27686_26_gram569_run0Rows.map Grid.ofRows
theorem box27686_26_gram569_run0_eq : (box27686_26_gram568_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_26_gram569_run0 := by decide +kernel

theorem box27686_26_gram569_run : box27686_26_gram568_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_26_gram569_run0 :=
  box27686_26_gram569_run0_eq

def box27686_26_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram569_run0 0 0 3 7 (-3476440849032) false).map Grid.toRows)
def box27686_26_gram569_left : Option (Grid 12) := box27686_26_gram569_leftRows.map Grid.ofRows
theorem box27686_26_gram569_left_eq : splitChild? row27686Orientation.signs box27686_26_gram569_run0 0 0 3 7 (-3476440849032) false = box27686_26_gram569_left := by decide +kernel

def box27686_26_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram569_run0 0 0 3 7 (-3476440849032) true).map Grid.toRows)
def box27686_26_gram569_right : Option (Grid 12) := box27686_26_gram569_rightRows.map Grid.ofRows
theorem box27686_26_gram569_right_eq : splitChild? row27686Orientation.signs box27686_26_gram569_run0 0 0 3 7 (-3476440849032) true = box27686_26_gram569_right := by decide +kernel

def box27686_26_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram569_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_26_gram570_run0 : Option (Grid 12) := box27686_26_gram570_run0Rows.map Grid.ofRows
theorem box27686_26_gram570_run0_eq : (box27686_26_gram569_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_26_gram570_run0 := by decide +kernel

theorem box27686_26_gram570_run : box27686_26_gram569_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_26_gram570_run0 :=
  box27686_26_gram570_run0_eq

def box27686_26_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram570_run0 0 0 1 7 (-95592158019745) false).map Grid.toRows)
def box27686_26_gram570_left : Option (Grid 12) := box27686_26_gram570_leftRows.map Grid.ofRows
theorem box27686_26_gram570_left_eq : splitChild? row27686Orientation.signs box27686_26_gram570_run0 0 0 1 7 (-95592158019745) false = box27686_26_gram570_left := by decide +kernel

def box27686_26_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram570_run0 0 0 1 7 (-95592158019745) true).map Grid.toRows)
def box27686_26_gram570_right : Option (Grid 12) := box27686_26_gram570_rightRows.map Grid.ofRows
theorem box27686_26_gram570_right_eq : splitChild? row27686Orientation.signs box27686_26_gram570_run0 0 0 1 7 (-95592158019745) true = box27686_26_gram570_right := by decide +kernel

def box27686_26_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram570_left.bind (run row27686Orientation.signs 5 0x92309541327091434371))).map Grid.toRows)
def box27686_26_gram571_run0 : Option (Grid 12) := box27686_26_gram571_run0Rows.map Grid.ofRows
theorem box27686_26_gram571_run0_eq : (box27686_26_gram570_left.bind (run row27686Orientation.signs 5 0x92309541327091434371)) = box27686_26_gram571_run0 := by decide +kernel

theorem box27686_26_gram571_run : box27686_26_gram570_left.bind (run row27686Orientation.signs 5 0x92309541327091434371) = box27686_26_gram571_run0 :=
  box27686_26_gram571_run0_eq

def box27686_26_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram571_run0 0 0 1 10 (140652215662847) false).map Grid.toRows)
def box27686_26_gram571_left : Option (Grid 12) := box27686_26_gram571_leftRows.map Grid.ofRows
theorem box27686_26_gram571_left_eq : splitChild? row27686Orientation.signs box27686_26_gram571_run0 0 0 1 10 (140652215662847) false = box27686_26_gram571_left := by decide +kernel

def box27686_26_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram571_run0 0 0 1 10 (140652215662847) true).map Grid.toRows)
def box27686_26_gram571_right : Option (Grid 12) := box27686_26_gram571_rightRows.map Grid.ofRows
theorem box27686_26_gram571_right_eq : splitChild? row27686Orientation.signs box27686_26_gram571_run0 0 0 1 10 (140652215662847) true = box27686_26_gram571_right := by decide +kernel

theorem box27686_26_gram572_run : box27686_26_gram571_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram571_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram571_left

def box27686_26_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram571_left 0 0 3 7 (-15268202445207) false).map Grid.toRows)
def box27686_26_gram572_left : Option (Grid 12) := box27686_26_gram572_leftRows.map Grid.ofRows
theorem box27686_26_gram572_left_eq : splitChild? row27686Orientation.signs box27686_26_gram571_left 0 0 3 7 (-15268202445207) false = box27686_26_gram572_left := by decide +kernel

def box27686_26_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram571_left 0 0 3 7 (-15268202445207) true).map Grid.toRows)
def box27686_26_gram572_right : Option (Grid 12) := box27686_26_gram572_rightRows.map Grid.ofRows
theorem box27686_26_gram572_right_eq : splitChild? row27686Orientation.signs box27686_26_gram571_left 0 0 3 7 (-15268202445207) true = box27686_26_gram572_right := by decide +kernel

def box27686_26_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram571_right.bind (run row27686Orientation.signs 2 0x75a1a371))).map Grid.toRows)
def box27686_26_gram605_run0 : Option (Grid 12) := box27686_26_gram605_run0Rows.map Grid.ofRows
theorem box27686_26_gram605_run0_eq : (box27686_26_gram571_right.bind (run row27686Orientation.signs 2 0x75a1a371)) = box27686_26_gram605_run0 := by decide +kernel

theorem box27686_26_gram605_run : box27686_26_gram571_right.bind (run row27686Orientation.signs 2 0x75a1a371) = box27686_26_gram605_run0 :=
  box27686_26_gram605_run0_eq

def box27686_26_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram605_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
def box27686_26_gram605_left : Option (Grid 12) := box27686_26_gram605_leftRows.map Grid.ofRows
theorem box27686_26_gram605_left_eq : splitChild? row27686Orientation.signs box27686_26_gram605_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram605_left := by decide +kernel

def box27686_26_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram605_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
def box27686_26_gram605_right : Option (Grid 12) := box27686_26_gram605_rightRows.map Grid.ofRows
theorem box27686_26_gram605_right_eq : splitChild? row27686Orientation.signs box27686_26_gram605_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram605_right := by decide +kernel

def box27686_26_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram570_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_26_gram640_run0 : Option (Grid 12) := box27686_26_gram640_run0Rows.map Grid.ofRows
theorem box27686_26_gram640_run0_eq : (box27686_26_gram570_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_26_gram640_run0 := by decide +kernel

theorem box27686_26_gram640_run : box27686_26_gram570_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_26_gram640_run0 :=
  box27686_26_gram640_run0_eq

def box27686_26_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram640_run0 0 0 1 10 (140652215662847) false).map Grid.toRows)
def box27686_26_gram640_left : Option (Grid 12) := box27686_26_gram640_leftRows.map Grid.ofRows
theorem box27686_26_gram640_left_eq : splitChild? row27686Orientation.signs box27686_26_gram640_run0 0 0 1 10 (140652215662847) false = box27686_26_gram640_left := by decide +kernel

def box27686_26_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram640_run0 0 0 1 10 (140652215662847) true).map Grid.toRows)
def box27686_26_gram640_right : Option (Grid 12) := box27686_26_gram640_rightRows.map Grid.ofRows
theorem box27686_26_gram640_right_eq : splitChild? row27686Orientation.signs box27686_26_gram640_run0 0 0 1 10 (140652215662847) true = box27686_26_gram640_right := by decide +kernel

def box27686_26_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram640_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_26_gram641_run0 : Option (Grid 12) := box27686_26_gram641_run0Rows.map Grid.ofRows
theorem box27686_26_gram641_run0_eq : (box27686_26_gram640_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram641_run0 := by decide +kernel

theorem box27686_26_gram641_run : box27686_26_gram640_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram641_run0 :=
  box27686_26_gram641_run0_eq

def box27686_26_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram641_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
def box27686_26_gram641_left : Option (Grid 12) := box27686_26_gram641_leftRows.map Grid.ofRows
theorem box27686_26_gram641_left_eq : splitChild? row27686Orientation.signs box27686_26_gram641_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram641_left := by decide +kernel

def box27686_26_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram641_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
def box27686_26_gram641_right : Option (Grid 12) := box27686_26_gram641_rightRows.map Grid.ofRows
theorem box27686_26_gram641_right_eq : splitChild? row27686Orientation.signs box27686_26_gram641_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram641_right := by decide +kernel

def box27686_26_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram641_left.bind (run row27686Orientation.signs 3 0x327075a37031))).map Grid.toRows)
def box27686_26_gram642_run0 : Option (Grid 12) := box27686_26_gram642_run0Rows.map Grid.ofRows
theorem box27686_26_gram642_run0_eq : (box27686_26_gram641_left.bind (run row27686Orientation.signs 3 0x327075a37031)) = box27686_26_gram642_run0 := by decide +kernel

theorem box27686_26_gram642_run : box27686_26_gram641_left.bind (run row27686Orientation.signs 3 0x327075a37031) = box27686_26_gram642_run0 :=
  box27686_26_gram642_run0_eq

def box27686_26_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram642_run0 0 0 1 7 (-84273847033509) false).map Grid.toRows)
def box27686_26_gram642_left : Option (Grid 12) := box27686_26_gram642_leftRows.map Grid.ofRows
theorem box27686_26_gram642_left_eq : splitChild? row27686Orientation.signs box27686_26_gram642_run0 0 0 1 7 (-84273847033509) false = box27686_26_gram642_left := by decide +kernel

def box27686_26_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram642_run0 0 0 1 7 (-84273847033509) true).map Grid.toRows)
def box27686_26_gram642_right : Option (Grid 12) := box27686_26_gram642_rightRows.map Grid.ofRows
theorem box27686_26_gram642_right_eq : splitChild? row27686Orientation.signs box27686_26_gram642_run0 0 0 1 7 (-84273847033509) true = box27686_26_gram642_right := by decide +kernel

theorem box27686_26_gram667_run : box27686_26_gram641_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram641_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram641_right

def box27686_26_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram641_right 0 0 1 7 (-84273847033509) false).map Grid.toRows)
def box27686_26_gram667_left : Option (Grid 12) := box27686_26_gram667_leftRows.map Grid.ofRows
theorem box27686_26_gram667_left_eq : splitChild? row27686Orientation.signs box27686_26_gram641_right 0 0 1 7 (-84273847033509) false = box27686_26_gram667_left := by decide +kernel

def box27686_26_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram641_right 0 0 1 7 (-84273847033509) true).map Grid.toRows)
def box27686_26_gram667_right : Option (Grid 12) := box27686_26_gram667_rightRows.map Grid.ofRows
theorem box27686_26_gram667_right_eq : splitChild? row27686Orientation.signs box27686_26_gram641_right 0 0 1 7 (-84273847033509) true = box27686_26_gram667_right := by decide +kernel

theorem box27686_26_gram711_run : box27686_26_gram569_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram569_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram569_right

def box27686_26_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram569_right 0 0 1 7 (-95592158019745) false).map Grid.toRows)
def box27686_26_gram711_left : Option (Grid 12) := box27686_26_gram711_leftRows.map Grid.ofRows
theorem box27686_26_gram711_left_eq : splitChild? row27686Orientation.signs box27686_26_gram569_right 0 0 1 7 (-95592158019745) false = box27686_26_gram711_left := by decide +kernel

def box27686_26_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram569_right 0 0 1 7 (-95592158019745) true).map Grid.toRows)
def box27686_26_gram711_right : Option (Grid 12) := box27686_26_gram711_rightRows.map Grid.ofRows
theorem box27686_26_gram711_right_eq : splitChild? row27686Orientation.signs box27686_26_gram569_right 0 0 1 7 (-95592158019745) true = box27686_26_gram711_right := by decide +kernel

def box27686_26_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram711_left.bind (run row27686Orientation.signs 4 0x9230327043755471))).map Grid.toRows)
def box27686_26_gram712_run0 : Option (Grid 12) := box27686_26_gram712_run0Rows.map Grid.ofRows
theorem box27686_26_gram712_run0_eq : (box27686_26_gram711_left.bind (run row27686Orientation.signs 4 0x9230327043755471)) = box27686_26_gram712_run0 := by decide +kernel

theorem box27686_26_gram712_run : box27686_26_gram711_left.bind (run row27686Orientation.signs 4 0x9230327043755471) = box27686_26_gram712_run0 :=
  box27686_26_gram712_run0_eq

def box27686_26_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram712_run0 0 0 1 10 (140652215662847) false).map Grid.toRows)
def box27686_26_gram712_left : Option (Grid 12) := box27686_26_gram712_leftRows.map Grid.ofRows
theorem box27686_26_gram712_left_eq : splitChild? row27686Orientation.signs box27686_26_gram712_run0 0 0 1 10 (140652215662847) false = box27686_26_gram712_left := by decide +kernel

def box27686_26_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram712_run0 0 0 1 10 (140652215662847) true).map Grid.toRows)
def box27686_26_gram712_right : Option (Grid 12) := box27686_26_gram712_rightRows.map Grid.ofRows
theorem box27686_26_gram712_right_eq : splitChild? row27686Orientation.signs box27686_26_gram712_run0 0 0 1 10 (140652215662847) true = box27686_26_gram712_right := by decide +kernel

def box27686_26_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram712_right.bind (run row27686Orientation.signs 3 0x954187a1a471))).map Grid.toRows)
def box27686_26_gram732_run0 : Option (Grid 12) := box27686_26_gram732_run0Rows.map Grid.ofRows
theorem box27686_26_gram732_run0_eq : (box27686_26_gram712_right.bind (run row27686Orientation.signs 3 0x954187a1a471)) = box27686_26_gram732_run0 := by decide +kernel

theorem box27686_26_gram732_run : box27686_26_gram712_right.bind (run row27686Orientation.signs 3 0x954187a1a471) = box27686_26_gram732_run0 :=
  box27686_26_gram732_run0_eq

def box27686_26_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram732_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
def box27686_26_gram732_left : Option (Grid 12) := box27686_26_gram732_leftRows.map Grid.ofRows
theorem box27686_26_gram732_left_eq : splitChild? row27686Orientation.signs box27686_26_gram732_run0 0 0 3 7 (8315320747142) false = box27686_26_gram732_left := by decide +kernel

def box27686_26_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram732_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
def box27686_26_gram732_right : Option (Grid 12) := box27686_26_gram732_rightRows.map Grid.ofRows
theorem box27686_26_gram732_right_eq : splitChild? row27686Orientation.signs box27686_26_gram732_run0 0 0 3 7 (8315320747142) true = box27686_26_gram732_right := by decide +kernel

def box27686_26_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram711_right.bind (run row27686Orientation.signs 6 0x923095413270437575a15471))).map Grid.toRows)
def box27686_26_gram771_run0 : Option (Grid 12) := box27686_26_gram771_run0Rows.map Grid.ofRows
theorem box27686_26_gram771_run0_eq : (box27686_26_gram711_right.bind (run row27686Orientation.signs 6 0x923095413270437575a15471)) = box27686_26_gram771_run0 := by decide +kernel

theorem box27686_26_gram771_run : box27686_26_gram711_right.bind (run row27686Orientation.signs 6 0x923095413270437575a15471) = box27686_26_gram771_run0 :=
  box27686_26_gram771_run0_eq

def box27686_26_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram771_run0 0 0 1 10 (140652215662847) false).map Grid.toRows)
def box27686_26_gram771_left : Option (Grid 12) := box27686_26_gram771_leftRows.map Grid.ofRows
theorem box27686_26_gram771_left_eq : splitChild? row27686Orientation.signs box27686_26_gram771_run0 0 0 1 10 (140652215662847) false = box27686_26_gram771_left := by decide +kernel

def box27686_26_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram771_run0 0 0 1 10 (140652215662847) true).map Grid.toRows)
def box27686_26_gram771_right : Option (Grid 12) := box27686_26_gram771_rightRows.map Grid.ofRows
theorem box27686_26_gram771_right_eq : splitChild? row27686Orientation.signs box27686_26_gram771_run0 0 0 1 10 (140652215662847) true = box27686_26_gram771_right := by decide +kernel

def box27686_26_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram771_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
def box27686_26_gram772_run0 : Option (Grid 12) := box27686_26_gram772_run0Rows.map Grid.ofRows
theorem box27686_26_gram772_run0_eq : (box27686_26_gram771_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_26_gram772_run0 := by decide +kernel

theorem box27686_26_gram772_run : box27686_26_gram771_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_26_gram772_run0 :=
  box27686_26_gram772_run0_eq

def box27686_26_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram772_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
def box27686_26_gram772_left : Option (Grid 12) := box27686_26_gram772_leftRows.map Grid.ofRows
theorem box27686_26_gram772_left_eq : splitChild? row27686Orientation.signs box27686_26_gram772_run0 0 0 3 7 (8315320747142) false = box27686_26_gram772_left := by decide +kernel

def box27686_26_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram772_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
def box27686_26_gram772_right : Option (Grid 12) := box27686_26_gram772_rightRows.map Grid.ofRows
theorem box27686_26_gram772_right_eq : splitChild? row27686Orientation.signs box27686_26_gram772_run0 0 0 3 7 (8315320747142) true = box27686_26_gram772_right := by decide +kernel

theorem box27686_26_gram773_run : box27686_26_gram772_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram772_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram772_left

def box27686_26_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram772_left 0 0 1 7 (-84273847033509) false).map Grid.toRows)
def box27686_26_gram773_left : Option (Grid 12) := box27686_26_gram773_leftRows.map Grid.ofRows
theorem box27686_26_gram773_left_eq : splitChild? row27686Orientation.signs box27686_26_gram772_left 0 0 1 7 (-84273847033509) false = box27686_26_gram773_left := by decide +kernel

def box27686_26_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram772_left 0 0 1 7 (-84273847033509) true).map Grid.toRows)
def box27686_26_gram773_right : Option (Grid 12) := box27686_26_gram773_rightRows.map Grid.ofRows
theorem box27686_26_gram773_right_eq : splitChild? row27686Orientation.signs box27686_26_gram772_left 0 0 1 7 (-84273847033509) true = box27686_26_gram773_right := by decide +kernel

def box27686_26_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram771_right.bind (run row27686Orientation.signs 3 0x87a1a471a931))).map Grid.toRows)
def box27686_26_gram809_run0 : Option (Grid 12) := box27686_26_gram809_run0Rows.map Grid.ofRows
theorem box27686_26_gram809_run0_eq : (box27686_26_gram771_right.bind (run row27686Orientation.signs 3 0x87a1a471a931)) = box27686_26_gram809_run0 := by decide +kernel

theorem box27686_26_gram809_run : box27686_26_gram771_right.bind (run row27686Orientation.signs 3 0x87a1a471a931) = box27686_26_gram809_run0 :=
  box27686_26_gram809_run0_eq

def box27686_26_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram809_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
def box27686_26_gram809_left : Option (Grid 12) := box27686_26_gram809_leftRows.map Grid.ofRows
theorem box27686_26_gram809_left_eq : splitChild? row27686Orientation.signs box27686_26_gram809_run0 0 0 3 7 (8315320747142) false = box27686_26_gram809_left := by decide +kernel

def box27686_26_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram809_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
def box27686_26_gram809_right : Option (Grid 12) := box27686_26_gram809_rightRows.map Grid.ofRows
theorem box27686_26_gram809_right_eq : splitChild? row27686Orientation.signs box27686_26_gram809_run0 0 0 3 7 (8315320747142) true = box27686_26_gram809_right := by decide +kernel

def box27686_26_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram567_right.bind (run row27686Orientation.signs 3 0x3270a1737031))).map Grid.toRows)
def box27686_26_gram847_run0 : Option (Grid 12) := box27686_26_gram847_run0Rows.map Grid.ofRows
theorem box27686_26_gram847_run0_eq : (box27686_26_gram567_right.bind (run row27686Orientation.signs 3 0x3270a1737031)) = box27686_26_gram847_run0 := by decide +kernel

theorem box27686_26_gram847_run : box27686_26_gram567_right.bind (run row27686Orientation.signs 3 0x3270a1737031) = box27686_26_gram847_run0 :=
  box27686_26_gram847_run0_eq

def box27686_26_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram847_run0 0 0 1 10 (147025506028468) false).map Grid.toRows)
def box27686_26_gram847_left : Option (Grid 12) := box27686_26_gram847_leftRows.map Grid.ofRows
theorem box27686_26_gram847_left_eq : splitChild? row27686Orientation.signs box27686_26_gram847_run0 0 0 1 10 (147025506028468) false = box27686_26_gram847_left := by decide +kernel

def box27686_26_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram847_run0 0 0 1 10 (147025506028468) true).map Grid.toRows)
def box27686_26_gram847_right : Option (Grid 12) := box27686_26_gram847_rightRows.map Grid.ofRows
theorem box27686_26_gram847_right_eq : splitChild? row27686Orientation.signs box27686_26_gram847_run0 0 0 1 10 (147025506028468) true = box27686_26_gram847_right := by decide +kernel

theorem box27686_26_gram848_run : box27686_26_gram847_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram847_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram847_left

def box27686_26_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram847_left 0 0 3 7 (-3476440849032) false).map Grid.toRows)
def box27686_26_gram848_left : Option (Grid 12) := box27686_26_gram848_leftRows.map Grid.ofRows
theorem box27686_26_gram848_left_eq : splitChild? row27686Orientation.signs box27686_26_gram847_left 0 0 3 7 (-3476440849032) false = box27686_26_gram848_left := by decide +kernel

def box27686_26_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram847_left 0 0 3 7 (-3476440849032) true).map Grid.toRows)
def box27686_26_gram848_right : Option (Grid 12) := box27686_26_gram848_rightRows.map Grid.ofRows
theorem box27686_26_gram848_right_eq : splitChild? row27686Orientation.signs box27686_26_gram847_left 0 0 3 7 (-3476440849032) true = box27686_26_gram848_right := by decide +kernel

def box27686_26_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram848_left.bind (run row27686Orientation.signs 25 0x43a72173213032102173713275a1a471213032102173213032102173213032102173213032102173321021302173a3713270))).map Grid.toRows)
def box27686_26_gram849_run0 : Option (Grid 12) := box27686_26_gram849_run0Rows.map Grid.ofRows
theorem box27686_26_gram849_run0_eq : (box27686_26_gram848_left.bind (run row27686Orientation.signs 25 0x43a72173213032102173713275a1a471213032102173213032102173213032102173213032102173321021302173a3713270)) = box27686_26_gram849_run0 := by decide +kernel

theorem box27686_26_gram849_run : box27686_26_gram848_left.bind (run row27686Orientation.signs 25 0x43a72173213032102173713275a1a471213032102173213032102173213032102173213032102173321021302173a3713270) = box27686_26_gram849_run0 :=
  box27686_26_gram849_run0_eq

def box27686_26_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram849_run0 0 0 1 7 (-56001634951143) false).map Grid.toRows)
def box27686_26_gram849_left : Option (Grid 12) := box27686_26_gram849_leftRows.map Grid.ofRows
theorem box27686_26_gram849_left_eq : splitChild? row27686Orientation.signs box27686_26_gram849_run0 0 0 1 7 (-56001634951143) false = box27686_26_gram849_left := by decide +kernel

def box27686_26_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram849_run0 0 0 1 7 (-56001634951143) true).map Grid.toRows)
def box27686_26_gram849_right : Option (Grid 12) := box27686_26_gram849_rightRows.map Grid.ofRows
theorem box27686_26_gram849_right_eq : splitChild? row27686Orientation.signs box27686_26_gram849_run0 0 0 1 7 (-56001634951143) true = box27686_26_gram849_right := by decide +kernel

def box27686_26_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram849_left.bind (run row27686Orientation.signs 12 0x403121303210a9742173a073637243719731923021303210))).map Grid.toRows)
def box27686_26_gram850_run0 : Option (Grid 12) := box27686_26_gram850_run0Rows.map Grid.ofRows
theorem box27686_26_gram850_run0_eq : (box27686_26_gram849_left.bind (run row27686Orientation.signs 12 0x403121303210a9742173a073637243719731923021303210)) = box27686_26_gram850_run0 := by decide +kernel

theorem box27686_26_gram850_run : box27686_26_gram849_left.bind (run row27686Orientation.signs 12 0x403121303210a9742173a073637243719731923021303210) = box27686_26_gram850_run0 :=
  box27686_26_gram850_run0_eq

def box27686_26_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram850_run0 0 0 1 10 (132627143010342) false).map Grid.toRows)
def box27686_26_gram850_left : Option (Grid 12) := box27686_26_gram850_leftRows.map Grid.ofRows
theorem box27686_26_gram850_left_eq : splitChild? row27686Orientation.signs box27686_26_gram850_run0 0 0 1 10 (132627143010342) false = box27686_26_gram850_left := by decide +kernel

def box27686_26_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram850_run0 0 0 1 10 (132627143010342) true).map Grid.toRows)
def box27686_26_gram850_right : Option (Grid 12) := box27686_26_gram850_rightRows.map Grid.ofRows
theorem box27686_26_gram850_right_eq : splitChild? row27686Orientation.signs box27686_26_gram850_run0 0 0 1 10 (132627143010342) true = box27686_26_gram850_right := by decide +kernel

def box27686_26_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram848_right.bind (run row27686Orientation.signs 5 0x21733210217321303270))).map Grid.toRows)
def box27686_26_gram870_run0 : Option (Grid 12) := box27686_26_gram870_run0Rows.map Grid.ofRows
theorem box27686_26_gram870_run0_eq : (box27686_26_gram848_right.bind (run row27686Orientation.signs 5 0x21733210217321303270)) = box27686_26_gram870_run0 := by decide +kernel

theorem box27686_26_gram870_run : box27686_26_gram848_right.bind (run row27686Orientation.signs 5 0x21733210217321303270) = box27686_26_gram870_run0 :=
  box27686_26_gram870_run0_eq

def box27686_26_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram870_run0 0 0 1 7 (-50318914074801) false).map Grid.toRows)
def box27686_26_gram870_left : Option (Grid 12) := box27686_26_gram870_leftRows.map Grid.ofRows
theorem box27686_26_gram870_left_eq : splitChild? row27686Orientation.signs box27686_26_gram870_run0 0 0 1 7 (-50318914074801) false = box27686_26_gram870_left := by decide +kernel

def box27686_26_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram870_run0 0 0 1 7 (-50318914074801) true).map Grid.toRows)
def box27686_26_gram870_right : Option (Grid 12) := box27686_26_gram870_rightRows.map Grid.ofRows
theorem box27686_26_gram870_right_eq : splitChild? row27686Orientation.signs box27686_26_gram870_run0 0 0 1 7 (-50318914074801) true = box27686_26_gram870_right := by decide +kernel

def box27686_26_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram870_left.bind (run row27686Orientation.signs 21 0x321021732130321021732130321021735371a94192302130321043a7217375a1a471a371703121303210))).map Grid.toRows)
def box27686_26_gram871_run0 : Option (Grid 12) := box27686_26_gram871_run0Rows.map Grid.ofRows
theorem box27686_26_gram871_run0_eq : (box27686_26_gram870_left.bind (run row27686Orientation.signs 21 0x321021732130321021732130321021735371a94192302130321043a7217375a1a471a371703121303210)) = box27686_26_gram871_run0 := by decide +kernel

theorem box27686_26_gram871_run : box27686_26_gram870_left.bind (run row27686Orientation.signs 21 0x321021732130321021732130321021735371a94192302130321043a7217375a1a471a371703121303210) = box27686_26_gram871_run0 :=
  box27686_26_gram871_run0_eq

def box27686_26_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram871_run0 0 0 1 10 (132627143010342) false).map Grid.toRows)
def box27686_26_gram871_left : Option (Grid 12) := box27686_26_gram871_leftRows.map Grid.ofRows
theorem box27686_26_gram871_left_eq : splitChild? row27686Orientation.signs box27686_26_gram871_run0 0 0 1 10 (132627143010342) false = box27686_26_gram871_left := by decide +kernel

def box27686_26_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram871_run0 0 0 1 10 (132627143010342) true).map Grid.toRows)
def box27686_26_gram871_right : Option (Grid 12) := box27686_26_gram871_rightRows.map Grid.ofRows
theorem box27686_26_gram871_right_eq : splitChild? row27686Orientation.signs box27686_26_gram871_run0 0 0 1 10 (132627143010342) true = box27686_26_gram871_right := by decide +kernel

def box27686_26_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram871_left.bind (run row27686Orientation.signs 4 0x60525273507375a1))).map Grid.toRows)
def box27686_26_gram872_run0 : Option (Grid 12) := box27686_26_gram872_run0Rows.map Grid.ofRows
theorem box27686_26_gram872_run0_eq : (box27686_26_gram871_left.bind (run row27686Orientation.signs 4 0x60525273507375a1)) = box27686_26_gram872_run0 := by decide +kernel

theorem box27686_26_gram872_run : box27686_26_gram871_left.bind (run row27686Orientation.signs 4 0x60525273507375a1) = box27686_26_gram872_run0 :=
  box27686_26_gram872_run0_eq

def box27686_26_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram872_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
def box27686_26_gram872_left : Option (Grid 12) := box27686_26_gram872_leftRows.map Grid.ofRows
theorem box27686_26_gram872_left_eq : splitChild? row27686Orientation.signs box27686_26_gram872_run0 0 0 3 7 (8315320747142) false = box27686_26_gram872_left := by decide +kernel

def box27686_26_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram872_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
def box27686_26_gram872_right : Option (Grid 12) := box27686_26_gram872_rightRows.map Grid.ofRows
theorem box27686_26_gram872_right_eq : splitChild? row27686Orientation.signs box27686_26_gram872_run0 0 0 3 7 (8315320747142) true = box27686_26_gram872_right := by decide +kernel

def box27686_26_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram871_right.bind (run row27686Orientation.signs 7 0x632060525273507387a175a1a471))).map Grid.toRows)
def box27686_26_gram897_run0 : Option (Grid 12) := box27686_26_gram897_run0Rows.map Grid.ofRows
theorem box27686_26_gram897_run0_eq : (box27686_26_gram871_right.bind (run row27686Orientation.signs 7 0x632060525273507387a175a1a471)) = box27686_26_gram897_run0 := by decide +kernel

theorem box27686_26_gram897_run : box27686_26_gram871_right.bind (run row27686Orientation.signs 7 0x632060525273507387a175a1a471) = box27686_26_gram897_run0 :=
  box27686_26_gram897_run0_eq

def box27686_26_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram897_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
def box27686_26_gram897_left : Option (Grid 12) := box27686_26_gram897_leftRows.map Grid.ofRows
theorem box27686_26_gram897_left_eq : splitChild? row27686Orientation.signs box27686_26_gram897_run0 0 0 3 7 (8315320747142) false = box27686_26_gram897_left := by decide +kernel

def box27686_26_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram897_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
def box27686_26_gram897_right : Option (Grid 12) := box27686_26_gram897_rightRows.map Grid.ofRows
theorem box27686_26_gram897_right_eq : splitChild? row27686Orientation.signs box27686_26_gram897_run0 0 0 3 7 (8315320747142) true = box27686_26_gram897_right := by decide +kernel

theorem box27686_26_gram905_run : box27686_26_gram897_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram897_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram897_right

def box27686_26_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram897_right 0 0 1 7 (-61637225061037) false).map Grid.toRows)
def box27686_26_gram905_left : Option (Grid 12) := box27686_26_gram905_leftRows.map Grid.ofRows
theorem box27686_26_gram905_left_eq : splitChild? row27686Orientation.signs box27686_26_gram897_right 0 0 1 7 (-61637225061037) false = box27686_26_gram905_left := by decide +kernel

def box27686_26_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram897_right 0 0 1 7 (-61637225061037) true).map Grid.toRows)
def box27686_26_gram905_right : Option (Grid 12) := box27686_26_gram905_rightRows.map Grid.ofRows
theorem box27686_26_gram905_right_eq : splitChild? row27686Orientation.signs box27686_26_gram897_right 0 0 1 7 (-61637225061037) true = box27686_26_gram905_right := by decide +kernel

theorem box27686_26_gram936_run : box27686_26_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram0_right

def box27686_26_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram0_right 0 0 3 7 (114441175112711) false).map Grid.toRows)
def box27686_26_gram936_left : Option (Grid 12) := box27686_26_gram936_leftRows.map Grid.ofRows
theorem box27686_26_gram936_left_eq : splitChild? row27686Orientation.signs box27686_26_gram0_right 0 0 3 7 (114441175112711) false = box27686_26_gram936_left := by decide +kernel

def box27686_26_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram0_right 0 0 3 7 (114441175112711) true).map Grid.toRows)
def box27686_26_gram936_right : Option (Grid 12) := box27686_26_gram936_rightRows.map Grid.ofRows
theorem box27686_26_gram936_right_eq : splitChild? row27686Orientation.signs box27686_26_gram0_right 0 0 3 7 (114441175112711) true = box27686_26_gram936_right := by decide +kernel

theorem box27686_26_gram937_run : box27686_26_gram936_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram936_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram936_left

def box27686_26_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram936_left 0 0 1 10 (118228779992217) false).map Grid.toRows)
def box27686_26_gram937_left : Option (Grid 12) := box27686_26_gram937_leftRows.map Grid.ofRows
theorem box27686_26_gram937_left_eq : splitChild? row27686Orientation.signs box27686_26_gram936_left 0 0 1 10 (118228779992217) false = box27686_26_gram937_left := by decide +kernel

def box27686_26_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram936_left 0 0 1 10 (118228779992217) true).map Grid.toRows)
def box27686_26_gram937_right : Option (Grid 12) := box27686_26_gram937_rightRows.map Grid.ofRows
theorem box27686_26_gram937_right_eq : splitChild? row27686Orientation.signs box27686_26_gram936_left 0 0 1 10 (118228779992217) true = box27686_26_gram937_right := by decide +kernel

theorem box27686_26_gram938_run : box27686_26_gram937_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram937_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram937_left

def box27686_26_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram937_left 0 0 1 7 (-117794637194548) false).map Grid.toRows)
def box27686_26_gram938_left : Option (Grid 12) := box27686_26_gram938_leftRows.map Grid.ofRows
theorem box27686_26_gram938_left_eq : splitChild? row27686Orientation.signs box27686_26_gram937_left 0 0 1 7 (-117794637194548) false = box27686_26_gram938_left := by decide +kernel

def box27686_26_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram937_left 0 0 1 7 (-117794637194548) true).map Grid.toRows)
def box27686_26_gram938_right : Option (Grid 12) := box27686_26_gram938_rightRows.map Grid.ofRows
theorem box27686_26_gram938_right_eq : splitChild? row27686Orientation.signs box27686_26_gram937_left 0 0 1 7 (-117794637194548) true = box27686_26_gram938_right := by decide +kernel

theorem box27686_26_gram974_run : box27686_26_gram938_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram938_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram938_right

def box27686_26_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram938_right 0 0 3 7 (67274128728014) false).map Grid.toRows)
def box27686_26_gram974_left : Option (Grid 12) := box27686_26_gram974_leftRows.map Grid.ofRows
theorem box27686_26_gram974_left_eq : splitChild? row27686Orientation.signs box27686_26_gram938_right 0 0 3 7 (67274128728014) false = box27686_26_gram974_left := by decide +kernel

def box27686_26_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram938_right 0 0 3 7 (67274128728014) true).map Grid.toRows)
def box27686_26_gram974_right : Option (Grid 12) := box27686_26_gram974_rightRows.map Grid.ofRows
theorem box27686_26_gram974_right_eq : splitChild? row27686Orientation.signs box27686_26_gram938_right 0 0 3 7 (67274128728014) true = box27686_26_gram974_right := by decide +kernel

theorem box27686_26_gram975_run : box27686_26_gram974_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram974_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram974_left

def box27686_26_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram974_left 0 0 1 10 (72955536047272) false).map Grid.toRows)
def box27686_26_gram975_left : Option (Grid 12) := box27686_26_gram975_leftRows.map Grid.ofRows
theorem box27686_26_gram975_left_eq : splitChild? row27686Orientation.signs box27686_26_gram974_left 0 0 1 10 (72955536047272) false = box27686_26_gram975_left := by decide +kernel

def box27686_26_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram974_left 0 0 1 10 (72955536047272) true).map Grid.toRows)
def box27686_26_gram975_right : Option (Grid 12) := box27686_26_gram975_rightRows.map Grid.ofRows
theorem box27686_26_gram975_right_eq : splitChild? row27686Orientation.signs box27686_26_gram974_left 0 0 1 10 (72955536047272) true = box27686_26_gram975_right := by decide +kernel

theorem box27686_26_gram976_run : box27686_26_gram975_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram975_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram975_left

def box27686_26_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram975_left 0 0 1 7 (-72738464648438) false).map Grid.toRows)
def box27686_26_gram976_left : Option (Grid 12) := box27686_26_gram976_leftRows.map Grid.ofRows
theorem box27686_26_gram976_left_eq : splitChild? row27686Orientation.signs box27686_26_gram975_left 0 0 1 7 (-72738464648438) false = box27686_26_gram976_left := by decide +kernel

def box27686_26_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram975_left 0 0 1 7 (-72738464648438) true).map Grid.toRows)
def box27686_26_gram976_right : Option (Grid 12) := box27686_26_gram976_rightRows.map Grid.ofRows
theorem box27686_26_gram976_right_eq : splitChild? row27686Orientation.signs box27686_26_gram975_left 0 0 1 7 (-72738464648438) true = box27686_26_gram976_right := by decide +kernel

theorem box27686_26_gram1012_run : box27686_26_gram976_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram976_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram976_right

def box27686_26_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram976_right 0 0 3 7 (43690605535665) false).map Grid.toRows)
def box27686_26_gram1012_left : Option (Grid 12) := box27686_26_gram1012_leftRows.map Grid.ofRows
theorem box27686_26_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_26_gram976_right 0 0 3 7 (43690605535665) false = box27686_26_gram1012_left := by decide +kernel

def box27686_26_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram976_right 0 0 3 7 (43690605535665) true).map Grid.toRows)
def box27686_26_gram1012_right : Option (Grid 12) := box27686_26_gram1012_rightRows.map Grid.ofRows
theorem box27686_26_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_26_gram976_right 0 0 3 7 (43690605535665) true = box27686_26_gram1012_right := by decide +kernel

theorem box27686_26_gram1013_run : box27686_26_gram1012_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1012_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1012_left

def box27686_26_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1012_left 0 0 1 10 (50318914074800) false).map Grid.toRows)
def box27686_26_gram1013_left : Option (Grid 12) := box27686_26_gram1013_leftRows.map Grid.ofRows
theorem box27686_26_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1012_left 0 0 1 10 (50318914074800) false = box27686_26_gram1013_left := by decide +kernel

def box27686_26_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1012_left 0 0 1 10 (50318914074800) true).map Grid.toRows)
def box27686_26_gram1013_right : Option (Grid 12) := box27686_26_gram1013_rightRows.map Grid.ofRows
theorem box27686_26_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1012_left 0 0 1 10 (50318914074800) true = box27686_26_gram1013_right := by decide +kernel

theorem box27686_26_gram1036_run : box27686_26_gram1012_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1012_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1012_right

def box27686_26_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1012_right 0 0 1 10 (50318914074800) false).map Grid.toRows)
def box27686_26_gram1036_left : Option (Grid 12) := box27686_26_gram1036_leftRows.map Grid.ofRows
theorem box27686_26_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1012_right 0 0 1 10 (50318914074800) false = box27686_26_gram1036_left := by decide +kernel

def box27686_26_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1012_right 0 0 1 10 (50318914074800) true).map Grid.toRows)
def box27686_26_gram1036_right : Option (Grid 12) := box27686_26_gram1036_rightRows.map Grid.ofRows
theorem box27686_26_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1012_right 0 0 1 10 (50318914074800) true = box27686_26_gram1036_right := by decide +kernel

theorem box27686_26_gram1069_run : box27686_26_gram975_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram975_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram975_right

def box27686_26_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram975_right 0 0 1 7 (-72738464648438) false).map Grid.toRows)
def box27686_26_gram1069_left : Option (Grid 12) := box27686_26_gram1069_leftRows.map Grid.ofRows
theorem box27686_26_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_26_gram975_right 0 0 1 7 (-72738464648438) false = box27686_26_gram1069_left := by decide +kernel

def box27686_26_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram975_right 0 0 1 7 (-72738464648438) true).map Grid.toRows)
def box27686_26_gram1069_right : Option (Grid 12) := box27686_26_gram1069_rightRows.map Grid.ofRows
theorem box27686_26_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_26_gram975_right 0 0 1 7 (-72738464648438) true = box27686_26_gram1069_right := by decide +kernel

theorem box27686_26_gram1070_run : box27686_26_gram1069_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1069_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1069_left

def box27686_26_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1069_left 0 0 3 7 (43690605535665) false).map Grid.toRows)
def box27686_26_gram1070_left : Option (Grid 12) := box27686_26_gram1070_leftRows.map Grid.ofRows
theorem box27686_26_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1069_left 0 0 3 7 (43690605535665) false = box27686_26_gram1070_left := by decide +kernel

def box27686_26_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1069_left 0 0 3 7 (43690605535665) true).map Grid.toRows)
def box27686_26_gram1070_right : Option (Grid 12) := box27686_26_gram1070_rightRows.map Grid.ofRows
theorem box27686_26_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1069_left 0 0 3 7 (43690605535665) true = box27686_26_gram1070_right := by decide +kernel

theorem box27686_26_gram1123_run : box27686_26_gram1069_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1069_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1069_right

def box27686_26_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1069_right 0 0 3 7 (43690605535665) false).map Grid.toRows)
def box27686_26_gram1123_left : Option (Grid 12) := box27686_26_gram1123_leftRows.map Grid.ofRows
theorem box27686_26_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1069_right 0 0 3 7 (43690605535665) false = box27686_26_gram1123_left := by decide +kernel

def box27686_26_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1069_right 0 0 3 7 (43690605535665) true).map Grid.toRows)
def box27686_26_gram1123_right : Option (Grid 12) := box27686_26_gram1123_rightRows.map Grid.ofRows
theorem box27686_26_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1069_right 0 0 3 7 (43690605535665) true = box27686_26_gram1123_right := by decide +kernel

def box27686_26_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1123_left.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_26_gram1124_run0 : Option (Grid 12) := box27686_26_gram1124_run0Rows.map Grid.ofRows
theorem box27686_26_gram1124_run0_eq : (box27686_26_gram1123_left.bind (run row27686Orientation.signs 1 0x2130)) = box27686_26_gram1124_run0 := by decide +kernel

theorem box27686_26_gram1124_run : box27686_26_gram1123_left.bind (run row27686Orientation.signs 1 0x2130) = box27686_26_gram1124_run0 :=
  box27686_26_gram1124_run0_eq

def box27686_26_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1124_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram1124_left : Option (Grid 12) := box27686_26_gram1124_leftRows.map Grid.ofRows
theorem box27686_26_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1124_run0 0 0 1 10 (95592158019744) false = box27686_26_gram1124_left := by decide +kernel

def box27686_26_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1124_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram1124_right : Option (Grid 12) := box27686_26_gram1124_rightRows.map Grid.ofRows
theorem box27686_26_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1124_run0 0 0 1 10 (95592158019744) true = box27686_26_gram1124_right := by decide +kernel

theorem box27686_26_gram1125_run : box27686_26_gram1124_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1124_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1124_left

def box27686_26_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1124_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1125_left : Option (Grid 12) := box27686_26_gram1125_leftRows.map Grid.ofRows
theorem box27686_26_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1124_left 0 0 1 7 (-50210378375383) false = box27686_26_gram1125_left := by decide +kernel

def box27686_26_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1124_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1125_right : Option (Grid 12) := box27686_26_gram1125_rightRows.map Grid.ofRows
theorem box27686_26_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1124_left 0 0 1 7 (-50210378375383) true = box27686_26_gram1125_right := by decide +kernel

theorem box27686_26_gram1148_run : box27686_26_gram1124_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1124_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1124_right

def box27686_26_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1124_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1148_left : Option (Grid 12) := box27686_26_gram1148_leftRows.map Grid.ofRows
theorem box27686_26_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1124_right 0 0 1 7 (-50210378375383) false = box27686_26_gram1148_left := by decide +kernel

def box27686_26_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1124_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1148_right : Option (Grid 12) := box27686_26_gram1148_rightRows.map Grid.ofRows
theorem box27686_26_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1124_right 0 0 1 7 (-50210378375383) true = box27686_26_gram1148_right := by decide +kernel

def box27686_26_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1148_left.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
def box27686_26_gram1149_run0 : Option (Grid 12) := box27686_26_gram1149_run0Rows.map Grid.ofRows
theorem box27686_26_gram1149_run0_eq : (box27686_26_gram1148_left.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_26_gram1149_run0 := by decide +kernel

theorem box27686_26_gram1149_run : box27686_26_gram1148_left.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_26_gram1149_run0 :=
  box27686_26_gram1149_run0_eq

def box27686_26_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1149_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram1149_left : Option (Grid 12) := box27686_26_gram1149_leftRows.map Grid.ofRows
theorem box27686_26_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1149_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1149_left := by decide +kernel

def box27686_26_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1149_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram1149_right : Option (Grid 12) := box27686_26_gram1149_rightRows.map Grid.ofRows
theorem box27686_26_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1149_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1149_right := by decide +kernel

theorem box27686_26_gram1183_run : box27686_26_gram1123_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1123_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1123_right

def box27686_26_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1123_right 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram1183_left : Option (Grid 12) := box27686_26_gram1183_leftRows.map Grid.ofRows
theorem box27686_26_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1123_right 0 0 1 10 (95592158019744) false = box27686_26_gram1183_left := by decide +kernel

def box27686_26_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1123_right 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram1183_right : Option (Grid 12) := box27686_26_gram1183_rightRows.map Grid.ofRows
theorem box27686_26_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1123_right 0 0 1 10 (95592158019744) true = box27686_26_gram1183_right := by decide +kernel

theorem box27686_26_gram1184_run : box27686_26_gram1183_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1183_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1183_left

def box27686_26_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1183_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1184_left : Option (Grid 12) := box27686_26_gram1184_leftRows.map Grid.ofRows
theorem box27686_26_gram1184_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1183_left 0 0 1 7 (-50210378375383) false = box27686_26_gram1184_left := by decide +kernel

def box27686_26_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1183_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1184_right : Option (Grid 12) := box27686_26_gram1184_rightRows.map Grid.ofRows
theorem box27686_26_gram1184_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1183_left 0 0 1 7 (-50210378375383) true = box27686_26_gram1184_right := by decide +kernel

def box27686_26_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1184_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_26_gram1190_run0 : Option (Grid 12) := box27686_26_gram1190_run0Rows.map Grid.ofRows
theorem box27686_26_gram1190_run0_eq : (box27686_26_gram1184_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_26_gram1190_run0 := by decide +kernel

theorem box27686_26_gram1190_run : box27686_26_gram1184_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_26_gram1190_run0 :=
  box27686_26_gram1190_run0_eq

def box27686_26_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1190_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram1190_left : Option (Grid 12) := box27686_26_gram1190_leftRows.map Grid.ofRows
theorem box27686_26_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1190_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1190_left := by decide +kernel

def box27686_26_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1190_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram1190_right : Option (Grid 12) := box27686_26_gram1190_rightRows.map Grid.ofRows
theorem box27686_26_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1190_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1190_right := by decide +kernel

theorem box27686_26_gram1211_run : box27686_26_gram1183_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1183_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1183_right

def box27686_26_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1183_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1211_left : Option (Grid 12) := box27686_26_gram1211_leftRows.map Grid.ofRows
theorem box27686_26_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1183_right 0 0 1 7 (-50210378375383) false = box27686_26_gram1211_left := by decide +kernel

def box27686_26_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1183_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1211_right : Option (Grid 12) := box27686_26_gram1211_rightRows.map Grid.ofRows
theorem box27686_26_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1183_right 0 0 1 7 (-50210378375383) true = box27686_26_gram1211_right := by decide +kernel

def box27686_26_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1211_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_26_gram1212_run0 : Option (Grid 12) := box27686_26_gram1212_run0Rows.map Grid.ofRows
theorem box27686_26_gram1212_run0_eq : (box27686_26_gram1211_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_26_gram1212_run0 := by decide +kernel

theorem box27686_26_gram1212_run : box27686_26_gram1211_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_26_gram1212_run0 :=
  box27686_26_gram1212_run0_eq

def box27686_26_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1212_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram1212_left : Option (Grid 12) := box27686_26_gram1212_leftRows.map Grid.ofRows
theorem box27686_26_gram1212_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1212_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1212_left := by decide +kernel

def box27686_26_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1212_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram1212_right : Option (Grid 12) := box27686_26_gram1212_rightRows.map Grid.ofRows
theorem box27686_26_gram1212_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1212_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1212_right := by decide +kernel

def box27686_26_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1211_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_26_gram1231_run0 : Option (Grid 12) := box27686_26_gram1231_run0Rows.map Grid.ofRows
theorem box27686_26_gram1231_run0_eq : (box27686_26_gram1211_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_26_gram1231_run0 := by decide +kernel

theorem box27686_26_gram1231_run : box27686_26_gram1211_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_26_gram1231_run0 :=
  box27686_26_gram1231_run0_eq

def box27686_26_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1231_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram1231_left : Option (Grid 12) := box27686_26_gram1231_leftRows.map Grid.ofRows
theorem box27686_26_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1231_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1231_left := by decide +kernel

def box27686_26_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1231_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram1231_right : Option (Grid 12) := box27686_26_gram1231_rightRows.map Grid.ofRows
theorem box27686_26_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1231_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1231_right := by decide +kernel

def box27686_26_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1231_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
def box27686_26_gram1243_run0 : Option (Grid 12) := box27686_26_gram1243_run0Rows.map Grid.ofRows
theorem box27686_26_gram1243_run0_eq : (box27686_26_gram1231_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_26_gram1243_run0 := by decide +kernel

theorem box27686_26_gram1243_run : box27686_26_gram1231_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_26_gram1243_run0 :=
  box27686_26_gram1243_run0_eq

def box27686_26_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1243_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
def box27686_26_gram1243_left : Option (Grid 12) := box27686_26_gram1243_leftRows.map Grid.ofRows
theorem box27686_26_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1243_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1243_left := by decide +kernel

def box27686_26_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1243_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
def box27686_26_gram1243_right : Option (Grid 12) := box27686_26_gram1243_rightRows.map Grid.ofRows
theorem box27686_26_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1243_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1243_right := by decide +kernel

theorem box27686_26_gram1258_run : box27686_26_gram974_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram974_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram974_right

def box27686_26_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram974_right 0 0 1 10 (72955536047272) false).map Grid.toRows)
def box27686_26_gram1258_left : Option (Grid 12) := box27686_26_gram1258_leftRows.map Grid.ofRows
theorem box27686_26_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_26_gram974_right 0 0 1 10 (72955536047272) false = box27686_26_gram1258_left := by decide +kernel

def box27686_26_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram974_right 0 0 1 10 (72955536047272) true).map Grid.toRows)
def box27686_26_gram1258_right : Option (Grid 12) := box27686_26_gram1258_rightRows.map Grid.ofRows
theorem box27686_26_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_26_gram974_right 0 0 1 10 (72955536047272) true = box27686_26_gram1258_right := by decide +kernel

theorem box27686_26_gram1259_run : box27686_26_gram1258_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1258_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1258_left

def box27686_26_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1258_left 0 0 1 7 (-72738464648438) false).map Grid.toRows)
def box27686_26_gram1259_left : Option (Grid 12) := box27686_26_gram1259_leftRows.map Grid.ofRows
theorem box27686_26_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1258_left 0 0 1 7 (-72738464648438) false = box27686_26_gram1259_left := by decide +kernel

def box27686_26_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1258_left 0 0 1 7 (-72738464648438) true).map Grid.toRows)
def box27686_26_gram1259_right : Option (Grid 12) := box27686_26_gram1259_rightRows.map Grid.ofRows
theorem box27686_26_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1258_left 0 0 1 7 (-72738464648438) true = box27686_26_gram1259_right := by decide +kernel

def box27686_26_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1259_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
def box27686_26_gram1273_run0 : Option (Grid 12) := box27686_26_gram1273_run0Rows.map Grid.ofRows
theorem box27686_26_gram1273_run0_eq : (box27686_26_gram1259_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_26_gram1273_run0 := by decide +kernel

theorem box27686_26_gram1273_run : box27686_26_gram1259_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_26_gram1273_run0 :=
  box27686_26_gram1273_run0_eq

def box27686_26_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1273_run0 0 0 3 7 (90857651920362) false).map Grid.toRows)
def box27686_26_gram1273_left : Option (Grid 12) := box27686_26_gram1273_leftRows.map Grid.ofRows
theorem box27686_26_gram1273_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1273_run0 0 0 3 7 (90857651920362) false = box27686_26_gram1273_left := by decide +kernel

def box27686_26_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1273_run0 0 0 3 7 (90857651920362) true).map Grid.toRows)
def box27686_26_gram1273_right : Option (Grid 12) := box27686_26_gram1273_rightRows.map Grid.ofRows
theorem box27686_26_gram1273_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1273_run0 0 0 3 7 (90857651920362) true = box27686_26_gram1273_right := by decide +kernel

def box27686_26_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1273_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_26_gram1274_run0 : Option (Grid 12) := box27686_26_gram1274_run0Rows.map Grid.ofRows
theorem box27686_26_gram1274_run0_eq : (box27686_26_gram1273_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram1274_run0 := by decide +kernel

theorem box27686_26_gram1274_run : box27686_26_gram1273_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram1274_run0 :=
  box27686_26_gram1274_run0_eq

def box27686_26_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1274_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
def box27686_26_gram1274_left : Option (Grid 12) := box27686_26_gram1274_leftRows.map Grid.ofRows
theorem box27686_26_gram1274_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1274_run0 0 0 1 10 (50318914074800) false = box27686_26_gram1274_left := by decide +kernel

def box27686_26_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1274_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
def box27686_26_gram1274_right : Option (Grid 12) := box27686_26_gram1274_rightRows.map Grid.ofRows
theorem box27686_26_gram1274_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1274_run0 0 0 1 10 (50318914074800) true = box27686_26_gram1274_right := by decide +kernel

theorem box27686_26_gram1296_run : box27686_26_gram1274_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1274_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1274_right

def box27686_26_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1274_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1296_left : Option (Grid 12) := box27686_26_gram1296_leftRows.map Grid.ofRows
theorem box27686_26_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1274_right 0 0 1 7 (-50210378375383) false = box27686_26_gram1296_left := by decide +kernel

def box27686_26_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1274_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1296_right : Option (Grid 12) := box27686_26_gram1296_rightRows.map Grid.ofRows
theorem box27686_26_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1274_right 0 0 1 7 (-50210378375383) true = box27686_26_gram1296_right := by decide +kernel

theorem box27686_26_gram1298_run : box27686_26_gram1296_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1296_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1296_right

def box27686_26_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1296_right 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram1298_left : Option (Grid 12) := box27686_26_gram1298_leftRows.map Grid.ofRows
theorem box27686_26_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1296_right 0 0 3 7 (79065890324188) false = box27686_26_gram1298_left := by decide +kernel

def box27686_26_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1296_right 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram1298_right : Option (Grid 12) := box27686_26_gram1298_rightRows.map Grid.ofRows
theorem box27686_26_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1296_right 0 0 3 7 (79065890324188) true = box27686_26_gram1298_right := by decide +kernel

def box27686_26_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1298_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_26_gram1310_run0 : Option (Grid 12) := box27686_26_gram1310_run0Rows.map Grid.ofRows
theorem box27686_26_gram1310_run0_eq : (box27686_26_gram1298_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1310_run0 := by decide +kernel

theorem box27686_26_gram1310_run : box27686_26_gram1298_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1310_run0 :=
  box27686_26_gram1310_run0_eq

def box27686_26_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1310_run0 0 0 1 10 (61637225061036) false).map Grid.toRows)
def box27686_26_gram1310_left : Option (Grid 12) := box27686_26_gram1310_leftRows.map Grid.ofRows
theorem box27686_26_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1310_run0 0 0 1 10 (61637225061036) false = box27686_26_gram1310_left := by decide +kernel

def box27686_26_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1310_run0 0 0 1 10 (61637225061036) true).map Grid.toRows)
def box27686_26_gram1310_right : Option (Grid 12) := box27686_26_gram1310_rightRows.map Grid.ofRows
theorem box27686_26_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1310_run0 0 0 1 10 (61637225061036) true = box27686_26_gram1310_right := by decide +kernel

def box27686_26_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1273_right.bind (run row27686Orientation.signs 1 0x8431))).map Grid.toRows)
def box27686_26_gram1329_run0 : Option (Grid 12) := box27686_26_gram1329_run0Rows.map Grid.ofRows
theorem box27686_26_gram1329_run0_eq : (box27686_26_gram1273_right.bind (run row27686Orientation.signs 1 0x8431)) = box27686_26_gram1329_run0 := by decide +kernel

theorem box27686_26_gram1329_run : box27686_26_gram1273_right.bind (run row27686Orientation.signs 1 0x8431) = box27686_26_gram1329_run0 :=
  box27686_26_gram1329_run0_eq

def box27686_26_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1329_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
def box27686_26_gram1329_left : Option (Grid 12) := box27686_26_gram1329_leftRows.map Grid.ofRows
theorem box27686_26_gram1329_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1329_run0 0 0 1 10 (50318914074800) false = box27686_26_gram1329_left := by decide +kernel

def box27686_26_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1329_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
def box27686_26_gram1329_right : Option (Grid 12) := box27686_26_gram1329_rightRows.map Grid.ofRows
theorem box27686_26_gram1329_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1329_run0 0 0 1 10 (50318914074800) true = box27686_26_gram1329_right := by decide +kernel

theorem box27686_26_gram1347_run : box27686_26_gram1329_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1329_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1329_right

def box27686_26_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1329_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1347_left : Option (Grid 12) := box27686_26_gram1347_leftRows.map Grid.ofRows
theorem box27686_26_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1329_right 0 0 1 7 (-50210378375383) false = box27686_26_gram1347_left := by decide +kernel

def box27686_26_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1329_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1347_right : Option (Grid 12) := box27686_26_gram1347_rightRows.map Grid.ofRows
theorem box27686_26_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1329_right 0 0 1 7 (-50210378375383) true = box27686_26_gram1347_right := by decide +kernel

theorem box27686_26_gram1349_run : box27686_26_gram1347_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1347_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1347_right

def box27686_26_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1347_right 0 0 3 7 (102649413516536) false).map Grid.toRows)
def box27686_26_gram1349_left : Option (Grid 12) := box27686_26_gram1349_leftRows.map Grid.ofRows
theorem box27686_26_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1347_right 0 0 3 7 (102649413516536) false = box27686_26_gram1349_left := by decide +kernel

def box27686_26_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1347_right 0 0 3 7 (102649413516536) true).map Grid.toRows)
def box27686_26_gram1349_right : Option (Grid 12) := box27686_26_gram1349_rightRows.map Grid.ofRows
theorem box27686_26_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1347_right 0 0 3 7 (102649413516536) true = box27686_26_gram1349_right := by decide +kernel

def box27686_26_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1349_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031))).map Grid.toRows)
def box27686_26_gram1350_run0 : Option (Grid 12) := box27686_26_gram1350_run0Rows.map Grid.ofRows
theorem box27686_26_gram1350_run0_eq : (box27686_26_gram1349_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031)) = box27686_26_gram1350_run0 := by decide +kernel

theorem box27686_26_gram1350_run : box27686_26_gram1349_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031) = box27686_26_gram1350_run0 :=
  box27686_26_gram1350_run0_eq

def box27686_26_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1350_run0 0 0 1 10 (61637225061036) false).map Grid.toRows)
def box27686_26_gram1350_left : Option (Grid 12) := box27686_26_gram1350_leftRows.map Grid.ofRows
theorem box27686_26_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1350_run0 0 0 1 10 (61637225061036) false = box27686_26_gram1350_left := by decide +kernel

def box27686_26_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1350_run0 0 0 1 10 (61637225061036) true).map Grid.toRows)
def box27686_26_gram1350_right : Option (Grid 12) := box27686_26_gram1350_rightRows.map Grid.ofRows
theorem box27686_26_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1350_run0 0 0 1 10 (61637225061036) true = box27686_26_gram1350_right := by decide +kernel

theorem box27686_26_gram1390_run : box27686_26_gram1258_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1258_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1258_right

def box27686_26_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1258_right 0 0 1 7 (-72738464648438) false).map Grid.toRows)
def box27686_26_gram1390_left : Option (Grid 12) := box27686_26_gram1390_leftRows.map Grid.ofRows
theorem box27686_26_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1258_right 0 0 1 7 (-72738464648438) false = box27686_26_gram1390_left := by decide +kernel

def box27686_26_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1258_right 0 0 1 7 (-72738464648438) true).map Grid.toRows)
def box27686_26_gram1390_right : Option (Grid 12) := box27686_26_gram1390_rightRows.map Grid.ofRows
theorem box27686_26_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1258_right 0 0 1 7 (-72738464648438) true = box27686_26_gram1390_right := by decide +kernel

theorem box27686_26_gram1434_run : box27686_26_gram1390_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1390_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1390_right

def box27686_26_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1390_right 0 0 3 7 (90857651920362) false).map Grid.toRows)
def box27686_26_gram1434_left : Option (Grid 12) := box27686_26_gram1434_leftRows.map Grid.ofRows
theorem box27686_26_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1390_right 0 0 3 7 (90857651920362) false = box27686_26_gram1434_left := by decide +kernel

def box27686_26_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1390_right 0 0 3 7 (90857651920362) true).map Grid.toRows)
def box27686_26_gram1434_right : Option (Grid 12) := box27686_26_gram1434_rightRows.map Grid.ofRows
theorem box27686_26_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1390_right 0 0 3 7 (90857651920362) true = box27686_26_gram1434_right := by decide +kernel

theorem box27686_26_gram1435_run : box27686_26_gram1434_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1434_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1434_left

def box27686_26_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1434_left 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram1435_left : Option (Grid 12) := box27686_26_gram1435_leftRows.map Grid.ofRows
theorem box27686_26_gram1435_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1434_left 0 0 1 10 (95592158019744) false = box27686_26_gram1435_left := by decide +kernel

def box27686_26_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1434_left 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram1435_right : Option (Grid 12) := box27686_26_gram1435_rightRows.map Grid.ofRows
theorem box27686_26_gram1435_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1434_left 0 0 1 10 (95592158019744) true = box27686_26_gram1435_right := by decide +kernel

theorem box27686_26_gram1436_run : box27686_26_gram1435_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1435_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1435_left

def box27686_26_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1435_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1436_left : Option (Grid 12) := box27686_26_gram1436_leftRows.map Grid.ofRows
theorem box27686_26_gram1436_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1435_left 0 0 1 7 (-50210378375383) false = box27686_26_gram1436_left := by decide +kernel

def box27686_26_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1435_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1436_right : Option (Grid 12) := box27686_26_gram1436_rightRows.map Grid.ofRows
theorem box27686_26_gram1436_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1435_left 0 0 1 7 (-50210378375383) true = box27686_26_gram1436_right := by decide +kernel

theorem box27686_26_gram1440_run : box27686_26_gram1436_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1436_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1436_right

def box27686_26_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1436_right 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram1440_left : Option (Grid 12) := box27686_26_gram1440_leftRows.map Grid.ofRows
theorem box27686_26_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1436_right 0 0 3 7 (79065890324188) false = box27686_26_gram1440_left := by decide +kernel

def box27686_26_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1436_right 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram1440_right : Option (Grid 12) := box27686_26_gram1440_rightRows.map Grid.ofRows
theorem box27686_26_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1436_right 0 0 3 7 (79065890324188) true = box27686_26_gram1440_right := by decide +kernel

def box27686_26_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1440_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_26_gram1441_run0 : Option (Grid 12) := box27686_26_gram1441_run0Rows.map Grid.ofRows
theorem box27686_26_gram1441_run0_eq : (box27686_26_gram1440_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1441_run0 := by decide +kernel

theorem box27686_26_gram1441_run : box27686_26_gram1440_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1441_run0 :=
  box27686_26_gram1441_run0_eq

def box27686_26_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1441_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
def box27686_26_gram1441_left : Option (Grid 12) := box27686_26_gram1441_leftRows.map Grid.ofRows
theorem box27686_26_gram1441_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1441_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1441_left := by decide +kernel

def box27686_26_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1441_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
def box27686_26_gram1441_right : Option (Grid 12) := box27686_26_gram1441_rightRows.map Grid.ofRows
theorem box27686_26_gram1441_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1441_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1441_right := by decide +kernel

def box27686_26_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1440_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_26_gram1460_run0 : Option (Grid 12) := box27686_26_gram1460_run0Rows.map Grid.ofRows
theorem box27686_26_gram1460_run0_eq : (box27686_26_gram1440_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1460_run0 := by decide +kernel

theorem box27686_26_gram1460_run : box27686_26_gram1440_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1460_run0 :=
  box27686_26_gram1460_run0_eq

def box27686_26_gram1460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1460_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
def box27686_26_gram1460_left : Option (Grid 12) := box27686_26_gram1460_leftRows.map Grid.ofRows
theorem box27686_26_gram1460_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1460_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1460_left := by decide +kernel

def box27686_26_gram1460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1460_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
def box27686_26_gram1460_right : Option (Grid 12) := box27686_26_gram1460_rightRows.map Grid.ofRows
theorem box27686_26_gram1460_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1460_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1460_right := by decide +kernel

theorem box27686_26_gram1481_run : box27686_26_gram1435_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1435_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1435_right

def box27686_26_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1435_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1481_left : Option (Grid 12) := box27686_26_gram1481_leftRows.map Grid.ofRows
theorem box27686_26_gram1481_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1435_right 0 0 1 7 (-50210378375383) false = box27686_26_gram1481_left := by decide +kernel

def box27686_26_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1435_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1481_right : Option (Grid 12) := box27686_26_gram1481_rightRows.map Grid.ofRows
theorem box27686_26_gram1481_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1435_right 0 0 1 7 (-50210378375383) true = box27686_26_gram1481_right := by decide +kernel

def box27686_26_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1481_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_26_gram1482_run0 : Option (Grid 12) := box27686_26_gram1482_run0Rows.map Grid.ofRows
theorem box27686_26_gram1482_run0_eq : (box27686_26_gram1481_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_26_gram1482_run0 := by decide +kernel

theorem box27686_26_gram1482_run : box27686_26_gram1481_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_26_gram1482_run0 :=
  box27686_26_gram1482_run0_eq

def box27686_26_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1482_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram1482_left : Option (Grid 12) := box27686_26_gram1482_leftRows.map Grid.ofRows
theorem box27686_26_gram1482_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1482_run0 0 0 3 7 (79065890324188) false = box27686_26_gram1482_left := by decide +kernel

def box27686_26_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1482_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram1482_right : Option (Grid 12) := box27686_26_gram1482_rightRows.map Grid.ofRows
theorem box27686_26_gram1482_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1482_run0 0 0 3 7 (79065890324188) true = box27686_26_gram1482_right := by decide +kernel

theorem box27686_26_gram1501_run : box27686_26_gram1481_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1481_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1481_right

def box27686_26_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1481_right 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram1501_left : Option (Grid 12) := box27686_26_gram1501_leftRows.map Grid.ofRows
theorem box27686_26_gram1501_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1481_right 0 0 3 7 (79065890324188) false = box27686_26_gram1501_left := by decide +kernel

def box27686_26_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1481_right 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram1501_right : Option (Grid 12) := box27686_26_gram1501_rightRows.map Grid.ofRows
theorem box27686_26_gram1501_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1481_right 0 0 3 7 (79065890324188) true = box27686_26_gram1501_right := by decide +kernel

theorem box27686_26_gram1502_run : box27686_26_gram1501_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1501_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1501_left

def box27686_26_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1501_left 0 0 1 10 (106910469005980) false).map Grid.toRows)
def box27686_26_gram1502_left : Option (Grid 12) := box27686_26_gram1502_leftRows.map Grid.ofRows
theorem box27686_26_gram1502_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1501_left 0 0 1 10 (106910469005980) false = box27686_26_gram1502_left := by decide +kernel

def box27686_26_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1501_left 0 0 1 10 (106910469005980) true).map Grid.toRows)
def box27686_26_gram1502_right : Option (Grid 12) := box27686_26_gram1502_rightRows.map Grid.ofRows
theorem box27686_26_gram1502_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1501_left 0 0 1 10 (106910469005980) true = box27686_26_gram1502_right := by decide +kernel

theorem box27686_26_gram1525_run : box27686_26_gram1501_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1501_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1501_right

def box27686_26_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1501_right 0 0 1 10 (106910469005980) false).map Grid.toRows)
def box27686_26_gram1525_left : Option (Grid 12) := box27686_26_gram1525_leftRows.map Grid.ofRows
theorem box27686_26_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1501_right 0 0 1 10 (106910469005980) false = box27686_26_gram1525_left := by decide +kernel

def box27686_26_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1501_right 0 0 1 10 (106910469005980) true).map Grid.toRows)
def box27686_26_gram1525_right : Option (Grid 12) := box27686_26_gram1525_rightRows.map Grid.ofRows
theorem box27686_26_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1501_right 0 0 1 10 (106910469005980) true = box27686_26_gram1525_right := by decide +kernel

theorem box27686_26_gram1556_run : box27686_26_gram1434_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1434_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1434_right

def box27686_26_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1434_right 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram1556_left : Option (Grid 12) := box27686_26_gram1556_leftRows.map Grid.ofRows
theorem box27686_26_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1434_right 0 0 1 10 (95592158019744) false = box27686_26_gram1556_left := by decide +kernel

def box27686_26_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1434_right 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram1556_right : Option (Grid 12) := box27686_26_gram1556_rightRows.map Grid.ofRows
theorem box27686_26_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1434_right 0 0 1 10 (95592158019744) true = box27686_26_gram1556_right := by decide +kernel

theorem box27686_26_gram1557_run : box27686_26_gram1556_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1556_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1556_left

def box27686_26_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1556_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1557_left : Option (Grid 12) := box27686_26_gram1557_leftRows.map Grid.ofRows
theorem box27686_26_gram1557_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1556_left 0 0 1 7 (-50210378375383) false = box27686_26_gram1557_left := by decide +kernel

def box27686_26_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1556_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1557_right : Option (Grid 12) := box27686_26_gram1557_rightRows.map Grid.ofRows
theorem box27686_26_gram1557_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1556_left 0 0 1 7 (-50210378375383) true = box27686_26_gram1557_right := by decide +kernel

theorem box27686_26_gram1561_run : box27686_26_gram1557_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1557_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1557_right

def box27686_26_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1557_right 0 0 3 7 (102649413516536) false).map Grid.toRows)
def box27686_26_gram1561_left : Option (Grid 12) := box27686_26_gram1561_leftRows.map Grid.ofRows
theorem box27686_26_gram1561_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1557_right 0 0 3 7 (102649413516536) false = box27686_26_gram1561_left := by decide +kernel

def box27686_26_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1557_right 0 0 3 7 (102649413516536) true).map Grid.toRows)
def box27686_26_gram1561_right : Option (Grid 12) := box27686_26_gram1561_rightRows.map Grid.ofRows
theorem box27686_26_gram1561_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1557_right 0 0 3 7 (102649413516536) true = box27686_26_gram1561_right := by decide +kernel

def box27686_26_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1561_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_26_gram1562_run0 : Option (Grid 12) := box27686_26_gram1562_run0Rows.map Grid.ofRows
theorem box27686_26_gram1562_run0_eq : (box27686_26_gram1561_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1562_run0 := by decide +kernel

theorem box27686_26_gram1562_run : box27686_26_gram1561_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1562_run0 :=
  box27686_26_gram1562_run0_eq

def box27686_26_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1562_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
def box27686_26_gram1562_left : Option (Grid 12) := box27686_26_gram1562_leftRows.map Grid.ofRows
theorem box27686_26_gram1562_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1562_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1562_left := by decide +kernel

def box27686_26_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1562_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
def box27686_26_gram1562_right : Option (Grid 12) := box27686_26_gram1562_rightRows.map Grid.ofRows
theorem box27686_26_gram1562_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1562_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1562_right := by decide +kernel

def box27686_26_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1561_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_26_gram1587_run0 : Option (Grid 12) := box27686_26_gram1587_run0Rows.map Grid.ofRows
theorem box27686_26_gram1587_run0_eq : (box27686_26_gram1561_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_26_gram1587_run0 := by decide +kernel

theorem box27686_26_gram1587_run : box27686_26_gram1561_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_26_gram1587_run0 :=
  box27686_26_gram1587_run0_eq

def box27686_26_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1587_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
def box27686_26_gram1587_left : Option (Grid 12) := box27686_26_gram1587_leftRows.map Grid.ofRows
theorem box27686_26_gram1587_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1587_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1587_left := by decide +kernel

def box27686_26_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1587_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
def box27686_26_gram1587_right : Option (Grid 12) := box27686_26_gram1587_rightRows.map Grid.ofRows
theorem box27686_26_gram1587_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1587_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1587_right := by decide +kernel

def box27686_26_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1587_right.bind (run row27686Orientation.signs 2 0x9273a273))).map Grid.toRows)
def box27686_26_gram1601_run0 : Option (Grid 12) := box27686_26_gram1601_run0Rows.map Grid.ofRows
theorem box27686_26_gram1601_run0_eq : (box27686_26_gram1587_right.bind (run row27686Orientation.signs 2 0x9273a273)) = box27686_26_gram1601_run0 := by decide +kernel

theorem box27686_26_gram1601_run : box27686_26_gram1587_right.bind (run row27686Orientation.signs 2 0x9273a273) = box27686_26_gram1601_run0 :=
  box27686_26_gram1601_run0_eq

def box27686_26_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1601_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
def box27686_26_gram1601_left : Option (Grid 12) := box27686_26_gram1601_leftRows.map Grid.ofRows
theorem box27686_26_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1601_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1601_left := by decide +kernel

def box27686_26_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1601_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
def box27686_26_gram1601_right : Option (Grid 12) := box27686_26_gram1601_rightRows.map Grid.ofRows
theorem box27686_26_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1601_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1601_right := by decide +kernel

theorem box27686_26_gram1624_run : box27686_26_gram1556_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1556_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1556_right

def box27686_26_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1556_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1624_left : Option (Grid 12) := box27686_26_gram1624_leftRows.map Grid.ofRows
theorem box27686_26_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1556_right 0 0 1 7 (-50210378375383) false = box27686_26_gram1624_left := by decide +kernel

def box27686_26_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1556_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1624_right : Option (Grid 12) := box27686_26_gram1624_rightRows.map Grid.ofRows
theorem box27686_26_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1556_right 0 0 1 7 (-50210378375383) true = box27686_26_gram1624_right := by decide +kernel

def box27686_26_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1624_left.bind (run row27686Orientation.signs 2 0x75a13271))).map Grid.toRows)
def box27686_26_gram1625_run0 : Option (Grid 12) := box27686_26_gram1625_run0Rows.map Grid.ofRows
theorem box27686_26_gram1625_run0_eq : (box27686_26_gram1624_left.bind (run row27686Orientation.signs 2 0x75a13271)) = box27686_26_gram1625_run0 := by decide +kernel

theorem box27686_26_gram1625_run : box27686_26_gram1624_left.bind (run row27686Orientation.signs 2 0x75a13271) = box27686_26_gram1625_run0 :=
  box27686_26_gram1625_run0_eq

def box27686_26_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1625_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
def box27686_26_gram1625_left : Option (Grid 12) := box27686_26_gram1625_leftRows.map Grid.ofRows
theorem box27686_26_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1625_run0 0 0 3 7 (102649413516536) false = box27686_26_gram1625_left := by decide +kernel

def box27686_26_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1625_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
def box27686_26_gram1625_right : Option (Grid 12) := box27686_26_gram1625_rightRows.map Grid.ofRows
theorem box27686_26_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1625_run0 0 0 3 7 (102649413516536) true = box27686_26_gram1625_right := by decide +kernel

theorem box27686_26_gram1650_run : box27686_26_gram1624_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1624_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1624_right

def box27686_26_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1624_right 0 0 3 7 (102649413516536) false).map Grid.toRows)
def box27686_26_gram1650_left : Option (Grid 12) := box27686_26_gram1650_leftRows.map Grid.ofRows
theorem box27686_26_gram1650_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1624_right 0 0 3 7 (102649413516536) false = box27686_26_gram1650_left := by decide +kernel

def box27686_26_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1624_right 0 0 3 7 (102649413516536) true).map Grid.toRows)
def box27686_26_gram1650_right : Option (Grid 12) := box27686_26_gram1650_rightRows.map Grid.ofRows
theorem box27686_26_gram1650_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1624_right 0 0 3 7 (102649413516536) true = box27686_26_gram1650_right := by decide +kernel

theorem box27686_26_gram1651_run : box27686_26_gram1650_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1650_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1650_left

def box27686_26_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1650_left 0 0 1 10 (106910469005980) false).map Grid.toRows)
def box27686_26_gram1651_left : Option (Grid 12) := box27686_26_gram1651_leftRows.map Grid.ofRows
theorem box27686_26_gram1651_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1650_left 0 0 1 10 (106910469005980) false = box27686_26_gram1651_left := by decide +kernel

def box27686_26_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1650_left 0 0 1 10 (106910469005980) true).map Grid.toRows)
def box27686_26_gram1651_right : Option (Grid 12) := box27686_26_gram1651_rightRows.map Grid.ofRows
theorem box27686_26_gram1651_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1650_left 0 0 1 10 (106910469005980) true = box27686_26_gram1651_right := by decide +kernel

theorem box27686_26_gram1715_run : box27686_26_gram937_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram937_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram937_right

def box27686_26_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram937_right 0 0 1 7 (-117794637194548) false).map Grid.toRows)
def box27686_26_gram1715_left : Option (Grid 12) := box27686_26_gram1715_leftRows.map Grid.ofRows
theorem box27686_26_gram1715_left_eq : splitChild? row27686Orientation.signs box27686_26_gram937_right 0 0 1 7 (-117794637194548) false = box27686_26_gram1715_left := by decide +kernel

def box27686_26_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram937_right 0 0 1 7 (-117794637194548) true).map Grid.toRows)
def box27686_26_gram1715_right : Option (Grid 12) := box27686_26_gram1715_rightRows.map Grid.ofRows
theorem box27686_26_gram1715_right_eq : splitChild? row27686Orientation.signs box27686_26_gram937_right 0 0 1 7 (-117794637194548) true = box27686_26_gram1715_right := by decide +kernel

theorem box27686_26_gram1739_run : box27686_26_gram1715_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1715_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1715_right

def box27686_26_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1715_right 0 0 3 7 (67274128728014) false).map Grid.toRows)
def box27686_26_gram1739_left : Option (Grid 12) := box27686_26_gram1739_leftRows.map Grid.ofRows
theorem box27686_26_gram1739_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1715_right 0 0 3 7 (67274128728014) false = box27686_26_gram1739_left := by decide +kernel

def box27686_26_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1715_right 0 0 3 7 (67274128728014) true).map Grid.toRows)
def box27686_26_gram1739_right : Option (Grid 12) := box27686_26_gram1739_rightRows.map Grid.ofRows
theorem box27686_26_gram1739_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1715_right 0 0 3 7 (67274128728014) true = box27686_26_gram1739_right := by decide +kernel

theorem box27686_26_gram1740_run : box27686_26_gram1739_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1739_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1739_left

def box27686_26_gram1740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1739_left 0 0 1 10 (163502023937161) false).map Grid.toRows)
def box27686_26_gram1740_left : Option (Grid 12) := box27686_26_gram1740_leftRows.map Grid.ofRows
theorem box27686_26_gram1740_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1739_left 0 0 1 10 (163502023937161) false = box27686_26_gram1740_left := by decide +kernel

def box27686_26_gram1740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1739_left 0 0 1 10 (163502023937161) true).map Grid.toRows)
def box27686_26_gram1740_right : Option (Grid 12) := box27686_26_gram1740_rightRows.map Grid.ofRows
theorem box27686_26_gram1740_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1739_left 0 0 1 10 (163502023937161) true = box27686_26_gram1740_right := by decide +kernel

theorem box27686_26_gram1741_run : box27686_26_gram1740_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1740_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1740_left

def box27686_26_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1740_left 0 0 1 7 (-72738464648438) false).map Grid.toRows)
def box27686_26_gram1741_left : Option (Grid 12) := box27686_26_gram1741_leftRows.map Grid.ofRows
theorem box27686_26_gram1741_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1740_left 0 0 1 7 (-72738464648438) false = box27686_26_gram1741_left := by decide +kernel

def box27686_26_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1740_left 0 0 1 7 (-72738464648438) true).map Grid.toRows)
def box27686_26_gram1741_right : Option (Grid 12) := box27686_26_gram1741_rightRows.map Grid.ofRows
theorem box27686_26_gram1741_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1740_left 0 0 1 7 (-72738464648438) true = box27686_26_gram1741_right := by decide +kernel

theorem box27686_26_gram1742_run : box27686_26_gram1741_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1741_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1741_left

def box27686_26_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1741_left 0 0 3 7 (43690605535665) false).map Grid.toRows)
def box27686_26_gram1742_left : Option (Grid 12) := box27686_26_gram1742_leftRows.map Grid.ofRows
theorem box27686_26_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1741_left 0 0 3 7 (43690605535665) false = box27686_26_gram1742_left := by decide +kernel

def box27686_26_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1741_left 0 0 3 7 (43690605535665) true).map Grid.toRows)
def box27686_26_gram1742_right : Option (Grid 12) := box27686_26_gram1742_rightRows.map Grid.ofRows
theorem box27686_26_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1741_left 0 0 3 7 (43690605535665) true = box27686_26_gram1742_right := by decide +kernel

theorem box27686_26_gram1743_run : box27686_26_gram1742_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1742_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1742_left

def box27686_26_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1742_left 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram1743_left : Option (Grid 12) := box27686_26_gram1743_leftRows.map Grid.ofRows
theorem box27686_26_gram1743_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1742_left 0 0 1 10 (140865401964689) false = box27686_26_gram1743_left := by decide +kernel

def box27686_26_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1742_left 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram1743_right : Option (Grid 12) := box27686_26_gram1743_rightRows.map Grid.ofRows
theorem box27686_26_gram1743_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1742_left 0 0 1 10 (140865401964689) true = box27686_26_gram1743_right := by decide +kernel

def box27686_26_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1743_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
def box27686_26_gram1744_run0 : Option (Grid 12) := box27686_26_gram1744_run0Rows.map Grid.ofRows
theorem box27686_26_gram1744_run0_eq : (box27686_26_gram1743_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_26_gram1744_run0 := by decide +kernel

theorem box27686_26_gram1744_run : box27686_26_gram1743_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_26_gram1744_run0 :=
  box27686_26_gram1744_run0_eq

def box27686_26_gram1744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1744_run0 0 0 1 7 (-95266550921493) false).map Grid.toRows)
def box27686_26_gram1744_left : Option (Grid 12) := box27686_26_gram1744_leftRows.map Grid.ofRows
theorem box27686_26_gram1744_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1744_run0 0 0 1 7 (-95266550921493) false = box27686_26_gram1744_left := by decide +kernel

def box27686_26_gram1744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1744_run0 0 0 1 7 (-95266550921493) true).map Grid.toRows)
def box27686_26_gram1744_right : Option (Grid 12) := box27686_26_gram1744_rightRows.map Grid.ofRows
theorem box27686_26_gram1744_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1744_run0 0 0 1 7 (-95266550921493) true = box27686_26_gram1744_right := by decide +kernel

def box27686_26_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1744_right.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
def box27686_26_gram1756_run0 : Option (Grid 12) := box27686_26_gram1756_run0Rows.map Grid.ofRows
theorem box27686_26_gram1756_run0_eq : (box27686_26_gram1744_right.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_26_gram1756_run0 := by decide +kernel

theorem box27686_26_gram1756_run : box27686_26_gram1744_right.bind (run row27686Orientation.signs 2 0x95417031) = box27686_26_gram1756_run0 :=
  box27686_26_gram1756_run0_eq

def box27686_26_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1756_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram1756_left : Option (Grid 12) := box27686_26_gram1756_leftRows.map Grid.ofRows
theorem box27686_26_gram1756_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1756_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1756_left := by decide +kernel

def box27686_26_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1756_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram1756_right : Option (Grid 12) := box27686_26_gram1756_rightRows.map Grid.ofRows
theorem box27686_26_gram1756_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1756_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1756_right := by decide +kernel

def box27686_26_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1743_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
def box27686_26_gram1783_run0 : Option (Grid 12) := box27686_26_gram1783_run0Rows.map Grid.ofRows
theorem box27686_26_gram1783_run0_eq : (box27686_26_gram1743_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_26_gram1783_run0 := by decide +kernel

theorem box27686_26_gram1783_run : box27686_26_gram1743_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_26_gram1783_run0 :=
  box27686_26_gram1783_run0_eq

def box27686_26_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1783_run0 0 0 1 7 (-95266550921493) false).map Grid.toRows)
def box27686_26_gram1783_left : Option (Grid 12) := box27686_26_gram1783_leftRows.map Grid.ofRows
theorem box27686_26_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1783_run0 0 0 1 7 (-95266550921493) false = box27686_26_gram1783_left := by decide +kernel

def box27686_26_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1783_run0 0 0 1 7 (-95266550921493) true).map Grid.toRows)
def box27686_26_gram1783_right : Option (Grid 12) := box27686_26_gram1783_rightRows.map Grid.ofRows
theorem box27686_26_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1783_run0 0 0 1 7 (-95266550921493) true = box27686_26_gram1783_right := by decide +kernel

def box27686_26_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1783_left.bind (run row27686Orientation.signs 4 0xa94197419173a471))).map Grid.toRows)
def box27686_26_gram1784_run0 : Option (Grid 12) := box27686_26_gram1784_run0Rows.map Grid.ofRows
theorem box27686_26_gram1784_run0_eq : (box27686_26_gram1783_left.bind (run row27686Orientation.signs 4 0xa94197419173a471)) = box27686_26_gram1784_run0 := by decide +kernel

theorem box27686_26_gram1784_run : box27686_26_gram1783_left.bind (run row27686Orientation.signs 4 0xa94197419173a471) = box27686_26_gram1784_run0 :=
  box27686_26_gram1784_run0_eq

def box27686_26_gram1784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1784_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram1784_left : Option (Grid 12) := box27686_26_gram1784_leftRows.map Grid.ofRows
theorem box27686_26_gram1784_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1784_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1784_left := by decide +kernel

def box27686_26_gram1784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1784_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram1784_right : Option (Grid 12) := box27686_26_gram1784_rightRows.map Grid.ofRows
theorem box27686_26_gram1784_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1784_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1784_right := by decide +kernel

def box27686_26_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1783_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_26_gram1807_run0 : Option (Grid 12) := box27686_26_gram1807_run0Rows.map Grid.ofRows
theorem box27686_26_gram1807_run0_eq : (box27686_26_gram1783_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1807_run0 := by decide +kernel

theorem box27686_26_gram1807_run : box27686_26_gram1783_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1807_run0 :=
  box27686_26_gram1807_run0_eq

def box27686_26_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1807_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram1807_left : Option (Grid 12) := box27686_26_gram1807_leftRows.map Grid.ofRows
theorem box27686_26_gram1807_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1807_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1807_left := by decide +kernel

def box27686_26_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1807_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram1807_right : Option (Grid 12) := box27686_26_gram1807_rightRows.map Grid.ofRows
theorem box27686_26_gram1807_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1807_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1807_right := by decide +kernel

theorem box27686_26_gram1840_run : box27686_26_gram1742_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1742_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1742_right

def box27686_26_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1742_right 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram1840_left : Option (Grid 12) := box27686_26_gram1840_leftRows.map Grid.ofRows
theorem box27686_26_gram1840_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1742_right 0 0 1 10 (140865401964689) false = box27686_26_gram1840_left := by decide +kernel

def box27686_26_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1742_right 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram1840_right : Option (Grid 12) := box27686_26_gram1840_rightRows.map Grid.ofRows
theorem box27686_26_gram1840_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1742_right 0 0 1 10 (140865401964689) true = box27686_26_gram1840_right := by decide +kernel

def box27686_26_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1840_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_26_gram1841_run0 : Option (Grid 12) := box27686_26_gram1841_run0Rows.map Grid.ofRows
theorem box27686_26_gram1841_run0_eq : (box27686_26_gram1840_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_26_gram1841_run0 := by decide +kernel

theorem box27686_26_gram1841_run : box27686_26_gram1840_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_26_gram1841_run0 :=
  box27686_26_gram1841_run0_eq

def box27686_26_gram1841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1841_run0 0 0 1 7 (-95266550921493) false).map Grid.toRows)
def box27686_26_gram1841_left : Option (Grid 12) := box27686_26_gram1841_leftRows.map Grid.ofRows
theorem box27686_26_gram1841_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1841_run0 0 0 1 7 (-95266550921493) false = box27686_26_gram1841_left := by decide +kernel

def box27686_26_gram1841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1841_run0 0 0 1 7 (-95266550921493) true).map Grid.toRows)
def box27686_26_gram1841_right : Option (Grid 12) := box27686_26_gram1841_rightRows.map Grid.ofRows
theorem box27686_26_gram1841_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1841_run0 0 0 1 7 (-95266550921493) true = box27686_26_gram1841_right := by decide +kernel

def box27686_26_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1841_right.bind (run row27686Orientation.signs 2 0x954175a1))).map Grid.toRows)
def box27686_26_gram1853_run0 : Option (Grid 12) := box27686_26_gram1853_run0Rows.map Grid.ofRows
theorem box27686_26_gram1853_run0_eq : (box27686_26_gram1841_right.bind (run row27686Orientation.signs 2 0x954175a1)) = box27686_26_gram1853_run0 := by decide +kernel

theorem box27686_26_gram1853_run : box27686_26_gram1841_right.bind (run row27686Orientation.signs 2 0x954175a1) = box27686_26_gram1853_run0 :=
  box27686_26_gram1853_run0_eq

def box27686_26_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1853_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram1853_left : Option (Grid 12) := box27686_26_gram1853_leftRows.map Grid.ofRows
theorem box27686_26_gram1853_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1853_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1853_left := by decide +kernel

def box27686_26_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1853_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram1853_right : Option (Grid 12) := box27686_26_gram1853_rightRows.map Grid.ofRows
theorem box27686_26_gram1853_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1853_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1853_right := by decide +kernel

theorem box27686_26_gram1878_run : box27686_26_gram1840_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1840_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1840_right

def box27686_26_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1840_right 0 0 1 7 (-95266550921493) false).map Grid.toRows)
def box27686_26_gram1878_left : Option (Grid 12) := box27686_26_gram1878_leftRows.map Grid.ofRows
theorem box27686_26_gram1878_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1840_right 0 0 1 7 (-95266550921493) false = box27686_26_gram1878_left := by decide +kernel

def box27686_26_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1840_right 0 0 1 7 (-95266550921493) true).map Grid.toRows)
def box27686_26_gram1878_right : Option (Grid 12) := box27686_26_gram1878_rightRows.map Grid.ofRows
theorem box27686_26_gram1878_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1840_right 0 0 1 7 (-95266550921493) true = box27686_26_gram1878_right := by decide +kernel

def box27686_26_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1878_right.bind (run row27686Orientation.signs 2 0x97317031))).map Grid.toRows)
def box27686_26_gram1890_run0 : Option (Grid 12) := box27686_26_gram1890_run0Rows.map Grid.ofRows
theorem box27686_26_gram1890_run0_eq : (box27686_26_gram1878_right.bind (run row27686Orientation.signs 2 0x97317031)) = box27686_26_gram1890_run0 := by decide +kernel

theorem box27686_26_gram1890_run : box27686_26_gram1878_right.bind (run row27686Orientation.signs 2 0x97317031) = box27686_26_gram1890_run0 :=
  box27686_26_gram1890_run0_eq

def box27686_26_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1890_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram1890_left : Option (Grid 12) := box27686_26_gram1890_leftRows.map Grid.ofRows
theorem box27686_26_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1890_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1890_left := by decide +kernel

def box27686_26_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1890_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram1890_right : Option (Grid 12) := box27686_26_gram1890_rightRows.map Grid.ofRows
theorem box27686_26_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1890_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1890_right := by decide +kernel

theorem box27686_26_gram1923_run : box27686_26_gram1741_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1741_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1741_right

def box27686_26_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1741_right 0 0 3 7 (43690605535665) false).map Grid.toRows)
def box27686_26_gram1923_left : Option (Grid 12) := box27686_26_gram1923_leftRows.map Grid.ofRows
theorem box27686_26_gram1923_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1741_right 0 0 3 7 (43690605535665) false = box27686_26_gram1923_left := by decide +kernel

def box27686_26_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1741_right 0 0 3 7 (43690605535665) true).map Grid.toRows)
def box27686_26_gram1923_right : Option (Grid 12) := box27686_26_gram1923_rightRows.map Grid.ofRows
theorem box27686_26_gram1923_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1741_right 0 0 3 7 (43690605535665) true = box27686_26_gram1923_right := by decide +kernel

def box27686_26_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1923_left.bind (run row27686Orientation.signs 6 0x327021307032327070327031))).map Grid.toRows)
def box27686_26_gram1924_run0 : Option (Grid 12) := box27686_26_gram1924_run0Rows.map Grid.ofRows
theorem box27686_26_gram1924_run0_eq : (box27686_26_gram1923_left.bind (run row27686Orientation.signs 6 0x327021307032327070327031)) = box27686_26_gram1924_run0 := by decide +kernel

theorem box27686_26_gram1924_run : box27686_26_gram1923_left.bind (run row27686Orientation.signs 6 0x327021307032327070327031) = box27686_26_gram1924_run0 :=
  box27686_26_gram1924_run0_eq

def box27686_26_gram1924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1924_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram1924_left : Option (Grid 12) := box27686_26_gram1924_leftRows.map Grid.ofRows
theorem box27686_26_gram1924_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1924_run0 0 0 1 10 (140865401964689) false = box27686_26_gram1924_left := by decide +kernel

def box27686_26_gram1924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1924_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram1924_right : Option (Grid 12) := box27686_26_gram1924_rightRows.map Grid.ofRows
theorem box27686_26_gram1924_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1924_run0 0 0 1 10 (140865401964689) true = box27686_26_gram1924_right := by decide +kernel

theorem box27686_26_gram1925_run : box27686_26_gram1924_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1924_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1924_left

def box27686_26_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1924_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram1925_left : Option (Grid 12) := box27686_26_gram1925_leftRows.map Grid.ofRows
theorem box27686_26_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1924_left 0 0 1 7 (-50210378375383) false = box27686_26_gram1925_left := by decide +kernel

def box27686_26_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1924_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram1925_right : Option (Grid 12) := box27686_26_gram1925_rightRows.map Grid.ofRows
theorem box27686_26_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1924_left 0 0 1 7 (-50210378375383) true = box27686_26_gram1925_right := by decide +kernel

def box27686_26_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1925_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371))).map Grid.toRows)
def box27686_26_gram1926_run0 : Option (Grid 12) := box27686_26_gram1926_run0Rows.map Grid.ofRows
theorem box27686_26_gram1926_run0_eq : (box27686_26_gram1925_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371)) = box27686_26_gram1926_run0 := by decide +kernel

theorem box27686_26_gram1926_run : box27686_26_gram1925_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371) = box27686_26_gram1926_run0 :=
  box27686_26_gram1926_run0_eq

def box27686_26_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1926_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram1926_left : Option (Grid 12) := box27686_26_gram1926_leftRows.map Grid.ofRows
theorem box27686_26_gram1926_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1926_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1926_left := by decide +kernel

def box27686_26_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1926_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram1926_right : Option (Grid 12) := box27686_26_gram1926_rightRows.map Grid.ofRows
theorem box27686_26_gram1926_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1926_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1926_right := by decide +kernel

def box27686_26_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1926_left.bind (run row27686Orientation.signs 2 0x9230a953))).map Grid.toRows)
def box27686_26_gram1927_run0 : Option (Grid 12) := box27686_26_gram1927_run0Rows.map Grid.ofRows
theorem box27686_26_gram1927_run0_eq : (box27686_26_gram1926_left.bind (run row27686Orientation.signs 2 0x9230a953)) = box27686_26_gram1927_run0 := by decide +kernel

theorem box27686_26_gram1927_run : box27686_26_gram1926_left.bind (run row27686Orientation.signs 2 0x9230a953) = box27686_26_gram1927_run0 :=
  box27686_26_gram1927_run0_eq

def box27686_26_gram1927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1927_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
def box27686_26_gram1927_left : Option (Grid 12) := box27686_26_gram1927_leftRows.map Grid.ofRows
theorem box27686_26_gram1927_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1927_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1927_left := by decide +kernel

def box27686_26_gram1927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1927_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
def box27686_26_gram1927_right : Option (Grid 12) := box27686_26_gram1927_rightRows.map Grid.ofRows
theorem box27686_26_gram1927_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1927_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1927_right := by decide +kernel

def box27686_26_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1925_right.bind (run row27686Orientation.signs 11 0x2130632032102173537132102173607275a1a4717031))).map Grid.toRows)
def box27686_26_gram1969_run0 : Option (Grid 12) := box27686_26_gram1969_run0Rows.map Grid.ofRows
theorem box27686_26_gram1969_run0_eq : (box27686_26_gram1925_right.bind (run row27686Orientation.signs 11 0x2130632032102173537132102173607275a1a4717031)) = box27686_26_gram1969_run0 := by decide +kernel

theorem box27686_26_gram1969_run : box27686_26_gram1925_right.bind (run row27686Orientation.signs 11 0x2130632032102173537132102173607275a1a4717031) = box27686_26_gram1969_run0 :=
  box27686_26_gram1969_run0_eq

def box27686_26_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1969_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram1969_left : Option (Grid 12) := box27686_26_gram1969_leftRows.map Grid.ofRows
theorem box27686_26_gram1969_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1969_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1969_left := by decide +kernel

def box27686_26_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1969_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram1969_right : Option (Grid 12) := box27686_26_gram1969_rightRows.map Grid.ofRows
theorem box27686_26_gram1969_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1969_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1969_right := by decide +kernel

def box27686_26_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1969_left.bind (run row27686Orientation.signs 24 0x21303210217321303210217321303210a273217397319140213032106152703240312130321043a752732173a3713210))).map Grid.toRows)
def box27686_26_gram1970_run0 : Option (Grid 12) := box27686_26_gram1970_run0Rows.map Grid.ofRows
theorem box27686_26_gram1970_run0_eq : (box27686_26_gram1969_left.bind (run row27686Orientation.signs 24 0x21303210217321303210217321303210a273217397319140213032106152703240312130321043a752732173a3713210)) = box27686_26_gram1970_run0 := by decide +kernel

theorem box27686_26_gram1970_run : box27686_26_gram1969_left.bind (run row27686Orientation.signs 24 0x21303210217321303210217321303210a273217397319140213032106152703240312130321043a752732173a3713210) = box27686_26_gram1970_run0 :=
  box27686_26_gram1970_run0_eq

def box27686_26_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1970_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
def box27686_26_gram1970_left : Option (Grid 12) := box27686_26_gram1970_leftRows.map Grid.ofRows
theorem box27686_26_gram1970_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1970_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1970_left := by decide +kernel

def box27686_26_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1970_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
def box27686_26_gram1970_right : Option (Grid 12) := box27686_26_gram1970_rightRows.map Grid.ofRows
theorem box27686_26_gram1970_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1970_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1970_right := by decide +kernel

def box27686_26_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1969_right.bind (run row27686Orientation.signs 12 0x3210217321303210a6537653635221303210527321733210))).map Grid.toRows)
def box27686_26_gram1989_run0 : Option (Grid 12) := box27686_26_gram1989_run0Rows.map Grid.ofRows
theorem box27686_26_gram1989_run0_eq : (box27686_26_gram1969_right.bind (run row27686Orientation.signs 12 0x3210217321303210a6537653635221303210527321733210)) = box27686_26_gram1989_run0 := by decide +kernel

theorem box27686_26_gram1989_run : box27686_26_gram1969_right.bind (run row27686Orientation.signs 12 0x3210217321303210a6537653635221303210527321733210) = box27686_26_gram1989_run0 :=
  box27686_26_gram1989_run0_eq

def box27686_26_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1989_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
def box27686_26_gram1989_left : Option (Grid 12) := box27686_26_gram1989_leftRows.map Grid.ofRows
theorem box27686_26_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1989_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1989_left := by decide +kernel

def box27686_26_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1989_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
def box27686_26_gram1989_right : Option (Grid 12) := box27686_26_gram1989_rightRows.map Grid.ofRows
theorem box27686_26_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1989_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1989_right := by decide +kernel

def box27686_26_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1924_right.bind (run row27686Orientation.signs 3 0x954175a154a1))).map Grid.toRows)
def box27686_26_gram2018_run0 : Option (Grid 12) := box27686_26_gram2018_run0Rows.map Grid.ofRows
theorem box27686_26_gram2018_run0_eq : (box27686_26_gram1924_right.bind (run row27686Orientation.signs 3 0x954175a154a1)) = box27686_26_gram2018_run0 := by decide +kernel

theorem box27686_26_gram2018_run : box27686_26_gram1924_right.bind (run row27686Orientation.signs 3 0x954175a154a1) = box27686_26_gram2018_run0 :=
  box27686_26_gram2018_run0_eq

def box27686_26_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2018_run0 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram2018_left : Option (Grid 12) := box27686_26_gram2018_leftRows.map Grid.ofRows
theorem box27686_26_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2018_run0 0 0 1 7 (-50210378375383) false = box27686_26_gram2018_left := by decide +kernel

def box27686_26_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2018_run0 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram2018_right : Option (Grid 12) := box27686_26_gram2018_rightRows.map Grid.ofRows
theorem box27686_26_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2018_run0 0 0 1 7 (-50210378375383) true = box27686_26_gram2018_right := by decide +kernel

def box27686_26_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2018_left.bind (run row27686Orientation.signs 5 0x9230a93143a7a471a371))).map Grid.toRows)
def box27686_26_gram2019_run0 : Option (Grid 12) := box27686_26_gram2019_run0Rows.map Grid.ofRows
theorem box27686_26_gram2019_run0_eq : (box27686_26_gram2018_left.bind (run row27686Orientation.signs 5 0x9230a93143a7a471a371)) = box27686_26_gram2019_run0 := by decide +kernel

theorem box27686_26_gram2019_run : box27686_26_gram2018_left.bind (run row27686Orientation.signs 5 0x9230a93143a7a471a371) = box27686_26_gram2019_run0 :=
  box27686_26_gram2019_run0_eq

def box27686_26_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2019_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
def box27686_26_gram2019_left : Option (Grid 12) := box27686_26_gram2019_leftRows.map Grid.ofRows
theorem box27686_26_gram2019_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2019_run0 0 0 3 7 (31898843939491) false = box27686_26_gram2019_left := by decide +kernel

def box27686_26_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2019_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
def box27686_26_gram2019_right : Option (Grid 12) := box27686_26_gram2019_rightRows.map Grid.ofRows
theorem box27686_26_gram2019_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2019_run0 0 0 3 7 (31898843939491) true = box27686_26_gram2019_right := by decide +kernel

theorem box27686_26_gram2057_run : box27686_26_gram1923_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1923_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1923_right

def box27686_26_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1923_right 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram2057_left : Option (Grid 12) := box27686_26_gram2057_leftRows.map Grid.ofRows
theorem box27686_26_gram2057_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1923_right 0 0 1 10 (140865401964689) false = box27686_26_gram2057_left := by decide +kernel

def box27686_26_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1923_right 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram2057_right : Option (Grid 12) := box27686_26_gram2057_rightRows.map Grid.ofRows
theorem box27686_26_gram2057_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1923_right 0 0 1 10 (140865401964689) true = box27686_26_gram2057_right := by decide +kernel

theorem box27686_26_gram2058_run : box27686_26_gram2057_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2057_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2057_left

def box27686_26_gram2058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2057_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram2058_left : Option (Grid 12) := box27686_26_gram2058_leftRows.map Grid.ofRows
theorem box27686_26_gram2058_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2057_left 0 0 1 7 (-50210378375383) false = box27686_26_gram2058_left := by decide +kernel

def box27686_26_gram2058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2057_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram2058_right : Option (Grid 12) := box27686_26_gram2058_rightRows.map Grid.ofRows
theorem box27686_26_gram2058_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2057_left 0 0 1 7 (-50210378375383) true = box27686_26_gram2058_right := by decide +kernel

def box27686_26_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2058_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_26_gram2059_run0 : Option (Grid 12) := box27686_26_gram2059_run0Rows.map Grid.ofRows
theorem box27686_26_gram2059_run0_eq : (box27686_26_gram2058_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_26_gram2059_run0 := by decide +kernel

theorem box27686_26_gram2059_run : box27686_26_gram2058_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_26_gram2059_run0 :=
  box27686_26_gram2059_run0_eq

def box27686_26_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2059_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram2059_left : Option (Grid 12) := box27686_26_gram2059_leftRows.map Grid.ofRows
theorem box27686_26_gram2059_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2059_run0 0 0 3 7 (55482367131839) false = box27686_26_gram2059_left := by decide +kernel

def box27686_26_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2059_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram2059_right : Option (Grid 12) := box27686_26_gram2059_rightRows.map Grid.ofRows
theorem box27686_26_gram2059_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2059_run0 0 0 3 7 (55482367131839) true = box27686_26_gram2059_right := by decide +kernel

def box27686_26_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2058_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_26_gram2090_run0 : Option (Grid 12) := box27686_26_gram2090_run0Rows.map Grid.ofRows
theorem box27686_26_gram2090_run0_eq : (box27686_26_gram2058_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_26_gram2090_run0 := by decide +kernel

theorem box27686_26_gram2090_run : box27686_26_gram2058_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_26_gram2090_run0 :=
  box27686_26_gram2090_run0_eq

def box27686_26_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2090_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram2090_left : Option (Grid 12) := box27686_26_gram2090_leftRows.map Grid.ofRows
theorem box27686_26_gram2090_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2090_run0 0 0 3 7 (55482367131839) false = box27686_26_gram2090_left := by decide +kernel

def box27686_26_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2090_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram2090_right : Option (Grid 12) := box27686_26_gram2090_rightRows.map Grid.ofRows
theorem box27686_26_gram2090_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2090_run0 0 0 3 7 (55482367131839) true = box27686_26_gram2090_right := by decide +kernel

def box27686_26_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2090_left.bind (run row27686Orientation.signs 5 0x63723210217392302130))).map Grid.toRows)
def box27686_26_gram2091_run0 : Option (Grid 12) := box27686_26_gram2091_run0Rows.map Grid.ofRows
theorem box27686_26_gram2091_run0_eq : (box27686_26_gram2090_left.bind (run row27686Orientation.signs 5 0x63723210217392302130)) = box27686_26_gram2091_run0 := by decide +kernel

theorem box27686_26_gram2091_run : box27686_26_gram2090_left.bind (run row27686Orientation.signs 5 0x63723210217392302130) = box27686_26_gram2091_run0 :=
  box27686_26_gram2091_run0_eq

def box27686_26_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2091_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
def box27686_26_gram2091_left : Option (Grid 12) := box27686_26_gram2091_leftRows.map Grid.ofRows
theorem box27686_26_gram2091_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2091_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2091_left := by decide +kernel

def box27686_26_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2091_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
def box27686_26_gram2091_right : Option (Grid 12) := box27686_26_gram2091_rightRows.map Grid.ofRows
theorem box27686_26_gram2091_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2091_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2091_right := by decide +kernel

def box27686_26_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2090_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_26_gram2126_run0 : Option (Grid 12) := box27686_26_gram2126_run0Rows.map Grid.ofRows
theorem box27686_26_gram2126_run0_eq : (box27686_26_gram2090_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_26_gram2126_run0 := by decide +kernel

theorem box27686_26_gram2126_run : box27686_26_gram2090_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_26_gram2126_run0 :=
  box27686_26_gram2126_run0_eq

def box27686_26_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2126_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
def box27686_26_gram2126_left : Option (Grid 12) := box27686_26_gram2126_leftRows.map Grid.ofRows
theorem box27686_26_gram2126_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2126_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2126_left := by decide +kernel

def box27686_26_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2126_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
def box27686_26_gram2126_right : Option (Grid 12) := box27686_26_gram2126_rightRows.map Grid.ofRows
theorem box27686_26_gram2126_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2126_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2126_right := by decide +kernel

theorem box27686_26_gram2151_run : box27686_26_gram2057_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2057_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2057_right

def box27686_26_gram2151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2057_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram2151_left : Option (Grid 12) := box27686_26_gram2151_leftRows.map Grid.ofRows
theorem box27686_26_gram2151_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2057_right 0 0 1 7 (-50210378375383) false = box27686_26_gram2151_left := by decide +kernel

def box27686_26_gram2151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2057_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram2151_right : Option (Grid 12) := box27686_26_gram2151_rightRows.map Grid.ofRows
theorem box27686_26_gram2151_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2057_right 0 0 1 7 (-50210378375383) true = box27686_26_gram2151_right := by decide +kernel

def box27686_26_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2151_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
def box27686_26_gram2152_run0 : Option (Grid 12) := box27686_26_gram2152_run0Rows.map Grid.ofRows
theorem box27686_26_gram2152_run0_eq : (box27686_26_gram2151_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_26_gram2152_run0 := by decide +kernel

theorem box27686_26_gram2152_run : box27686_26_gram2151_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_26_gram2152_run0 :=
  box27686_26_gram2152_run0_eq

def box27686_26_gram2152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2152_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram2152_left : Option (Grid 12) := box27686_26_gram2152_leftRows.map Grid.ofRows
theorem box27686_26_gram2152_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2152_run0 0 0 3 7 (55482367131839) false = box27686_26_gram2152_left := by decide +kernel

def box27686_26_gram2152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2152_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram2152_right : Option (Grid 12) := box27686_26_gram2152_rightRows.map Grid.ofRows
theorem box27686_26_gram2152_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2152_run0 0 0 3 7 (55482367131839) true = box27686_26_gram2152_right := by decide +kernel

def box27686_26_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2152_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_26_gram2153_run0 : Option (Grid 12) := box27686_26_gram2153_run0Rows.map Grid.ofRows
theorem box27686_26_gram2153_run0_eq : (box27686_26_gram2152_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_26_gram2153_run0 := by decide +kernel

theorem box27686_26_gram2153_run : box27686_26_gram2152_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_26_gram2153_run0 :=
  box27686_26_gram2153_run0_eq

def box27686_26_gram2153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2153_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
def box27686_26_gram2153_left : Option (Grid 12) := box27686_26_gram2153_leftRows.map Grid.ofRows
theorem box27686_26_gram2153_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2153_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2153_left := by decide +kernel

def box27686_26_gram2153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2153_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
def box27686_26_gram2153_right : Option (Grid 12) := box27686_26_gram2153_rightRows.map Grid.ofRows
theorem box27686_26_gram2153_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2153_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2153_right := by decide +kernel

def box27686_26_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2152_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270))).map Grid.toRows)
def box27686_26_gram2170_run0 : Option (Grid 12) := box27686_26_gram2170_run0Rows.map Grid.ofRows
theorem box27686_26_gram2170_run0_eq : (box27686_26_gram2152_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270)) = box27686_26_gram2170_run0 := by decide +kernel

theorem box27686_26_gram2170_run : box27686_26_gram2152_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270) = box27686_26_gram2170_run0 :=
  box27686_26_gram2170_run0_eq

def box27686_26_gram2170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2170_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
def box27686_26_gram2170_left : Option (Grid 12) := box27686_26_gram2170_leftRows.map Grid.ofRows
theorem box27686_26_gram2170_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2170_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2170_left := by decide +kernel

def box27686_26_gram2170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2170_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
def box27686_26_gram2170_right : Option (Grid 12) := box27686_26_gram2170_rightRows.map Grid.ofRows
theorem box27686_26_gram2170_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2170_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2170_right := by decide +kernel

def box27686_26_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2151_right.bind (run row27686Orientation.signs 6 0x9230a0313270a974a4717031))).map Grid.toRows)
def box27686_26_gram2189_run0 : Option (Grid 12) := box27686_26_gram2189_run0Rows.map Grid.ofRows
theorem box27686_26_gram2189_run0_eq : (box27686_26_gram2151_right.bind (run row27686Orientation.signs 6 0x9230a0313270a974a4717031)) = box27686_26_gram2189_run0 := by decide +kernel

theorem box27686_26_gram2189_run : box27686_26_gram2151_right.bind (run row27686Orientation.signs 6 0x9230a0313270a974a4717031) = box27686_26_gram2189_run0 :=
  box27686_26_gram2189_run0_eq

def box27686_26_gram2189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2189_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
def box27686_26_gram2189_left : Option (Grid 12) := box27686_26_gram2189_leftRows.map Grid.ofRows
theorem box27686_26_gram2189_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2189_run0 0 0 3 7 (55482367131839) false = box27686_26_gram2189_left := by decide +kernel

def box27686_26_gram2189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2189_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
def box27686_26_gram2189_right : Option (Grid 12) := box27686_26_gram2189_rightRows.map Grid.ofRows
theorem box27686_26_gram2189_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2189_run0 0 0 3 7 (55482367131839) true = box27686_26_gram2189_right := by decide +kernel

def box27686_26_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1740_right.bind (run row27686Orientation.signs 4 0x75a371a382a1a351))).map Grid.toRows)
def box27686_26_gram2218_run0 : Option (Grid 12) := box27686_26_gram2218_run0Rows.map Grid.ofRows
theorem box27686_26_gram2218_run0_eq : (box27686_26_gram1740_right.bind (run row27686Orientation.signs 4 0x75a371a382a1a351)) = box27686_26_gram2218_run0 := by decide +kernel

theorem box27686_26_gram2218_run : box27686_26_gram1740_right.bind (run row27686Orientation.signs 4 0x75a371a382a1a351) = box27686_26_gram2218_run0 :=
  box27686_26_gram2218_run0_eq

def box27686_26_gram2218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2218_run0 0 0 1 7 (-84560770162327) false).map Grid.toRows)
def box27686_26_gram2218_left : Option (Grid 12) := box27686_26_gram2218_leftRows.map Grid.ofRows
theorem box27686_26_gram2218_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2218_run0 0 0 1 7 (-84560770162327) false = box27686_26_gram2218_left := by decide +kernel

def box27686_26_gram2218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2218_run0 0 0 1 7 (-84560770162327) true).map Grid.toRows)
def box27686_26_gram2218_right : Option (Grid 12) := box27686_26_gram2218_rightRows.map Grid.ofRows
theorem box27686_26_gram2218_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2218_run0 0 0 1 7 (-84560770162327) true = box27686_26_gram2218_right := by decide +kernel

def box27686_26_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2218_left.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
def box27686_26_gram2219_run0 : Option (Grid 12) := box27686_26_gram2219_run0Rows.map Grid.ofRows
theorem box27686_26_gram2219_run0_eq : (box27686_26_gram2218_left.bind (run row27686Orientation.signs 1 0x5471)) = box27686_26_gram2219_run0 := by decide +kernel

theorem box27686_26_gram2219_run : box27686_26_gram2218_left.bind (run row27686Orientation.signs 1 0x5471) = box27686_26_gram2219_run0 :=
  box27686_26_gram2219_run0_eq

def box27686_26_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2219_run0 0 0 3 7 (43690605535665) false).map Grid.toRows)
def box27686_26_gram2219_left : Option (Grid 12) := box27686_26_gram2219_leftRows.map Grid.ofRows
theorem box27686_26_gram2219_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2219_run0 0 0 3 7 (43690605535665) false = box27686_26_gram2219_left := by decide +kernel

def box27686_26_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2219_run0 0 0 3 7 (43690605535665) true).map Grid.toRows)
def box27686_26_gram2219_right : Option (Grid 12) := box27686_26_gram2219_rightRows.map Grid.ofRows
theorem box27686_26_gram2219_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2219_run0 0 0 3 7 (43690605535665) true = box27686_26_gram2219_right := by decide +kernel

theorem box27686_26_gram2257_run : box27686_26_gram1739_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1739_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1739_right

def box27686_26_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1739_right 0 0 1 10 (163502023937161) false).map Grid.toRows)
def box27686_26_gram2257_left : Option (Grid 12) := box27686_26_gram2257_leftRows.map Grid.ofRows
theorem box27686_26_gram2257_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1739_right 0 0 1 10 (163502023937161) false = box27686_26_gram2257_left := by decide +kernel

def box27686_26_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1739_right 0 0 1 10 (163502023937161) true).map Grid.toRows)
def box27686_26_gram2257_right : Option (Grid 12) := box27686_26_gram2257_rightRows.map Grid.ofRows
theorem box27686_26_gram2257_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1739_right 0 0 1 10 (163502023937161) true = box27686_26_gram2257_right := by decide +kernel

theorem box27686_26_gram2258_run : box27686_26_gram2257_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2257_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2257_left

def box27686_26_gram2258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2257_left 0 0 1 7 (-72738464648438) false).map Grid.toRows)
def box27686_26_gram2258_left : Option (Grid 12) := box27686_26_gram2258_leftRows.map Grid.ofRows
theorem box27686_26_gram2258_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2257_left 0 0 1 7 (-72738464648438) false = box27686_26_gram2258_left := by decide +kernel

def box27686_26_gram2258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2257_left 0 0 1 7 (-72738464648438) true).map Grid.toRows)
def box27686_26_gram2258_right : Option (Grid 12) := box27686_26_gram2258_rightRows.map Grid.ofRows
theorem box27686_26_gram2258_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2257_left 0 0 1 7 (-72738464648438) true = box27686_26_gram2258_right := by decide +kernel

def box27686_26_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2258_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
def box27686_26_gram2259_run0 : Option (Grid 12) := box27686_26_gram2259_run0Rows.map Grid.ofRows
theorem box27686_26_gram2259_run0_eq : (box27686_26_gram2258_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram2259_run0 := by decide +kernel

theorem box27686_26_gram2259_run : box27686_26_gram2258_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram2259_run0 :=
  box27686_26_gram2259_run0_eq

def box27686_26_gram2259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2259_run0 0 0 3 7 (90857651920362) false).map Grid.toRows)
def box27686_26_gram2259_left : Option (Grid 12) := box27686_26_gram2259_leftRows.map Grid.ofRows
theorem box27686_26_gram2259_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2259_run0 0 0 3 7 (90857651920362) false = box27686_26_gram2259_left := by decide +kernel

def box27686_26_gram2259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2259_run0 0 0 3 7 (90857651920362) true).map Grid.toRows)
def box27686_26_gram2259_right : Option (Grid 12) := box27686_26_gram2259_rightRows.map Grid.ofRows
theorem box27686_26_gram2259_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2259_run0 0 0 3 7 (90857651920362) true = box27686_26_gram2259_right := by decide +kernel

theorem box27686_26_gram2260_run : box27686_26_gram2259_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2259_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2259_left

def box27686_26_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2259_left 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram2260_left : Option (Grid 12) := box27686_26_gram2260_leftRows.map Grid.ofRows
theorem box27686_26_gram2260_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2259_left 0 0 1 10 (140865401964689) false = box27686_26_gram2260_left := by decide +kernel

def box27686_26_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2259_left 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram2260_right : Option (Grid 12) := box27686_26_gram2260_rightRows.map Grid.ofRows
theorem box27686_26_gram2260_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2259_left 0 0 1 10 (140865401964689) true = box27686_26_gram2260_right := by decide +kernel

theorem box27686_26_gram2308_run : box27686_26_gram2258_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2258_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2258_right

def box27686_26_gram2308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2258_right 0 0 3 7 (90857651920362) false).map Grid.toRows)
def box27686_26_gram2308_left : Option (Grid 12) := box27686_26_gram2308_leftRows.map Grid.ofRows
theorem box27686_26_gram2308_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2258_right 0 0 3 7 (90857651920362) false = box27686_26_gram2308_left := by decide +kernel

def box27686_26_gram2308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2258_right 0 0 3 7 (90857651920362) true).map Grid.toRows)
def box27686_26_gram2308_right : Option (Grid 12) := box27686_26_gram2308_rightRows.map Grid.ofRows
theorem box27686_26_gram2308_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2258_right 0 0 3 7 (90857651920362) true = box27686_26_gram2308_right := by decide +kernel

theorem box27686_26_gram2309_run : box27686_26_gram2308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2308_left

def box27686_26_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2308_left 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram2309_left : Option (Grid 12) := box27686_26_gram2309_leftRows.map Grid.ofRows
theorem box27686_26_gram2309_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2308_left 0 0 1 10 (140865401964689) false = box27686_26_gram2309_left := by decide +kernel

def box27686_26_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2308_left 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram2309_right : Option (Grid 12) := box27686_26_gram2309_rightRows.map Grid.ofRows
theorem box27686_26_gram2309_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2308_left 0 0 1 10 (140865401964689) true = box27686_26_gram2309_right := by decide +kernel

theorem box27686_26_gram2310_run : box27686_26_gram2309_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2309_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2309_left

def box27686_26_gram2310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2309_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram2310_left : Option (Grid 12) := box27686_26_gram2310_leftRows.map Grid.ofRows
theorem box27686_26_gram2310_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2309_left 0 0 1 7 (-50210378375383) false = box27686_26_gram2310_left := by decide +kernel

def box27686_26_gram2310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2309_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram2310_right : Option (Grid 12) := box27686_26_gram2310_rightRows.map Grid.ofRows
theorem box27686_26_gram2310_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2309_left 0 0 1 7 (-50210378375383) true = box27686_26_gram2310_right := by decide +kernel

theorem box27686_26_gram2311_run : box27686_26_gram2310_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2310_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2310_left

def box27686_26_gram2311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2310_left 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram2311_left : Option (Grid 12) := box27686_26_gram2311_leftRows.map Grid.ofRows
theorem box27686_26_gram2311_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2310_left 0 0 3 7 (79065890324188) false = box27686_26_gram2311_left := by decide +kernel

def box27686_26_gram2311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2310_left 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram2311_right : Option (Grid 12) := box27686_26_gram2311_rightRows.map Grid.ofRows
theorem box27686_26_gram2311_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2310_left 0 0 3 7 (79065890324188) true = box27686_26_gram2311_right := by decide +kernel

theorem box27686_26_gram2358_run : box27686_26_gram2310_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2310_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2310_right

def box27686_26_gram2358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2310_right 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram2358_left : Option (Grid 12) := box27686_26_gram2358_leftRows.map Grid.ofRows
theorem box27686_26_gram2358_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2310_right 0 0 3 7 (79065890324188) false = box27686_26_gram2358_left := by decide +kernel

def box27686_26_gram2358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2310_right 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram2358_right : Option (Grid 12) := box27686_26_gram2358_rightRows.map Grid.ofRows
theorem box27686_26_gram2358_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2310_right 0 0 3 7 (79065890324188) true = box27686_26_gram2358_right := by decide +kernel

theorem box27686_26_gram2391_run : box27686_26_gram2309_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2309_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2309_right

def box27686_26_gram2391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2309_right 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram2391_left : Option (Grid 12) := box27686_26_gram2391_leftRows.map Grid.ofRows
theorem box27686_26_gram2391_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2309_right 0 0 1 7 (-50210378375383) false = box27686_26_gram2391_left := by decide +kernel

def box27686_26_gram2391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2309_right 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram2391_right : Option (Grid 12) := box27686_26_gram2391_rightRows.map Grid.ofRows
theorem box27686_26_gram2391_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2309_right 0 0 1 7 (-50210378375383) true = box27686_26_gram2391_right := by decide +kernel

def box27686_26_gram2392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2391_left.bind (run row27686Orientation.signs 3 0x9541a4715471))).map Grid.toRows)
def box27686_26_gram2392_run0 : Option (Grid 12) := box27686_26_gram2392_run0Rows.map Grid.ofRows
theorem box27686_26_gram2392_run0_eq : (box27686_26_gram2391_left.bind (run row27686Orientation.signs 3 0x9541a4715471)) = box27686_26_gram2392_run0 := by decide +kernel

theorem box27686_26_gram2392_run : box27686_26_gram2391_left.bind (run row27686Orientation.signs 3 0x9541a4715471) = box27686_26_gram2392_run0 :=
  box27686_26_gram2392_run0_eq

def box27686_26_gram2392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2392_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
def box27686_26_gram2392_left : Option (Grid 12) := box27686_26_gram2392_leftRows.map Grid.ofRows
theorem box27686_26_gram2392_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2392_run0 0 0 3 7 (79065890324188) false = box27686_26_gram2392_left := by decide +kernel

def box27686_26_gram2392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2392_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
def box27686_26_gram2392_right : Option (Grid 12) := box27686_26_gram2392_rightRows.map Grid.ofRows
theorem box27686_26_gram2392_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2392_run0 0 0 3 7 (79065890324188) true = box27686_26_gram2392_right := by decide +kernel

def box27686_26_gram2393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2392_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
def box27686_26_gram2393_run0 : Option (Grid 12) := box27686_26_gram2393_run0Rows.map Grid.ofRows
theorem box27686_26_gram2393_run0_eq : (box27686_26_gram2392_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_26_gram2393_run0 := by decide +kernel

theorem box27686_26_gram2393_run : box27686_26_gram2392_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_26_gram2393_run0 :=
  box27686_26_gram2393_run0_eq

def box27686_26_gram2393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2393_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
def box27686_26_gram2393_left : Option (Grid 12) := box27686_26_gram2393_leftRows.map Grid.ofRows
theorem box27686_26_gram2393_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2393_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2393_left := by decide +kernel

def box27686_26_gram2393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2393_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
def box27686_26_gram2393_right : Option (Grid 12) := box27686_26_gram2393_rightRows.map Grid.ofRows
theorem box27686_26_gram2393_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2393_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2393_right := by decide +kernel

theorem box27686_26_gram2436_run : box27686_26_gram2308_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2308_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2308_right

def box27686_26_gram2436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2308_right 0 0 1 10 (140865401964689) false).map Grid.toRows)
def box27686_26_gram2436_left : Option (Grid 12) := box27686_26_gram2436_leftRows.map Grid.ofRows
theorem box27686_26_gram2436_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2308_right 0 0 1 10 (140865401964689) false = box27686_26_gram2436_left := by decide +kernel

def box27686_26_gram2436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2308_right 0 0 1 10 (140865401964689) true).map Grid.toRows)
def box27686_26_gram2436_right : Option (Grid 12) := box27686_26_gram2436_rightRows.map Grid.ofRows
theorem box27686_26_gram2436_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2308_right 0 0 1 10 (140865401964689) true = box27686_26_gram2436_right := by decide +kernel

theorem box27686_26_gram2437_run : box27686_26_gram2436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2436_left

def box27686_26_gram2437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2436_left 0 0 1 7 (-50210378375383) false).map Grid.toRows)
def box27686_26_gram2437_left : Option (Grid 12) := box27686_26_gram2437_leftRows.map Grid.ofRows
theorem box27686_26_gram2437_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2436_left 0 0 1 7 (-50210378375383) false = box27686_26_gram2437_left := by decide +kernel

def box27686_26_gram2437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2436_left 0 0 1 7 (-50210378375383) true).map Grid.toRows)
def box27686_26_gram2437_right : Option (Grid 12) := box27686_26_gram2437_rightRows.map Grid.ofRows
theorem box27686_26_gram2437_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2436_left 0 0 1 7 (-50210378375383) true = box27686_26_gram2437_right := by decide +kernel

def box27686_26_gram2524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram936_right.bind (run row27686Orientation.signs 4 0x9230321021303271))).map Grid.toRows)
def box27686_26_gram2524_run0 : Option (Grid 12) := box27686_26_gram2524_run0Rows.map Grid.ofRows
theorem box27686_26_gram2524_run0_eq : (box27686_26_gram936_right.bind (run row27686Orientation.signs 4 0x9230321021303271)) = box27686_26_gram2524_run0 := by decide +kernel

theorem box27686_26_gram2524_run : box27686_26_gram936_right.bind (run row27686Orientation.signs 4 0x9230321021303271) = box27686_26_gram2524_run0 :=
  box27686_26_gram2524_run0_eq

def box27686_26_gram2524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2524_run0 0 0 1 10 (118228779992217) false).map Grid.toRows)
def box27686_26_gram2524_left : Option (Grid 12) := box27686_26_gram2524_leftRows.map Grid.ofRows
theorem box27686_26_gram2524_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2524_run0 0 0 1 10 (118228779992217) false = box27686_26_gram2524_left := by decide +kernel

def box27686_26_gram2524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2524_run0 0 0 1 10 (118228779992217) true).map Grid.toRows)
def box27686_26_gram2524_right : Option (Grid 12) := box27686_26_gram2524_rightRows.map Grid.ofRows
theorem box27686_26_gram2524_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2524_run0 0 0 1 10 (118228779992217) true = box27686_26_gram2524_right := by decide +kernel

theorem box27686_26_gram2525_run : box27686_26_gram2524_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2524_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2524_left

def box27686_26_gram2525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2524_left 0 0 1 7 (-77801898360547) false).map Grid.toRows)
def box27686_26_gram2525_left : Option (Grid 12) := box27686_26_gram2525_leftRows.map Grid.ofRows
theorem box27686_26_gram2525_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2524_left 0 0 1 7 (-77801898360547) false = box27686_26_gram2525_left := by decide +kernel

def box27686_26_gram2525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2524_left 0 0 1 7 (-77801898360547) true).map Grid.toRows)
def box27686_26_gram2525_right : Option (Grid 12) := box27686_26_gram2525_rightRows.map Grid.ofRows
theorem box27686_26_gram2525_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2524_left 0 0 1 7 (-77801898360547) true = box27686_26_gram2525_right := by decide +kernel

theorem box27686_26_gram2527_run : box27686_26_gram2525_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2525_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2525_right

def box27686_26_gram2527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2525_right 0 0 3 7 (161608221497408) false).map Grid.toRows)
def box27686_26_gram2527_left : Option (Grid 12) := box27686_26_gram2527_leftRows.map Grid.ofRows
theorem box27686_26_gram2527_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2525_right 0 0 3 7 (161608221497408) false = box27686_26_gram2527_left := by decide +kernel

def box27686_26_gram2527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2525_right 0 0 3 7 (161608221497408) true).map Grid.toRows)
def box27686_26_gram2527_right : Option (Grid 12) := box27686_26_gram2527_rightRows.map Grid.ofRows
theorem box27686_26_gram2527_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2525_right 0 0 3 7 (161608221497408) true = box27686_26_gram2527_right := by decide +kernel

theorem box27686_26_gram2528_run : box27686_26_gram2527_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2527_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2527_left

def box27686_26_gram2528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2527_left 0 0 1 10 (72955536047272) false).map Grid.toRows)
def box27686_26_gram2528_left : Option (Grid 12) := box27686_26_gram2528_leftRows.map Grid.ofRows
theorem box27686_26_gram2528_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2527_left 0 0 1 10 (72955536047272) false = box27686_26_gram2528_left := by decide +kernel

def box27686_26_gram2528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2527_left 0 0 1 10 (72955536047272) true).map Grid.toRows)
def box27686_26_gram2528_right : Option (Grid 12) := box27686_26_gram2528_rightRows.map Grid.ofRows
theorem box27686_26_gram2528_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2527_left 0 0 1 10 (72955536047272) true = box27686_26_gram2528_right := by decide +kernel

theorem box27686_26_gram2540_run : box27686_26_gram2528_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2528_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2528_right

def box27686_26_gram2540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2528_right 0 0 1 7 (-52742095231438) false).map Grid.toRows)
def box27686_26_gram2540_left : Option (Grid 12) := box27686_26_gram2540_leftRows.map Grid.ofRows
theorem box27686_26_gram2540_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2528_right 0 0 1 7 (-52742095231438) false = box27686_26_gram2540_left := by decide +kernel

def box27686_26_gram2540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2528_right 0 0 1 7 (-52742095231438) true).map Grid.toRows)
def box27686_26_gram2540_right : Option (Grid 12) := box27686_26_gram2540_rightRows.map Grid.ofRows
theorem box27686_26_gram2540_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2528_right 0 0 1 7 (-52742095231438) true = box27686_26_gram2540_right := by decide +kernel

def box27686_26_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2540_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_26_gram2546_run0 : Option (Grid 12) := box27686_26_gram2546_run0Rows.map Grid.ofRows
theorem box27686_26_gram2546_run0_eq : (box27686_26_gram2540_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_26_gram2546_run0 := by decide +kernel

theorem box27686_26_gram2546_run : box27686_26_gram2540_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_26_gram2546_run0 :=
  box27686_26_gram2546_run0_eq

def box27686_26_gram2546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2546_run0 0 0 3 7 (138024698305059) false).map Grid.toRows)
def box27686_26_gram2546_left : Option (Grid 12) := box27686_26_gram2546_leftRows.map Grid.ofRows
theorem box27686_26_gram2546_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2546_run0 0 0 3 7 (138024698305059) false = box27686_26_gram2546_left := by decide +kernel

def box27686_26_gram2546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2546_run0 0 0 3 7 (138024698305059) true).map Grid.toRows)
def box27686_26_gram2546_right : Option (Grid 12) := box27686_26_gram2546_rightRows.map Grid.ofRows
theorem box27686_26_gram2546_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2546_run0 0 0 3 7 (138024698305059) true = box27686_26_gram2546_right := by decide +kernel

def box27686_26_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2546_left.bind (run row27686Orientation.signs 3 0xa273a3717031))).map Grid.toRows)
def box27686_26_gram2547_run0 : Option (Grid 12) := box27686_26_gram2547_run0Rows.map Grid.ofRows
theorem box27686_26_gram2547_run0_eq : (box27686_26_gram2546_left.bind (run row27686Orientation.signs 3 0xa273a3717031)) = box27686_26_gram2547_run0 := by decide +kernel

theorem box27686_26_gram2547_run : box27686_26_gram2546_left.bind (run row27686Orientation.signs 3 0xa273a3717031) = box27686_26_gram2547_run0 :=
  box27686_26_gram2547_run0_eq

def box27686_26_gram2547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2547_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
def box27686_26_gram2547_left : Option (Grid 12) := box27686_26_gram2547_leftRows.map Grid.ofRows
theorem box27686_26_gram2547_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2547_run0 0 0 1 10 (95592158019744) false = box27686_26_gram2547_left := by decide +kernel

def box27686_26_gram2547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2547_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
def box27686_26_gram2547_right : Option (Grid 12) := box27686_26_gram2547_rightRows.map Grid.ofRows
theorem box27686_26_gram2547_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2547_run0 0 0 1 10 (95592158019744) true = box27686_26_gram2547_right := by decide +kernel

def box27686_26_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2547_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
def box27686_26_gram2548_run0 : Option (Grid 12) := box27686_26_gram2548_run0Rows.map Grid.ofRows
theorem box27686_26_gram2548_run0_eq : (box27686_26_gram2547_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_26_gram2548_run0 := by decide +kernel

theorem box27686_26_gram2548_run : box27686_26_gram2547_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_26_gram2548_run0 :=
  box27686_26_gram2548_run0_eq

def box27686_26_gram2548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2548_run0 0 0 1 7 (-40212193666883) false).map Grid.toRows)
def box27686_26_gram2548_left : Option (Grid 12) := box27686_26_gram2548_leftRows.map Grid.ofRows
theorem box27686_26_gram2548_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2548_run0 0 0 1 7 (-40212193666883) false = box27686_26_gram2548_left := by decide +kernel

def box27686_26_gram2548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2548_run0 0 0 1 7 (-40212193666883) true).map Grid.toRows)
def box27686_26_gram2548_right : Option (Grid 12) := box27686_26_gram2548_rightRows.map Grid.ofRows
theorem box27686_26_gram2548_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2548_run0 0 0 1 7 (-40212193666883) true = box27686_26_gram2548_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
