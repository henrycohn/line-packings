module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23817_14_start : Option (Grid 12) := box23817_14_startRows.map Grid.ofRows
theorem box23817_14_start_eq : (some (angleStart row23817Pattern row23817Cuts (208959985835573, 209329421742506))) = box23817_14_start := by decide +kernel

def box23817_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_start.bind (run row23817Orientation.signs 1 0xb062))).map Grid.toRows)
def box23817_14_gram0_run0 : Option (Grid 12) := box23817_14_gram0_run0Rows.map Grid.ofRows
theorem box23817_14_gram0_run0_eq : (box23817_14_start.bind (run row23817Orientation.signs 1 0xb062)) = box23817_14_gram0_run0 := by decide +kernel

theorem box23817_14_gram0_run : box23817_14_start.bind (run row23817Orientation.signs 1 0xb062) = box23817_14_gram0_run0 :=
  box23817_14_gram0_run0_eq

def box23817_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram0_run0 0 0 0 7 (137076589041245) false).map Grid.toRows)
def box23817_14_gram0_left : Option (Grid 12) := box23817_14_gram0_leftRows.map Grid.ofRows
theorem box23817_14_gram0_left_eq : splitChild? row23817Orientation.signs box23817_14_gram0_run0 0 0 0 7 (137076589041245) false = box23817_14_gram0_left := by decide +kernel

def box23817_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram0_run0 0 0 0 7 (137076589041245) true).map Grid.toRows)
def box23817_14_gram0_right : Option (Grid 12) := box23817_14_gram0_rightRows.map Grid.ofRows
theorem box23817_14_gram0_right_eq : splitChild? row23817Orientation.signs box23817_14_gram0_run0 0 0 0 7 (137076589041245) true = box23817_14_gram0_right := by decide +kernel

theorem box23817_14_gram14_run : box23817_14_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_14_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_14_gram0_right

def box23817_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram0_right 0 0 0 7 (173203005391875) false).map Grid.toRows)
def box23817_14_gram14_left : Option (Grid 12) := box23817_14_gram14_leftRows.map Grid.ofRows
theorem box23817_14_gram14_left_eq : splitChild? row23817Orientation.signs box23817_14_gram0_right 0 0 0 7 (173203005391875) false = box23817_14_gram14_left := by decide +kernel

def box23817_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram0_right 0 0 0 7 (173203005391875) true).map Grid.toRows)
def box23817_14_gram14_right : Option (Grid 12) := box23817_14_gram14_rightRows.map Grid.ofRows
theorem box23817_14_gram14_right_eq : splitChild? row23817Orientation.signs box23817_14_gram0_right 0 0 0 7 (173203005391875) true = box23817_14_gram14_right := by decide +kernel

theorem box23817_14_gram15_run : box23817_14_gram14_left.bind (run row23817Orientation.signs 0 0x0) = box23817_14_gram14_left :=
  run_from_zero row23817Orientation.signs 0 box23817_14_gram14_left

def box23817_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram14_left 0 0 1 2 (88609562211888) false).map Grid.toRows)
def box23817_14_gram15_left : Option (Grid 12) := box23817_14_gram15_leftRows.map Grid.ofRows
theorem box23817_14_gram15_left_eq : splitChild? row23817Orientation.signs box23817_14_gram14_left 0 0 1 2 (88609562211888) false = box23817_14_gram15_left := by decide +kernel

def box23817_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram14_left 0 0 1 2 (88609562211888) true).map Grid.toRows)
def box23817_14_gram15_right : Option (Grid 12) := box23817_14_gram15_rightRows.map Grid.ofRows
theorem box23817_14_gram15_right_eq : splitChild? row23817Orientation.signs box23817_14_gram14_left 0 0 1 2 (88609562211888) true = box23817_14_gram15_right := by decide +kernel

def box23817_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram15_left.bind (run row23817Orientation.signs 4 0x2160605250212160))).map Grid.toRows)
def box23817_14_gram16_run0 : Option (Grid 12) := box23817_14_gram16_run0Rows.map Grid.ofRows
theorem box23817_14_gram16_run0_eq : (box23817_14_gram15_left.bind (run row23817Orientation.signs 4 0x2160605250212160)) = box23817_14_gram16_run0 := by decide +kernel

theorem box23817_14_gram16_run : box23817_14_gram15_left.bind (run row23817Orientation.signs 4 0x2160605250212160) = box23817_14_gram16_run0 :=
  box23817_14_gram16_run0_eq

def box23817_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram16_run0 0 0 0 7 (155139797216560) false).map Grid.toRows)
def box23817_14_gram16_left : Option (Grid 12) := box23817_14_gram16_leftRows.map Grid.ofRows
theorem box23817_14_gram16_left_eq : splitChild? row23817Orientation.signs box23817_14_gram16_run0 0 0 0 7 (155139797216560) false = box23817_14_gram16_left := by decide +kernel

def box23817_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram16_run0 0 0 0 7 (155139797216560) true).map Grid.toRows)
def box23817_14_gram16_right : Option (Grid 12) := box23817_14_gram16_rightRows.map Grid.ofRows
theorem box23817_14_gram16_right_eq : splitChild? row23817Orientation.signs box23817_14_gram16_run0 0 0 0 7 (155139797216560) true = box23817_14_gram16_right := by decide +kernel

theorem box23817_14_gram26_run : box23817_14_gram16_right.bind (run row23817Orientation.signs 0 0x0) = box23817_14_gram16_right :=
  run_from_zero row23817Orientation.signs 0 box23817_14_gram16_right

def box23817_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram16_right 0 0 1 2 (75859591347630) false).map Grid.toRows)
def box23817_14_gram26_left : Option (Grid 12) := box23817_14_gram26_leftRows.map Grid.ofRows
theorem box23817_14_gram26_left_eq : splitChild? row23817Orientation.signs box23817_14_gram16_right 0 0 1 2 (75859591347630) false = box23817_14_gram26_left := by decide +kernel

def box23817_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram16_right 0 0 1 2 (75859591347630) true).map Grid.toRows)
def box23817_14_gram26_right : Option (Grid 12) := box23817_14_gram26_rightRows.map Grid.ofRows
theorem box23817_14_gram26_right_eq : splitChild? row23817Orientation.signs box23817_14_gram16_right 0 0 1 2 (75859591347630) true = box23817_14_gram26_right := by decide +kernel

def box23817_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram26_right.bind (run row23817Orientation.signs 6 0x546192539153615253213210))).map Grid.toRows)
def box23817_14_gram30_run0 : Option (Grid 12) := box23817_14_gram30_run0Rows.map Grid.ofRows
theorem box23817_14_gram30_run0_eq : (box23817_14_gram26_right.bind (run row23817Orientation.signs 6 0x546192539153615253213210)) = box23817_14_gram30_run0 := by decide +kernel

theorem box23817_14_gram30_run : box23817_14_gram26_right.bind (run row23817Orientation.signs 6 0x546192539153615253213210) = box23817_14_gram30_run0 :=
  box23817_14_gram30_run0_eq

def box23817_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram30_run0 0 0 0 7 (164171401304217) false).map Grid.toRows)
def box23817_14_gram30_left : Option (Grid 12) := box23817_14_gram30_leftRows.map Grid.ofRows
theorem box23817_14_gram30_left_eq : splitChild? row23817Orientation.signs box23817_14_gram30_run0 0 0 0 7 (164171401304217) false = box23817_14_gram30_left := by decide +kernel

def box23817_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram30_run0 0 0 0 7 (164171401304217) true).map Grid.toRows)
def box23817_14_gram30_right : Option (Grid 12) := box23817_14_gram30_rightRows.map Grid.ofRows
theorem box23817_14_gram30_right_eq : splitChild? row23817Orientation.signs box23817_14_gram30_run0 0 0 0 7 (164171401304217) true = box23817_14_gram30_right := by decide +kernel

theorem box23817_14_gram54_run : box23817_14_gram14_right.bind (run row23817Orientation.signs 0 0x0) = box23817_14_gram14_right :=
  run_from_zero row23817Orientation.signs 0 box23817_14_gram14_right

def box23817_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram14_right 0 0 1 2 (88609562211888) false).map Grid.toRows)
def box23817_14_gram54_left : Option (Grid 12) := box23817_14_gram54_leftRows.map Grid.ofRows
theorem box23817_14_gram54_left_eq : splitChild? row23817Orientation.signs box23817_14_gram14_right 0 0 1 2 (88609562211888) false = box23817_14_gram54_left := by decide +kernel

def box23817_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram14_right 0 0 1 2 (88609562211888) true).map Grid.toRows)
def box23817_14_gram54_right : Option (Grid 12) := box23817_14_gram54_rightRows.map Grid.ofRows
theorem box23817_14_gram54_right_eq : splitChild? row23817Orientation.signs box23817_14_gram14_right 0 0 1 2 (88609562211888) true = box23817_14_gram54_right := by decide +kernel

def box23817_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram54_left.bind (run row23817Orientation.signs 6 0x216032106152605250212160))).map Grid.toRows)
def box23817_14_gram55_run0 : Option (Grid 12) := box23817_14_gram55_run0Rows.map Grid.ofRows
theorem box23817_14_gram55_run0_eq : (box23817_14_gram54_left.bind (run row23817Orientation.signs 6 0x216032106152605250212160)) = box23817_14_gram55_run0 := by decide +kernel

theorem box23817_14_gram55_run : box23817_14_gram54_left.bind (run row23817Orientation.signs 6 0x216032106152605250212160) = box23817_14_gram55_run0 :=
  box23817_14_gram55_run0_eq

def box23817_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram55_run0 0 0 0 7 (191266213567190) false).map Grid.toRows)
def box23817_14_gram55_left : Option (Grid 12) := box23817_14_gram55_leftRows.map Grid.ofRows
theorem box23817_14_gram55_left_eq : splitChild? row23817Orientation.signs box23817_14_gram55_run0 0 0 0 7 (191266213567190) false = box23817_14_gram55_left := by decide +kernel

def box23817_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram55_run0 0 0 0 7 (191266213567190) true).map Grid.toRows)
def box23817_14_gram55_right : Option (Grid 12) := box23817_14_gram55_rightRows.map Grid.ofRows
theorem box23817_14_gram55_right_eq : splitChild? row23817Orientation.signs box23817_14_gram55_run0 0 0 0 7 (191266213567190) true = box23817_14_gram55_right := by decide +kernel

theorem box23817_14_gram56_run : box23817_14_gram55_left.bind (run row23817Orientation.signs 0 0x0) = box23817_14_gram55_left :=
  run_from_zero row23817Orientation.signs 0 box23817_14_gram55_left

def box23817_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram55_left 0 0 1 2 (75859591347630) false).map Grid.toRows)
def box23817_14_gram56_left : Option (Grid 12) := box23817_14_gram56_leftRows.map Grid.ofRows
theorem box23817_14_gram56_left_eq : splitChild? row23817Orientation.signs box23817_14_gram55_left 0 0 1 2 (75859591347630) false = box23817_14_gram56_left := by decide +kernel

def box23817_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram55_left 0 0 1 2 (75859591347630) true).map Grid.toRows)
def box23817_14_gram56_right : Option (Grid 12) := box23817_14_gram56_rightRows.map Grid.ofRows
theorem box23817_14_gram56_right_eq : splitChild? row23817Orientation.signs box23817_14_gram55_left 0 0 1 2 (75859591347630) true = box23817_14_gram56_right := by decide +kernel

def box23817_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram56_right.bind (run row23817Orientation.signs 12 0xa276546192539153615260527621b3215321502171203210))).map Grid.toRows)
def box23817_14_gram60_run0 : Option (Grid 12) := box23817_14_gram60_run0Rows.map Grid.ofRows
theorem box23817_14_gram60_run0_eq : (box23817_14_gram56_right.bind (run row23817Orientation.signs 12 0xa276546192539153615260527621b3215321502171203210)) = box23817_14_gram60_run0 := by decide +kernel

theorem box23817_14_gram60_run : box23817_14_gram56_right.bind (run row23817Orientation.signs 12 0xa276546192539153615260527621b3215321502171203210) = box23817_14_gram60_run0 :=
  box23817_14_gram60_run0_eq

def box23817_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram60_run0 0 0 0 7 (182234609479532) false).map Grid.toRows)
def box23817_14_gram60_left : Option (Grid 12) := box23817_14_gram60_leftRows.map Grid.ofRows
theorem box23817_14_gram60_left_eq : splitChild? row23817Orientation.signs box23817_14_gram60_run0 0 0 0 7 (182234609479532) false = box23817_14_gram60_left := by decide +kernel

def box23817_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram60_run0 0 0 0 7 (182234609479532) true).map Grid.toRows)
def box23817_14_gram60_right : Option (Grid 12) := box23817_14_gram60_rightRows.map Grid.ofRows
theorem box23817_14_gram60_right_eq : splitChild? row23817Orientation.signs box23817_14_gram60_run0 0 0 0 7 (182234609479532) true = box23817_14_gram60_right := by decide +kernel

def box23817_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram55_right.bind (run row23817Orientation.signs 6 0x813282717160617576217120))).map Grid.toRows)
def box23817_14_gram75_run0 : Option (Grid 12) := box23817_14_gram75_run0Rows.map Grid.ofRows
theorem box23817_14_gram75_run0_eq : (box23817_14_gram55_right.bind (run row23817Orientation.signs 6 0x813282717160617576217120)) = box23817_14_gram75_run0 := by decide +kernel

theorem box23817_14_gram75_run : box23817_14_gram55_right.bind (run row23817Orientation.signs 6 0x813282717160617576217120) = box23817_14_gram75_run0 :=
  box23817_14_gram75_run0_eq

def box23817_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram75_run0 0 0 1 2 (75859591347630) false).map Grid.toRows)
def box23817_14_gram75_left : Option (Grid 12) := box23817_14_gram75_leftRows.map Grid.ofRows
theorem box23817_14_gram75_left_eq : splitChild? row23817Orientation.signs box23817_14_gram75_run0 0 0 1 2 (75859591347630) false = box23817_14_gram75_left := by decide +kernel

def box23817_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram75_run0 0 0 1 2 (75859591347630) true).map Grid.toRows)
def box23817_14_gram75_right : Option (Grid 12) := box23817_14_gram75_rightRows.map Grid.ofRows
theorem box23817_14_gram75_right_eq : splitChild? row23817Orientation.signs box23817_14_gram75_run0 0 0 1 2 (75859591347630) true = box23817_14_gram75_right := by decide +kernel

def box23817_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram75_right.bind (run row23817Orientation.signs 8 0xb1626352615260524251532150213210))).map Grid.toRows)
def box23817_14_gram77_run0 : Option (Grid 12) := box23817_14_gram77_run0Rows.map Grid.ofRows
theorem box23817_14_gram77_run0_eq : (box23817_14_gram75_right.bind (run row23817Orientation.signs 8 0xb1626352615260524251532150213210)) = box23817_14_gram77_run0 := by decide +kernel

theorem box23817_14_gram77_run : box23817_14_gram75_right.bind (run row23817Orientation.signs 8 0xb1626352615260524251532150213210) = box23817_14_gram77_run0 :=
  box23817_14_gram77_run0_eq

def box23817_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram77_run0 0 0 0 7 (200297817654848) false).map Grid.toRows)
def box23817_14_gram77_left : Option (Grid 12) := box23817_14_gram77_leftRows.map Grid.ofRows
theorem box23817_14_gram77_left_eq : splitChild? row23817Orientation.signs box23817_14_gram77_run0 0 0 0 7 (200297817654848) false = box23817_14_gram77_left := by decide +kernel

def box23817_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram77_run0 0 0 0 7 (200297817654848) true).map Grid.toRows)
def box23817_14_gram77_right : Option (Grid 12) := box23817_14_gram77_rightRows.map Grid.ofRows
theorem box23817_14_gram77_right_eq : splitChild? row23817Orientation.signs box23817_14_gram77_run0 0 0 0 7 (200297817654848) true = box23817_14_gram77_right := by decide +kernel

def box23817_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram54_right.bind (run row23817Orientation.signs 12 0x916021303210546121303210615221303210b32121303210))).map Grid.toRows)
def box23817_14_gram86_run0 : Option (Grid 12) := box23817_14_gram86_run0Rows.map Grid.ofRows
theorem box23817_14_gram86_run0_eq : (box23817_14_gram54_right.bind (run row23817Orientation.signs 12 0x916021303210546121303210615221303210b32121303210)) = box23817_14_gram86_run0 := by decide +kernel

theorem box23817_14_gram86_run : box23817_14_gram54_right.bind (run row23817Orientation.signs 12 0x916021303210546121303210615221303210b32121303210) = box23817_14_gram86_run0 :=
  box23817_14_gram86_run0_eq

def box23817_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram86_run0 0 0 0 7 (191266213567190) false).map Grid.toRows)
def box23817_14_gram86_left : Option (Grid 12) := box23817_14_gram86_leftRows.map Grid.ofRows
theorem box23817_14_gram86_left_eq : splitChild? row23817Orientation.signs box23817_14_gram86_run0 0 0 0 7 (191266213567190) false = box23817_14_gram86_left := by decide +kernel

def box23817_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram86_run0 0 0 0 7 (191266213567190) true).map Grid.toRows)
def box23817_14_gram86_right : Option (Grid 12) := box23817_14_gram86_rightRows.map Grid.ofRows
theorem box23817_14_gram86_right_eq : splitChild? row23817Orientation.signs box23817_14_gram86_run0 0 0 0 7 (191266213567190) true = box23817_14_gram86_right := by decide +kernel

def box23817_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram86_right.bind (run row23817Orientation.signs 1 0x7320))).map Grid.toRows)
def box23817_14_gram98_run0 : Option (Grid 12) := box23817_14_gram98_run0Rows.map Grid.ofRows
theorem box23817_14_gram98_run0_eq : (box23817_14_gram86_right.bind (run row23817Orientation.signs 1 0x7320)) = box23817_14_gram98_run0 := by decide +kernel

theorem box23817_14_gram98_run : box23817_14_gram86_right.bind (run row23817Orientation.signs 1 0x7320) = box23817_14_gram98_run0 :=
  box23817_14_gram98_run0_eq

def box23817_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram98_run0 0 0 1 2 (97816370442941) false).map Grid.toRows)
def box23817_14_gram98_left : Option (Grid 12) := box23817_14_gram98_leftRows.map Grid.ofRows
theorem box23817_14_gram98_left_eq : splitChild? row23817Orientation.signs box23817_14_gram98_run0 0 0 1 2 (97816370442941) false = box23817_14_gram98_left := by decide +kernel

def box23817_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram98_run0 0 0 1 2 (97816370442941) true).map Grid.toRows)
def box23817_14_gram98_right : Option (Grid 12) := box23817_14_gram98_rightRows.map Grid.ofRows
theorem box23817_14_gram98_right_eq : splitChild? row23817Orientation.signs box23817_14_gram98_run0 0 0 1 2 (97816370442941) true = box23817_14_gram98_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
