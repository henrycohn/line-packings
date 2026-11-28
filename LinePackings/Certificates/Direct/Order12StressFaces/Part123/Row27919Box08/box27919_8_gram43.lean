module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram23_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_8_gram43_run0 : Option (Grid 12) := box27919_8_gram43_run0Rows.map Grid.ofRows
private theorem box27919_8_gram43_run0_eq : (box27919_8_gram23_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_8_gram43_run0 := by decide +kernel

private theorem box27919_8_gram43_run : box27919_8_gram23_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_8_gram43_run0 :=
  box27919_8_gram43_run0_eq

private def box27919_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram43_run0 0 0 3 7 (45341255885944) false).map Grid.toRows)
private def box27919_8_gram43_left : Option (Grid 12) := box27919_8_gram43_leftRows.map Grid.ofRows
private theorem box27919_8_gram43_left_eq : splitChild? row27919Orientation.signs box27919_8_gram43_run0 0 0 3 7 (45341255885944) false = box27919_8_gram43_left := by decide +kernel

private def box27919_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram43_run0 0 0 3 7 (45341255885944) true).map Grid.toRows)
private def box27919_8_gram43_right : Option (Grid 12) := box27919_8_gram43_rightRows.map Grid.ofRows
private theorem box27919_8_gram43_right_eq : splitChild? row27919Orientation.signs box27919_8_gram43_run0 0 0 3 7 (45341255885944) true = box27919_8_gram43_right := by decide +kernel

private theorem box27919_8_gram44_run : box27919_8_gram43_left.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram43_left :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram43_left

private def box27919_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram43_left 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27919_8_gram44_left : Option (Grid 12) := box27919_8_gram44_leftRows.map Grid.ofRows
private theorem box27919_8_gram44_left_eq : splitChild? row27919Orientation.signs box27919_8_gram43_left 0 0 1 7 (-80006588117722) false = box27919_8_gram44_left := by decide +kernel

private def box27919_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram43_left 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27919_8_gram44_right : Option (Grid 12) := box27919_8_gram44_rightRows.map Grid.ofRows
private theorem box27919_8_gram44_right_eq : splitChild? row27919Orientation.signs box27919_8_gram43_left 0 0 1 7 (-80006588117722) true = box27919_8_gram44_right := by decide +kernel

private def box27919_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram44_left.bind (run row27919Orientation.signs 7 0x6152945053415471437150717031))).map Grid.toRows)
private def box27919_8_gram45_run0 : Option (Grid 12) := box27919_8_gram45_run0Rows.map Grid.ofRows
private theorem box27919_8_gram45_run0_eq : (box27919_8_gram44_left.bind (run row27919Orientation.signs 7 0x6152945053415471437150717031)) = box27919_8_gram45_run0 := by decide +kernel

private theorem box27919_8_gram45_run : box27919_8_gram44_left.bind (run row27919Orientation.signs 7 0x6152945053415471437150717031) = box27919_8_gram45_run0 :=
  box27919_8_gram45_run0_eq

private def box27919_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram45_run0 0 0 3 7 (33786145142018) false).map Grid.toRows)
private def box27919_8_gram45_left : Option (Grid 12) := box27919_8_gram45_leftRows.map Grid.ofRows
private theorem box27919_8_gram45_left_eq : splitChild? row27919Orientation.signs box27919_8_gram45_run0 0 0 3 7 (33786145142018) false = box27919_8_gram45_left := by decide +kernel

private def box27919_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram45_run0 0 0 3 7 (33786145142018) true).map Grid.toRows)
private def box27919_8_gram45_right : Option (Grid 12) := box27919_8_gram45_rightRows.map Grid.ofRows
private theorem box27919_8_gram45_right_eq : splitChild? row27919Orientation.signs box27919_8_gram45_run0 0 0 3 7 (33786145142018) true = box27919_8_gram45_right := by decide +kernel

private def box27919_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram45_left.bind (run row27919Orientation.signs 29 0x6397763263b9b37596737632b78163b96387b37597537652b352b152b78196815341327061849873847352739173817321739753437170313270))).map Grid.toRows)
private def box27919_8_gram46_run0 : Option (Grid 12) := box27919_8_gram46_run0Rows.map Grid.ofRows
private theorem box27919_8_gram46_run0_eq : (box27919_8_gram45_left.bind (run row27919Orientation.signs 29 0x6397763263b9b37596737632b78163b96387b37597537652b352b152b78196815341327061849873847352739173817321739753437170313270)) = box27919_8_gram46_run0 := by decide +kernel

private theorem box27919_8_gram46_run : box27919_8_gram45_left.bind (run row27919Orientation.signs 29 0x6397763263b9b37596737632b78163b96387b37597537652b352b152b78196815341327061849873847352739173817321739753437170313270) = box27919_8_gram46_run0 :=
  box27919_8_gram46_run0_eq

private def box27919_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram46_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27919_8_gram46_left : Option (Grid 12) := box27919_8_gram46_leftRows.map Grid.ofRows
private theorem box27919_8_gram46_left_eq : splitChild? row27919Orientation.signs box27919_8_gram46_run0 0 0 1 7 (-85784143489685) false = box27919_8_gram46_left := by decide +kernel

private def box27919_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram46_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27919_8_gram46_right : Option (Grid 12) := box27919_8_gram46_rightRows.map Grid.ofRows
private theorem box27919_8_gram46_right_eq : splitChild? row27919Orientation.signs box27919_8_gram46_run0 0 0 1 7 (-85784143489685) true = box27919_8_gram46_right := by decide +kernel

private def box27919_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram46_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a7913270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_8_gram47_run0 : Option (Grid 12) := box27919_8_gram47_run0Rows.map Grid.ofRows
private theorem box27919_8_gram47_run0_eq : (box27919_8_gram46_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a7913270a19452739173975394535471537143717031)) = box27919_8_gram47_run0 := by decide +kernel

private theorem box27919_8_gram47_run : box27919_8_gram46_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a7913270a19452739173975394535471537143717031) = box27919_8_gram47_run0 :=
  box27919_8_gram47_run0_eq

def box27919_8_gram47 : Tree 12 := .close 14 0x32a5a395a574a7913270a19452739173975394535471537143717031
private theorem box27919_8_gram47_checked : box27919_8_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram47_run (by decide +kernel)

private def box27919_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram46_right.bind (run row27919Orientation.signs 27 0x92a5a295a574a274a764527392537632a79164815341327042506397a194527391738173617350739753945376325471537143717031))).map Grid.toRows)
private def box27919_8_gram48_run0 : Option (Grid 12) := box27919_8_gram48_run0Rows.map Grid.ofRows
private theorem box27919_8_gram48_run0_eq : (box27919_8_gram46_right.bind (run row27919Orientation.signs 27 0x92a5a295a574a274a764527392537632a79164815341327042506397a194527391738173617350739753945376325471537143717031)) = box27919_8_gram48_run0 := by decide +kernel

private theorem box27919_8_gram48_run : box27919_8_gram46_right.bind (run row27919Orientation.signs 27 0x92a5a295a574a274a764527392537632a79164815341327042506397a194527391738173617350739753945376325471537143717031) = box27919_8_gram48_run0 :=
  box27919_8_gram48_run0_eq

def box27919_8_gram48 : Tree 12 := .close 27 0x92a5a295a574a274a764527392537632a79164815341327042506397a194527391738173617350739753945376325471537143717031
private theorem box27919_8_gram48_checked : box27919_8_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram48_run (by decide +kernel)

def box27919_8_gram46 : Tree 12 := .split 29 0x6397763263b9b37596737632b78163b96387b37597537652b352b152b78196815341327061849873847352739173817321739753437170313270 1 7 (-85784143489685) box27919_8_gram47 box27919_8_gram48
private theorem box27919_8_gram46_checked : box27919_8_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram46_run box27919_8_gram46_left_eq box27919_8_gram46_right_eq box27919_8_gram47_checked box27919_8_gram48_checked

private def box27919_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram45_right.bind (run row27919Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27919_8_gram49_run0 : Option (Grid 12) := box27919_8_gram49_run0Rows.map Grid.ofRows
private theorem box27919_8_gram49_run0_eq : (box27919_8_gram45_right.bind (run row27919Orientation.signs 1 0x3270)) = box27919_8_gram49_run0 := by decide +kernel

private theorem box27919_8_gram49_run : box27919_8_gram45_right.bind (run row27919Orientation.signs 1 0x3270) = box27919_8_gram49_run0 :=
  box27919_8_gram49_run0_eq

private def box27919_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram49_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27919_8_gram49_left : Option (Grid 12) := box27919_8_gram49_leftRows.map Grid.ofRows
private theorem box27919_8_gram49_left_eq : splitChild? row27919Orientation.signs box27919_8_gram49_run0 0 0 1 7 (-85784143489685) false = box27919_8_gram49_left := by decide +kernel

private def box27919_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram49_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27919_8_gram49_right : Option (Grid 12) := box27919_8_gram49_rightRows.map Grid.ofRows
private theorem box27919_8_gram49_right_eq : splitChild? row27919Orientation.signs box27919_8_gram49_run0 0 0 1 7 (-85784143489685) true = box27919_8_gram49_right := by decide +kernel

private def box27919_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram49_left.bind (run row27919Orientation.signs 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031))).map Grid.toRows)
private def box27919_8_gram50_run0 : Option (Grid 12) := box27919_8_gram50_run0Rows.map Grid.ofRows
private theorem box27919_8_gram50_run0_eq : (box27919_8_gram49_left.bind (run row27919Orientation.signs 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031)) = box27919_8_gram50_run0 := by decide +kernel

private theorem box27919_8_gram50_run : box27919_8_gram49_left.bind (run row27919Orientation.signs 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031) = box27919_8_gram50_run0 :=
  box27919_8_gram50_run0_eq

def box27919_8_gram50 : Tree 12 := .close 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031
private theorem box27919_8_gram50_checked : box27919_8_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram50_run (by decide +kernel)

private def box27919_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram49_right.bind (run row27919Orientation.signs 16 0x732032a5a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_8_gram51_run0 : Option (Grid 12) := box27919_8_gram51_run0Rows.map Grid.ofRows
private theorem box27919_8_gram51_run0_eq : (box27919_8_gram49_right.bind (run row27919Orientation.signs 16 0x732032a5a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_8_gram51_run0 := by decide +kernel

private theorem box27919_8_gram51_run : box27919_8_gram49_right.bind (run row27919Orientation.signs 16 0x732032a5a395a5745273a79153413270a1949173975394535471537143717031) = box27919_8_gram51_run0 :=
  box27919_8_gram51_run0_eq

def box27919_8_gram51 : Tree 12 := .close 16 0x732032a5a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_8_gram51_checked : box27919_8_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram51_run (by decide +kernel)

def box27919_8_gram49 : Tree 12 := .split 1 0x3270 1 7 (-85784143489685) box27919_8_gram50 box27919_8_gram51
private theorem box27919_8_gram49_checked : box27919_8_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram49_run box27919_8_gram49_left_eq box27919_8_gram49_right_eq box27919_8_gram50_checked box27919_8_gram51_checked

def box27919_8_gram45 : Tree 12 := .split 7 0x6152945053415471437150717031 3 7 (33786145142018) box27919_8_gram46 box27919_8_gram49
private theorem box27919_8_gram45_checked : box27919_8_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram45_run box27919_8_gram45_left_eq box27919_8_gram45_right_eq box27919_8_gram46_checked box27919_8_gram49_checked

private def box27919_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram44_right.bind (run row27919Orientation.signs 4 0x5341a57454714371))).map Grid.toRows)
private def box27919_8_gram52_run0 : Option (Grid 12) := box27919_8_gram52_run0Rows.map Grid.ofRows
private theorem box27919_8_gram52_run0_eq : (box27919_8_gram44_right.bind (run row27919Orientation.signs 4 0x5341a57454714371)) = box27919_8_gram52_run0 := by decide +kernel

private theorem box27919_8_gram52_run : box27919_8_gram44_right.bind (run row27919Orientation.signs 4 0x5341a57454714371) = box27919_8_gram52_run0 :=
  box27919_8_gram52_run0_eq

private def box27919_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram52_run0 0 0 3 7 (33786145142018) false).map Grid.toRows)
private def box27919_8_gram52_left : Option (Grid 12) := box27919_8_gram52_leftRows.map Grid.ofRows
private theorem box27919_8_gram52_left_eq : splitChild? row27919Orientation.signs box27919_8_gram52_run0 0 0 3 7 (33786145142018) false = box27919_8_gram52_left := by decide +kernel

private def box27919_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram52_run0 0 0 3 7 (33786145142018) true).map Grid.toRows)
private def box27919_8_gram52_right : Option (Grid 12) := box27919_8_gram52_rightRows.map Grid.ofRows
private theorem box27919_8_gram52_right_eq : splitChild? row27919Orientation.signs box27919_8_gram52_run0 0 0 3 7 (33786145142018) true = box27919_8_gram52_right := by decide +kernel

private def box27919_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram52_left.bind (run row27919Orientation.signs 32 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b1527632325063b96387b785b37585738273527321739753b352b7819681768185718471534150414031327061b86184987385739173817380735073975343717031))).map Grid.toRows)
private def box27919_8_gram53_run0 : Option (Grid 12) := box27919_8_gram53_run0Rows.map Grid.ofRows
private theorem box27919_8_gram53_run0_eq : (box27919_8_gram52_left.bind (run row27919Orientation.signs 32 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b1527632325063b96387b785b37585738273527321739753b352b7819681768185718471534150414031327061b86184987385739173817380735073975343717031)) = box27919_8_gram53_run0 := by decide +kernel

private def box27919_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram53_run0.bind (run row27919Orientation.signs 23 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b152))).map Grid.toRows)
private def box27919_8_gram53_run32 : Option (Grid 12) := box27919_8_gram53_run32Rows.map Grid.ofRows
private theorem box27919_8_gram53_run32_eq : (box27919_8_gram53_run0.bind (run row27919Orientation.signs 23 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b152)) = box27919_8_gram53_run32 := by decide +kernel

private theorem box27919_8_gram53_run : box27919_8_gram52_left.bind (run row27919Orientation.signs 55 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b1527632325063b96387b785b37585738273527321739753b352b7819681768185718471534150414031327061b86184987385739173817380735073975343717031) = box27919_8_gram53_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b1527632325063b96387b785b37585738273527321739753b352b7819681768185718471534150414031327061b86184987385739173817380735073975343717031 box27919_8_gram53_run0_eq (box27919_8_gram53_run32_eq)

private def box27919_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram53_run32 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram53_left : Option (Grid 12) := box27919_8_gram53_leftRows.map Grid.ofRows
private theorem box27919_8_gram53_left_eq : splitChild? row27919Orientation.signs box27919_8_gram53_run32 0 0 1 7 (-74229032745759) false = box27919_8_gram53_left := by decide +kernel

private def box27919_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram53_run32 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram53_right : Option (Grid 12) := box27919_8_gram53_rightRows.map Grid.ofRows
private theorem box27919_8_gram53_right_eq : splitChild? row27919Orientation.signs box27919_8_gram53_run32 0 0 1 7 (-74229032745759) true = box27919_8_gram53_right := by decide +kernel

private def box27919_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram53_left.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a79321739753a592a3527632a79164815341a5903270639792a6a076a574967352739173617360735073975392539053a143a062a3525471537143717031))).map Grid.toRows)
private def box27919_8_gram54_run0 : Option (Grid 12) := box27919_8_gram54_run0Rows.map Grid.ofRows
private theorem box27919_8_gram54_run0_eq : (box27919_8_gram53_left.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a79321739753a592a3527632a79164815341a5903270639792a6a076a574967352739173617360735073975392539053a143a062a3525471537143717031)) = box27919_8_gram54_run0 := by decide +kernel

private def box27919_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram54_run0.bind (run row27919Orientation.signs 4 0x312032a5a395a574))).map Grid.toRows)
private def box27919_8_gram54_run32 : Option (Grid 12) := box27919_8_gram54_run32Rows.map Grid.ofRows
private theorem box27919_8_gram54_run32_eq : (box27919_8_gram54_run0.bind (run row27919Orientation.signs 4 0x312032a5a395a574)) = box27919_8_gram54_run32 := by decide +kernel

private theorem box27919_8_gram54_run : box27919_8_gram53_left.bind (run row27919Orientation.signs 36 0x312032a5a395a574a764a79321739753a592a3527632a79164815341a5903270639792a6a076a574967352739173617360735073975392539053a143a062a3525471537143717031) = box27919_8_gram54_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x312032a5a395a574a764a79321739753a592a3527632a79164815341a5903270639792a6a076a574967352739173617360735073975392539053a143a062a3525471537143717031 box27919_8_gram54_run0_eq (box27919_8_gram54_run32_eq)

def box27919_8_gram54 : Tree 12 := .close 36 0x312032a5a395a574a764a79321739753a592a3527632a79164815341a5903270639792a6a076a574967352739173617360735073975392539053a143a062a3525471537143717031
private theorem box27919_8_gram54_checked : box27919_8_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram54_run (by decide +kernel)

private def box27919_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram53_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a793527321739753a592a3527632a79164815341a5903270639792a6a076a57496735273917361735073975392539053a143a062a3525471537143717031))).map Grid.toRows)
private def box27919_8_gram55_run0 : Option (Grid 12) := box27919_8_gram55_run0Rows.map Grid.ofRows
private theorem box27919_8_gram55_run0_eq : (box27919_8_gram53_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a793527321739753a592a3527632a79164815341a5903270639792a6a076a57496735273917361735073975392539053a143a062a3525471537143717031)) = box27919_8_gram55_run0 := by decide +kernel

private def box27919_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram55_run0.bind (run row27919Orientation.signs 4 0x312032a5a395a574))).map Grid.toRows)
private def box27919_8_gram55_run32 : Option (Grid 12) := box27919_8_gram55_run32Rows.map Grid.ofRows
private theorem box27919_8_gram55_run32_eq : (box27919_8_gram55_run0.bind (run row27919Orientation.signs 4 0x312032a5a395a574)) = box27919_8_gram55_run32 := by decide +kernel

private theorem box27919_8_gram55_run : box27919_8_gram53_right.bind (run row27919Orientation.signs 36 0x312032a5a395a574a764a793527321739753a592a3527632a79164815341a5903270639792a6a076a57496735273917361735073975392539053a143a062a3525471537143717031) = box27919_8_gram55_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x312032a5a395a574a764a793527321739753a592a3527632a79164815341a5903270639792a6a076a57496735273917361735073975392539053a143a062a3525471537143717031 box27919_8_gram55_run0_eq (box27919_8_gram55_run32_eq)

def box27919_8_gram55 : Tree 12 := .close 36 0x312032a5a395a574a764a793527321739753a592a3527632a79164815341a5903270639792a6a076a57496735273917361735073975392539053a143a062a3525471537143717031
private theorem box27919_8_gram55_checked : box27919_8_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram55_run (by decide +kernel)

def box27919_8_gram53 : Tree 12 := .split 55 0xa276a562763263976573607360b2763263976387b287b08476326397b4757632b781325063b996735273b352b1527632325063b96387b785b37585738273527321739753b352b7819681768185718471534150414031327061b86184987385739173817380735073975343717031 1 7 (-74229032745759) box27919_8_gram54 box27919_8_gram55
private theorem box27919_8_gram53_checked : box27919_8_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram53_run box27919_8_gram53_left_eq box27919_8_gram53_right_eq box27919_8_gram54_checked box27919_8_gram55_checked

private theorem box27919_8_gram56_run : box27919_8_gram52_right.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram52_right :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram52_right

private def box27919_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram52_right 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram56_left : Option (Grid 12) := box27919_8_gram56_leftRows.map Grid.ofRows
private theorem box27919_8_gram56_left_eq : splitChild? row27919Orientation.signs box27919_8_gram52_right 0 0 1 7 (-74229032745759) false = box27919_8_gram56_left := by decide +kernel

private def box27919_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram52_right 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram56_right : Option (Grid 12) := box27919_8_gram56_rightRows.map Grid.ofRows
private theorem box27919_8_gram56_right_eq : splitChild? row27919Orientation.signs box27919_8_gram52_right 0 0 1 7 (-74229032745759) true = box27919_8_gram56_right := by decide +kernel

private def box27919_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram56_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a593a352a574a79152739173975353413270a143547143717031))).map Grid.toRows)
private def box27919_8_gram57_run0 : Option (Grid 12) := box27919_8_gram57_run0Rows.map Grid.ofRows
private theorem box27919_8_gram57_run0_eq : (box27919_8_gram56_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a593a352a574a79152739173975353413270a143547143717031)) = box27919_8_gram57_run0 := by decide +kernel

private theorem box27919_8_gram57_run : box27919_8_gram56_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a593a352a574a79152739173975353413270a143547143717031) = box27919_8_gram57_run0 :=
  box27919_8_gram57_run0_eq

def box27919_8_gram57 : Tree 12 := .close 17 0x32a5a395a574a793a593a352a574a79152739173975353413270a143547143717031
private theorem box27919_8_gram57_checked : box27919_8_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram57_run (by decide +kernel)

private def box27919_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram56_right.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031))).map Grid.toRows)
private def box27919_8_gram58_run0 : Option (Grid 12) := box27919_8_gram58_run0Rows.map Grid.ofRows
private theorem box27919_8_gram58_run0_eq : (box27919_8_gram56_right.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031)) = box27919_8_gram58_run0 := by decide +kernel

private theorem box27919_8_gram58_run : box27919_8_gram56_right.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031) = box27919_8_gram58_run0 :=
  box27919_8_gram58_run0_eq

def box27919_8_gram58 : Tree 12 := .close 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031
private theorem box27919_8_gram58_checked : box27919_8_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram58_run (by decide +kernel)

def box27919_8_gram56 : Tree 12 := .split 0 0x0 1 7 (-74229032745759) box27919_8_gram57 box27919_8_gram58
private theorem box27919_8_gram56_checked : box27919_8_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram56_run box27919_8_gram56_left_eq box27919_8_gram56_right_eq box27919_8_gram57_checked box27919_8_gram58_checked

def box27919_8_gram52 : Tree 12 := .split 4 0x5341a57454714371 3 7 (33786145142018) box27919_8_gram53 box27919_8_gram56
private theorem box27919_8_gram52_checked : box27919_8_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram52_run box27919_8_gram52_left_eq box27919_8_gram52_right_eq box27919_8_gram53_checked box27919_8_gram56_checked

def box27919_8_gram44 : Tree 12 := .split 0 0x0 1 7 (-80006588117722) box27919_8_gram45 box27919_8_gram52
private theorem box27919_8_gram44_checked : box27919_8_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram44_run box27919_8_gram44_left_eq box27919_8_gram44_right_eq box27919_8_gram45_checked box27919_8_gram52_checked

private def box27919_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram43_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_8_gram59_run0 : Option (Grid 12) := box27919_8_gram59_run0Rows.map Grid.ofRows
private theorem box27919_8_gram59_run0_eq : (box27919_8_gram43_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_8_gram59_run0 := by decide +kernel

private theorem box27919_8_gram59_run : box27919_8_gram43_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_8_gram59_run0 :=
  box27919_8_gram59_run0_eq

private def box27919_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram59_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27919_8_gram59_left : Option (Grid 12) := box27919_8_gram59_leftRows.map Grid.ofRows
private theorem box27919_8_gram59_left_eq : splitChild? row27919Orientation.signs box27919_8_gram59_run0 0 0 1 7 (-80006588117722) false = box27919_8_gram59_left := by decide +kernel

private def box27919_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram59_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27919_8_gram59_right : Option (Grid 12) := box27919_8_gram59_rightRows.map Grid.ofRows
private theorem box27919_8_gram59_right_eq : splitChild? row27919Orientation.signs box27919_8_gram59_run0 0 0 1 7 (-80006588117722) true = box27919_8_gram59_right := by decide +kernel

private def box27919_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram59_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_8_gram60_run0 : Option (Grid 12) := box27919_8_gram60_run0Rows.map Grid.ofRows
private theorem box27919_8_gram60_run0_eq : (box27919_8_gram59_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_8_gram60_run0 := by decide +kernel

private theorem box27919_8_gram60_run : box27919_8_gram59_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_8_gram60_run0 :=
  box27919_8_gram60_run0_eq

private def box27919_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram60_run0 0 0 3 7 (56896366629870) false).map Grid.toRows)
private def box27919_8_gram60_left : Option (Grid 12) := box27919_8_gram60_leftRows.map Grid.ofRows
private theorem box27919_8_gram60_left_eq : splitChild? row27919Orientation.signs box27919_8_gram60_run0 0 0 3 7 (56896366629870) false = box27919_8_gram60_left := by decide +kernel

private def box27919_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram60_run0 0 0 3 7 (56896366629870) true).map Grid.toRows)
private def box27919_8_gram60_right : Option (Grid 12) := box27919_8_gram60_rightRows.map Grid.ofRows
private theorem box27919_8_gram60_right_eq : splitChild? row27919Orientation.signs box27919_8_gram60_run0 0 0 3 7 (56896366629870) true = box27919_8_gram60_right := by decide +kernel

private def box27919_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram60_left.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_8_gram61_run0 : Option (Grid 12) := box27919_8_gram61_run0Rows.map Grid.ofRows
private theorem box27919_8_gram61_run0_eq : (box27919_8_gram60_left.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_8_gram61_run0 := by decide +kernel

private theorem box27919_8_gram61_run : box27919_8_gram60_left.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_8_gram61_run0 :=
  box27919_8_gram61_run0_eq

private def box27919_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram61_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27919_8_gram61_left : Option (Grid 12) := box27919_8_gram61_leftRows.map Grid.ofRows
private theorem box27919_8_gram61_left_eq : splitChild? row27919Orientation.signs box27919_8_gram61_run0 0 0 1 7 (-85784143489685) false = box27919_8_gram61_left := by decide +kernel

private def box27919_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram61_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27919_8_gram61_right : Option (Grid 12) := box27919_8_gram61_rightRows.map Grid.ofRows
private theorem box27919_8_gram61_right_eq : splitChild? row27919Orientation.signs box27919_8_gram61_run0 0 0 1 7 (-85784143489685) true = box27919_8_gram61_right := by decide +kernel

private def box27919_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram61_left.bind (run row27919Orientation.signs 22 0x95a2a532a231a321213032a5a395a574a17452739253a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_8_gram62_run0 : Option (Grid 12) := box27919_8_gram62_run0Rows.map Grid.ofRows
private theorem box27919_8_gram62_run0_eq : (box27919_8_gram61_left.bind (run row27919Orientation.signs 22 0x95a2a532a231a321213032a5a395a574a17452739253a79153413270a1949173975394535471537143717031)) = box27919_8_gram62_run0 := by decide +kernel

private theorem box27919_8_gram62_run : box27919_8_gram61_left.bind (run row27919Orientation.signs 22 0x95a2a532a231a321213032a5a395a574a17452739253a79153413270a1949173975394535471537143717031) = box27919_8_gram62_run0 :=
  box27919_8_gram62_run0_eq

def box27919_8_gram62 : Tree 12 := .close 22 0x95a2a532a231a321213032a5a395a574a17452739253a79153413270a1949173975394535471537143717031
private theorem box27919_8_gram62_checked : box27919_8_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram62_run (by decide +kernel)

private def box27919_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram61_right.bind (run row27919Orientation.signs 16 0x52a3a593a253a543a352a395a5745273a7913270a19491739453547143717031))).map Grid.toRows)
private def box27919_8_gram63_run0 : Option (Grid 12) := box27919_8_gram63_run0Rows.map Grid.ofRows
private theorem box27919_8_gram63_run0_eq : (box27919_8_gram61_right.bind (run row27919Orientation.signs 16 0x52a3a593a253a543a352a395a5745273a7913270a19491739453547143717031)) = box27919_8_gram63_run0 := by decide +kernel

private theorem box27919_8_gram63_run : box27919_8_gram61_right.bind (run row27919Orientation.signs 16 0x52a3a593a253a543a352a395a5745273a7913270a19491739453547143717031) = box27919_8_gram63_run0 :=
  box27919_8_gram63_run0_eq

def box27919_8_gram63 : Tree 12 := .close 16 0x52a3a593a253a543a352a395a5745273a7913270a19491739453547143717031
private theorem box27919_8_gram63_checked : box27919_8_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram63_run (by decide +kernel)

def box27919_8_gram61 : Tree 12 := .split 3 0x975353414371 1 7 (-85784143489685) box27919_8_gram62 box27919_8_gram63
private theorem box27919_8_gram61_checked : box27919_8_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram61_run box27919_8_gram61_left_eq box27919_8_gram61_right_eq box27919_8_gram62_checked box27919_8_gram63_checked

private def box27919_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram60_right.bind (run row27919Orientation.signs 5 0x97535341327043717031))).map Grid.toRows)
private def box27919_8_gram64_run0 : Option (Grid 12) := box27919_8_gram64_run0Rows.map Grid.ofRows
private theorem box27919_8_gram64_run0_eq : (box27919_8_gram60_right.bind (run row27919Orientation.signs 5 0x97535341327043717031)) = box27919_8_gram64_run0 := by decide +kernel

private theorem box27919_8_gram64_run : box27919_8_gram60_right.bind (run row27919Orientation.signs 5 0x97535341327043717031) = box27919_8_gram64_run0 :=
  box27919_8_gram64_run0_eq

private def box27919_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram64_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27919_8_gram64_left : Option (Grid 12) := box27919_8_gram64_leftRows.map Grid.ofRows
private theorem box27919_8_gram64_left_eq : splitChild? row27919Orientation.signs box27919_8_gram64_run0 0 0 1 7 (-85784143489685) false = box27919_8_gram64_left := by decide +kernel

private def box27919_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram64_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27919_8_gram64_right : Option (Grid 12) := box27919_8_gram64_rightRows.map Grid.ofRows
private theorem box27919_8_gram64_right_eq : splitChild? row27919Orientation.signs box27919_8_gram64_run0 0 0 1 7 (-85784143489685) true = box27919_8_gram64_right := by decide +kernel

private def box27919_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram64_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a7915341423140313270a194917321739753945354715371437132717031))).map Grid.toRows)
private def box27919_8_gram65_run0 : Option (Grid 12) := box27919_8_gram65_run0Rows.map Grid.ofRows
private theorem box27919_8_gram65_run0_eq : (box27919_8_gram64_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a7915341423140313270a194917321739753945354715371437132717031)) = box27919_8_gram65_run0 := by decide +kernel

private theorem box27919_8_gram65_run : box27919_8_gram64_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a7915341423140313270a194917321739753945354715371437132717031) = box27919_8_gram65_run0 :=
  box27919_8_gram65_run0_eq

def box27919_8_gram65 : Tree 12 := .close 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a7915341423140313270a194917321739753945354715371437132717031
private theorem box27919_8_gram65_checked : box27919_8_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram65_run (by decide +kernel)

private def box27919_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram64_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a793a593a253a352a57452739753a79153413270a19491739453547143717031))).map Grid.toRows)
private def box27919_8_gram66_run0 : Option (Grid 12) := box27919_8_gram66_run0Rows.map Grid.ofRows
private theorem box27919_8_gram66_run0_eq : (box27919_8_gram64_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a793a593a253a352a57452739753a79153413270a19491739453547143717031)) = box27919_8_gram66_run0 := by decide +kernel

private theorem box27919_8_gram66_run : box27919_8_gram64_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a793a593a253a352a57452739753a79153413270a19491739453547143717031) = box27919_8_gram66_run0 :=
  box27919_8_gram66_run0_eq

def box27919_8_gram66 : Tree 12 := .close 20 0x732032a5a395a574a793a593a253a352a57452739753a79153413270a19491739453547143717031
private theorem box27919_8_gram66_checked : box27919_8_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram66_run (by decide +kernel)

def box27919_8_gram64 : Tree 12 := .split 5 0x97535341327043717031 1 7 (-85784143489685) box27919_8_gram65 box27919_8_gram66
private theorem box27919_8_gram64_checked : box27919_8_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram64_run box27919_8_gram64_left_eq box27919_8_gram64_right_eq box27919_8_gram65_checked box27919_8_gram66_checked

def box27919_8_gram60 : Tree 12 := .split 1 0x5471 3 7 (56896366629870) box27919_8_gram61 box27919_8_gram64
private theorem box27919_8_gram60_checked : box27919_8_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram60_run box27919_8_gram60_left_eq box27919_8_gram60_right_eq box27919_8_gram61_checked box27919_8_gram64_checked

private theorem box27919_8_gram67_run : box27919_8_gram59_right.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram59_right :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram59_right

private def box27919_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram59_right 0 0 3 7 (56896366629870) false).map Grid.toRows)
private def box27919_8_gram67_left : Option (Grid 12) := box27919_8_gram67_leftRows.map Grid.ofRows
private theorem box27919_8_gram67_left_eq : splitChild? row27919Orientation.signs box27919_8_gram59_right 0 0 3 7 (56896366629870) false = box27919_8_gram67_left := by decide +kernel

private def box27919_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram59_right 0 0 3 7 (56896366629870) true).map Grid.toRows)
private def box27919_8_gram67_right : Option (Grid 12) := box27919_8_gram67_rightRows.map Grid.ofRows
private theorem box27919_8_gram67_right_eq : splitChild? row27919Orientation.signs box27919_8_gram59_right 0 0 3 7 (56896366629870) true = box27919_8_gram67_right := by decide +kernel

private def box27919_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram67_left.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_8_gram68_run0 : Option (Grid 12) := box27919_8_gram68_run0Rows.map Grid.ofRows
private theorem box27919_8_gram68_run0_eq : (box27919_8_gram67_left.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_8_gram68_run0 := by decide +kernel

private theorem box27919_8_gram68_run : box27919_8_gram67_left.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_8_gram68_run0 :=
  box27919_8_gram68_run0_eq

private def box27919_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram68_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram68_left : Option (Grid 12) := box27919_8_gram68_leftRows.map Grid.ofRows
private theorem box27919_8_gram68_left_eq : splitChild? row27919Orientation.signs box27919_8_gram68_run0 0 0 1 7 (-74229032745759) false = box27919_8_gram68_left := by decide +kernel

private def box27919_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram68_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram68_right : Option (Grid 12) := box27919_8_gram68_rightRows.map Grid.ofRows
private theorem box27919_8_gram68_right_eq : splitChild? row27919Orientation.signs box27919_8_gram68_run0 0 0 1 7 (-74229032745759) true = box27919_8_gram68_right := by decide +kernel

private def box27919_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram68_left.bind (run row27919Orientation.signs 19 0x32a5a395a574a793a593a253a352a574a791a194527391739753945353413270547143717031))).map Grid.toRows)
private def box27919_8_gram69_run0 : Option (Grid 12) := box27919_8_gram69_run0Rows.map Grid.ofRows
private theorem box27919_8_gram69_run0_eq : (box27919_8_gram68_left.bind (run row27919Orientation.signs 19 0x32a5a395a574a793a593a253a352a574a791a194527391739753945353413270547143717031)) = box27919_8_gram69_run0 := by decide +kernel

private theorem box27919_8_gram69_run : box27919_8_gram68_left.bind (run row27919Orientation.signs 19 0x32a5a395a574a793a593a253a352a574a791a194527391739753945353413270547143717031) = box27919_8_gram69_run0 :=
  box27919_8_gram69_run0_eq

def box27919_8_gram69 : Tree 12 := .close 19 0x32a5a395a574a793a593a253a352a574a791a194527391739753945353413270547143717031
private theorem box27919_8_gram69_checked : box27919_8_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram69_run (by decide +kernel)

private def box27919_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram68_right.bind (run row27919Orientation.signs 30 0x327552a432a4a574a274a754a354a793a593a352a231423132a5a395a574a174a793a352a574527321739753a791534132709173a143547143717031))).map Grid.toRows)
private def box27919_8_gram70_run0 : Option (Grid 12) := box27919_8_gram70_run0Rows.map Grid.ofRows
private theorem box27919_8_gram70_run0_eq : (box27919_8_gram68_right.bind (run row27919Orientation.signs 30 0x327552a432a4a574a274a754a354a793a593a352a231423132a5a395a574a174a793a352a574527321739753a791534132709173a143547143717031)) = box27919_8_gram70_run0 := by decide +kernel

private theorem box27919_8_gram70_run : box27919_8_gram68_right.bind (run row27919Orientation.signs 30 0x327552a432a4a574a274a754a354a793a593a352a231423132a5a395a574a174a793a352a574527321739753a791534132709173a143547143717031) = box27919_8_gram70_run0 :=
  box27919_8_gram70_run0_eq

def box27919_8_gram70 : Tree 12 := .close 30 0x327552a432a4a574a274a754a354a793a593a352a231423132a5a395a574a174a793a352a574527321739753a791534132709173a143547143717031
private theorem box27919_8_gram70_checked : box27919_8_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram70_run (by decide +kernel)

def box27919_8_gram68 : Tree 12 := .split 3 0x975353414371 1 7 (-74229032745759) box27919_8_gram69 box27919_8_gram70
private theorem box27919_8_gram68_checked : box27919_8_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram68_run box27919_8_gram68_left_eq box27919_8_gram68_right_eq box27919_8_gram69_checked box27919_8_gram70_checked

private def box27919_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram67_right.bind (run row27919Orientation.signs 6 0x987191739753534181734371))).map Grid.toRows)
private def box27919_8_gram71_run0 : Option (Grid 12) := box27919_8_gram71_run0Rows.map Grid.ofRows
private theorem box27919_8_gram71_run0_eq : (box27919_8_gram67_right.bind (run row27919Orientation.signs 6 0x987191739753534181734371)) = box27919_8_gram71_run0 := by decide +kernel

private theorem box27919_8_gram71_run : box27919_8_gram67_right.bind (run row27919Orientation.signs 6 0x987191739753534181734371) = box27919_8_gram71_run0 :=
  box27919_8_gram71_run0_eq

private def box27919_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram71_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram71_left : Option (Grid 12) := box27919_8_gram71_leftRows.map Grid.ofRows
private theorem box27919_8_gram71_left_eq : splitChild? row27919Orientation.signs box27919_8_gram71_run0 0 0 1 7 (-74229032745759) false = box27919_8_gram71_left := by decide +kernel

private def box27919_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram71_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram71_right : Option (Grid 12) := box27919_8_gram71_rightRows.map Grid.ofRows
private theorem box27919_8_gram71_right_eq : splitChild? row27919Orientation.signs box27919_8_gram71_run0 0 0 1 7 (-74229032745759) true = box27919_8_gram71_right := by decide +kernel

private def box27919_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram71_left.bind (run row27919Orientation.signs 6 0x618484715341547143717031))).map Grid.toRows)
private def box27919_8_gram72_run0 : Option (Grid 12) := box27919_8_gram72_run0Rows.map Grid.ofRows
private theorem box27919_8_gram72_run0_eq : (box27919_8_gram71_left.bind (run row27919Orientation.signs 6 0x618484715341547143717031)) = box27919_8_gram72_run0 := by decide +kernel

private theorem box27919_8_gram72_run : box27919_8_gram71_left.bind (run row27919Orientation.signs 6 0x618484715341547143717031) = box27919_8_gram72_run0 :=
  box27919_8_gram72_run0_eq

private def box27919_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram72_run0 0 0 3 7 (62673922001833) false).map Grid.toRows)
private def box27919_8_gram72_left : Option (Grid 12) := box27919_8_gram72_leftRows.map Grid.ofRows
private theorem box27919_8_gram72_left_eq : splitChild? row27919Orientation.signs box27919_8_gram72_run0 0 0 3 7 (62673922001833) false = box27919_8_gram72_left := by decide +kernel

private def box27919_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram72_run0 0 0 3 7 (62673922001833) true).map Grid.toRows)
private def box27919_8_gram72_right : Option (Grid 12) := box27919_8_gram72_rightRows.map Grid.ofRows
private theorem box27919_8_gram72_right_eq : splitChild? row27919Orientation.signs box27919_8_gram72_run0 0 0 3 7 (62673922001833) true = box27919_8_gram72_right := by decide +kernel

private def box27919_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram72_left.bind (run row27919Orientation.signs 26 0xa592a53252a992a632a5a395a295a574a2749253a79196814231327061b8a1949873527391738173217397539453437170313270))).map Grid.toRows)
private def box27919_8_gram73_run0 : Option (Grid 12) := box27919_8_gram73_run0Rows.map Grid.ofRows
private theorem box27919_8_gram73_run0_eq : (box27919_8_gram72_left.bind (run row27919Orientation.signs 26 0xa592a53252a992a632a5a395a295a574a2749253a79196814231327061b8a1949873527391738173217397539453437170313270)) = box27919_8_gram73_run0 := by decide +kernel

private theorem box27919_8_gram73_run : box27919_8_gram72_left.bind (run row27919Orientation.signs 26 0xa592a53252a992a632a5a395a295a574a2749253a79196814231327061b8a1949873527391738173217397539453437170313270) = box27919_8_gram73_run0 :=
  box27919_8_gram73_run0_eq

def box27919_8_gram73 : Tree 12 := .close 26 0xa592a53252a992a632a5a395a295a574a2749253a79196814231327061b8a1949873527391738173217397539453437170313270
private theorem box27919_8_gram73_checked : box27919_8_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram73_run (by decide +kernel)

private def box27919_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram72_right.bind (run row27919Orientation.signs 18 0x52a3a5935273a253a543a352a395a574a79153413270a194917397539453537143717031))).map Grid.toRows)
private def box27919_8_gram74_run0 : Option (Grid 12) := box27919_8_gram74_run0Rows.map Grid.ofRows
private theorem box27919_8_gram74_run0_eq : (box27919_8_gram72_right.bind (run row27919Orientation.signs 18 0x52a3a5935273a253a543a352a395a574a79153413270a194917397539453537143717031)) = box27919_8_gram74_run0 := by decide +kernel

private theorem box27919_8_gram74_run : box27919_8_gram72_right.bind (run row27919Orientation.signs 18 0x52a3a5935273a253a543a352a395a574a79153413270a194917397539453537143717031) = box27919_8_gram74_run0 :=
  box27919_8_gram74_run0_eq

def box27919_8_gram74 : Tree 12 := .close 18 0x52a3a5935273a253a543a352a395a574a79153413270a194917397539453537143717031
private theorem box27919_8_gram74_checked : box27919_8_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram74_run (by decide +kernel)

def box27919_8_gram72 : Tree 12 := .split 6 0x618484715341547143717031 3 7 (62673922001833) box27919_8_gram73 box27919_8_gram74
private theorem box27919_8_gram72_checked : box27919_8_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram72_run box27919_8_gram72_left_eq box27919_8_gram72_right_eq box27919_8_gram73_checked box27919_8_gram74_checked

private def box27919_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram71_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_8_gram75_run0 : Option (Grid 12) := box27919_8_gram75_run0Rows.map Grid.ofRows
private theorem box27919_8_gram75_run0_eq : (box27919_8_gram71_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_8_gram75_run0 := by decide +kernel

private theorem box27919_8_gram75_run : box27919_8_gram71_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_8_gram75_run0 :=
  box27919_8_gram75_run0_eq

private def box27919_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram75_run0 0 0 3 7 (62673922001833) false).map Grid.toRows)
private def box27919_8_gram75_left : Option (Grid 12) := box27919_8_gram75_leftRows.map Grid.ofRows
private theorem box27919_8_gram75_left_eq : splitChild? row27919Orientation.signs box27919_8_gram75_run0 0 0 3 7 (62673922001833) false = box27919_8_gram75_left := by decide +kernel

private def box27919_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram75_run0 0 0 3 7 (62673922001833) true).map Grid.toRows)
private def box27919_8_gram75_right : Option (Grid 12) := box27919_8_gram75_rightRows.map Grid.ofRows
private theorem box27919_8_gram75_right_eq : splitChild? row27919Orientation.signs box27919_8_gram75_run0 0 0 3 7 (62673922001833) true = box27919_8_gram75_right := by decide +kernel

private def box27919_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram75_left.bind (run row27919Orientation.signs 15 0xa5323271213032a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_8_gram76_run0 : Option (Grid 12) := box27919_8_gram76_run0Rows.map Grid.ofRows
private theorem box27919_8_gram76_run0_eq : (box27919_8_gram75_left.bind (run row27919Orientation.signs 15 0xa5323271213032a5a395a5745273a7913270a19491739753945343717031)) = box27919_8_gram76_run0 := by decide +kernel

private theorem box27919_8_gram76_run : box27919_8_gram75_left.bind (run row27919Orientation.signs 15 0xa5323271213032a5a395a5745273a7913270a19491739753945343717031) = box27919_8_gram76_run0 :=
  box27919_8_gram76_run0_eq

def box27919_8_gram76 : Tree 12 := .close 15 0xa5323271213032a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_8_gram76_checked : box27919_8_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram75_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram76_run (by decide +kernel)

private def box27919_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram75_right.bind (run row27919Orientation.signs 16 0x52a3a5935273a253a543a352a395a574a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_8_gram77_run0 : Option (Grid 12) := box27919_8_gram77_run0Rows.map Grid.ofRows
private theorem box27919_8_gram77_run0_eq : (box27919_8_gram75_right.bind (run row27919Orientation.signs 16 0x52a3a5935273a253a543a352a395a574a7913270a19491739753945343717031)) = box27919_8_gram77_run0 := by decide +kernel

private theorem box27919_8_gram77_run : box27919_8_gram75_right.bind (run row27919Orientation.signs 16 0x52a3a5935273a253a543a352a395a574a7913270a19491739753945343717031) = box27919_8_gram77_run0 :=
  box27919_8_gram77_run0_eq

def box27919_8_gram77 : Tree 12 := .close 16 0x52a3a5935273a253a543a352a395a574a7913270a19491739753945343717031
private theorem box27919_8_gram77_checked : box27919_8_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram77_run (by decide +kernel)

def box27919_8_gram75 : Tree 12 := .split 3 0x534154714371 3 7 (62673922001833) box27919_8_gram76 box27919_8_gram77
private theorem box27919_8_gram75_checked : box27919_8_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram75_run box27919_8_gram75_left_eq box27919_8_gram75_right_eq box27919_8_gram76_checked box27919_8_gram77_checked

def box27919_8_gram71 : Tree 12 := .split 6 0x987191739753534181734371 1 7 (-74229032745759) box27919_8_gram72 box27919_8_gram75
private theorem box27919_8_gram71_checked : box27919_8_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram71_run box27919_8_gram71_left_eq box27919_8_gram71_right_eq box27919_8_gram72_checked box27919_8_gram75_checked

def box27919_8_gram67 : Tree 12 := .split 0 0x0 3 7 (56896366629870) box27919_8_gram68 box27919_8_gram71
private theorem box27919_8_gram67_checked : box27919_8_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram67_run box27919_8_gram67_left_eq box27919_8_gram67_right_eq box27919_8_gram68_checked box27919_8_gram71_checked

def box27919_8_gram59 : Tree 12 := .split 2 0x94759753 1 7 (-80006588117722) box27919_8_gram60 box27919_8_gram67
private theorem box27919_8_gram59_checked : box27919_8_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram59_run box27919_8_gram59_left_eq box27919_8_gram59_right_eq box27919_8_gram60_checked box27919_8_gram67_checked

def box27919_8_gram43 : Tree 12 := .split 2 0x43755471 3 7 (45341255885944) box27919_8_gram44 box27919_8_gram59
theorem box27919_8_gram43_checked : box27919_8_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram43_run box27919_8_gram43_left_eq box27919_8_gram43_right_eq box27919_8_gram44_checked box27919_8_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
