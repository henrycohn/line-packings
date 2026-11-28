module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30243_3_start : Option (Grid 12) := box30243_3_startRows.map Grid.ofRows
private theorem box30243_3_start_eq : (some (angleStart row30243Pattern row30243Cuts (204896190859312, 205265626766245))) = box30243_3_start := by decide +kernel

private def box30243_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_start.bind (run row30243Orientation.signs 7 0x6582218582656153605343813180))).map Grid.toRows)
private def box30243_3_gram0_run0 : Option (Grid 12) := box30243_3_gram0_run0Rows.map Grid.ofRows
private theorem box30243_3_gram0_run0_eq : (box30243_3_start.bind (run row30243Orientation.signs 7 0x6582218582656153605343813180)) = box30243_3_gram0_run0 := by decide +kernel

private theorem box30243_3_gram0_run : box30243_3_start.bind (run row30243Orientation.signs 7 0x6582218582656153605343813180) = box30243_3_gram0_run0 :=
  box30243_3_gram0_run0_eq

private def box30243_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram0_run0 0 0 3 4 (51961886253140) false).map Grid.toRows)
private def box30243_3_gram0_left : Option (Grid 12) := box30243_3_gram0_leftRows.map Grid.ofRows
private theorem box30243_3_gram0_left_eq : splitChild? row30243Orientation.signs box30243_3_gram0_run0 0 0 3 4 (51961886253140) false = box30243_3_gram0_left := by decide +kernel

private def box30243_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram0_run0 0 0 3 4 (51961886253140) true).map Grid.toRows)
private def box30243_3_gram0_right : Option (Grid 12) := box30243_3_gram0_rightRows.map Grid.ofRows
private theorem box30243_3_gram0_right_eq : splitChild? row30243Orientation.signs box30243_3_gram0_run0 0 0 3 4 (51961886253140) true = box30243_3_gram0_right := by decide +kernel

private theorem box30243_3_gram1_run : box30243_3_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_3_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_3_gram0_left

private def box30243_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram0_left 0 0 3 4 (-24689984003412) false).map Grid.toRows)
private def box30243_3_gram1_left : Option (Grid 12) := box30243_3_gram1_leftRows.map Grid.ofRows
private theorem box30243_3_gram1_left_eq : splitChild? row30243Orientation.signs box30243_3_gram0_left 0 0 3 4 (-24689984003412) false = box30243_3_gram1_left := by decide +kernel

private def box30243_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram0_left 0 0 3 4 (-24689984003412) true).map Grid.toRows)
private def box30243_3_gram1_right : Option (Grid 12) := box30243_3_gram1_rightRows.map Grid.ofRows
private theorem box30243_3_gram1_right_eq : splitChild? row30243Orientation.signs box30243_3_gram0_left 0 0 3 4 (-24689984003412) true = box30243_3_gram1_right := by decide +kernel

private def box30243_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram1_left.bind (run row30243Orientation.signs 8 0x6481613061a8a1843184648354838453))).map Grid.toRows)
private def box30243_3_gram2_run0 : Option (Grid 12) := box30243_3_gram2_run0Rows.map Grid.ofRows
private theorem box30243_3_gram2_run0_eq : (box30243_3_gram1_left.bind (run row30243Orientation.signs 8 0x6481613061a8a1843184648354838453)) = box30243_3_gram2_run0 := by decide +kernel

private theorem box30243_3_gram2_run : box30243_3_gram1_left.bind (run row30243Orientation.signs 8 0x6481613061a8a1843184648354838453) = box30243_3_gram2_run0 :=
  box30243_3_gram2_run0_eq

private def box30243_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram2_run0 0 0 1 3 (58232522921950) false).map Grid.toRows)
private def box30243_3_gram2_left : Option (Grid 12) := box30243_3_gram2_leftRows.map Grid.ofRows
private theorem box30243_3_gram2_left_eq : splitChild? row30243Orientation.signs box30243_3_gram2_run0 0 0 1 3 (58232522921950) false = box30243_3_gram2_left := by decide +kernel

private def box30243_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram2_run0 0 0 1 3 (58232522921950) true).map Grid.toRows)
private def box30243_3_gram2_right : Option (Grid 12) := box30243_3_gram2_rightRows.map Grid.ofRows
private theorem box30243_3_gram2_right_eq : splitChild? row30243Orientation.signs box30243_3_gram2_run0 0 0 1 3 (58232522921950) true = box30243_3_gram2_right := by decide +kernel

private def box30243_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram2_left.bind (run row30243Orientation.signs 24 0x4381846143618631643164a861a86152a681648143818631653161a8218581758265a184718384538153715354316130))).map Grid.toRows)
private def box30243_3_gram3_run0 : Option (Grid 12) := box30243_3_gram3_run0Rows.map Grid.ofRows
private theorem box30243_3_gram3_run0_eq : (box30243_3_gram2_left.bind (run row30243Orientation.signs 24 0x4381846143618631643164a861a86152a681648143818631653161a8218581758265a184718384538153715354316130)) = box30243_3_gram3_run0 := by decide +kernel

private theorem box30243_3_gram3_run : box30243_3_gram2_left.bind (run row30243Orientation.signs 24 0x4381846143618631643164a861a86152a681648143818631653161a8218581758265a184718384538153715354316130) = box30243_3_gram3_run0 :=
  box30243_3_gram3_run0_eq

def box30243_3_gram3 : Tree 12 := .close 24 0x4381846143618631643164a861a86152a681648143818631653161a8218581758265a184718384538153715354316130
private theorem box30243_3_gram3_checked : box30243_3_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_3_gram3_run (by decide +kernel)

private def box30243_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram2_right.bind (run row30243Orientation.signs 7 0x86a46453a6814381653184316130))).map Grid.toRows)
private def box30243_3_gram4_run0 : Option (Grid 12) := box30243_3_gram4_run0Rows.map Grid.ofRows
private theorem box30243_3_gram4_run0_eq : (box30243_3_gram2_right.bind (run row30243Orientation.signs 7 0x86a46453a6814381653184316130)) = box30243_3_gram4_run0 := by decide +kernel

private theorem box30243_3_gram4_run : box30243_3_gram2_right.bind (run row30243Orientation.signs 7 0x86a46453a6814381653184316130) = box30243_3_gram4_run0 :=
  box30243_3_gram4_run0_eq

def box30243_3_gram4 : Tree 12 := .close 7 0x86a46453a6814381653184316130
private theorem box30243_3_gram4_checked : box30243_3_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram4_run (by decide +kernel)

def box30243_3_gram2 : Tree 12 := .split 8 0x6481613061a8a1843184648354838453 1 3 (58232522921950) box30243_3_gram3 box30243_3_gram4
private theorem box30243_3_gram2_checked : box30243_3_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram2_run box30243_3_gram2_left_eq box30243_3_gram2_right_eq box30243_3_gram3_checked box30243_3_gram4_checked

private theorem box30243_3_gram5_run : box30243_3_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_3_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_3_gram1_right

private def box30243_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram1_right 0 0 1 3 (78997056190891) false).map Grid.toRows)
private def box30243_3_gram5_left : Option (Grid 12) := box30243_3_gram5_leftRows.map Grid.ofRows
private theorem box30243_3_gram5_left_eq : splitChild? row30243Orientation.signs box30243_3_gram1_right 0 0 1 3 (78997056190891) false = box30243_3_gram5_left := by decide +kernel

private def box30243_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram1_right 0 0 1 3 (78997056190891) true).map Grid.toRows)
private def box30243_3_gram5_right : Option (Grid 12) := box30243_3_gram5_rightRows.map Grid.ofRows
private theorem box30243_3_gram5_right_eq : splitChild? row30243Orientation.signs box30243_3_gram1_right 0 0 1 3 (78997056190891) true = box30243_3_gram5_right := by decide +kernel

private def box30243_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_3_gram6_run0 : Option (Grid 12) := box30243_3_gram6_run0Rows.map Grid.ofRows
private theorem box30243_3_gram6_run0_eq : (box30243_3_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_3_gram6_run0 := by decide +kernel

private theorem box30243_3_gram6_run : box30243_3_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_3_gram6_run0 :=
  box30243_3_gram6_run0_eq

private def box30243_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram6_run0 0 0 3 4 (13635951124864) false).map Grid.toRows)
private def box30243_3_gram6_left : Option (Grid 12) := box30243_3_gram6_leftRows.map Grid.ofRows
private theorem box30243_3_gram6_left_eq : splitChild? row30243Orientation.signs box30243_3_gram6_run0 0 0 3 4 (13635951124864) false = box30243_3_gram6_left := by decide +kernel

private def box30243_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram6_run0 0 0 3 4 (13635951124864) true).map Grid.toRows)
private def box30243_3_gram6_right : Option (Grid 12) := box30243_3_gram6_rightRows.map Grid.ofRows
private theorem box30243_3_gram6_right_eq : splitChild? row30243Orientation.signs box30243_3_gram6_run0 0 0 3 4 (13635951124864) true = box30243_3_gram6_right := by decide +kernel

private def box30243_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram6_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_3_gram7_run0 : Option (Grid 12) := box30243_3_gram7_run0Rows.map Grid.ofRows
private theorem box30243_3_gram7_run0_eq : (box30243_3_gram6_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_3_gram7_run0 := by decide +kernel

private theorem box30243_3_gram7_run : box30243_3_gram6_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_3_gram7_run0 :=
  box30243_3_gram7_run0_eq

private def box30243_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram7_run0 0 0 1 3 (47912660673766) false).map Grid.toRows)
private def box30243_3_gram7_left : Option (Grid 12) := box30243_3_gram7_leftRows.map Grid.ofRows
private theorem box30243_3_gram7_left_eq : splitChild? row30243Orientation.signs box30243_3_gram7_run0 0 0 1 3 (47912660673766) false = box30243_3_gram7_left := by decide +kernel

private def box30243_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram7_run0 0 0 1 3 (47912660673766) true).map Grid.toRows)
private def box30243_3_gram7_right : Option (Grid 12) := box30243_3_gram7_rightRows.map Grid.ofRows
private theorem box30243_3_gram7_right_eq : splitChild? row30243Orientation.signs box30243_3_gram7_run0 0 0 1 3 (47912660673766) true = box30243_3_gram7_right := by decide +kernel

private def box30243_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram7_left.bind (run row30243Orientation.signs 32 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265a354a573406365436152a68160818631653164ba61a8a186a184a354a681325186318031217061a8b497a1868175a184a5748453745371535041543140316130))).map Grid.toRows)
private def box30243_3_gram8_run0 : Option (Grid 12) := box30243_3_gram8_run0Rows.map Grid.ofRows
private theorem box30243_3_gram8_run0_eq : (box30243_3_gram7_left.bind (run row30243Orientation.signs 32 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265a354a573406365436152a68160818631653164ba61a8a186a184a354a681325186318031217061a8b497a1868175a184a5748453745371535041543140316130)) = box30243_3_gram8_run0 := by decide +kernel

private def box30243_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram8_run0.bind (run row30243Orientation.signs 29 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265))).map Grid.toRows)
private def box30243_3_gram8_run32 : Option (Grid 12) := box30243_3_gram8_run32Rows.map Grid.ofRows
private theorem box30243_3_gram8_run32_eq : (box30243_3_gram8_run0.bind (run row30243Orientation.signs 29 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265)) = box30243_3_gram8_run32 := by decide +kernel

private theorem box30243_3_gram8_run : box30243_3_gram7_left.bind (run row30243Orientation.signs 61 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265a354a573406365436152a68160818631653164ba61a8a186a184a354a681325186318031217061a8b497a1868175a184a5748453745371535041543140316130) = box30243_3_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 29 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265a354a573406365436152a68160818631653164ba61a8a186a184a354a681325186318031217061a8b497a1868175a184a5748453745371535041543140316130 box30243_3_gram8_run0_eq (box30243_3_gram8_run32_eq)

def box30243_3_gram8 : Tree 12 := .close 61 0x65425461653164316120421064a860a84286a08680768265a054a5732163a0634063765360536543614365825062605286316431427064a88265a354a573406365436152a68160818631653164ba61a8a186a184a354a681325186318031217061a8b497a1868175a184a5748453745371535041543140316130
private theorem box30243_3_gram8_checked : box30243_3_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_3_gram8_run (by decide +kernel)

private def box30243_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram7_right.bind (run row30243Orientation.signs 10 0xa8616130a1848453815361536053504354314031))).map Grid.toRows)
private def box30243_3_gram9_run0 : Option (Grid 12) := box30243_3_gram9_run0Rows.map Grid.ofRows
private theorem box30243_3_gram9_run0_eq : (box30243_3_gram7_right.bind (run row30243Orientation.signs 10 0xa8616130a1848453815361536053504354314031)) = box30243_3_gram9_run0 := by decide +kernel

private theorem box30243_3_gram9_run : box30243_3_gram7_right.bind (run row30243Orientation.signs 10 0xa8616130a1848453815361536053504354314031) = box30243_3_gram9_run0 :=
  box30243_3_gram9_run0_eq

def box30243_3_gram9 : Tree 12 := .close 10 0xa8616130a1848453815361536053504354314031
private theorem box30243_3_gram9_checked : box30243_3_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram9_run (by decide +kernel)

def box30243_3_gram7 : Tree 12 := .split 2 0x64304031 1 3 (47912660673766) box30243_3_gram8 box30243_3_gram9
private theorem box30243_3_gram7_checked : box30243_3_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram7_run box30243_3_gram7_left_eq box30243_3_gram7_right_eq box30243_3_gram8_checked box30243_3_gram9_checked

private theorem box30243_3_gram10_run : box30243_3_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_3_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_3_gram6_right

private def box30243_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram6_right 0 0 1 3 (47912660673766) false).map Grid.toRows)
private def box30243_3_gram10_left : Option (Grid 12) := box30243_3_gram10_leftRows.map Grid.ofRows
private theorem box30243_3_gram10_left_eq : splitChild? row30243Orientation.signs box30243_3_gram6_right 0 0 1 3 (47912660673766) false = box30243_3_gram10_left := by decide +kernel

private def box30243_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram6_right 0 0 1 3 (47912660673766) true).map Grid.toRows)
private def box30243_3_gram10_right : Option (Grid 12) := box30243_3_gram10_rightRows.map Grid.ofRows
private theorem box30243_3_gram10_right_eq : splitChild? row30243Orientation.signs box30243_3_gram6_right 0 0 1 3 (47912660673766) true = box30243_3_gram10_right := by decide +kernel

private def box30243_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram10_left.bind (run row30243Orientation.signs 22 0xa354a57391439381a354a5739143938191439381a354914381759384a574a154845374537153543140316130))).map Grid.toRows)
private def box30243_3_gram11_run0 : Option (Grid 12) := box30243_3_gram11_run0Rows.map Grid.ofRows
private theorem box30243_3_gram11_run0_eq : (box30243_3_gram10_left.bind (run row30243Orientation.signs 22 0xa354a57391439381a354a5739143938191439381a354914381759384a574a154845374537153543140316130)) = box30243_3_gram11_run0 := by decide +kernel

private theorem box30243_3_gram11_run : box30243_3_gram10_left.bind (run row30243Orientation.signs 22 0xa354a57391439381a354a5739143938191439381a354914381759384a574a154845374537153543140316130) = box30243_3_gram11_run0 :=
  box30243_3_gram11_run0_eq

private def box30243_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram11_run0 0 0 3 4 (32798918689002) false).map Grid.toRows)
private def box30243_3_gram11_left : Option (Grid 12) := box30243_3_gram11_leftRows.map Grid.ofRows
private theorem box30243_3_gram11_left_eq : splitChild? row30243Orientation.signs box30243_3_gram11_run0 0 0 3 4 (32798918689002) false = box30243_3_gram11_left := by decide +kernel

private def box30243_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram11_run0 0 0 3 4 (32798918689002) true).map Grid.toRows)
private def box30243_3_gram11_right : Option (Grid 12) := box30243_3_gram11_rightRows.map Grid.ofRows
private theorem box30243_3_gram11_right_eq : splitChild? row30243Orientation.signs box30243_3_gram11_run0 0 0 3 4 (32798918689002) true = box30243_3_gram11_right := by decide +kernel

private def box30243_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram11_left.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a981a68196819631863161a8a1747453914393815431))).map Grid.toRows)
private def box30243_3_gram12_run0 : Option (Grid 12) := box30243_3_gram12_run0Rows.map Grid.ofRows
private theorem box30243_3_gram12_run0_eq : (box30243_3_gram11_left.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a981a68196819631863161a8a1747453914393815431)) = box30243_3_gram12_run0 := by decide +kernel

private theorem box30243_3_gram12_run : box30243_3_gram11_left.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a981a68196819631863161a8a1747453914393815431) = box30243_3_gram12_run0 :=
  box30243_3_gram12_run0_eq

def box30243_3_gram12 : Tree 12 := .close 14 0x96baa6b9a9b6a981a68196819631863161a8a1747453914393815431
private theorem box30243_3_gram12_checked : box30243_3_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box30243_3_gram12_run (by decide +kernel)

private def box30243_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram11_right.bind (run row30243Orientation.signs 32 0x9063904360436052609193819361653196ba64baa6b9b4a961a8a9b6a6819631a6b961a8a974a174a97374539143904350439381a34196316431543140316430))).map Grid.toRows)
private def box30243_3_gram13_run0 : Option (Grid 12) := box30243_3_gram13_run0Rows.map Grid.ofRows
private theorem box30243_3_gram13_run0_eq : (box30243_3_gram11_right.bind (run row30243Orientation.signs 32 0x9063904360436052609193819361653196ba64baa6b9b4a961a8a9b6a6819631a6b961a8a974a174a97374539143904350439381a34196316431543140316430)) = box30243_3_gram13_run0 := by decide +kernel

private theorem box30243_3_gram13_run : box30243_3_gram11_right.bind (run row30243Orientation.signs 32 0x9063904360436052609193819361653196ba64baa6b9b4a961a8a9b6a6819631a6b961a8a974a174a97374539143904350439381a34196316431543140316430) = box30243_3_gram13_run0 :=
  box30243_3_gram13_run0_eq

def box30243_3_gram13 : Tree 12 := .close 32 0x9063904360436052609193819361653196ba64baa6b9b4a961a8a9b6a6819631a6b961a8a974a174a97374539143904350439381a34196316431543140316430
private theorem box30243_3_gram13_checked : box30243_3_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram13_run (by decide +kernel)

def box30243_3_gram11 : Tree 12 := .split 22 0xa354a57391439381a354a5739143938191439381a354914381759384a574a154845374537153543140316130 3 4 (32798918689002) box30243_3_gram12 box30243_3_gram13
private theorem box30243_3_gram11_checked : box30243_3_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram11_run box30243_3_gram11_left_eq box30243_3_gram11_right_eq box30243_3_gram12_checked box30243_3_gram13_checked

private def box30243_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram10_right.bind (run row30243Orientation.signs 32 0x7453543174a03140431040a7a086a054a6738673a57370637653605276816051a341a0416531803150316130a1868175a574a17474537153615360535043543140316130))).map Grid.toRows)
private def box30243_3_gram14_run0 : Option (Grid 12) := box30243_3_gram14_run0Rows.map Grid.ofRows
private theorem box30243_3_gram14_run0_eq : (box30243_3_gram10_right.bind (run row30243Orientation.signs 32 0x7453543174a03140431040a7a086a054a6738673a57370637653605276816051a341a0416531803150316130a1868175a574a17474537153615360535043543140316130)) = box30243_3_gram14_run0 := by decide +kernel

private def box30243_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram14_run0.bind (run row30243Orientation.signs 2 0x74535431))).map Grid.toRows)
private def box30243_3_gram14_run32 : Option (Grid 12) := box30243_3_gram14_run32Rows.map Grid.ofRows
private theorem box30243_3_gram14_run32_eq : (box30243_3_gram14_run0.bind (run row30243Orientation.signs 2 0x74535431)) = box30243_3_gram14_run32 := by decide +kernel

private theorem box30243_3_gram14_run : box30243_3_gram10_right.bind (run row30243Orientation.signs 34 0x7453543174a03140431040a7a086a054a6738673a57370637653605276816051a341a0416531803150316130a1868175a574a17474537153615360535043543140316130) = box30243_3_gram14_run32 :=
  run_from_eq row30243Orientation.signs 32 2 0x7453543174a03140431040a7a086a054a6738673a57370637653605276816051a341a0416531803150316130a1868175a574a17474537153615360535043543140316130 box30243_3_gram14_run0_eq (box30243_3_gram14_run32_eq)

def box30243_3_gram14 : Tree 12 := .close 34 0x7453543174a03140431040a7a086a054a6738673a57370637653605276816051a341a0416531803150316130a1868175a574a17474537153615360535043543140316130
private theorem box30243_3_gram14_checked : box30243_3_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram14_run (by decide +kernel)

def box30243_3_gram10 : Tree 12 := .split 0 0x0 1 3 (47912660673766) box30243_3_gram11 box30243_3_gram14
private theorem box30243_3_gram10_checked : box30243_3_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_3_gram10_run box30243_3_gram10_left_eq box30243_3_gram10_right_eq box30243_3_gram11_checked box30243_3_gram14_checked

def box30243_3_gram6 : Tree 12 := .split 3 0x817571537183 3 4 (13635951124864) box30243_3_gram7 box30243_3_gram10
private theorem box30243_3_gram6_checked : box30243_3_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram6_run box30243_3_gram6_left_eq box30243_3_gram6_right_eq box30243_3_gram7_checked box30243_3_gram10_checked

private def box30243_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_3_gram15_run0 : Option (Grid 12) := box30243_3_gram15_run0Rows.map Grid.ofRows
private theorem box30243_3_gram15_run0_eq : (box30243_3_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_3_gram15_run0 := by decide +kernel

private theorem box30243_3_gram15_run : box30243_3_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_3_gram15_run0 :=
  box30243_3_gram15_run0_eq

def box30243_3_gram15 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_3_gram15_checked : box30243_3_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram15_run (by decide +kernel)

def box30243_3_gram5 : Tree 12 := .split 0 0x0 1 3 (78997056190891) box30243_3_gram6 box30243_3_gram15
private theorem box30243_3_gram5_checked : box30243_3_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_3_gram5_run box30243_3_gram5_left_eq box30243_3_gram5_right_eq box30243_3_gram6_checked box30243_3_gram15_checked

def box30243_3_gram1 : Tree 12 := .split 0 0x0 3 4 (-24689984003412) box30243_3_gram2 box30243_3_gram5
private theorem box30243_3_gram1_checked : box30243_3_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram1_run box30243_3_gram1_left_eq box30243_3_gram1_right_eq box30243_3_gram2_checked box30243_3_gram5_checked

private theorem box30243_3_gram16_run : box30243_3_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_3_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_3_gram0_right

private def box30243_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram0_right 0 0 3 4 (128613756509692) false).map Grid.toRows)
private def box30243_3_gram16_left : Option (Grid 12) := box30243_3_gram16_leftRows.map Grid.ofRows
private theorem box30243_3_gram16_left_eq : splitChild? row30243Orientation.signs box30243_3_gram0_right 0 0 3 4 (128613756509692) false = box30243_3_gram16_left := by decide +kernel

private def box30243_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram0_right 0 0 3 4 (128613756509692) true).map Grid.toRows)
private def box30243_3_gram16_right : Option (Grid 12) := box30243_3_gram16_rightRows.map Grid.ofRows
private theorem box30243_3_gram16_right_eq : splitChild? row30243Orientation.signs box30243_3_gram0_right 0 0 3 4 (128613756509692) true = box30243_3_gram16_right := by decide +kernel

private theorem box30243_3_gram17_run : box30243_3_gram16_left.bind (run row30243Orientation.signs 0 0x0) = box30243_3_gram16_left :=
  run_from_zero row30243Orientation.signs 0 box30243_3_gram16_left

private def box30243_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram16_left 0 0 1 3 (78997056190891) false).map Grid.toRows)
private def box30243_3_gram17_left : Option (Grid 12) := box30243_3_gram17_leftRows.map Grid.ofRows
private theorem box30243_3_gram17_left_eq : splitChild? row30243Orientation.signs box30243_3_gram16_left 0 0 1 3 (78997056190891) false = box30243_3_gram17_left := by decide +kernel

private def box30243_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram16_left 0 0 1 3 (78997056190891) true).map Grid.toRows)
private def box30243_3_gram17_right : Option (Grid 12) := box30243_3_gram17_rightRows.map Grid.ofRows
private theorem box30243_3_gram17_right_eq : splitChild? row30243Orientation.signs box30243_3_gram16_left 0 0 1 3 (78997056190891) true = box30243_3_gram17_right := by decide +kernel

private def box30243_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram17_left.bind (run row30243Orientation.signs 5 0x54718175715374837183))).map Grid.toRows)
private def box30243_3_gram18_run0 : Option (Grid 12) := box30243_3_gram18_run0Rows.map Grid.ofRows
private theorem box30243_3_gram18_run0_eq : (box30243_3_gram17_left.bind (run row30243Orientation.signs 5 0x54718175715374837183)) = box30243_3_gram18_run0 := by decide +kernel

private theorem box30243_3_gram18_run : box30243_3_gram17_left.bind (run row30243Orientation.signs 5 0x54718175715374837183) = box30243_3_gram18_run0 :=
  box30243_3_gram18_run0_eq

private def box30243_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram18_run0 0 0 3 4 (90287821381416) false).map Grid.toRows)
private def box30243_3_gram18_left : Option (Grid 12) := box30243_3_gram18_leftRows.map Grid.ofRows
private theorem box30243_3_gram18_left_eq : splitChild? row30243Orientation.signs box30243_3_gram18_run0 0 0 3 4 (90287821381416) false = box30243_3_gram18_left := by decide +kernel

private def box30243_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram18_run0 0 0 3 4 (90287821381416) true).map Grid.toRows)
private def box30243_3_gram18_right : Option (Grid 12) := box30243_3_gram18_rightRows.map Grid.ofRows
private theorem box30243_3_gram18_right_eq : splitChild? row30243Orientation.signs box30243_3_gram18_run0 0 0 3 4 (90287821381416) true = box30243_3_gram18_right := by decide +kernel

private def box30243_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram18_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191439381914393819143938484535431))).map Grid.toRows)
private def box30243_3_gram19_run0 : Option (Grid 12) := box30243_3_gram19_run0Rows.map Grid.ofRows
private theorem box30243_3_gram19_run0_eq : (box30243_3_gram18_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191439381914393819143938484535431)) = box30243_3_gram19_run0 := by decide +kernel

private theorem box30243_3_gram19_run : box30243_3_gram18_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191439381914393819143938484535431) = box30243_3_gram19_run0 :=
  box30243_3_gram19_run0_eq

private def box30243_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram19_run0 0 0 1 3 (47912660673766) false).map Grid.toRows)
private def box30243_3_gram19_left : Option (Grid 12) := box30243_3_gram19_leftRows.map Grid.ofRows
private theorem box30243_3_gram19_left_eq : splitChild? row30243Orientation.signs box30243_3_gram19_run0 0 0 1 3 (47912660673766) false = box30243_3_gram19_left := by decide +kernel

private def box30243_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram19_run0 0 0 1 3 (47912660673766) true).map Grid.toRows)
private def box30243_3_gram19_right : Option (Grid 12) := box30243_3_gram19_rightRows.map Grid.ofRows
private theorem box30243_3_gram19_right_eq : splitChild? row30243Orientation.signs box30243_3_gram19_run0 0 0 1 3 (47912660673766) true = box30243_3_gram19_right := by decide +kernel

private def box30243_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram19_left.bind (run row30243Orientation.signs 8 0x93819143938181757153914393816130))).map Grid.toRows)
private def box30243_3_gram20_run0 : Option (Grid 12) := box30243_3_gram20_run0Rows.map Grid.ofRows
private theorem box30243_3_gram20_run0_eq : (box30243_3_gram19_left.bind (run row30243Orientation.signs 8 0x93819143938181757153914393816130)) = box30243_3_gram20_run0 := by decide +kernel

private theorem box30243_3_gram20_run : box30243_3_gram19_left.bind (run row30243Orientation.signs 8 0x93819143938181757153914393816130) = box30243_3_gram20_run0 :=
  box30243_3_gram20_run0_eq

private def box30243_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram20_run0 0 0 3 4 (71124853817278) false).map Grid.toRows)
private def box30243_3_gram20_left : Option (Grid 12) := box30243_3_gram20_leftRows.map Grid.ofRows
private theorem box30243_3_gram20_left_eq : splitChild? row30243Orientation.signs box30243_3_gram20_run0 0 0 3 4 (71124853817278) false = box30243_3_gram20_left := by decide +kernel

private def box30243_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram20_run0 0 0 3 4 (71124853817278) true).map Grid.toRows)
private def box30243_3_gram20_right : Option (Grid 12) := box30243_3_gram20_rightRows.map Grid.ofRows
private theorem box30243_3_gram20_right_eq : splitChild? row30243Orientation.signs box30243_3_gram20_run0 0 0 3 4 (71124853817278) true = box30243_3_gram20_right := by decide +kernel

private def box30243_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram20_left.bind (run row30243Orientation.signs 32 0x9631612096baa6b961b9b1a961a860a8a9b6a1869143a681a0419631217096baa6b961a8a9b6b194a194a974a9739381963161a8a394a354914380438491a981a6819381a574a1747453914354314031))).map Grid.toRows)
private def box30243_3_gram21_run0 : Option (Grid 12) := box30243_3_gram21_run0Rows.map Grid.ofRows
private theorem box30243_3_gram21_run0_eq : (box30243_3_gram20_left.bind (run row30243Orientation.signs 32 0x9631612096baa6b961b9b1a961a860a8a9b6a1869143a681a0419631217096baa6b961a8a9b6b194a194a974a9739381963161a8a394a354914380438491a981a6819381a574a1747453914354314031)) = box30243_3_gram21_run0 := by decide +kernel

private def box30243_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram21_run0.bind (run row30243Orientation.signs 8 0x9631612096baa6b961b9b1a961a860a8))).map Grid.toRows)
private def box30243_3_gram21_run32 : Option (Grid 12) := box30243_3_gram21_run32Rows.map Grid.ofRows
private theorem box30243_3_gram21_run32_eq : (box30243_3_gram21_run0.bind (run row30243Orientation.signs 8 0x9631612096baa6b961b9b1a961a860a8)) = box30243_3_gram21_run32 := by decide +kernel

private theorem box30243_3_gram21_run : box30243_3_gram20_left.bind (run row30243Orientation.signs 40 0x9631612096baa6b961b9b1a961a860a8a9b6a1869143a681a0419631217096baa6b961a8a9b6b194a194a974a9739381963161a8a394a354914380438491a981a6819381a574a1747453914354314031) = box30243_3_gram21_run32 :=
  run_from_eq row30243Orientation.signs 32 8 0x9631612096baa6b961b9b1a961a860a8a9b6a1869143a681a0419631217096baa6b961a8a9b6b194a194a974a9739381963161a8a394a354914380438491a981a6819381a574a1747453914354314031 box30243_3_gram21_run0_eq (box30243_3_gram21_run32_eq)

def box30243_3_gram21 : Tree 12 := .close 40 0x9631612096baa6b961b9b1a961a860a8a9b6a1869143a681a0419631217096baa6b961a8a9b6b194a194a974a9739381963161a8a394a354914380438491a981a6819381a574a1747453914354314031
private theorem box30243_3_gram21_checked : box30243_3_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30243_3_gram21_run (by decide +kernel)

private def box30243_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram20_right.bind (run row30243Orientation.signs 12 0x315454939583934154319385319495839543914393415431))).map Grid.toRows)
private def box30243_3_gram22_run0 : Option (Grid 12) := box30243_3_gram22_run0Rows.map Grid.ofRows
private theorem box30243_3_gram22_run0_eq : (box30243_3_gram20_right.bind (run row30243Orientation.signs 12 0x315454939583934154319385319495839543914393415431)) = box30243_3_gram22_run0 := by decide +kernel

private theorem box30243_3_gram22_run : box30243_3_gram20_right.bind (run row30243Orientation.signs 12 0x315454939583934154319385319495839543914393415431) = box30243_3_gram22_run0 :=
  box30243_3_gram22_run0_eq

def box30243_3_gram22 : Tree 12 := .close 12 0x315454939583934154319385319495839543914393415431
private theorem box30243_3_gram22_checked : box30243_3_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram22_run (by decide +kernel)

def box30243_3_gram20 : Tree 12 := .split 8 0x93819143938181757153914393816130 3 4 (71124853817278) box30243_3_gram21 box30243_3_gram22
private theorem box30243_3_gram20_checked : box30243_3_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram20_run box30243_3_gram20_left_eq box30243_3_gram20_right_eq box30243_3_gram21_checked box30243_3_gram22_checked

private def box30243_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram19_right.bind (run row30243Orientation.signs 20 0x86b98673765396817681b86165316130b1a8a1868175b19471536153605391435043938140316130))).map Grid.toRows)
private def box30243_3_gram23_run0 : Option (Grid 12) := box30243_3_gram23_run0Rows.map Grid.ofRows
private theorem box30243_3_gram23_run0_eq : (box30243_3_gram19_right.bind (run row30243Orientation.signs 20 0x86b98673765396817681b86165316130b1a8a1868175b19471536153605391435043938140316130)) = box30243_3_gram23_run0 := by decide +kernel

private theorem box30243_3_gram23_run : box30243_3_gram19_right.bind (run row30243Orientation.signs 20 0x86b98673765396817681b86165316130b1a8a1868175b19471536153605391435043938140316130) = box30243_3_gram23_run0 :=
  box30243_3_gram23_run0_eq

def box30243_3_gram23 : Tree 12 := .close 20 0x86b98673765396817681b86165316130b1a8a1868175b19471536153605391435043938140316130
private theorem box30243_3_gram23_checked : box30243_3_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram23_run (by decide +kernel)

def box30243_3_gram19 : Tree 12 := .split 18 0x914393819143938191439381914393819143938191439381914393819143938484535431 1 3 (47912660673766) box30243_3_gram20 box30243_3_gram23
private theorem box30243_3_gram19_checked : box30243_3_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram19_run box30243_3_gram19_left_eq box30243_3_gram19_right_eq box30243_3_gram20_checked box30243_3_gram23_checked

private def box30243_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram18_right.bind (run row30243Orientation.signs 5 0x91848453543154838431))).map Grid.toRows)
private def box30243_3_gram24_run0 : Option (Grid 12) := box30243_3_gram24_run0Rows.map Grid.ofRows
private theorem box30243_3_gram24_run0_eq : (box30243_3_gram18_right.bind (run row30243Orientation.signs 5 0x91848453543154838431)) = box30243_3_gram24_run0 := by decide +kernel

private theorem box30243_3_gram24_run : box30243_3_gram18_right.bind (run row30243Orientation.signs 5 0x91848453543154838431) = box30243_3_gram24_run0 :=
  box30243_3_gram24_run0_eq

private def box30243_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram24_run0 0 0 1 3 (47912660673766) false).map Grid.toRows)
private def box30243_3_gram24_left : Option (Grid 12) := box30243_3_gram24_leftRows.map Grid.ofRows
private theorem box30243_3_gram24_left_eq : splitChild? row30243Orientation.signs box30243_3_gram24_run0 0 0 1 3 (47912660673766) false = box30243_3_gram24_left := by decide +kernel

private def box30243_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram24_run0 0 0 1 3 (47912660673766) true).map Grid.toRows)
private def box30243_3_gram24_right : Option (Grid 12) := box30243_3_gram24_rightRows.map Grid.ofRows
private theorem box30243_3_gram24_right_eq : splitChild? row30243Orientation.signs box30243_3_gram24_run0 0 0 1 3 (47912660673766) true = box30243_3_gram24_right := by decide +kernel

private def box30243_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram24_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341))).map Grid.toRows)
private def box30243_3_gram25_run0 : Option (Grid 12) := box30243_3_gram25_run0Rows.map Grid.ofRows
private theorem box30243_3_gram25_run0_eq : (box30243_3_gram24_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341)) = box30243_3_gram25_run0 := by decide +kernel

private theorem box30243_3_gram25_run : box30243_3_gram24_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341) = box30243_3_gram25_run0 :=
  box30243_3_gram25_run0_eq

def box30243_3_gram25 : Tree 12 := .close 9 0x319491839381934181757153914393819341
private theorem box30243_3_gram25_checked : box30243_3_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box30243_3_gram25_run (by decide +kernel)

private def box30243_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram24_right.bind (run row30243Orientation.signs 32 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186b894967386737653914360528491a981a68193816081b86193416531503176806130b4a8b1a85087a1868175b194917460838453745371536153543180316130))).map Grid.toRows)
private def box30243_3_gram26_run0 : Option (Grid 12) := box30243_3_gram26_run0Rows.map Grid.ofRows
private theorem box30243_3_gram26_run0_eq : (box30243_3_gram24_right.bind (run row30243Orientation.signs 32 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186b894967386737653914360528491a981a68193816081b86193416531503176806130b4a8b1a85087a1868175b194917460838453745371536153543180316130)) = box30243_3_gram26_run0 := by decide +kernel

private def box30243_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram26_run0.bind (run row30243Orientation.signs 13 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186))).map Grid.toRows)
private def box30243_3_gram26_run32 : Option (Grid 12) := box30243_3_gram26_run32Rows.map Grid.ofRows
private theorem box30243_3_gram26_run32_eq : (box30243_3_gram26_run0.bind (run row30243Orientation.signs 13 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186)) = box30243_3_gram26_run32 := by decide +kernel

private theorem box30243_3_gram26_run : box30243_3_gram24_right.bind (run row30243Orientation.signs 45 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186b894967386737653914360528491a981a68193816081b86193416531503176806130b4a8b1a85087a1868175b194917460838453745371536153543180316130) = box30243_3_gram26_run32 :=
  run_from_eq row30243Orientation.signs 32 13 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186b894967386737653914360528491a981a68193816081b86193416531503176806130b4a8b1a85087a1868175b194917460838453745371536153543180316130 box30243_3_gram26_run0_eq (box30243_3_gram26_run32_eq)

def box30243_3_gram26 : Tree 12 := .close 45 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a186b894967386737653914360528491a981a68193816081b86193416531503176806130b4a8b1a85087a1868175b194917460838453745371536153543180316130
private theorem box30243_3_gram26_checked : box30243_3_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram26_run (by decide +kernel)

def box30243_3_gram24 : Tree 12 := .split 5 0x91848453543154838431 1 3 (47912660673766) box30243_3_gram25 box30243_3_gram26
private theorem box30243_3_gram24_checked : box30243_3_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box30243_3_gram24_run box30243_3_gram24_left_eq box30243_3_gram24_right_eq box30243_3_gram25_checked box30243_3_gram26_checked

def box30243_3_gram18 : Tree 12 := .split 5 0x54718175715374837183 3 4 (90287821381416) box30243_3_gram19 box30243_3_gram24
private theorem box30243_3_gram18_checked : box30243_3_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram18_run box30243_3_gram18_left_eq box30243_3_gram18_right_eq box30243_3_gram19_checked box30243_3_gram24_checked

private def box30243_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram17_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_3_gram27_run0 : Option (Grid 12) := box30243_3_gram27_run0Rows.map Grid.ofRows
private theorem box30243_3_gram27_run0_eq : (box30243_3_gram17_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_3_gram27_run0 := by decide +kernel

private theorem box30243_3_gram27_run : box30243_3_gram17_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_3_gram27_run0 :=
  box30243_3_gram27_run0_eq

def box30243_3_gram27 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_3_gram27_checked : box30243_3_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram27_run (by decide +kernel)

def box30243_3_gram17 : Tree 12 := .split 0 0x0 1 3 (78997056190891) box30243_3_gram18 box30243_3_gram27
private theorem box30243_3_gram17_checked : box30243_3_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram17_run box30243_3_gram17_left_eq box30243_3_gram17_right_eq box30243_3_gram18_checked box30243_3_gram27_checked

private theorem box30243_3_gram28_run : box30243_3_gram16_right.bind (run row30243Orientation.signs 0 0x0) = box30243_3_gram16_right :=
  run_from_zero row30243Orientation.signs 0 box30243_3_gram16_right

private def box30243_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram16_right 0 0 1 3 (78997056190891) false).map Grid.toRows)
private def box30243_3_gram28_left : Option (Grid 12) := box30243_3_gram28_leftRows.map Grid.ofRows
private theorem box30243_3_gram28_left_eq : splitChild? row30243Orientation.signs box30243_3_gram16_right 0 0 1 3 (78997056190891) false = box30243_3_gram28_left := by decide +kernel

private def box30243_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram16_right 0 0 1 3 (78997056190891) true).map Grid.toRows)
private def box30243_3_gram28_right : Option (Grid 12) := box30243_3_gram28_rightRows.map Grid.ofRows
private theorem box30243_3_gram28_right_eq : splitChild? row30243Orientation.signs box30243_3_gram16_right 0 0 1 3 (78997056190891) true = box30243_3_gram28_right := by decide +kernel

private def box30243_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram28_left.bind (run row30243Orientation.signs 4 0x9184715371834031))).map Grid.toRows)
private def box30243_3_gram29_run0 : Option (Grid 12) := box30243_3_gram29_run0Rows.map Grid.ofRows
private theorem box30243_3_gram29_run0_eq : (box30243_3_gram28_left.bind (run row30243Orientation.signs 4 0x9184715371834031)) = box30243_3_gram29_run0 := by decide +kernel

private theorem box30243_3_gram29_run : box30243_3_gram28_left.bind (run row30243Orientation.signs 4 0x9184715371834031) = box30243_3_gram29_run0 :=
  box30243_3_gram29_run0_eq

private def box30243_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram29_run0 0 0 3 4 (166939691637968) false).map Grid.toRows)
private def box30243_3_gram29_left : Option (Grid 12) := box30243_3_gram29_leftRows.map Grid.ofRows
private theorem box30243_3_gram29_left_eq : splitChild? row30243Orientation.signs box30243_3_gram29_run0 0 0 3 4 (166939691637968) false = box30243_3_gram29_left := by decide +kernel

private def box30243_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram29_run0 0 0 3 4 (166939691637968) true).map Grid.toRows)
private def box30243_3_gram29_right : Option (Grid 12) := box30243_3_gram29_rightRows.map Grid.ofRows
private theorem box30243_3_gram29_right_eq : splitChild? row30243Orientation.signs box30243_3_gram29_run0 0 0 3 4 (166939691637968) true = box30243_3_gram29_right := by decide +kernel

private def box30243_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram29_left.bind (run row30243Orientation.signs 4 0x5471918474838431))).map Grid.toRows)
private def box30243_3_gram30_run0 : Option (Grid 12) := box30243_3_gram30_run0Rows.map Grid.ofRows
private theorem box30243_3_gram30_run0_eq : (box30243_3_gram29_left.bind (run row30243Orientation.signs 4 0x5471918474838431)) = box30243_3_gram30_run0 := by decide +kernel

private theorem box30243_3_gram30_run : box30243_3_gram29_left.bind (run row30243Orientation.signs 4 0x5471918474838431) = box30243_3_gram30_run0 :=
  box30243_3_gram30_run0_eq

private def box30243_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram30_run0 0 0 1 3 (47912660673766) false).map Grid.toRows)
private def box30243_3_gram30_left : Option (Grid 12) := box30243_3_gram30_leftRows.map Grid.ofRows
private theorem box30243_3_gram30_left_eq : splitChild? row30243Orientation.signs box30243_3_gram30_run0 0 0 1 3 (47912660673766) false = box30243_3_gram30_left := by decide +kernel

private def box30243_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_3_gram30_run0 0 0 1 3 (47912660673766) true).map Grid.toRows)
private def box30243_3_gram30_right : Option (Grid 12) := box30243_3_gram30_rightRows.map Grid.ofRows
private theorem box30243_3_gram30_right_eq : splitChild? row30243Orientation.signs box30243_3_gram30_run0 0 0 1 3 (47912660673766) true = box30243_3_gram30_right := by decide +kernel

private def box30243_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram30_left.bind (run row30243Orientation.signs 4 0x3194918381539341))).map Grid.toRows)
private def box30243_3_gram31_run0 : Option (Grid 12) := box30243_3_gram31_run0Rows.map Grid.ofRows
private theorem box30243_3_gram31_run0_eq : (box30243_3_gram30_left.bind (run row30243Orientation.signs 4 0x3194918381539341)) = box30243_3_gram31_run0 := by decide +kernel

private theorem box30243_3_gram31_run : box30243_3_gram30_left.bind (run row30243Orientation.signs 4 0x3194918381539341) = box30243_3_gram31_run0 :=
  box30243_3_gram31_run0_eq

def box30243_3_gram31 : Tree 12 := .close 4 0x3194918381539341
private theorem box30243_3_gram31_checked : box30243_3_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box30243_3_gram31_run (by decide +kernel)

private def box30243_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram30_right.bind (run row30243Orientation.signs 9 0x319491839381934191747453815371535431))).map Grid.toRows)
private def box30243_3_gram32_run0 : Option (Grid 12) := box30243_3_gram32_run0Rows.map Grid.ofRows
private theorem box30243_3_gram32_run0_eq : (box30243_3_gram30_right.bind (run row30243Orientation.signs 9 0x319491839381934191747453815371535431)) = box30243_3_gram32_run0 := by decide +kernel

private theorem box30243_3_gram32_run : box30243_3_gram30_right.bind (run row30243Orientation.signs 9 0x319491839381934191747453815371535431) = box30243_3_gram32_run0 :=
  box30243_3_gram32_run0_eq

def box30243_3_gram32 : Tree 12 := .close 9 0x319491839381934191747453815371535431
private theorem box30243_3_gram32_checked : box30243_3_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram32_run (by decide +kernel)

def box30243_3_gram30 : Tree 12 := .split 4 0x5471918474838431 1 3 (47912660673766) box30243_3_gram31 box30243_3_gram32
private theorem box30243_3_gram30_checked : box30243_3_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram30_run box30243_3_gram30_left_eq box30243_3_gram30_right_eq box30243_3_gram31_checked box30243_3_gram32_checked

private def box30243_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram29_right.bind (run row30243Orientation.signs 9 0x319881759374917471545473745354717430))).map Grid.toRows)
private def box30243_3_gram33_run0 : Option (Grid 12) := box30243_3_gram33_run0Rows.map Grid.ofRows
private theorem box30243_3_gram33_run0_eq : (box30243_3_gram29_right.bind (run row30243Orientation.signs 9 0x319881759374917471545473745354717430)) = box30243_3_gram33_run0 := by decide +kernel

private theorem box30243_3_gram33_run : box30243_3_gram29_right.bind (run row30243Orientation.signs 9 0x319881759374917471545473745354717430) = box30243_3_gram33_run0 :=
  box30243_3_gram33_run0_eq

def box30243_3_gram33 : Tree 12 := .close 9 0x319881759374917471545473745354717430
private theorem box30243_3_gram33_checked : box30243_3_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram33_run (by decide +kernel)

def box30243_3_gram29 : Tree 12 := .split 4 0x9184715371834031 3 4 (166939691637968) box30243_3_gram30 box30243_3_gram33
private theorem box30243_3_gram29_checked : box30243_3_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box30243_3_gram29_run box30243_3_gram29_left_eq box30243_3_gram29_right_eq box30243_3_gram30_checked box30243_3_gram33_checked

private def box30243_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_3_gram28_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_3_gram34_run0 : Option (Grid 12) := box30243_3_gram34_run0Rows.map Grid.ofRows
private theorem box30243_3_gram34_run0_eq : (box30243_3_gram28_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_3_gram34_run0 := by decide +kernel

private theorem box30243_3_gram34_run : box30243_3_gram28_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_3_gram34_run0 :=
  box30243_3_gram34_run0_eq

def box30243_3_gram34 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_3_gram34_checked : box30243_3_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box30243_3_gram34_run (by decide +kernel)

def box30243_3_gram28 : Tree 12 := .split 0 0x0 1 3 (78997056190891) box30243_3_gram29 box30243_3_gram34
private theorem box30243_3_gram28_checked : box30243_3_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_3_gram28_run box30243_3_gram28_left_eq box30243_3_gram28_right_eq box30243_3_gram29_checked box30243_3_gram34_checked

def box30243_3_gram16 : Tree 12 := .split 0 0x0 3 4 (128613756509692) box30243_3_gram17 box30243_3_gram28
private theorem box30243_3_gram16_checked : box30243_3_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_3_gram16_run box30243_3_gram16_left_eq box30243_3_gram16_right_eq box30243_3_gram17_checked box30243_3_gram28_checked

def box30243_3_gram0 : Tree 12 := .split 7 0x6582218582656153605343813180 3 4 (51961886253140) box30243_3_gram1 box30243_3_gram16
private theorem box30243_3_gram0_checked : box30243_3_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_3_start = true :=
  Tree.checkToFrom_split_eq box30243_3_gram0_run box30243_3_gram0_left_eq box30243_3_gram0_right_eq box30243_3_gram1_checked box30243_3_gram16_checked

def box30243_3 : CoherenceTree 12 := .box box30243_3_gram0

theorem box30243_3_checked : box30243_3.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30243_3_gram0)
    box30243_3_start_eq box30243_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
