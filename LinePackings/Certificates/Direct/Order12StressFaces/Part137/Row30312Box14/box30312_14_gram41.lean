module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

/-! # Gram checks for row 30312 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram9_right.bind (run row30312Orientation.signs 2 0x65716175))).map Grid.toRows)
private def box30312_14_gram41_run0 : Option (Grid 12) := box30312_14_gram41_run0Rows.map Grid.ofRows
private theorem box30312_14_gram41_run0_eq : (box30312_14_gram9_right.bind (run row30312Orientation.signs 2 0x65716175)) = box30312_14_gram41_run0 := by decide +kernel

private theorem box30312_14_gram41_run : box30312_14_gram9_right.bind (run row30312Orientation.signs 2 0x65716175) = box30312_14_gram41_run0 :=
  box30312_14_gram41_run0_eq

private def box30312_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram41_run0 0 0 5 11 (-71396953552772) false).map Grid.toRows)
private def box30312_14_gram41_left : Option (Grid 12) := box30312_14_gram41_leftRows.map Grid.ofRows
private theorem box30312_14_gram41_left_eq : splitChild? row30312Orientation.signs box30312_14_gram41_run0 0 0 5 11 (-71396953552772) false = box30312_14_gram41_left := by decide +kernel

private def box30312_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram41_run0 0 0 5 11 (-71396953552772) true).map Grid.toRows)
private def box30312_14_gram41_right : Option (Grid 12) := box30312_14_gram41_rightRows.map Grid.ofRows
private theorem box30312_14_gram41_right_eq : splitChild? row30312Orientation.signs box30312_14_gram41_run0 0 0 5 11 (-71396953552772) true = box30312_14_gram41_right := by decide +kernel

private def box30312_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram41_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_14_gram42_run0 : Option (Grid 12) := box30312_14_gram42_run0Rows.map Grid.ofRows
private theorem box30312_14_gram42_run0_eq : (box30312_14_gram41_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_14_gram42_run0 := by decide +kernel

private theorem box30312_14_gram42_run : box30312_14_gram41_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_14_gram42_run0 :=
  box30312_14_gram42_run0_eq

private def box30312_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram42_run0 0 0 5 6 (108717881960272) false).map Grid.toRows)
private def box30312_14_gram42_left : Option (Grid 12) := box30312_14_gram42_leftRows.map Grid.ofRows
private theorem box30312_14_gram42_left_eq : splitChild? row30312Orientation.signs box30312_14_gram42_run0 0 0 5 6 (108717881960272) false = box30312_14_gram42_left := by decide +kernel

private def box30312_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram42_run0 0 0 5 6 (108717881960272) true).map Grid.toRows)
private def box30312_14_gram42_right : Option (Grid 12) := box30312_14_gram42_rightRows.map Grid.ofRows
private theorem box30312_14_gram42_right_eq : splitChild? row30312Orientation.signs box30312_14_gram42_run0 0 0 5 6 (108717881960272) true = box30312_14_gram42_right := by decide +kernel

private def box30312_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram42_left.bind (run row30312Orientation.signs 5 0x64a9a265b16571656152))).map Grid.toRows)
private def box30312_14_gram43_run0 : Option (Grid 12) := box30312_14_gram43_run0Rows.map Grid.ofRows
private theorem box30312_14_gram43_run0_eq : (box30312_14_gram42_left.bind (run row30312Orientation.signs 5 0x64a9a265b16571656152)) = box30312_14_gram43_run0 := by decide +kernel

private theorem box30312_14_gram43_run : box30312_14_gram42_left.bind (run row30312Orientation.signs 5 0x64a9a265b16571656152) = box30312_14_gram43_run0 :=
  box30312_14_gram43_run0_eq

private def box30312_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram43_run0 0 0 1 6 (20423020327832) false).map Grid.toRows)
private def box30312_14_gram43_left : Option (Grid 12) := box30312_14_gram43_leftRows.map Grid.ofRows
private theorem box30312_14_gram43_left_eq : splitChild? row30312Orientation.signs box30312_14_gram43_run0 0 0 1 6 (20423020327832) false = box30312_14_gram43_left := by decide +kernel

private def box30312_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram43_run0 0 0 1 6 (20423020327832) true).map Grid.toRows)
private def box30312_14_gram43_right : Option (Grid 12) := box30312_14_gram43_rightRows.map Grid.ofRows
private theorem box30312_14_gram43_right_eq : splitChild? row30312Orientation.signs box30312_14_gram43_run0 0 0 1 6 (20423020327832) true = box30312_14_gram43_right := by decide +kernel

private def box30312_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram43_left.bind (run row30312Orientation.signs 6 0x4251b4a99175b16571652165))).map Grid.toRows)
private def box30312_14_gram44_run0 : Option (Grid 12) := box30312_14_gram44_run0Rows.map Grid.ofRows
private theorem box30312_14_gram44_run0_eq : (box30312_14_gram43_left.bind (run row30312Orientation.signs 6 0x4251b4a99175b16571652165)) = box30312_14_gram44_run0 := by decide +kernel

private theorem box30312_14_gram44_run : box30312_14_gram43_left.bind (run row30312Orientation.signs 6 0x4251b4a99175b16571652165) = box30312_14_gram44_run0 :=
  box30312_14_gram44_run0_eq

private def box30312_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram44_run0 0 0 5 11 (-92149657066984) false).map Grid.toRows)
private def box30312_14_gram44_left : Option (Grid 12) := box30312_14_gram44_leftRows.map Grid.ofRows
private theorem box30312_14_gram44_left_eq : splitChild? row30312Orientation.signs box30312_14_gram44_run0 0 0 5 11 (-92149657066984) false = box30312_14_gram44_left := by decide +kernel

private def box30312_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram44_run0 0 0 5 11 (-92149657066984) true).map Grid.toRows)
private def box30312_14_gram44_right : Option (Grid 12) := box30312_14_gram44_rightRows.map Grid.ofRows
private theorem box30312_14_gram44_right_eq : splitChild? row30312Orientation.signs box30312_14_gram44_run0 0 0 5 11 (-92149657066984) true = box30312_14_gram44_right := by decide +kernel

private def box30312_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram44_left.bind (run row30312Orientation.signs 3 0x51b991b5b165))).map Grid.toRows)
private def box30312_14_gram45_run0 : Option (Grid 12) := box30312_14_gram45_run0Rows.map Grid.ofRows
private theorem box30312_14_gram45_run0_eq : (box30312_14_gram44_left.bind (run row30312Orientation.signs 3 0x51b991b5b165)) = box30312_14_gram45_run0 := by decide +kernel

private theorem box30312_14_gram45_run : box30312_14_gram44_left.bind (run row30312Orientation.signs 3 0x51b991b5b165) = box30312_14_gram45_run0 :=
  box30312_14_gram45_run0_eq

def box30312_14_gram45 : Tree 12 := .close 3 0x51b991b5b165
private theorem box30312_14_gram45_checked : box30312_14_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram45_run (by decide +kernel)

private def box30312_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram44_right.bind (run row30312Orientation.signs 32 0x7432863143a8a39293726372321031768194637231203210317698a4637232104271312031b77492b372a4914271b2a9a49872a5a97598a476b1ba61a76174b993b797b5a1b5b195))).map Grid.toRows)
private def box30312_14_gram46_run0 : Option (Grid 12) := box30312_14_gram46_run0Rows.map Grid.ofRows
private theorem box30312_14_gram46_run0_eq : (box30312_14_gram44_right.bind (run row30312Orientation.signs 32 0x7432863143a8a39293726372321031768194637231203210317698a4637232104271312031b77492b372a4914271b2a9a49872a5a97598a476b1ba61a76174b993b797b5a1b5b195)) = box30312_14_gram46_run0 := by decide +kernel

private def box30312_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram46_run0.bind (run row30312Orientation.signs 4 0x7432863143a8a392))).map Grid.toRows)
private def box30312_14_gram46_run32 : Option (Grid 12) := box30312_14_gram46_run32Rows.map Grid.ofRows
private theorem box30312_14_gram46_run32_eq : (box30312_14_gram46_run0.bind (run row30312Orientation.signs 4 0x7432863143a8a392)) = box30312_14_gram46_run32 := by decide +kernel

private theorem box30312_14_gram46_run : box30312_14_gram44_right.bind (run row30312Orientation.signs 36 0x7432863143a8a39293726372321031768194637231203210317698a4637232104271312031b77492b372a4914271b2a9a49872a5a97598a476b1ba61a76174b993b797b5a1b5b195) = box30312_14_gram46_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x7432863143a8a39293726372321031768194637231203210317698a4637232104271312031b77492b372a4914271b2a9a49872a5a97598a476b1ba61a76174b993b797b5a1b5b195 box30312_14_gram46_run0_eq (box30312_14_gram46_run32_eq)

private def box30312_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram46_run32 0 0 5 6 (95479593805540) false).map Grid.toRows)
private def box30312_14_gram46_left : Option (Grid 12) := box30312_14_gram46_leftRows.map Grid.ofRows
private theorem box30312_14_gram46_left_eq : splitChild? row30312Orientation.signs box30312_14_gram46_run32 0 0 5 6 (95479593805540) false = box30312_14_gram46_left := by decide +kernel

private def box30312_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram46_run32 0 0 5 6 (95479593805540) true).map Grid.toRows)
private def box30312_14_gram46_right : Option (Grid 12) := box30312_14_gram46_rightRows.map Grid.ofRows
private theorem box30312_14_gram46_right_eq : splitChild? row30312Orientation.signs box30312_14_gram46_run32 0 0 5 6 (95479593805540) true = box30312_14_gram46_right := by decide +kernel

private def box30312_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram46_left.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a3847492a392937243727432a4714271321043a831767492a39293726372743276b1a4915491427131203210317672a5a975a1759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_14_gram47_run0 : Option (Grid 12) := box30312_14_gram47_run0Rows.map Grid.ofRows
private theorem box30312_14_gram47_run0_eq : (box30312_14_gram46_left.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a3847492a392937243727432a4714271321043a831767492a39293726372743276b1a4915491427131203210317672a5a975a1759175a765a265b165a16571652165)) = box30312_14_gram47_run0 := by decide +kernel

private def box30312_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram47_run0.bind (run row30312Orientation.signs 21 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a384))).map Grid.toRows)
private def box30312_14_gram47_run32 : Option (Grid 12) := box30312_14_gram47_run32Rows.map Grid.ofRows
private theorem box30312_14_gram47_run32_eq : (box30312_14_gram47_run0.bind (run row30312Orientation.signs 21 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a384)) = box30312_14_gram47_run32 := by decide +kernel

private theorem box30312_14_gram47_run : box30312_14_gram46_left.bind (run row30312Orientation.signs 53 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a3847492a392937243727432a4714271321043a831767492a39293726372743276b1a4915491427131203210317672a5a975a1759175a765a265b165a16571652165) = box30312_14_gram47_run32 :=
  run_from_eq row30312Orientation.signs 32 21 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a3847492a392937243727432a4714271321043a831767492a39293726372743276b1a4915491427131203210317672a5a975a1759175a765a265b165a16571652165 box30312_14_gram47_run0_eq (box30312_14_gram47_run32_eq)

def box30312_14_gram47 : Tree 12 := .close 53 0x92739243937243729742934274324271321043a83176a384637442937492a4716471427143a8a475a3847492a392937243727432a4714271321043a831767492a39293726372743276b1a4915491427131203210317672a5a975a1759175a765a265b165a16571652165
private theorem box30312_14_gram47_checked : box30312_14_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram47_run (by decide +kernel)

private def box30312_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram46_right.bind (run row30312Orientation.signs 29 0xa483a3924382937243727432a4917491427197519251321082bab8a982a6b2763176217672a5a975a17591756175a765a265a165716563727651))).map Grid.toRows)
private def box30312_14_gram48_run0 : Option (Grid 12) := box30312_14_gram48_run0Rows.map Grid.ofRows
private theorem box30312_14_gram48_run0_eq : (box30312_14_gram46_right.bind (run row30312Orientation.signs 29 0xa483a3924382937243727432a4917491427197519251321082bab8a982a6b2763176217672a5a975a17591756175a765a265a165716563727651)) = box30312_14_gram48_run0 := by decide +kernel

private theorem box30312_14_gram48_run : box30312_14_gram46_right.bind (run row30312Orientation.signs 29 0xa483a3924382937243727432a4917491427197519251321082bab8a982a6b2763176217672a5a975a17591756175a765a265a165716563727651) = box30312_14_gram48_run0 :=
  box30312_14_gram48_run0_eq

def box30312_14_gram48 : Tree 12 := .close 29 0xa483a3924382937243727432a4917491427197519251321082bab8a982a6b2763176217672a5a975a17591756175a765a265a165716563727651
private theorem box30312_14_gram48_checked : box30312_14_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram48_run (by decide +kernel)

def box30312_14_gram46 : Tree 12 := .split 36 0x7432863143a8a39293726372321031768194637231203210317698a4637232104271312031b77492b372a4914271b2a9a49872a5a97598a476b1ba61a76174b993b797b5a1b5b195 5 6 (95479593805540) box30312_14_gram47 box30312_14_gram48
private theorem box30312_14_gram46_checked : box30312_14_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram46_run box30312_14_gram46_left_eq box30312_14_gram46_right_eq box30312_14_gram47_checked box30312_14_gram48_checked

def box30312_14_gram44 : Tree 12 := .split 6 0x4251b4a99175b16571652165 5 11 (-92149657066984) box30312_14_gram45 box30312_14_gram46
private theorem box30312_14_gram44_checked : box30312_14_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram44_run box30312_14_gram44_left_eq box30312_14_gram44_right_eq box30312_14_gram45_checked box30312_14_gram46_checked

private def box30312_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram43_right.bind (run row30312Orientation.signs 11 0xb3724251312074b9b4a9b2a972a5a9752165ba61a761))).map Grid.toRows)
private def box30312_14_gram49_run0 : Option (Grid 12) := box30312_14_gram49_run0Rows.map Grid.ofRows
private theorem box30312_14_gram49_run0_eq : (box30312_14_gram43_right.bind (run row30312Orientation.signs 11 0xb3724251312074b9b4a9b2a972a5a9752165ba61a761)) = box30312_14_gram49_run0 := by decide +kernel

private theorem box30312_14_gram49_run : box30312_14_gram43_right.bind (run row30312Orientation.signs 11 0xb3724251312074b9b4a9b2a972a5a9752165ba61a761) = box30312_14_gram49_run0 :=
  box30312_14_gram49_run0_eq

private def box30312_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram49_run0 0 0 5 11 (-92706249199803) false).map Grid.toRows)
private def box30312_14_gram49_left : Option (Grid 12) := box30312_14_gram49_leftRows.map Grid.ofRows
private theorem box30312_14_gram49_left_eq : splitChild? row30312Orientation.signs box30312_14_gram49_run0 0 0 5 11 (-92706249199803) false = box30312_14_gram49_left := by decide +kernel

private def box30312_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram49_run0 0 0 5 11 (-92706249199803) true).map Grid.toRows)
private def box30312_14_gram49_right : Option (Grid 12) := box30312_14_gram49_rightRows.map Grid.ofRows
private theorem box30312_14_gram49_right_eq : splitChild? row30312Orientation.signs box30312_14_gram49_run0 0 0 5 11 (-92706249199803) true = box30312_14_gram49_right := by decide +kernel

private def box30312_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram49_left.bind (run row30312Orientation.signs 32 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a491427193413120321043a8317672a5a9757492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b1321093b731b7a7b597b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_14_gram50_run0 : Option (Grid 12) := box30312_14_gram50_run0Rows.map Grid.ofRows
private theorem box30312_14_gram50_run0_eq : (box30312_14_gram49_left.bind (run row30312Orientation.signs 32 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a491427193413120321043a8317672a5a9757492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b1321093b731b7a7b597b5a1b591b5b195b165)) = box30312_14_gram50_run0 := by decide +kernel

private def box30312_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram50_run0.bind (run row30312Orientation.signs 32 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a4914271934131203210))).map Grid.toRows)
private def box30312_14_gram50_run32 : Option (Grid 12) := box30312_14_gram50_run32Rows.map Grid.ofRows
private theorem box30312_14_gram50_run32_eq : (box30312_14_gram50_run0.bind (run row30312Orientation.signs 32 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a4914271934131203210)) = box30312_14_gram50_run32 := by decide +kernel

private theorem box30312_14_gram50_run : box30312_14_gram49_left.bind (run row30312Orientation.signs 64 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a491427193413120321043a8317672a5a9757492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b1321093b731b7a7b597b5a1b591b5b195b165) = box30312_14_gram50_run32 :=
  run_from_eq row30312Orientation.signs 32 32 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a491427193413120321043a8317672a5a9757492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b1321093b731b7a7b597b5a1b591b5b195b165 box30312_14_gram50_run0_eq (box30312_14_gram50_run32_eq)

def box30312_14_gram50 : Tree 12 := .close 64 0x9273924393724372974293427432427143a8a3847492a3927432a4714271321074927432427143a831769275a3924392937263727432a491427193413120321043a8317672a5a9757492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b1321093b731b7a7b597b5a1b591b5b195b165
private theorem box30312_14_gram50_checked : box30312_14_gram50.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram50_run (by decide +kernel)

private def box30312_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram49_right.bind (run row30312Orientation.signs 7 0x7492b37286a9b2a9ba6197b5b195))).map Grid.toRows)
private def box30312_14_gram51_run0 : Option (Grid 12) := box30312_14_gram51_run0Rows.map Grid.ofRows
private theorem box30312_14_gram51_run0_eq : (box30312_14_gram49_right.bind (run row30312Orientation.signs 7 0x7492b37286a9b2a9ba6197b5b195)) = box30312_14_gram51_run0 := by decide +kernel

private theorem box30312_14_gram51_run : box30312_14_gram49_right.bind (run row30312Orientation.signs 7 0x7492b37286a9b2a9ba6197b5b195) = box30312_14_gram51_run0 :=
  box30312_14_gram51_run0_eq

private def box30312_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram51_run0 0 0 5 6 (95847574632323) false).map Grid.toRows)
private def box30312_14_gram51_left : Option (Grid 12) := box30312_14_gram51_leftRows.map Grid.ofRows
private theorem box30312_14_gram51_left_eq : splitChild? row30312Orientation.signs box30312_14_gram51_run0 0 0 5 6 (95847574632323) false = box30312_14_gram51_left := by decide +kernel

private def box30312_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram51_run0 0 0 5 6 (95847574632323) true).map Grid.toRows)
private def box30312_14_gram51_right : Option (Grid 12) := box30312_14_gram51_rightRows.map Grid.ofRows
private theorem box30312_14_gram51_right_eq : splitChild? row30312Orientation.signs box30312_14_gram51_run0 0 0 5 6 (95847574632323) true = box30312_14_gram51_right := by decide +kernel

private def box30312_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram51_left.bind (run row30312Orientation.signs 32 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a4714271312032103176749263724271312032103176749263724271327093b7b27674927062605276b14271ba617021502182a672a5a975a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_14_gram52_run0 : Option (Grid 12) := box30312_14_gram52_run0Rows.map Grid.ofRows
private theorem box30312_14_gram52_run0_eq : (box30312_14_gram51_left.bind (run row30312Orientation.signs 32 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a4714271312032103176749263724271312032103176749263724271327093b7b27674927062605276b14271ba617021502182a672a5a975a765a265b165a165716521656152)) = box30312_14_gram52_run0 := by decide +kernel

private def box30312_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram52_run0.bind (run row30312Orientation.signs 32 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a47142713120))).map Grid.toRows)
private def box30312_14_gram52_run32 : Option (Grid 12) := box30312_14_gram52_run32Rows.map Grid.ofRows
private theorem box30312_14_gram52_run32_eq : (box30312_14_gram52_run0.bind (run row30312Orientation.signs 32 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a47142713120)) = box30312_14_gram52_run32 := by decide +kernel

private def box30312_14_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram52_run32.bind (run row30312Orientation.signs 17 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492))).map Grid.toRows)
private def box30312_14_gram52_run64 : Option (Grid 12) := box30312_14_gram52_run64Rows.map Grid.ofRows
private theorem box30312_14_gram52_run64_eq : (box30312_14_gram52_run32.bind (run row30312Orientation.signs 17 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492)) = box30312_14_gram52_run64 := by decide +kernel

private theorem box30312_14_gram52_run : box30312_14_gram51_left.bind (run row30312Orientation.signs 81 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a4714271312032103176749263724271312032103176749263724271327093b7b27674927062605276b14271ba617021502182a672a5a975a765a265b165a165716521656152) = box30312_14_gram52_run64 :=
  run_from_eq row30312Orientation.signs 32 49 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a4714271312032103176749263724271312032103176749263724271327093b7b27674927062605276b14271ba617021502182a672a5a975a765a265b165a165716521656152 box30312_14_gram52_run0_eq (run_from_eq row30312Orientation.signs 32 17 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a47142713120 box30312_14_gram52_run32_eq (box30312_14_gram52_run64_eq))

def box30312_14_gram52 : Tree 12 := .close 81 0x92a8827398438743437298428742934274324271321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a898a482437492a39293724372317274323120321082a943a8a392937243723172a4714271312032103176749263724271312032103176749263724271327093b7b27674927062605276b14271ba617021502182a672a5a975a765a265b165a165716521656152
private theorem box30312_14_gram52_checked : box30312_14_gram52.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram52_run (by decide +kernel)

private def box30312_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram51_right.bind (run row30312Orientation.signs 32 0x8743749274824382437287428732427182313120321082ba81bab8a9317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321031b782a6b27692a572a5a975a1759175a765a265b165a1657165216561527651))).map Grid.toRows)
private def box30312_14_gram53_run0 : Option (Grid 12) := box30312_14_gram53_run0Rows.map Grid.ofRows
private theorem box30312_14_gram53_run0_eq : (box30312_14_gram51_right.bind (run row30312Orientation.signs 32 0x8743749274824382437287428732427182313120321082ba81bab8a9317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321031b782a6b27692a572a5a975a1759175a765a265b165a1657165216561527651)) = box30312_14_gram53_run0 := by decide +kernel

private def box30312_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram53_run0.bind (run row30312Orientation.signs 15 0x8743749274824382437287428732427182313120321082ba81bab8a93176))).map Grid.toRows)
private def box30312_14_gram53_run32 : Option (Grid 12) := box30312_14_gram53_run32Rows.map Grid.ofRows
private theorem box30312_14_gram53_run32_eq : (box30312_14_gram53_run0.bind (run row30312Orientation.signs 15 0x8743749274824382437287428732427182313120321082ba81bab8a93176)) = box30312_14_gram53_run32 := by decide +kernel

private theorem box30312_14_gram53_run : box30312_14_gram51_right.bind (run row30312Orientation.signs 47 0x8743749274824382437287428732427182313120321082ba81bab8a9317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321031b782a6b27692a572a5a975a1759175a765a265b165a1657165216561527651) = box30312_14_gram53_run32 :=
  run_from_eq row30312Orientation.signs 32 15 0x8743749274824382437287428732427182313120321082ba81bab8a9317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321031b782a6b27692a572a5a975a1759175a765a265b165a1657165216561527651 box30312_14_gram53_run0_eq (box30312_14_gram53_run32_eq)

def box30312_14_gram53 : Tree 12 := .close 47 0x8743749274824382437287428732427182313120321082ba81bab8a9317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321031b782a6b27692a572a5a975a1759175a765a265b165a1657165216561527651
private theorem box30312_14_gram53_checked : box30312_14_gram53.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram53_run (by decide +kernel)

def box30312_14_gram51 : Tree 12 := .split 7 0x7492b37286a9b2a9ba6197b5b195 5 6 (95847574632323) box30312_14_gram52 box30312_14_gram53
private theorem box30312_14_gram51_checked : box30312_14_gram51.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram51_run box30312_14_gram51_left_eq box30312_14_gram51_right_eq box30312_14_gram52_checked box30312_14_gram53_checked

def box30312_14_gram49 : Tree 12 := .split 11 0xb3724251312074b9b4a9b2a972a5a9752165ba61a761 5 11 (-92706249199803) box30312_14_gram50 box30312_14_gram51
private theorem box30312_14_gram49_checked : box30312_14_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram49_run box30312_14_gram49_left_eq box30312_14_gram49_right_eq box30312_14_gram50_checked box30312_14_gram51_checked

def box30312_14_gram43 : Tree 12 := .split 5 0x64a9a265b16571656152 1 6 (20423020327832) box30312_14_gram44 box30312_14_gram49
private theorem box30312_14_gram43_checked : box30312_14_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram43_run box30312_14_gram43_left_eq box30312_14_gram43_right_eq box30312_14_gram44_checked box30312_14_gram49_checked

private def box30312_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram42_right.bind (run row30312Orientation.signs 2 0x61756152))).map Grid.toRows)
private def box30312_14_gram54_run0 : Option (Grid 12) := box30312_14_gram54_run0Rows.map Grid.ofRows
private theorem box30312_14_gram54_run0_eq : (box30312_14_gram42_right.bind (run row30312Orientation.signs 2 0x61756152)) = box30312_14_gram54_run0 := by decide +kernel

private theorem box30312_14_gram54_run : box30312_14_gram42_right.bind (run row30312Orientation.signs 2 0x61756152) = box30312_14_gram54_run0 :=
  box30312_14_gram54_run0_eq

def box30312_14_gram54 : Tree 12 := .close 2 0x61756152
private theorem box30312_14_gram54_checked : box30312_14_gram54.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram54_run (by decide +kernel)

def box30312_14_gram42 : Tree 12 := .split 1 0xb195 5 6 (108717881960272) box30312_14_gram43 box30312_14_gram54
private theorem box30312_14_gram42_checked : box30312_14_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram42_run box30312_14_gram42_left_eq box30312_14_gram42_right_eq box30312_14_gram43_checked box30312_14_gram54_checked

private def box30312_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram41_right.bind (run row30312Orientation.signs 2 0x95b797b5))).map Grid.toRows)
private def box30312_14_gram55_run0 : Option (Grid 12) := box30312_14_gram55_run0Rows.map Grid.ofRows
private theorem box30312_14_gram55_run0_eq : (box30312_14_gram41_right.bind (run row30312Orientation.signs 2 0x95b797b5)) = box30312_14_gram55_run0 := by decide +kernel

private theorem box30312_14_gram55_run : box30312_14_gram41_right.bind (run row30312Orientation.signs 2 0x95b797b5) = box30312_14_gram55_run0 :=
  box30312_14_gram55_run0_eq

def box30312_14_gram55 : Tree 12 := .close 2 0x95b797b5
private theorem box30312_14_gram55_checked : box30312_14_gram55.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram55_run (by decide +kernel)

def box30312_14_gram41 : Tree 12 := .split 2 0x65716175 5 11 (-71396953552772) box30312_14_gram42 box30312_14_gram55
theorem box30312_14_gram41_checked : box30312_14_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram41_run box30312_14_gram41_left_eq box30312_14_gram41_right_eq box30312_14_gram42_checked box30312_14_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
