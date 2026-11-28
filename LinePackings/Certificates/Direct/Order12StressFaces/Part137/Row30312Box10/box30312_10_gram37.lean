module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.Bounds

/-! # Gram checks for row 30312 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram13_right.bind (run row30312Orientation.signs 1 0x6175))).map Grid.toRows)
private def box30312_10_gram37_run0 : Option (Grid 12) := box30312_10_gram37_run0Rows.map Grid.ofRows
private theorem box30312_10_gram37_run0_eq : (box30312_10_gram13_right.bind (run row30312Orientation.signs 1 0x6175)) = box30312_10_gram37_run0 := by decide +kernel

private theorem box30312_10_gram37_run : box30312_10_gram13_right.bind (run row30312Orientation.signs 1 0x6175) = box30312_10_gram37_run0 :=
  box30312_10_gram37_run0_eq

private def box30312_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram37_run0 0 0 5 11 (-69045461318200) false).map Grid.toRows)
private def box30312_10_gram37_left : Option (Grid 12) := box30312_10_gram37_leftRows.map Grid.ofRows
private theorem box30312_10_gram37_left_eq : splitChild? row30312Orientation.signs box30312_10_gram37_run0 0 0 5 11 (-69045461318200) false = box30312_10_gram37_left := by decide +kernel

private def box30312_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram37_run0 0 0 5 11 (-69045461318200) true).map Grid.toRows)
private def box30312_10_gram37_right : Option (Grid 12) := box30312_10_gram37_rightRows.map Grid.ofRows
private theorem box30312_10_gram37_right_eq : splitChild? row30312Orientation.signs box30312_10_gram37_run0 0 0 5 11 (-69045461318200) true = box30312_10_gram37_right := by decide +kernel

private def box30312_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram37_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_10_gram38_run0 : Option (Grid 12) := box30312_10_gram38_run0Rows.map Grid.ofRows
private theorem box30312_10_gram38_run0_eq : (box30312_10_gram37_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_10_gram38_run0 := by decide +kernel

private theorem box30312_10_gram38_run : box30312_10_gram37_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_10_gram38_run0 :=
  box30312_10_gram38_run0_eq

private def box30312_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram38_run0 0 0 1 6 (18763499400978) false).map Grid.toRows)
private def box30312_10_gram38_left : Option (Grid 12) := box30312_10_gram38_leftRows.map Grid.ofRows
private theorem box30312_10_gram38_left_eq : splitChild? row30312Orientation.signs box30312_10_gram38_run0 0 0 1 6 (18763499400978) false = box30312_10_gram38_left := by decide +kernel

private def box30312_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram38_run0 0 0 1 6 (18763499400978) true).map Grid.toRows)
private def box30312_10_gram38_right : Option (Grid 12) := box30312_10_gram38_rightRows.map Grid.ofRows
private theorem box30312_10_gram38_right_eq : splitChild? row30312Orientation.signs box30312_10_gram38_run0 0 0 1 6 (18763499400978) true = box30312_10_gram38_right := by decide +kernel

private def box30312_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram38_left.bind (run row30312Orientation.signs 25 0x6571312072a59175b165716521656571a76132707165706265714251b4a954a972a5a9757165216560526571a76150617651))).map Grid.toRows)
private def box30312_10_gram39_run0 : Option (Grid 12) := box30312_10_gram39_run0Rows.map Grid.ofRows
private theorem box30312_10_gram39_run0_eq : (box30312_10_gram38_left.bind (run row30312Orientation.signs 25 0x6571312072a59175b165716521656571a76132707165706265714251b4a954a972a5a9757165216560526571a76150617651)) = box30312_10_gram39_run0 := by decide +kernel

private theorem box30312_10_gram39_run : box30312_10_gram38_left.bind (run row30312Orientation.signs 25 0x6571312072a59175b165716521656571a76132707165706265714251b4a954a972a5a9757165216560526571a76150617651) = box30312_10_gram39_run0 :=
  box30312_10_gram39_run0_eq

private def box30312_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram39_run0 0 0 5 11 (-90731606767449) false).map Grid.toRows)
private def box30312_10_gram39_left : Option (Grid 12) := box30312_10_gram39_leftRows.map Grid.ofRows
private theorem box30312_10_gram39_left_eq : splitChild? row30312Orientation.signs box30312_10_gram39_run0 0 0 5 11 (-90731606767449) false = box30312_10_gram39_left := by decide +kernel

private def box30312_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram39_run0 0 0 5 11 (-90731606767449) true).map Grid.toRows)
private def box30312_10_gram39_right : Option (Grid 12) := box30312_10_gram39_rightRows.map Grid.ofRows
private theorem box30312_10_gram39_right_eq : splitChild? row30312Orientation.signs box30312_10_gram39_run0 0 0 5 11 (-90731606767449) true = box30312_10_gram39_right := by decide +kernel

private def box30312_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram39_left.bind (run row30312Orientation.signs 4 0x51b991b5b195b165))).map Grid.toRows)
private def box30312_10_gram40_run0 : Option (Grid 12) := box30312_10_gram40_run0Rows.map Grid.ofRows
private theorem box30312_10_gram40_run0_eq : (box30312_10_gram39_left.bind (run row30312Orientation.signs 4 0x51b991b5b195b165)) = box30312_10_gram40_run0 := by decide +kernel

private theorem box30312_10_gram40_run : box30312_10_gram39_left.bind (run row30312Orientation.signs 4 0x51b991b5b195b165) = box30312_10_gram40_run0 :=
  box30312_10_gram40_run0_eq

def box30312_10_gram40 : Tree 12 := .close 4 0x51b991b5b195b165
private theorem box30312_10_gram40_checked : box30312_10_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram40_run (by decide +kernel)

private def box30312_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram39_right.bind (run row30312Orientation.signs 32 0x74324271863198a481947492743243a8a498a3929372637242713210317698a46372a4913210317672a5a295a9757492637276b14271ba61a76174b993b797b5a1b5b195))).map Grid.toRows)
private def box30312_10_gram41_run0 : Option (Grid 12) := box30312_10_gram41_run0Rows.map Grid.ofRows
private theorem box30312_10_gram41_run0_eq : (box30312_10_gram39_right.bind (run row30312Orientation.signs 32 0x74324271863198a481947492743243a8a498a3929372637242713210317698a46372a4913210317672a5a295a9757492637276b14271ba61a76174b993b797b5a1b5b195)) = box30312_10_gram41_run0 := by decide +kernel

private def box30312_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram41_run0.bind (run row30312Orientation.signs 2 0x74324271))).map Grid.toRows)
private def box30312_10_gram41_run32 : Option (Grid 12) := box30312_10_gram41_run32Rows.map Grid.ofRows
private theorem box30312_10_gram41_run32_eq : (box30312_10_gram41_run0.bind (run row30312Orientation.signs 2 0x74324271)) = box30312_10_gram41_run32 := by decide +kernel

private theorem box30312_10_gram41_run : box30312_10_gram39_right.bind (run row30312Orientation.signs 34 0x74324271863198a481947492743243a8a498a3929372637242713210317698a46372a4913210317672a5a295a9757492637276b14271ba61a76174b993b797b5a1b5b195) = box30312_10_gram41_run32 :=
  run_from_eq row30312Orientation.signs 32 2 0x74324271863198a481947492743243a8a498a3929372637242713210317698a46372a4913210317672a5a295a9757492637276b14271ba61a76174b993b797b5a1b5b195 box30312_10_gram41_run0_eq (box30312_10_gram41_run32_eq)

private def box30312_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram41_run32 0 0 5 6 (97408081798024) false).map Grid.toRows)
private def box30312_10_gram41_left : Option (Grid 12) := box30312_10_gram41_leftRows.map Grid.ofRows
private theorem box30312_10_gram41_left_eq : splitChild? row30312Orientation.signs box30312_10_gram41_run32 0 0 5 6 (97408081798024) false = box30312_10_gram41_left := by decide +kernel

private def box30312_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram41_run32 0 0 5 6 (97408081798024) true).map Grid.toRows)
private def box30312_10_gram41_right : Option (Grid 12) := box30312_10_gram41_rightRows.map Grid.ofRows
private theorem box30312_10_gram41_right_eq : splitChild? row30312Orientation.signs box30312_10_gram41_run32 0 0 5 6 (97408081798024) true = box30312_10_gram41_right := by decide +kernel

private def box30312_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram41_left.bind (run row30312Orientation.signs 32 0x43a8a475a384a4935493749243929372934274324271321043a853763176a39293726372743276b1a49154914271312072a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_10_gram42_run0 : Option (Grid 12) := box30312_10_gram42_run0Rows.map Grid.ofRows
private theorem box30312_10_gram42_run0_eq : (box30312_10_gram41_left.bind (run row30312Orientation.signs 32 0x43a8a475a384a4935493749243929372934274324271321043a853763176a39293726372743276b1a49154914271312072a5a9759175a765a265b165a16571652165)) = box30312_10_gram42_run0 := by decide +kernel

private def box30312_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram42_run0.bind (run row30312Orientation.signs 1 0x43a8))).map Grid.toRows)
private def box30312_10_gram42_run32 : Option (Grid 12) := box30312_10_gram42_run32Rows.map Grid.ofRows
private theorem box30312_10_gram42_run32_eq : (box30312_10_gram42_run0.bind (run row30312Orientation.signs 1 0x43a8)) = box30312_10_gram42_run32 := by decide +kernel

private theorem box30312_10_gram42_run : box30312_10_gram41_left.bind (run row30312Orientation.signs 33 0x43a8a475a384a4935493749243929372934274324271321043a853763176a39293726372743276b1a49154914271312072a5a9759175a765a265b165a16571652165) = box30312_10_gram42_run32 :=
  run_from_eq row30312Orientation.signs 32 1 0x43a8a475a384a4935493749243929372934274324271321043a853763176a39293726372743276b1a49154914271312072a5a9759175a765a265b165a16571652165 box30312_10_gram42_run0_eq (box30312_10_gram42_run32_eq)

def box30312_10_gram42 : Tree 12 := .close 33 0x43a8a475a384a4935493749243929372934274324271321043a853763176a39293726372743276b1a49154914271312072a5a9759175a765a265b165a16571652165
private theorem box30312_10_gram42_checked : box30312_10_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram42_run (by decide +kernel)

private def box30312_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram41_right.bind (run row30312Orientation.signs 23 0x724343824372743274914271321082bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651))).map Grid.toRows)
private def box30312_10_gram43_run0 : Option (Grid 12) := box30312_10_gram43_run0Rows.map Grid.ofRows
private theorem box30312_10_gram43_run0_eq : (box30312_10_gram41_right.bind (run row30312Orientation.signs 23 0x724343824372743274914271321082bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651)) = box30312_10_gram43_run0 := by decide +kernel

private theorem box30312_10_gram43_run : box30312_10_gram41_right.bind (run row30312Orientation.signs 23 0x724343824372743274914271321082bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651) = box30312_10_gram43_run0 :=
  box30312_10_gram43_run0_eq

def box30312_10_gram43 : Tree 12 := .close 23 0x724343824372743274914271321082bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651
private theorem box30312_10_gram43_checked : box30312_10_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram43_run (by decide +kernel)

def box30312_10_gram41 : Tree 12 := .split 34 0x74324271863198a481947492743243a8a498a3929372637242713210317698a46372a4913210317672a5a295a9757492637276b14271ba61a76174b993b797b5a1b5b195 5 6 (97408081798024) box30312_10_gram42 box30312_10_gram43
private theorem box30312_10_gram41_checked : box30312_10_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram41_run box30312_10_gram41_left_eq box30312_10_gram41_right_eq box30312_10_gram42_checked box30312_10_gram43_checked

def box30312_10_gram39 : Tree 12 := .split 25 0x6571312072a59175b165716521656571a76132707165706265714251b4a954a972a5a9757165216560526571a76150617651 5 11 (-90731606767449) box30312_10_gram40 box30312_10_gram41
private theorem box30312_10_gram39_checked : box30312_10_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram39_run box30312_10_gram39_left_eq box30312_10_gram39_right_eq box30312_10_gram40_checked box30312_10_gram41_checked

private def box30312_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram38_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_10_gram44_run0 : Option (Grid 12) := box30312_10_gram44_run0Rows.map Grid.ofRows
private theorem box30312_10_gram44_run0_eq : (box30312_10_gram38_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_10_gram44_run0 := by decide +kernel

private theorem box30312_10_gram44_run : box30312_10_gram38_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_10_gram44_run0 :=
  box30312_10_gram44_run0_eq

private def box30312_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram44_run0 0 0 5 6 (108802541338814) false).map Grid.toRows)
private def box30312_10_gram44_left : Option (Grid 12) := box30312_10_gram44_leftRows.map Grid.ofRows
private theorem box30312_10_gram44_left_eq : splitChild? row30312Orientation.signs box30312_10_gram44_run0 0 0 5 6 (108802541338814) false = box30312_10_gram44_left := by decide +kernel

private def box30312_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram44_run0 0 0 5 6 (108802541338814) true).map Grid.toRows)
private def box30312_10_gram44_right : Option (Grid 12) := box30312_10_gram44_rightRows.map Grid.ofRows
private theorem box30312_10_gram44_right_eq : splitChild? row30312Orientation.signs box30312_10_gram44_run0 0 0 5 6 (108802541338814) true = box30312_10_gram44_right := by decide +kernel

private def box30312_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram44_left.bind (run row30312Orientation.signs 17 0x4271b372425174b986a9b4a9b2a972a5a97596a1ba61a761a265b165716521656152))).map Grid.toRows)
private def box30312_10_gram45_run0 : Option (Grid 12) := box30312_10_gram45_run0Rows.map Grid.ofRows
private theorem box30312_10_gram45_run0_eq : (box30312_10_gram44_left.bind (run row30312Orientation.signs 17 0x4271b372425174b986a9b4a9b2a972a5a97596a1ba61a761a265b165716521656152)) = box30312_10_gram45_run0 := by decide +kernel

private theorem box30312_10_gram45_run : box30312_10_gram44_left.bind (run row30312Orientation.signs 17 0x4271b372425174b986a9b4a9b2a972a5a97596a1ba61a761a265b165716521656152) = box30312_10_gram45_run0 :=
  box30312_10_gram45_run0_eq

private def box30312_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram45_run0 0 0 5 11 (-91365332545175) false).map Grid.toRows)
private def box30312_10_gram45_left : Option (Grid 12) := box30312_10_gram45_leftRows.map Grid.ofRows
private theorem box30312_10_gram45_left_eq : splitChild? row30312Orientation.signs box30312_10_gram45_run0 0 0 5 11 (-91365332545175) false = box30312_10_gram45_left := by decide +kernel

private def box30312_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram45_run0 0 0 5 11 (-91365332545175) true).map Grid.toRows)
private def box30312_10_gram45_right : Option (Grid 12) := box30312_10_gram45_rightRows.map Grid.ofRows
private theorem box30312_10_gram45_right_eq : splitChild? row30312Orientation.signs box30312_10_gram45_run0 0 0 5 11 (-91365332545175) true = box30312_10_gram45_right := by decide +kernel

private def box30312_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram45_left.bind (run row30312Orientation.signs 32 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9b4a982a982a6b276317691b572a5a2957195a975a265b165216598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_10_gram46_run0 : Option (Grid 12) := box30312_10_gram46_run0Rows.map Grid.ofRows
private theorem box30312_10_gram46_run0_eq : (box30312_10_gram45_left.bind (run row30312Orientation.signs 32 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9b4a982a982a6b276317691b572a5a2957195a975a265b165216598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165)) = box30312_10_gram46_run0 := by decide +kernel

private def box30312_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram46_run0.bind (run row30312Orientation.signs 22 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9))).map Grid.toRows)
private def box30312_10_gram46_run32 : Option (Grid 12) := box30312_10_gram46_run32Rows.map Grid.ofRows
private theorem box30312_10_gram46_run32_eq : (box30312_10_gram46_run0.bind (run row30312Orientation.signs 22 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9)) = box30312_10_gram46_run32 := by decide +kernel

private theorem box30312_10_gram46_run : box30312_10_gram45_left.bind (run row30312Orientation.signs 54 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9b4a982a982a6b276317691b572a5a2957195a975a265b165216598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165) = box30312_10_gram46_run32 :=
  run_from_eq row30312Orientation.signs 32 22 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9b4a982a982a6b276317691b572a5a2957195a975a265b165216598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165 box30312_10_gram46_run0_eq (box30312_10_gram46_run32_eq)

def box30312_10_gram46 : Tree 12 := .close 54 0x31a8a398a9758194a3849184a39243929382987293728732a4b14271a761984182313120321082ba81bab8a9b4a982a982a6b276317691b572a5a2957195a975a265b165216598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165
private theorem box30312_10_gram46_checked : box30312_10_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram46_run (by decide +kernel)

private def box30312_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram45_right.bind (run row30312Orientation.signs 14 0x7492427132707492703242713270749270323270702193b797b5b195))).map Grid.toRows)
private def box30312_10_gram47_run0 : Option (Grid 12) := box30312_10_gram47_run0Rows.map Grid.ofRows
private theorem box30312_10_gram47_run0_eq : (box30312_10_gram45_right.bind (run row30312Orientation.signs 14 0x7492427132707492703242713270749270323270702193b797b5b195)) = box30312_10_gram47_run0 := by decide +kernel

private theorem box30312_10_gram47_run : box30312_10_gram45_right.bind (run row30312Orientation.signs 14 0x7492427132707492703242713270749270323270702193b797b5b195) = box30312_10_gram47_run0 :=
  box30312_10_gram47_run0_eq

private def box30312_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram47_run0 0 0 5 6 (95615253141841) false).map Grid.toRows)
private def box30312_10_gram47_left : Option (Grid 12) := box30312_10_gram47_leftRows.map Grid.ofRows
private theorem box30312_10_gram47_left_eq : splitChild? row30312Orientation.signs box30312_10_gram47_run0 0 0 5 6 (95615253141841) false = box30312_10_gram47_left := by decide +kernel

private def box30312_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram47_run0 0 0 5 6 (95615253141841) true).map Grid.toRows)
private def box30312_10_gram47_right : Option (Grid 12) := box30312_10_gram47_rightRows.map Grid.ofRows
private theorem box30312_10_gram47_right_eq : splitChild? row30312Orientation.signs box30312_10_gram47_run0 0 0 5 6 (95615253141841) true = box30312_10_gram47_right := by decide +kernel

private def box30312_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram47_left.bind (run row30312Orientation.signs 32 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372437231729842a47142713120321082bab8a982a9b276317698a48194a4927492637276b14271ba61312082a672a5a9759175a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_10_gram48_run0 : Option (Grid 12) := box30312_10_gram48_run0Rows.map Grid.ofRows
private theorem box30312_10_gram48_run0_eq : (box30312_10_gram47_left.bind (run row30312Orientation.signs 32 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372437231729842a47142713120321082bab8a982a9b276317698a48194a4927492637276b14271ba61312082a672a5a9759175a765a265b165a165716521656152)) = box30312_10_gram48_run0 := by decide +kernel

private def box30312_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram48_run0.bind (run row30312Orientation.signs 23 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372))).map Grid.toRows)
private def box30312_10_gram48_run32 : Option (Grid 12) := box30312_10_gram48_run32Rows.map Grid.ofRows
private theorem box30312_10_gram48_run32_eq : (box30312_10_gram48_run0.bind (run row30312Orientation.signs 23 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372)) = box30312_10_gram48_run32 := by decide +kernel

private theorem box30312_10_gram48_run : box30312_10_gram47_left.bind (run row30312Orientation.signs 55 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372437231729842a47142713120321082bab8a982a9b276317698a48194a4927492637276b14271ba61312082a672a5a9759175a765a265b165a165716521656152) = box30312_10_gram48_run32 :=
  run_from_eq row30312Orientation.signs 32 23 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372437231729842a47142713120321082bab8a982a9b276317698a48194a4927492637276b14271ba61312082a672a5a9759175a765a265b165a165716521656152 box30312_10_gram48_run0_eq (box30312_10_gram48_run32_eq)

def box30312_10_gram48 : Tree 12 := .close 55 0x6521213031a8a3848174a483a3929372437287327432a471427187418231321082ba81bab8a943a87492a3929372437231729842a47142713120321082bab8a982a9b276317698a48194a4927492637276b14271ba61312082a672a5a9759175a765a265b165a165716521656152
private theorem box30312_10_gram48_checked : box30312_10_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram48_run (by decide +kernel)

private def box30312_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram47_right.bind (run row30312Orientation.signs 25 0x7432321043a831767492a39293726372a491427131203210317692a572a5a9759175a765a265a16571652165637261527651))).map Grid.toRows)
private def box30312_10_gram49_run0 : Option (Grid 12) := box30312_10_gram49_run0Rows.map Grid.ofRows
private theorem box30312_10_gram49_run0_eq : (box30312_10_gram47_right.bind (run row30312Orientation.signs 25 0x7432321043a831767492a39293726372a491427131203210317692a572a5a9759175a765a265a16571652165637261527651)) = box30312_10_gram49_run0 := by decide +kernel

private theorem box30312_10_gram49_run : box30312_10_gram47_right.bind (run row30312Orientation.signs 25 0x7432321043a831767492a39293726372a491427131203210317692a572a5a9759175a765a265a16571652165637261527651) = box30312_10_gram49_run0 :=
  box30312_10_gram49_run0_eq

def box30312_10_gram49 : Tree 12 := .close 25 0x7432321043a831767492a39293726372a491427131203210317692a572a5a9759175a765a265a16571652165637261527651
private theorem box30312_10_gram49_checked : box30312_10_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram49_run (by decide +kernel)

def box30312_10_gram47 : Tree 12 := .split 14 0x7492427132707492703242713270749270323270702193b797b5b195 5 6 (95615253141841) box30312_10_gram48 box30312_10_gram49
private theorem box30312_10_gram47_checked : box30312_10_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram47_run box30312_10_gram47_left_eq box30312_10_gram47_right_eq box30312_10_gram48_checked box30312_10_gram49_checked

def box30312_10_gram45 : Tree 12 := .split 17 0x4271b372425174b986a9b4a9b2a972a5a97596a1ba61a761a265b165716521656152 5 11 (-91365332545175) box30312_10_gram46 box30312_10_gram47
private theorem box30312_10_gram45_checked : box30312_10_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram45_run box30312_10_gram45_left_eq box30312_10_gram45_right_eq box30312_10_gram46_checked box30312_10_gram47_checked

private def box30312_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265))).map Grid.toRows)
private def box30312_10_gram50_run0 : Option (Grid 12) := box30312_10_gram50_run0Rows.map Grid.ofRows
private theorem box30312_10_gram50_run0_eq : (box30312_10_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265)) = box30312_10_gram50_run0 := by decide +kernel

private theorem box30312_10_gram50_run : box30312_10_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265) = box30312_10_gram50_run0 :=
  box30312_10_gram50_run0_eq

def box30312_10_gram50 : Tree 12 := .close 7 0x652121a6a295a9756175a765a265
private theorem box30312_10_gram50_checked : box30312_10_gram50.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram50_run (by decide +kernel)

def box30312_10_gram44 : Tree 12 := .split 1 0x6571 5 6 (108802541338814) box30312_10_gram45 box30312_10_gram50
private theorem box30312_10_gram44_checked : box30312_10_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram44_run box30312_10_gram44_left_eq box30312_10_gram44_right_eq box30312_10_gram45_checked box30312_10_gram50_checked

def box30312_10_gram38 : Tree 12 := .split 1 0xb195 1 6 (18763499400978) box30312_10_gram39 box30312_10_gram44
private theorem box30312_10_gram38_checked : box30312_10_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram38_run box30312_10_gram38_left_eq box30312_10_gram38_right_eq box30312_10_gram39_checked box30312_10_gram44_checked

private def box30312_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram37_right.bind (run row30312Orientation.signs 4 0x95b797b5b59797b5))).map Grid.toRows)
private def box30312_10_gram51_run0 : Option (Grid 12) := box30312_10_gram51_run0Rows.map Grid.ofRows
private theorem box30312_10_gram51_run0_eq : (box30312_10_gram37_right.bind (run row30312Orientation.signs 4 0x95b797b5b59797b5)) = box30312_10_gram51_run0 := by decide +kernel

private theorem box30312_10_gram51_run : box30312_10_gram37_right.bind (run row30312Orientation.signs 4 0x95b797b5b59797b5) = box30312_10_gram51_run0 :=
  box30312_10_gram51_run0_eq

def box30312_10_gram51 : Tree 12 := .close 4 0x95b797b5b59797b5
private theorem box30312_10_gram51_checked : box30312_10_gram51.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram51_run (by decide +kernel)

def box30312_10_gram37 : Tree 12 := .split 1 0x6175 5 11 (-69045461318200) box30312_10_gram38 box30312_10_gram51
theorem box30312_10_gram37_checked : box30312_10_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram37_run box30312_10_gram37_left_eq box30312_10_gram37_right_eq box30312_10_gram38_checked box30312_10_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
