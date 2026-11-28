module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

/-! # Gram checks for row 30312 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram9_right.bind (run row30312Orientation.signs 2 0x65716175))).map Grid.toRows)
private def box30312_15_gram43_run0 : Option (Grid 12) := box30312_15_gram43_run0Rows.map Grid.ofRows
private theorem box30312_15_gram43_run0_eq : (box30312_15_gram9_right.bind (run row30312Orientation.signs 2 0x65716175)) = box30312_15_gram43_run0 := by decide +kernel

private theorem box30312_15_gram43_run : box30312_15_gram9_right.bind (run row30312Orientation.signs 2 0x65716175) = box30312_15_gram43_run0 :=
  box30312_15_gram43_run0_eq

private def box30312_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram43_run0 0 0 5 11 (-71980063031882) false).map Grid.toRows)
private def box30312_15_gram43_left : Option (Grid 12) := box30312_15_gram43_leftRows.map Grid.ofRows
private theorem box30312_15_gram43_left_eq : splitChild? row30312Orientation.signs box30312_15_gram43_run0 0 0 5 11 (-71980063031882) false = box30312_15_gram43_left := by decide +kernel

private def box30312_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram43_run0 0 0 5 11 (-71980063031882) true).map Grid.toRows)
private def box30312_15_gram43_right : Option (Grid 12) := box30312_15_gram43_rightRows.map Grid.ofRows
private theorem box30312_15_gram43_right_eq : splitChild? row30312Orientation.signs box30312_15_gram43_run0 0 0 5 11 (-71980063031882) true = box30312_15_gram43_right := by decide +kernel

private def box30312_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram43_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_15_gram44_run0 : Option (Grid 12) := box30312_15_gram44_run0Rows.map Grid.ofRows
private theorem box30312_15_gram44_run0_eq : (box30312_15_gram43_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_15_gram44_run0 := by decide +kernel

private theorem box30312_15_gram44_run : box30312_15_gram43_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_15_gram44_run0 :=
  box30312_15_gram44_run0_eq

private def box30312_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram44_run0 0 0 5 6 (108258883324701) false).map Grid.toRows)
private def box30312_15_gram44_left : Option (Grid 12) := box30312_15_gram44_leftRows.map Grid.ofRows
private theorem box30312_15_gram44_left_eq : splitChild? row30312Orientation.signs box30312_15_gram44_run0 0 0 5 6 (108258883324701) false = box30312_15_gram44_left := by decide +kernel

private def box30312_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram44_run0 0 0 5 6 (108258883324701) true).map Grid.toRows)
private def box30312_15_gram44_right : Option (Grid 12) := box30312_15_gram44_rightRows.map Grid.ofRows
private theorem box30312_15_gram44_right_eq : splitChild? row30312Orientation.signs box30312_15_gram44_run0 0 0 5 6 (108258883324701) true = box30312_15_gram44_right := by decide +kernel

private def box30312_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram44_left.bind (run row30312Orientation.signs 9 0x425174b954b9b4a964a9a265b16571656152))).map Grid.toRows)
private def box30312_15_gram45_run0 : Option (Grid 12) := box30312_15_gram45_run0Rows.map Grid.ofRows
private theorem box30312_15_gram45_run0_eq : (box30312_15_gram44_left.bind (run row30312Orientation.signs 9 0x425174b954b9b4a964a9a265b16571656152)) = box30312_15_gram45_run0 := by decide +kernel

private theorem box30312_15_gram45_run : box30312_15_gram44_left.bind (run row30312Orientation.signs 9 0x425174b954b9b4a964a9a265b16571656152) = box30312_15_gram45_run0 :=
  box30312_15_gram45_run0_eq

private def box30312_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram45_run0 0 0 1 6 (21862382862960) false).map Grid.toRows)
private def box30312_15_gram45_left : Option (Grid 12) := box30312_15_gram45_leftRows.map Grid.ofRows
private theorem box30312_15_gram45_left_eq : splitChild? row30312Orientation.signs box30312_15_gram45_run0 0 0 1 6 (21862382862960) false = box30312_15_gram45_left := by decide +kernel

private def box30312_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram45_run0 0 0 1 6 (21862382862960) true).map Grid.toRows)
private def box30312_15_gram45_right : Option (Grid 12) := box30312_15_gram45_rightRows.map Grid.ofRows
private theorem box30312_15_gram45_right_eq : splitChild? row30312Orientation.signs box30312_15_gram45_run0 0 0 1 6 (21862382862960) true = box30312_15_gram45_right := by decide +kernel

private def box30312_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram45_left.bind (run row30312Orientation.signs 7 0x9175b16571652165657171657651))).map Grid.toRows)
private def box30312_15_gram46_run0 : Option (Grid 12) := box30312_15_gram46_run0Rows.map Grid.ofRows
private theorem box30312_15_gram46_run0_eq : (box30312_15_gram45_left.bind (run row30312Orientation.signs 7 0x9175b16571652165657171657651)) = box30312_15_gram46_run0 := by decide +kernel

private theorem box30312_15_gram46_run : box30312_15_gram45_left.bind (run row30312Orientation.signs 7 0x9175b16571652165657171657651) = box30312_15_gram46_run0 :=
  box30312_15_gram46_run0_eq

private def box30312_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram46_run0 0 0 5 11 (-92875839221070) false).map Grid.toRows)
private def box30312_15_gram46_left : Option (Grid 12) := box30312_15_gram46_leftRows.map Grid.ofRows
private theorem box30312_15_gram46_left_eq : splitChild? row30312Orientation.signs box30312_15_gram46_run0 0 0 5 11 (-92875839221070) false = box30312_15_gram46_left := by decide +kernel

private def box30312_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram46_run0 0 0 5 11 (-92875839221070) true).map Grid.toRows)
private def box30312_15_gram46_right : Option (Grid 12) := box30312_15_gram46_rightRows.map Grid.ofRows
private theorem box30312_15_gram46_right_eq : splitChild? row30312Orientation.signs box30312_15_gram46_run0 0 0 5 11 (-92875839221070) true = box30312_15_gram46_right := by decide +kernel

private def box30312_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram46_left.bind (run row30312Orientation.signs 3 0x51b991b5b165))).map Grid.toRows)
private def box30312_15_gram47_run0 : Option (Grid 12) := box30312_15_gram47_run0Rows.map Grid.ofRows
private theorem box30312_15_gram47_run0_eq : (box30312_15_gram46_left.bind (run row30312Orientation.signs 3 0x51b991b5b165)) = box30312_15_gram47_run0 := by decide +kernel

private theorem box30312_15_gram47_run : box30312_15_gram46_left.bind (run row30312Orientation.signs 3 0x51b991b5b165) = box30312_15_gram47_run0 :=
  box30312_15_gram47_run0_eq

def box30312_15_gram47 : Tree 12 := .close 3 0x51b991b5b165
private theorem box30312_15_gram47_checked : box30312_15_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram47_run (by decide +kernel)

private def box30312_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram46_right.bind (run row30312Orientation.signs 32 0x43a87492a3929372637242713210317674926372321031766372321031766372321042713120321031b7b372a491b2a972a5a975ba61a76193b797b5a1b5b195))).map Grid.toRows)
private def box30312_15_gram48_run0 : Option (Grid 12) := box30312_15_gram48_run0Rows.map Grid.ofRows
private theorem box30312_15_gram48_run0_eq : (box30312_15_gram46_right.bind (run row30312Orientation.signs 32 0x43a87492a3929372637242713210317674926372321031766372321031766372321042713120321031b7b372a491b2a972a5a975ba61a76193b797b5a1b5b195)) = box30312_15_gram48_run0 := by decide +kernel

private theorem box30312_15_gram48_run : box30312_15_gram46_right.bind (run row30312Orientation.signs 32 0x43a87492a3929372637242713210317674926372321031766372321031766372321042713120321031b7b372a491b2a972a5a975ba61a76193b797b5a1b5b195) = box30312_15_gram48_run0 :=
  box30312_15_gram48_run0_eq

private def box30312_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram48_run0 0 0 5 6 (95482523002966) false).map Grid.toRows)
private def box30312_15_gram48_left : Option (Grid 12) := box30312_15_gram48_leftRows.map Grid.ofRows
private theorem box30312_15_gram48_left_eq : splitChild? row30312Orientation.signs box30312_15_gram48_run0 0 0 5 6 (95482523002966) false = box30312_15_gram48_left := by decide +kernel

private def box30312_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram48_run0 0 0 5 6 (95482523002966) true).map Grid.toRows)
private def box30312_15_gram48_right : Option (Grid 12) := box30312_15_gram48_rightRows.map Grid.ofRows
private theorem box30312_15_gram48_right_eq : splitChild? row30312Orientation.signs box30312_15_gram48_run0 0 0 5 6 (95482523002966) true = box30312_15_gram48_right := by decide +kernel

private def box30312_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram48_left.bind (run row30312Orientation.signs 32 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a87492a3929372743242713120321082a943a8b2763176a39293726372743276b1a4914271975131203210317672a5a975a1759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_15_gram49_run0 : Option (Grid 12) := box30312_15_gram49_run0Rows.map Grid.ofRows
private theorem box30312_15_gram49_run0_eq : (box30312_15_gram48_left.bind (run row30312Orientation.signs 32 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a87492a3929372743242713120321082a943a8b2763176a39293726372743276b1a4914271975131203210317672a5a975a1759175a765a265b165a16571652165)) = box30312_15_gram49_run0 := by decide +kernel

private def box30312_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram49_run0.bind (run row30312Orientation.signs 32 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a8))).map Grid.toRows)
private def box30312_15_gram49_run32 : Option (Grid 12) := box30312_15_gram49_run32Rows.map Grid.ofRows
private theorem box30312_15_gram49_run32_eq : (box30312_15_gram49_run0.bind (run row30312Orientation.signs 32 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a8)) = box30312_15_gram49_run32 := by decide +kernel

private def box30312_15_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram49_run32.bind (run row30312Orientation.signs 22 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b3729372437298428742))).map Grid.toRows)
private def box30312_15_gram49_run64 : Option (Grid 12) := box30312_15_gram49_run64Rows.map Grid.ofRows
private theorem box30312_15_gram49_run64_eq : (box30312_15_gram49_run32.bind (run row30312Orientation.signs 22 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b3729372437298428742)) = box30312_15_gram49_run64 := by decide +kernel

private theorem box30312_15_gram49_run : box30312_15_gram48_left.bind (run row30312Orientation.signs 86 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a87492a3929372743242713120321082a943a8b2763176a39293726372743276b1a4914271975131203210317672a5a975a1759175a765a265b165a16571652165) = box30312_15_gram49_run64 :=
  run_from_eq row30312Orientation.signs 32 54 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a87492a3929372743242713120321082a943a8b2763176a39293726372743276b1a4914271975131203210317672a5a975a1759175a765a265b165a16571652165 box30312_15_gram49_run0_eq (run_from_eq row30312Orientation.signs 32 22 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a8 box30312_15_gram49_run32_eq (box30312_15_gram49_run64_eq))

def box30312_15_gram49 : Tree 12 := .close 86 0x32a992a8a39893b7b397b395a9755394537492744293a7838273984387437492a392b372937243729842874293427432547142719741321082bab8a943a8317663744293824374927432a4716471427143a8537698a4a3847492a392937243727432a47142713120321043a87492a3929372743242713120321082a943a8b2763176a39293726372743276b1a4914271975131203210317672a5a975a1759175a765a265b165a16571652165
private theorem box30312_15_gram49_checked : box30312_15_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram49_run (by decide +kernel)

private def box30312_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram48_right.bind (run row30312Orientation.signs 27 0xa754a483a39293724372a491749154914271a761a36197517651925132103176217672a5a17591756175a765a265a165716563727651))).map Grid.toRows)
private def box30312_15_gram50_run0 : Option (Grid 12) := box30312_15_gram50_run0Rows.map Grid.ofRows
private theorem box30312_15_gram50_run0_eq : (box30312_15_gram48_right.bind (run row30312Orientation.signs 27 0xa754a483a39293724372a491749154914271a761a36197517651925132103176217672a5a17591756175a765a265a165716563727651)) = box30312_15_gram50_run0 := by decide +kernel

private theorem box30312_15_gram50_run : box30312_15_gram48_right.bind (run row30312Orientation.signs 27 0xa754a483a39293724372a491749154914271a761a36197517651925132103176217672a5a17591756175a765a265a165716563727651) = box30312_15_gram50_run0 :=
  box30312_15_gram50_run0_eq

def box30312_15_gram50 : Tree 12 := .close 27 0xa754a483a39293724372a491749154914271a761a36197517651925132103176217672a5a17591756175a765a265a165716563727651
private theorem box30312_15_gram50_checked : box30312_15_gram50.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram50_run (by decide +kernel)

def box30312_15_gram48 : Tree 12 := .split 32 0x43a87492a3929372637242713210317674926372321031766372321031766372321042713120321031b7b372a491b2a972a5a975ba61a76193b797b5a1b5b195 5 6 (95482523002966) box30312_15_gram49 box30312_15_gram50
private theorem box30312_15_gram48_checked : box30312_15_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram48_run box30312_15_gram48_left_eq box30312_15_gram48_right_eq box30312_15_gram49_checked box30312_15_gram50_checked

def box30312_15_gram46 : Tree 12 := .split 7 0x9175b16571652165657171657651 5 11 (-92875839221070) box30312_15_gram47 box30312_15_gram48
private theorem box30312_15_gram46_checked : box30312_15_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram46_run box30312_15_gram46_left_eq box30312_15_gram46_right_eq box30312_15_gram47_checked box30312_15_gram48_checked

private def box30312_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram45_right.bind (run row30312Orientation.signs 9 0x31203270b372b2a972a5a9752165ba61a761))).map Grid.toRows)
private def box30312_15_gram51_run0 : Option (Grid 12) := box30312_15_gram51_run0Rows.map Grid.ofRows
private theorem box30312_15_gram51_run0_eq : (box30312_15_gram45_right.bind (run row30312Orientation.signs 9 0x31203270b372b2a972a5a9752165ba61a761)) = box30312_15_gram51_run0 := by decide +kernel

private theorem box30312_15_gram51_run : box30312_15_gram45_right.bind (run row30312Orientation.signs 9 0x31203270b372b2a972a5a9752165ba61a761) = box30312_15_gram51_run0 :=
  box30312_15_gram51_run0_eq

private def box30312_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram51_run0 0 0 5 11 (-93031908571022) false).map Grid.toRows)
private def box30312_15_gram51_left : Option (Grid 12) := box30312_15_gram51_leftRows.map Grid.ofRows
private theorem box30312_15_gram51_left_eq : splitChild? row30312Orientation.signs box30312_15_gram51_run0 0 0 5 11 (-93031908571022) false = box30312_15_gram51_left := by decide +kernel

private def box30312_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram51_run0 0 0 5 11 (-93031908571022) true).map Grid.toRows)
private def box30312_15_gram51_right : Option (Grid 12) := box30312_15_gram51_rightRows.map Grid.ofRows
private theorem box30312_15_gram51_right_eq : splitChild? row30312Orientation.signs box30312_15_gram51_run0 0 0 5 11 (-93031908571022) true = box30312_15_gram51_right := by decide +kernel

private def box30312_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram51_left.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5a295a97598a47492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b13120321093b731b7a7b597b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_15_gram52_run0 : Option (Grid 12) := box30312_15_gram52_run0Rows.map Grid.ofRows
private theorem box30312_15_gram52_run0_eq : (box30312_15_gram51_left.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5a295a97598a47492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b13120321093b731b7a7b597b5a1b591b5b195b165)) = box30312_15_gram52_run0 := by decide +kernel

private def box30312_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram52_run0.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5))).map Grid.toRows)
private def box30312_15_gram52_run32 : Option (Grid 12) := box30312_15_gram52_run32Rows.map Grid.ofRows
private theorem box30312_15_gram52_run32_eq : (box30312_15_gram52_run0.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5)) = box30312_15_gram52_run32 := by decide +kernel

private def box30312_15_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram52_run32.bind (run row30312Orientation.signs 23 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a384))).map Grid.toRows)
private def box30312_15_gram52_run64 : Option (Grid 12) := box30312_15_gram52_run64Rows.map Grid.ofRows
private theorem box30312_15_gram52_run64_eq : (box30312_15_gram52_run32.bind (run row30312Orientation.signs 23 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a384)) = box30312_15_gram52_run64 := by decide +kernel

private theorem box30312_15_gram52_run : box30312_15_gram51_left.bind (run row30312Orientation.signs 87 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5a295a97598a47492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b13120321093b731b7a7b597b5a1b591b5b195b165) = box30312_15_gram52_run64 :=
  run_from_eq row30312Orientation.signs 32 55 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5a295a97598a47492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b13120321093b731b7a7b597b5a1b591b5b195b165 box30312_15_gram52_run0_eq (run_from_eq row30312Orientation.signs 32 23 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5 box30312_15_gram52_run32_eq (box30312_15_gram52_run64_eq))

def box30312_15_gram52 : Tree 12 := .close 87 0x92739243937243729742934274324271321043a83176a475a384637442937492437274326471427154b943a8a3847492a392439293727432b471a471427143a8a4987492a392934274324271321043a831769275a3929372637293427432a49142713120321043a8317692a572a5a295a97598a47492a39243929372637276b1a4914271a76131203210317672a5a2957195a975637276b174b13120321093b731b7a7b597b5a1b591b5b195b165
private theorem box30312_15_gram52_checked : box30312_15_gram52.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram52_run (by decide +kernel)

private def box30312_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram51_right.bind (run row30312Orientation.signs 17 0x31207492427132707492b372703242717021b2a9a975ba6174b9a7b597b5a1b5b195))).map Grid.toRows)
private def box30312_15_gram53_run0 : Option (Grid 12) := box30312_15_gram53_run0Rows.map Grid.ofRows
private theorem box30312_15_gram53_run0_eq : (box30312_15_gram51_right.bind (run row30312Orientation.signs 17 0x31207492427132707492b372703242717021b2a9a975ba6174b9a7b597b5a1b5b195)) = box30312_15_gram53_run0 := by decide +kernel

private theorem box30312_15_gram53_run : box30312_15_gram51_right.bind (run row30312Orientation.signs 17 0x31207492427132707492b372703242717021b2a9a975ba6174b9a7b597b5a1b5b195) = box30312_15_gram53_run0 :=
  box30312_15_gram53_run0_eq

private def box30312_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram53_run0 0 0 5 6 (95700355818741) false).map Grid.toRows)
private def box30312_15_gram53_left : Option (Grid 12) := box30312_15_gram53_leftRows.map Grid.ofRows
private theorem box30312_15_gram53_left_eq : splitChild? row30312Orientation.signs box30312_15_gram53_run0 0 0 5 6 (95700355818741) false = box30312_15_gram53_left := by decide +kernel

private def box30312_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram53_run0 0 0 5 6 (95700355818741) true).map Grid.toRows)
private def box30312_15_gram53_right : Option (Grid 12) := box30312_15_gram53_rightRows.map Grid.ofRows
private theorem box30312_15_gram53_right_eq : splitChild? row30312Orientation.signs box30312_15_gram53_run0 0 0 5 6 (95700355818741) true = box30312_15_gram53_right := by decide +kernel

private def box30312_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram53_left.bind (run row30312Orientation.signs 32 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a47142713120321031767492637242713120321093b73176749263724271327074927062605276b1427170215021312072a5a975a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_15_gram54_run0 : Option (Grid 12) := box30312_15_gram54_run0Rows.map Grid.ofRows
private theorem box30312_15_gram54_run0_eq : (box30312_15_gram53_left.bind (run row30312Orientation.signs 32 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a47142713120321031767492637242713120321093b73176749263724271327074927062605276b1427170215021312072a5a975a765a265b165a165716521656152)) = box30312_15_gram54_run0 := by decide +kernel

private def box30312_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram54_run0.bind (run row30312Orientation.signs 32 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a471))).map Grid.toRows)
private def box30312_15_gram54_run32 : Option (Grid 12) := box30312_15_gram54_run32Rows.map Grid.ofRows
private theorem box30312_15_gram54_run32_eq : (box30312_15_gram54_run0.bind (run row30312Orientation.signs 32 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a471)) = box30312_15_gram54_run32 := by decide +kernel

private def box30312_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram54_run32.bind (run row30312Orientation.signs 29 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a39293723172))).map Grid.toRows)
private def box30312_15_gram54_run64 : Option (Grid 12) := box30312_15_gram54_run64Rows.map Grid.ofRows
private theorem box30312_15_gram54_run64_eq : (box30312_15_gram54_run32.bind (run row30312Orientation.signs 29 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a39293723172)) = box30312_15_gram54_run64 := by decide +kernel

private theorem box30312_15_gram54_run : box30312_15_gram53_left.bind (run row30312Orientation.signs 93 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a47142713120321031767492637242713120321093b73176749263724271327074927062605276b1427170215021312072a5a975a765a265b165a165716521656152) = box30312_15_gram54_run64 :=
  run_from_eq row30312Orientation.signs 32 61 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a47142713120321031767492637242713120321093b73176749263724271327074927062605276b1427170215021312072a5a975a765a265b165a165716521656152 box30312_15_gram54_run0_eq (run_from_eq row30312Orientation.signs 32 29 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a471 box30312_15_gram54_run32_eq (box30312_15_gram54_run64_eq))

def box30312_15_gram54 : Tree 12 := .close 93 0x729442939273749293729742934274324271321043a8317663747492a392937243727432a471647142713120321043a8a3847492a392937231727432a47142713120321043a87492a3929372437231727432a47142713120321043a8a3929372437231727432a4713120321043a87492a392937243723172a47142713120321031767492637242713120321093b73176749263724271327074927062605276b1427170215021312072a5a975a765a265b165a165716521656152
private theorem box30312_15_gram54_checked : box30312_15_gram54.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram54_run (by decide +kernel)

private def box30312_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram53_right.bind (run row30312Orientation.signs 32 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6b276317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_15_gram55_run0 : Option (Grid 12) := box30312_15_gram55_run0Rows.map Grid.ofRows
private theorem box30312_15_gram55_run0_eq : (box30312_15_gram53_right.bind (run row30312Orientation.signs 32 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6b276317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152)) = box30312_15_gram55_run0 := by decide +kernel

private def box30312_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram55_run0.bind (run row30312Orientation.signs 19 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6))).map Grid.toRows)
private def box30312_15_gram55_run32 : Option (Grid 12) := box30312_15_gram55_run32Rows.map Grid.ofRows
private theorem box30312_15_gram55_run32_eq : (box30312_15_gram55_run0.bind (run row30312Orientation.signs 19 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6)) = box30312_15_gram55_run32 := by decide +kernel

private theorem box30312_15_gram55_run : box30312_15_gram53_right.bind (run row30312Orientation.signs 51 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6b276317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152) = box30312_15_gram55_run32 :=
  run_from_eq row30312Orientation.signs 32 19 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6b276317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152 box30312_15_gram55_run0_eq (box30312_15_gram55_run32_eq)

def box30312_15_gram55 : Tree 12 := .close 51 0x82744293748387437492748243829372437287428732427182313120321082ba81bab8a982a6b276317692a572a5a975a76598a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152
private theorem box30312_15_gram55_checked : box30312_15_gram55.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram55_run (by decide +kernel)

def box30312_15_gram53 : Tree 12 := .split 17 0x31207492427132707492b372703242717021b2a9a975ba6174b9a7b597b5a1b5b195 5 6 (95700355818741) box30312_15_gram54 box30312_15_gram55
private theorem box30312_15_gram53_checked : box30312_15_gram53.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram53_run box30312_15_gram53_left_eq box30312_15_gram53_right_eq box30312_15_gram54_checked box30312_15_gram55_checked

def box30312_15_gram51 : Tree 12 := .split 9 0x31203270b372b2a972a5a9752165ba61a761 5 11 (-93031908571022) box30312_15_gram52 box30312_15_gram53
private theorem box30312_15_gram51_checked : box30312_15_gram51.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram51_run box30312_15_gram51_left_eq box30312_15_gram51_right_eq box30312_15_gram52_checked box30312_15_gram53_checked

def box30312_15_gram45 : Tree 12 := .split 9 0x425174b954b9b4a964a9a265b16571656152 1 6 (21862382862960) box30312_15_gram46 box30312_15_gram51
private theorem box30312_15_gram45_checked : box30312_15_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram45_run box30312_15_gram45_left_eq box30312_15_gram45_right_eq box30312_15_gram46_checked box30312_15_gram51_checked

private def box30312_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram44_right.bind (run row30312Orientation.signs 2 0x61756152))).map Grid.toRows)
private def box30312_15_gram56_run0 : Option (Grid 12) := box30312_15_gram56_run0Rows.map Grid.ofRows
private theorem box30312_15_gram56_run0_eq : (box30312_15_gram44_right.bind (run row30312Orientation.signs 2 0x61756152)) = box30312_15_gram56_run0 := by decide +kernel

private theorem box30312_15_gram56_run : box30312_15_gram44_right.bind (run row30312Orientation.signs 2 0x61756152) = box30312_15_gram56_run0 :=
  box30312_15_gram56_run0_eq

def box30312_15_gram56 : Tree 12 := .close 2 0x61756152
private theorem box30312_15_gram56_checked : box30312_15_gram56.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram56_run (by decide +kernel)

def box30312_15_gram44 : Tree 12 := .split 1 0xb195 5 6 (108258883324701) box30312_15_gram45 box30312_15_gram56
private theorem box30312_15_gram44_checked : box30312_15_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram44_run box30312_15_gram44_left_eq box30312_15_gram44_right_eq box30312_15_gram45_checked box30312_15_gram56_checked

private def box30312_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram43_right.bind (run row30312Orientation.signs 2 0x95b797b5))).map Grid.toRows)
private def box30312_15_gram57_run0 : Option (Grid 12) := box30312_15_gram57_run0Rows.map Grid.ofRows
private theorem box30312_15_gram57_run0_eq : (box30312_15_gram43_right.bind (run row30312Orientation.signs 2 0x95b797b5)) = box30312_15_gram57_run0 := by decide +kernel

private theorem box30312_15_gram57_run : box30312_15_gram43_right.bind (run row30312Orientation.signs 2 0x95b797b5) = box30312_15_gram57_run0 :=
  box30312_15_gram57_run0_eq

def box30312_15_gram57 : Tree 12 := .close 2 0x95b797b5
private theorem box30312_15_gram57_checked : box30312_15_gram57.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram57_run (by decide +kernel)

def box30312_15_gram43 : Tree 12 := .split 2 0x65716175 5 11 (-71980063031882) box30312_15_gram44 box30312_15_gram57
theorem box30312_15_gram43_checked : box30312_15_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram43_run box30312_15_gram43_left_eq box30312_15_gram43_right_eq box30312_15_gram44_checked box30312_15_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
