module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.Bounds

/-! # Gram checks for row 30312 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram11_left.bind (run row30312Orientation.signs 2 0x90515061))).map Grid.toRows)
private def box30312_13_gram12_run0 : Option (Grid 12) := box30312_13_gram12_run0Rows.map Grid.ofRows
private theorem box30312_13_gram12_run0_eq : (box30312_13_gram11_left.bind (run row30312Orientation.signs 2 0x90515061)) = box30312_13_gram12_run0 := by decide +kernel

private theorem box30312_13_gram12_run : box30312_13_gram11_left.bind (run row30312Orientation.signs 2 0x90515061) = box30312_13_gram12_run0 :=
  box30312_13_gram12_run0_eq

private def box30312_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram12_run0 0 0 5 6 (60613995587866) false).map Grid.toRows)
private def box30312_13_gram12_left : Option (Grid 12) := box30312_13_gram12_leftRows.map Grid.ofRows
private theorem box30312_13_gram12_left_eq : splitChild? row30312Orientation.signs box30312_13_gram12_run0 0 0 5 6 (60613995587866) false = box30312_13_gram12_left := by decide +kernel

private def box30312_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram12_run0 0 0 5 6 (60613995587866) true).map Grid.toRows)
private def box30312_13_gram12_right : Option (Grid 12) := box30312_13_gram12_rightRows.map Grid.ofRows
private theorem box30312_13_gram12_right_eq : splitChild? row30312Orientation.signs box30312_13_gram12_run0 0 0 5 6 (60613995587866) true = box30312_13_gram12_right := by decide +kernel

private def box30312_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram12_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_13_gram13_run0 : Option (Grid 12) := box30312_13_gram13_run0Rows.map Grid.ofRows
private theorem box30312_13_gram13_run0_eq : (box30312_13_gram12_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_13_gram13_run0 := by decide +kernel

private theorem box30312_13_gram13_run : box30312_13_gram12_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_13_gram13_run0 :=
  box30312_13_gram13_run0_eq

def box30312_13_gram13 : Tree 12 := .close 1 0xa652
private theorem box30312_13_gram13_checked : box30312_13_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram13_run (by decide +kernel)

private def box30312_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram12_right.bind (run row30312Orientation.signs 12 0xb372b4a964a9b2a9ba6172a5a9759175a765a26571652165))).map Grid.toRows)
private def box30312_13_gram14_run0 : Option (Grid 12) := box30312_13_gram14_run0Rows.map Grid.ofRows
private theorem box30312_13_gram14_run0_eq : (box30312_13_gram12_right.bind (run row30312Orientation.signs 12 0xb372b4a964a9b2a9ba6172a5a9759175a765a26571652165)) = box30312_13_gram14_run0 := by decide +kernel

private theorem box30312_13_gram14_run : box30312_13_gram12_right.bind (run row30312Orientation.signs 12 0xb372b4a964a9b2a9ba6172a5a9759175a765a26571652165) = box30312_13_gram14_run0 :=
  box30312_13_gram14_run0_eq

private def box30312_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram14_run0 0 0 5 11 (-92376638754585) false).map Grid.toRows)
private def box30312_13_gram14_left : Option (Grid 12) := box30312_13_gram14_leftRows.map Grid.ofRows
private theorem box30312_13_gram14_left_eq : splitChild? row30312Orientation.signs box30312_13_gram14_run0 0 0 5 11 (-92376638754585) false = box30312_13_gram14_left := by decide +kernel

private def box30312_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram14_run0 0 0 5 11 (-92376638754585) true).map Grid.toRows)
private def box30312_13_gram14_right : Option (Grid 12) := box30312_13_gram14_rightRows.map Grid.ofRows
private theorem box30312_13_gram14_right_eq : splitChild? row30312Orientation.signs box30312_13_gram14_run0 0 0 5 11 (-92376638754585) true = box30312_13_gram14_right := by decide +kernel

private def box30312_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram14_left.bind (run row30312Orientation.signs 32 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8317692a572a5a9757492a3929372637276b1a4914271a761425131203210317621a57195a975637276b174b154b1321074b993b731b797b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_13_gram15_run0 : Option (Grid 12) := box30312_13_gram15_run0Rows.map Grid.ofRows
private theorem box30312_13_gram15_run0_eq : (box30312_13_gram14_left.bind (run row30312Orientation.signs 32 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8317692a572a5a9757492a3929372637276b1a4914271a761425131203210317621a57195a975637276b174b154b1321074b993b731b797b5a1b591b5b1a5b195)) = box30312_13_gram15_run0 := by decide +kernel

private def box30312_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram15_run0.bind (run row30312Orientation.signs 15 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8))).map Grid.toRows)
private def box30312_13_gram15_run32 : Option (Grid 12) := box30312_13_gram15_run32Rows.map Grid.ofRows
private theorem box30312_13_gram15_run32_eq : (box30312_13_gram15_run0.bind (run row30312Orientation.signs 15 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8)) = box30312_13_gram15_run32 := by decide +kernel

private theorem box30312_13_gram15_run : box30312_13_gram14_left.bind (run row30312Orientation.signs 47 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8317692a572a5a9757492a3929372637276b1a4914271a761425131203210317621a57195a975637276b174b154b1321074b993b731b797b5a1b591b5b1a5b195) = box30312_13_gram15_run32 :=
  run_from_eq row30312Orientation.signs 32 15 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8317692a572a5a9757492a3929372637276b1a4914271a761425131203210317621a57195a975637276b174b154b1321074b993b731b797b5a1b591b5b1a5b195 box30312_13_gram15_run0_eq (box30312_13_gram15_run32_eq)

def box30312_13_gram15 : Tree 12 := .close 47 0x43a8a384a49343929342a471427143a8a392937293427432a491321043a8317692a572a5a9757492a3929372637276b1a4914271a761425131203210317621a57195a975637276b174b154b1321074b993b731b797b5a1b591b5b1a5b195
private theorem box30312_13_gram15_checked : box30312_13_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram15_run (by decide +kernel)

private def box30312_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram14_right.bind (run row30312Orientation.signs 15 0x329093b7b37290a1b265a09290a13270b2a9a092ba6174b997b5a1b5b195))).map Grid.toRows)
private def box30312_13_gram16_run0 : Option (Grid 12) := box30312_13_gram16_run0Rows.map Grid.ofRows
private theorem box30312_13_gram16_run0_eq : (box30312_13_gram14_right.bind (run row30312Orientation.signs 15 0x329093b7b37290a1b265a09290a13270b2a9a092ba6174b997b5a1b5b195)) = box30312_13_gram16_run0 := by decide +kernel

private theorem box30312_13_gram16_run : box30312_13_gram14_right.bind (run row30312Orientation.signs 15 0x329093b7b37290a1b265a09290a13270b2a9a092ba6174b997b5a1b5b195) = box30312_13_gram16_run0 :=
  box30312_13_gram16_run0_eq

private def box30312_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram16_run0 0 0 1 6 (-4387768340821) false).map Grid.toRows)
private def box30312_13_gram16_left : Option (Grid 12) := box30312_13_gram16_leftRows.map Grid.ofRows
private theorem box30312_13_gram16_left_eq : splitChild? row30312Orientation.signs box30312_13_gram16_run0 0 0 1 6 (-4387768340821) false = box30312_13_gram16_left := by decide +kernel

private def box30312_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram16_run0 0 0 1 6 (-4387768340821) true).map Grid.toRows)
private def box30312_13_gram16_right : Option (Grid 12) := box30312_13_gram16_rightRows.map Grid.ofRows
private theorem box30312_13_gram16_right_eq : splitChild? row30312Orientation.signs box30312_13_gram16_run0 0 0 1 6 (-4387768340821) true = box30312_13_gram16_right := by decide +kernel

private def box30312_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram16_left.bind (run row30312Orientation.signs 9 0x32103176637276b1321031b7b16571652165))).map Grid.toRows)
private def box30312_13_gram17_run0 : Option (Grid 12) := box30312_13_gram17_run0Rows.map Grid.ofRows
private theorem box30312_13_gram17_run0_eq : (box30312_13_gram16_left.bind (run row30312Orientation.signs 9 0x32103176637276b1321031b7b16571652165)) = box30312_13_gram17_run0 := by decide +kernel

private theorem box30312_13_gram17_run : box30312_13_gram16_left.bind (run row30312Orientation.signs 9 0x32103176637276b1321031b7b16571652165) = box30312_13_gram17_run0 :=
  box30312_13_gram17_run0_eq

private def box30312_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram17_run0 0 0 5 6 (71717927244090) false).map Grid.toRows)
private def box30312_13_gram17_left : Option (Grid 12) := box30312_13_gram17_leftRows.map Grid.ofRows
private theorem box30312_13_gram17_left_eq : splitChild? row30312Orientation.signs box30312_13_gram17_run0 0 0 5 6 (71717927244090) false = box30312_13_gram17_left := by decide +kernel

private def box30312_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram17_run0 0 0 5 6 (71717927244090) true).map Grid.toRows)
private def box30312_13_gram17_right : Option (Grid 12) := box30312_13_gram17_rightRows.map Grid.ofRows
private theorem box30312_13_gram17_right_eq : splitChild? row30312Orientation.signs box30312_13_gram17_run0 0 0 5 6 (71717927244090) true = box30312_13_gram17_right := by decide +kernel

private def box30312_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram17_left.bind (run row30312Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box30312_13_gram18_run0 : Option (Grid 12) := box30312_13_gram18_run0Rows.map Grid.ofRows
private theorem box30312_13_gram18_run0_eq : (box30312_13_gram17_left.bind (run row30312Orientation.signs 2 0xa652a265)) = box30312_13_gram18_run0 := by decide +kernel

private theorem box30312_13_gram18_run : box30312_13_gram17_left.bind (run row30312Orientation.signs 2 0xa652a265) = box30312_13_gram18_run0 :=
  box30312_13_gram18_run0_eq

def box30312_13_gram18 : Tree 12 := .close 2 0xa652a265
private theorem box30312_13_gram18_checked : box30312_13_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram18_run (by decide +kernel)

private def box30312_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram17_right.bind (run row30312Orientation.signs 32 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a9b276317672a5a975a1759175a765a265b165a1657165216563727651))).map Grid.toRows)
private def box30312_13_gram19_run0 : Option (Grid 12) := box30312_13_gram19_run0Rows.map Grid.ofRows
private theorem box30312_13_gram19_run0_eq : (box30312_13_gram17_right.bind (run row30312Orientation.signs 32 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a9b276317672a5a975a1759175a765a265b165a1657165216563727651)) = box30312_13_gram19_run0 := by decide +kernel

private def box30312_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram19_run0.bind (run row30312Orientation.signs 10 0x91849174983274324271321082ba81bab8a943a8))).map Grid.toRows)
private def box30312_13_gram19_run32 : Option (Grid 12) := box30312_13_gram19_run32Rows.map Grid.ofRows
private theorem box30312_13_gram19_run32_eq : (box30312_13_gram19_run0.bind (run row30312Orientation.signs 10 0x91849174983274324271321082ba81bab8a943a8)) = box30312_13_gram19_run32 := by decide +kernel

private theorem box30312_13_gram19_run : box30312_13_gram17_right.bind (run row30312Orientation.signs 42 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a9b276317672a5a975a1759175a765a265b165a1657165216563727651) = box30312_13_gram19_run32 :=
  run_from_eq row30312Orientation.signs 32 10 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a9b276317672a5a975a1759175a765a265b165a1657165216563727651 box30312_13_gram19_run0_eq (box30312_13_gram19_run32_eq)

def box30312_13_gram19 : Tree 12 := .close 42 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a9b276317672a5a975a1759175a765a265b165a1657165216563727651
private theorem box30312_13_gram19_checked : box30312_13_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box30312_13_gram19_run (by decide +kernel)

def box30312_13_gram17 : Tree 12 := .split 9 0x32103176637276b1321031b7b16571652165 5 6 (71717927244090) box30312_13_gram18 box30312_13_gram19
private theorem box30312_13_gram17_checked : box30312_13_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram17_run box30312_13_gram17_left_eq box30312_13_gram17_right_eq box30312_13_gram18_checked box30312_13_gram19_checked

private def box30312_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram16_right.bind (run row30312Orientation.signs 10 0x31766372312032103176637272a5216576b1a761))).map Grid.toRows)
private def box30312_13_gram20_run0 : Option (Grid 12) := box30312_13_gram20_run0Rows.map Grid.ofRows
private theorem box30312_13_gram20_run0_eq : (box30312_13_gram16_right.bind (run row30312Orientation.signs 10 0x31766372312032103176637272a5216576b1a761)) = box30312_13_gram20_run0 := by decide +kernel

private theorem box30312_13_gram20_run : box30312_13_gram16_right.bind (run row30312Orientation.signs 10 0x31766372312032103176637272a5216576b1a761) = box30312_13_gram20_run0 :=
  box30312_13_gram20_run0_eq

private def box30312_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram20_run0 0 0 5 6 (71717927244090) false).map Grid.toRows)
private def box30312_13_gram20_left : Option (Grid 12) := box30312_13_gram20_leftRows.map Grid.ofRows
private theorem box30312_13_gram20_left_eq : splitChild? row30312Orientation.signs box30312_13_gram20_run0 0 0 5 6 (71717927244090) false = box30312_13_gram20_left := by decide +kernel

private def box30312_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram20_run0 0 0 5 6 (71717927244090) true).map Grid.toRows)
private def box30312_13_gram20_right : Option (Grid 12) := box30312_13_gram20_rightRows.map Grid.ofRows
private theorem box30312_13_gram20_right_eq : splitChild? row30312Orientation.signs box30312_13_gram20_run0 0 0 5 6 (71717927244090) true = box30312_13_gram20_right := by decide +kernel

private def box30312_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram20_left.bind (run row30312Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box30312_13_gram21_run0 : Option (Grid 12) := box30312_13_gram21_run0Rows.map Grid.ofRows
private theorem box30312_13_gram21_run0_eq : (box30312_13_gram20_left.bind (run row30312Orientation.signs 2 0xa652a265)) = box30312_13_gram21_run0 := by decide +kernel

private theorem box30312_13_gram21_run : box30312_13_gram20_left.bind (run row30312Orientation.signs 2 0xa652a265) = box30312_13_gram21_run0 :=
  box30312_13_gram21_run0_eq

def box30312_13_gram21 : Tree 12 := .close 2 0xa652a265
private theorem box30312_13_gram21_checked : box30312_13_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram21_run (by decide +kernel)

private def box30312_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram20_right.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492a39293727432a49142713120321043a8317672a5a975a76598a47492a3929372637276b1a4914271ba613120321072a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_13_gram22_run0 : Option (Grid 12) := box30312_13_gram22_run0Rows.map Grid.ofRows
private theorem box30312_13_gram22_run0_eq : (box30312_13_gram20_right.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492a39293727432a49142713120321043a8317672a5a975a76598a47492a3929372637276b1a4914271ba613120321072a5a9759175a765a265b165a16571652165)) = box30312_13_gram22_run0 := by decide +kernel

private def box30312_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram22_run0.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492))).map Grid.toRows)
private def box30312_13_gram22_run32 : Option (Grid 12) := box30312_13_gram22_run32Rows.map Grid.ofRows
private theorem box30312_13_gram22_run32_eq : (box30312_13_gram22_run0.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492)) = box30312_13_gram22_run32 := by decide +kernel

private def box30312_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram22_run32.bind (run row30312Orientation.signs 10 0x74324271321074b9b4a943a8b4a63176a475a384))).map Grid.toRows)
private def box30312_13_gram22_run64 : Option (Grid 12) := box30312_13_gram22_run64Rows.map Grid.ofRows
private theorem box30312_13_gram22_run64_eq : (box30312_13_gram22_run32.bind (run row30312Orientation.signs 10 0x74324271321074b9b4a943a8b4a63176a475a384)) = box30312_13_gram22_run64 := by decide +kernel

private theorem box30312_13_gram22_run : box30312_13_gram20_right.bind (run row30312Orientation.signs 74 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492a39293727432a49142713120321043a8317672a5a975a76598a47492a3929372637276b1a4914271ba613120321072a5a9759175a765a265b165a16571652165) = box30312_13_gram22_run64 :=
  run_from_eq row30312Orientation.signs 32 42 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492a39293727432a49142713120321043a8317672a5a975a76598a47492a3929372637276b1a4914271ba613120321072a5a9759175a765a265b165a16571652165 box30312_13_gram22_run0_eq (run_from_eq row30312Orientation.signs 32 10 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492 box30312_13_gram22_run32_eq (box30312_13_gram22_run64_eq))

def box30312_13_gram22 : Tree 12 := .close 74 0x74324271321074b9b4a943a8b4a63176a475a38463745493a4837492a3929372437293427432647154714271321054b943a85376a3847492637243727432a4714271b4a943a874927432a471427143a8a4987492a39293727432a49142713120321043a8317672a5a975a76598a47492a3929372637276b1a4914271ba613120321072a5a9759175a765a265b165a16571652165
private theorem box30312_13_gram22_checked : box30312_13_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box30312_13_gram22_run (by decide +kernel)

def box30312_13_gram20 : Tree 12 := .split 10 0x31766372312032103176637272a5216576b1a761 5 6 (71717927244090) box30312_13_gram21 box30312_13_gram22
private theorem box30312_13_gram20_checked : box30312_13_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram20_run box30312_13_gram20_left_eq box30312_13_gram20_right_eq box30312_13_gram21_checked box30312_13_gram22_checked

def box30312_13_gram16 : Tree 12 := .split 15 0x329093b7b37290a1b265a09290a13270b2a9a092ba6174b997b5a1b5b195 1 6 (-4387768340821) box30312_13_gram17 box30312_13_gram20
private theorem box30312_13_gram16_checked : box30312_13_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram16_run box30312_13_gram16_left_eq box30312_13_gram16_right_eq box30312_13_gram17_checked box30312_13_gram20_checked

def box30312_13_gram14 : Tree 12 := .split 12 0xb372b4a964a9b2a9ba6172a5a9759175a765a26571652165 5 11 (-92376638754585) box30312_13_gram15 box30312_13_gram16
private theorem box30312_13_gram14_checked : box30312_13_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram14_run box30312_13_gram14_left_eq box30312_13_gram14_right_eq box30312_13_gram15_checked box30312_13_gram16_checked

def box30312_13_gram12 : Tree 12 := .split 2 0x90515061 5 6 (60613995587866) box30312_13_gram13 box30312_13_gram14
theorem box30312_13_gram12_checked : box30312_13_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram12_run box30312_13_gram12_left_eq box30312_13_gram12_right_eq box30312_13_gram13_checked box30312_13_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
