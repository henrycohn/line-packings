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
private def box30312_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram11_right.bind (run row30312Orientation.signs 8 0xb372b4a964a9b2a942a9a975ba61a761))).map Grid.toRows)
private def box30312_14_gram25_run0 : Option (Grid 12) := box30312_14_gram25_run0Rows.map Grid.ofRows
private theorem box30312_14_gram25_run0_eq : (box30312_14_gram11_right.bind (run row30312Orientation.signs 8 0xb372b4a964a9b2a942a9a975ba61a761)) = box30312_14_gram25_run0 := by decide +kernel

private theorem box30312_14_gram25_run : box30312_14_gram11_right.bind (run row30312Orientation.signs 8 0xb372b4a964a9b2a942a9a975ba61a761) = box30312_14_gram25_run0 :=
  box30312_14_gram25_run0_eq

private def box30312_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram25_run0 0 0 5 11 (-92706249199803) false).map Grid.toRows)
private def box30312_14_gram25_left : Option (Grid 12) := box30312_14_gram25_leftRows.map Grid.ofRows
private theorem box30312_14_gram25_left_eq : splitChild? row30312Orientation.signs box30312_14_gram25_run0 0 0 5 11 (-92706249199803) false = box30312_14_gram25_left := by decide +kernel

private def box30312_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram25_run0 0 0 5 11 (-92706249199803) true).map Grid.toRows)
private def box30312_14_gram25_right : Option (Grid 12) := box30312_14_gram25_rightRows.map Grid.ofRows
private theorem box30312_14_gram25_right_eq : splitChild? row30312Orientation.signs box30312_14_gram25_run0 0 0 5 11 (-92706249199803) true = box30312_14_gram25_right := by decide +kernel

private def box30312_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram25_left.bind (run row30312Orientation.signs 32 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a39293726372a491427131203210317692a572a5a9756372a7b176b13120321072a521a57195a26565a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_14_gram26_run0 : Option (Grid 12) := box30312_14_gram26_run0Rows.map Grid.ofRows
private theorem box30312_14_gram26_run0_eq : (box30312_14_gram25_left.bind (run row30312Orientation.signs 32 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a39293726372a491427131203210317692a572a5a9756372a7b176b13120321072a521a57195a26565a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195)) = box30312_14_gram26_run0 := by decide +kernel

private def box30312_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram26_run0.bind (run row30312Orientation.signs 26 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a392))).map Grid.toRows)
private def box30312_14_gram26_run32 : Option (Grid 12) := box30312_14_gram26_run32Rows.map Grid.ofRows
private theorem box30312_14_gram26_run32_eq : (box30312_14_gram26_run0.bind (run row30312Orientation.signs 26 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a392)) = box30312_14_gram26_run32 := by decide +kernel

private theorem box30312_14_gram26_run : box30312_14_gram25_left.bind (run row30312Orientation.signs 58 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a39293726372a491427131203210317692a572a5a9756372a7b176b13120321072a521a57195a26565a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195) = box30312_14_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 26 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a39293726372a491427131203210317692a572a5a9756372a7b176b13120321072a521a57195a26565a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195 box30312_14_gram26_run0_eq (box30312_14_gram26_run32_eq)

private def box30312_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram26_run32 0 0 5 6 (65859754905333) false).map Grid.toRows)
private def box30312_14_gram26_left : Option (Grid 12) := box30312_14_gram26_leftRows.map Grid.ofRows
private theorem box30312_14_gram26_left_eq : splitChild? row30312Orientation.signs box30312_14_gram26_run32 0 0 5 6 (65859754905333) false = box30312_14_gram26_left := by decide +kernel

private def box30312_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram26_run32 0 0 5 6 (65859754905333) true).map Grid.toRows)
private def box30312_14_gram26_right : Option (Grid 12) := box30312_14_gram26_rightRows.map Grid.ofRows
private theorem box30312_14_gram26_right_eq : splitChild? row30312Orientation.signs box30312_14_gram26_run32 0 0 5 6 (65859754905333) true = box30312_14_gram26_right := by decide +kernel

private def box30312_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram26_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_14_gram27_run0 : Option (Grid 12) := box30312_14_gram27_run0Rows.map Grid.ofRows
private theorem box30312_14_gram27_run0_eq : (box30312_14_gram26_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_14_gram27_run0 := by decide +kernel

private theorem box30312_14_gram27_run : box30312_14_gram26_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_14_gram27_run0 :=
  box30312_14_gram27_run0_eq

def box30312_14_gram27 : Tree 12 := .close 1 0xa652
private theorem box30312_14_gram27_checked : box30312_14_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram27_run (by decide +kernel)

private def box30312_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram26_right.bind (run row30312Orientation.signs 32 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492a3929372437231727432a47142713120321043a8a498317698a4a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152))).map Grid.toRows)
private def box30312_14_gram28_run0 : Option (Grid 12) := box30312_14_gram28_run0Rows.map Grid.ofRows
private theorem box30312_14_gram28_run0_eq : (box30312_14_gram26_right.bind (run row30312Orientation.signs 32 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492a3929372437231727432a47142713120321043a8a498317698a4a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152)) = box30312_14_gram28_run0 := by decide +kernel

private def box30312_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram28_run0.bind (run row30312Orientation.signs 29 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492))).map Grid.toRows)
private def box30312_14_gram28_run32 : Option (Grid 12) := box30312_14_gram28_run32Rows.map Grid.ofRows
private theorem box30312_14_gram28_run32_eq : (box30312_14_gram28_run0.bind (run row30312Orientation.signs 29 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492)) = box30312_14_gram28_run32 := by decide +kernel

private theorem box30312_14_gram28_run : box30312_14_gram26_right.bind (run row30312Orientation.signs 61 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492a3929372437231727432a47142713120321043a8a498317698a4a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152) = box30312_14_gram28_run32 :=
  run_from_eq row30312Orientation.signs 32 29 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492a3929372437231727432a47142713120321043a8a498317698a4a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152 box30312_14_gram28_run0_eq (box30312_14_gram28_run32_eq)

def box30312_14_gram28 : Tree 12 := .close 61 0xa394a384a483a39293724372974293427432a4714271321043a8a38442937492a39293724372317297427432a47142713120321043a8a3847492a3929372437231727432a47142713120321043a8a498317698a4a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152
private theorem box30312_14_gram28_checked : box30312_14_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram28_run (by decide +kernel)

def box30312_14_gram26 : Tree 12 := .split 58 0x74324271321043a87492a39293729342743242713120321043a8a39293729342743242713120321043a8a498317698a47492a39293726372a491427131203210317692a572a5a9756372a7b176b13120321072a521a57195a26565a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195 5 6 (65859754905333) box30312_14_gram27 box30312_14_gram28
private theorem box30312_14_gram26_checked : box30312_14_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram26_run box30312_14_gram26_left_eq box30312_14_gram26_right_eq box30312_14_gram27_checked box30312_14_gram28_checked

private def box30312_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram25_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b195))).map Grid.toRows)
private def box30312_14_gram29_run0 : Option (Grid 12) := box30312_14_gram29_run0Rows.map Grid.ofRows
private theorem box30312_14_gram29_run0_eq : (box30312_14_gram25_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b195)) = box30312_14_gram29_run0 := by decide +kernel

private theorem box30312_14_gram29_run : box30312_14_gram25_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b195) = box30312_14_gram29_run0 :=
  box30312_14_gram29_run0_eq

private def box30312_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram29_run0 0 0 5 6 (64517108869791) false).map Grid.toRows)
private def box30312_14_gram29_left : Option (Grid 12) := box30312_14_gram29_leftRows.map Grid.ofRows
private theorem box30312_14_gram29_left_eq : splitChild? row30312Orientation.signs box30312_14_gram29_run0 0 0 5 6 (64517108869791) false = box30312_14_gram29_left := by decide +kernel

private def box30312_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram29_run0 0 0 5 6 (64517108869791) true).map Grid.toRows)
private def box30312_14_gram29_right : Option (Grid 12) := box30312_14_gram29_rightRows.map Grid.ofRows
private theorem box30312_14_gram29_right_eq : splitChild? row30312Orientation.signs box30312_14_gram29_run0 0 0 5 6 (64517108869791) true = box30312_14_gram29_right := by decide +kernel

private def box30312_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_14_gram30_run0 : Option (Grid 12) := box30312_14_gram30_run0Rows.map Grid.ofRows
private theorem box30312_14_gram30_run0_eq : (box30312_14_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_14_gram30_run0 := by decide +kernel

private theorem box30312_14_gram30_run : box30312_14_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_14_gram30_run0 :=
  box30312_14_gram30_run0_eq

def box30312_14_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_14_gram30_checked : box30312_14_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram30_run (by decide +kernel)

private def box30312_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram29_right.bind (run row30312Orientation.signs 14 0x93b7b372a0626052502172a591a5a975a765b265a265716521656152))).map Grid.toRows)
private def box30312_14_gram31_run0 : Option (Grid 12) := box30312_14_gram31_run0Rows.map Grid.ofRows
private theorem box30312_14_gram31_run0_eq : (box30312_14_gram29_right.bind (run row30312Orientation.signs 14 0x93b7b372a0626052502172a591a5a975a765b265a265716521656152)) = box30312_14_gram31_run0 := by decide +kernel

private theorem box30312_14_gram31_run : box30312_14_gram29_right.bind (run row30312Orientation.signs 14 0x93b7b372a0626052502172a591a5a975a765b265a265716521656152) = box30312_14_gram31_run0 :=
  box30312_14_gram31_run0_eq

private def box30312_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram31_run0 0 0 1 6 (30470027514431) false).map Grid.toRows)
private def box30312_14_gram31_left : Option (Grid 12) := box30312_14_gram31_leftRows.map Grid.ofRows
private theorem box30312_14_gram31_left_eq : splitChild? row30312Orientation.signs box30312_14_gram31_run0 0 0 1 6 (30470027514431) false = box30312_14_gram31_left := by decide +kernel

private def box30312_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram31_run0 0 0 1 6 (30470027514431) true).map Grid.toRows)
private def box30312_14_gram31_right : Option (Grid 12) := box30312_14_gram31_rightRows.map Grid.ofRows
private theorem box30312_14_gram31_right_eq : splitChild? row30312Orientation.signs box30312_14_gram31_run0 0 0 1 6 (30470027514431) true = box30312_14_gram31_right := by decide +kernel

private def box30312_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram31_left.bind (run row30312Orientation.signs 7 0x90a142713120a165716576b19651))).map Grid.toRows)
private def box30312_14_gram32_run0 : Option (Grid 12) := box30312_14_gram32_run0Rows.map Grid.ofRows
private theorem box30312_14_gram32_run0_eq : (box30312_14_gram31_left.bind (run row30312Orientation.signs 7 0x90a142713120a165716576b19651)) = box30312_14_gram32_run0 := by decide +kernel

private theorem box30312_14_gram32_run : box30312_14_gram31_left.bind (run row30312Orientation.signs 7 0x90a142713120a165716576b19651) = box30312_14_gram32_run0 :=
  box30312_14_gram32_run0_eq

private def box30312_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram32_run0 0 0 5 11 (-82051601376288) false).map Grid.toRows)
private def box30312_14_gram32_left : Option (Grid 12) := box30312_14_gram32_leftRows.map Grid.ofRows
private theorem box30312_14_gram32_left_eq : splitChild? row30312Orientation.signs box30312_14_gram32_run0 0 0 5 11 (-82051601376288) false = box30312_14_gram32_left := by decide +kernel

private def box30312_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram32_run0 0 0 5 11 (-82051601376288) true).map Grid.toRows)
private def box30312_14_gram32_right : Option (Grid 12) := box30312_14_gram32_rightRows.map Grid.ofRows
private theorem box30312_14_gram32_right_eq : splitChild? row30312Orientation.signs box30312_14_gram32_run0 0 0 5 11 (-82051601376288) true = box30312_14_gram32_right := by decide +kernel

private def box30312_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram32_left.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5a97598a47492a3929372637276b1a49142713120321082a63176a7b572a57195a9757492637276b1ba613120321086a931b7a7b597b5a1b591b5b1a5b195b265))).map Grid.toRows)
private def box30312_14_gram33_run0 : Option (Grid 12) := box30312_14_gram33_run0Rows.map Grid.ofRows
private theorem box30312_14_gram33_run0_eq : (box30312_14_gram32_left.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5a97598a47492a3929372637276b1a49142713120321082a63176a7b572a57195a9757492637276b1ba613120321086a931b7a7b597b5a1b591b5b1a5b195b265)) = box30312_14_gram33_run0 := by decide +kernel

private def box30312_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram33_run0.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5))).map Grid.toRows)
private def box30312_14_gram33_run32 : Option (Grid 12) := box30312_14_gram33_run32Rows.map Grid.ofRows
private theorem box30312_14_gram33_run32_eq : (box30312_14_gram33_run0.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5)) = box30312_14_gram33_run32 := by decide +kernel

private def box30312_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram33_run32.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a47142713210))).map Grid.toRows)
private def box30312_14_gram33_run64 : Option (Grid 12) := box30312_14_gram33_run64Rows.map Grid.ofRows
private theorem box30312_14_gram33_run64_eq : (box30312_14_gram33_run32.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a47142713210)) = box30312_14_gram33_run64 := by decide +kernel

private def box30312_14_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram33_run64.bind (run row30312Orientation.signs 14 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9))).map Grid.toRows)
private def box30312_14_gram33_run96 : Option (Grid 12) := box30312_14_gram33_run96Rows.map Grid.ofRows
private theorem box30312_14_gram33_run96_eq : (box30312_14_gram33_run64.bind (run row30312Orientation.signs 14 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9)) = box30312_14_gram33_run96 := by decide +kernel

private theorem box30312_14_gram33_run : box30312_14_gram32_left.bind (run row30312Orientation.signs 110 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5a97598a47492a3929372637276b1a49142713120321082a63176a7b572a57195a9757492637276b1ba613120321086a931b7a7b597b5a1b591b5b1a5b195b265) = box30312_14_gram33_run96 :=
  run_from_eq row30312Orientation.signs 32 78 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5a97598a47492a3929372637276b1a49142713120321082a63176a7b572a57195a9757492637276b1ba613120321086a931b7a7b597b5a1b591b5b1a5b195b265 box30312_14_gram33_run0_eq (run_from_eq row30312Orientation.signs 32 46 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5 box30312_14_gram33_run32_eq (run_from_eq row30312Orientation.signs 32 14 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a47142713210 box30312_14_gram33_run64_eq (box30312_14_gram33_run96_eq)))

def box30312_14_gram33 : Tree 12 := .close 110 0x31a8a398a1b5b195819491849872984287428732427182ba81bab8a9b873824343729842874287327432427182bab8a943a882437492a3924372984293427432a471427182bab8a943a882437492a392437298427432a4714271321082bab8a943a898a474927432a471427143a8a49898a47492a392b37293727432a4714271312043a8a4987492a3927432a4714271321043a8b276317692a572a5a97598a47492a3929372637276b1a49142713120321082a63176a7b572a57195a9757492637276b1ba613120321086a931b7a7b597b5a1b591b5b1a5b195b265
private theorem box30312_14_gram33_checked : box30312_14_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram33_run (by decide +kernel)

private def box30312_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram32_right.bind (run row30312Orientation.signs 32 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a392937263724271321096ba92b6317672a5a9757492637242713120321096ba85a682a63176a7b572a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165))).map Grid.toRows)
private def box30312_14_gram34_run0 : Option (Grid 12) := box30312_14_gram34_run0Rows.map Grid.ofRows
private theorem box30312_14_gram34_run0_eq : (box30312_14_gram32_right.bind (run row30312Orientation.signs 32 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a392937263724271321096ba92b6317672a5a9757492637242713120321096ba85a682a63176a7b572a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165)) = box30312_14_gram34_run0 := by decide +kernel

private def box30312_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram34_run0.bind (run row30312Orientation.signs 32 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a3929372637242713210))).map Grid.toRows)
private def box30312_14_gram34_run32 : Option (Grid 12) := box30312_14_gram34_run32Rows.map Grid.ofRows
private theorem box30312_14_gram34_run32_eq : (box30312_14_gram34_run0.bind (run row30312Orientation.signs 32 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a3929372637242713210)) = box30312_14_gram34_run32 := by decide +kernel

private def box30312_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram34_run32.bind (run row30312Orientation.signs 26 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471))).map Grid.toRows)
private def box30312_14_gram34_run64 : Option (Grid 12) := box30312_14_gram34_run64Rows.map Grid.ofRows
private theorem box30312_14_gram34_run64_eq : (box30312_14_gram34_run32.bind (run row30312Orientation.signs 26 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471)) = box30312_14_gram34_run64 := by decide +kernel

private theorem box30312_14_gram34_run : box30312_14_gram32_right.bind (run row30312Orientation.signs 90 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a392937263724271321096ba92b6317672a5a9757492637242713120321096ba85a682a63176a7b572a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165) = box30312_14_gram34_run64 :=
  run_from_eq row30312Orientation.signs 32 58 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a392937263724271321096ba92b6317672a5a9757492637242713120321096ba85a682a63176a7b572a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165 box30312_14_gram34_run0_eq (run_from_eq row30312Orientation.signs 32 26 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a3929372637242713210 box30312_14_gram34_run32_eq (box30312_14_gram34_run64_eq))

private def box30312_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram34_run64 0 0 5 6 (73747188087082) false).map Grid.toRows)
private def box30312_14_gram34_left : Option (Grid 12) := box30312_14_gram34_leftRows.map Grid.ofRows
private theorem box30312_14_gram34_left_eq : splitChild? row30312Orientation.signs box30312_14_gram34_run64 0 0 5 6 (73747188087082) false = box30312_14_gram34_left := by decide +kernel

private def box30312_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram34_run64 0 0 5 6 (73747188087082) true).map Grid.toRows)
private def box30312_14_gram34_right : Option (Grid 12) := box30312_14_gram34_rightRows.map Grid.ofRows
private theorem box30312_14_gram34_right_eq : splitChild? row30312Orientation.signs box30312_14_gram34_run64 0 0 5 6 (73747188087082) true = box30312_14_gram34_right := by decide +kernel

private def box30312_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram34_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_14_gram35_run0 : Option (Grid 12) := box30312_14_gram35_run0Rows.map Grid.ofRows
private theorem box30312_14_gram35_run0_eq : (box30312_14_gram34_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_14_gram35_run0 := by decide +kernel

private theorem box30312_14_gram35_run : box30312_14_gram34_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_14_gram35_run0 :=
  box30312_14_gram35_run0_eq

def box30312_14_gram35 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_14_gram35_checked : box30312_14_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram35_run (by decide +kernel)

private def box30312_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram34_right.bind (run row30312Orientation.signs 32 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b372937263729842743242713120321096ba85ba82bab8a943a8a2b692b65376b2763176a7b596b576b572a5a975ba65a765b265a2657165216598a4b85343727432a4714271))).map Grid.toRows)
private def box30312_14_gram36_run0 : Option (Grid 12) := box30312_14_gram36_run0Rows.map Grid.ofRows
private theorem box30312_14_gram36_run0_eq : (box30312_14_gram34_right.bind (run row30312Orientation.signs 32 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b372937263729842743242713120321096ba85ba82bab8a943a8a2b692b65376b2763176a7b596b576b572a5a975ba65a765b265a2657165216598a4b85343727432a4714271)) = box30312_14_gram36_run0 := by decide +kernel

private def box30312_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram36_run0.bind (run row30312Orientation.signs 25 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b37293726372))).map Grid.toRows)
private def box30312_14_gram36_run32 : Option (Grid 12) := box30312_14_gram36_run32Rows.map Grid.ofRows
private theorem box30312_14_gram36_run32_eq : (box30312_14_gram36_run0.bind (run row30312Orientation.signs 25 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b37293726372)) = box30312_14_gram36_run32 := by decide +kernel

private theorem box30312_14_gram36_run : box30312_14_gram34_right.bind (run row30312Orientation.signs 57 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b372937263729842743242713120321096ba85ba82bab8a943a8a2b692b65376b2763176a7b596b576b572a5a975ba65a765b265a2657165216598a4b85343727432a4714271) = box30312_14_gram36_run32 :=
  run_from_eq row30312Orientation.signs 32 25 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b372937263729842743242713120321096ba85ba82bab8a943a8a2b692b65376b2763176a7b596b576b572a5a975ba65a765b265a2657165216598a4b85343727432a4714271 box30312_14_gram36_run0_eq (box30312_14_gram36_run32_eq)

def box30312_14_gram36 : Tree 12 := .close 57 0x83747483874374924372874287324271321082bab8a943a892b6317672a5a975a384b853a4927492a3924392b372937263729842743242713120321096ba85ba82bab8a943a8a2b692b65376b2763176a7b596b576b572a5a975ba65a765b265a2657165216598a4b85343727432a4714271
private theorem box30312_14_gram36_checked : box30312_14_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram36_run (by decide +kernel)

def box30312_14_gram34 : Tree 12 := .split 90 0x85bab8a943a8a49898a4b85374927432a471427143a874927432a471427143a874927432a471427185ba43a8b85374927432a471427185bab8a943a853b798a47492a392b37293727432a4714271321043a87492a392743242713120321043a8a4713120537631767492a392937263724271321096ba92b6317672a5a9757492637242713120321096ba85a682a63176a7b572a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165 5 6 (73747188087082) box30312_14_gram35 box30312_14_gram36
private theorem box30312_14_gram34_checked : box30312_14_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram34_run box30312_14_gram34_left_eq box30312_14_gram34_right_eq box30312_14_gram35_checked box30312_14_gram36_checked

def box30312_14_gram32 : Tree 12 := .split 7 0x90a142713120a165716576b19651 5 11 (-82051601376288) box30312_14_gram33 box30312_14_gram34
private theorem box30312_14_gram32_checked : box30312_14_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram32_run box30312_14_gram32_left_eq box30312_14_gram32_right_eq box30312_14_gram33_checked box30312_14_gram34_checked

private def box30312_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram31_right.bind (run row30312Orientation.signs 32 0x317231203210317231203210317231203210317242713120321031723120321031723210b8a9317232103120321031767492637242713210317674926372329076b190a14271ba61312021a6b165a165))).map Grid.toRows)
private def box30312_14_gram37_run0 : Option (Grid 12) := box30312_14_gram37_run0Rows.map Grid.ofRows
private theorem box30312_14_gram37_run0_eq : (box30312_14_gram31_right.bind (run row30312Orientation.signs 32 0x317231203210317231203210317231203210317242713120321031723120321031723210b8a9317232103120321031767492637242713210317674926372329076b190a14271ba61312021a6b165a165)) = box30312_14_gram37_run0 := by decide +kernel

private def box30312_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram37_run0.bind (run row30312Orientation.signs 8 0x31723120321031723120321031723120))).map Grid.toRows)
private def box30312_14_gram37_run32 : Option (Grid 12) := box30312_14_gram37_run32Rows.map Grid.ofRows
private theorem box30312_14_gram37_run32_eq : (box30312_14_gram37_run0.bind (run row30312Orientation.signs 8 0x31723120321031723120321031723120)) = box30312_14_gram37_run32 := by decide +kernel

private theorem box30312_14_gram37_run : box30312_14_gram31_right.bind (run row30312Orientation.signs 40 0x317231203210317231203210317231203210317242713120321031723120321031723210b8a9317232103120321031767492637242713210317674926372329076b190a14271ba61312021a6b165a165) = box30312_14_gram37_run32 :=
  run_from_eq row30312Orientation.signs 32 8 0x317231203210317231203210317231203210317242713120321031723120321031723210b8a9317232103120321031767492637242713210317674926372329076b190a14271ba61312021a6b165a165 box30312_14_gram37_run0_eq (box30312_14_gram37_run32_eq)

private def box30312_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram37_run32 0 0 5 11 (-82051601376288) false).map Grid.toRows)
private def box30312_14_gram37_left : Option (Grid 12) := box30312_14_gram37_leftRows.map Grid.ofRows
private theorem box30312_14_gram37_left_eq : splitChild? row30312Orientation.signs box30312_14_gram37_run32 0 0 5 11 (-82051601376288) false = box30312_14_gram37_left := by decide +kernel

private def box30312_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram37_run32 0 0 5 11 (-82051601376288) true).map Grid.toRows)
private def box30312_14_gram37_right : Option (Grid 12) := box30312_14_gram37_rightRows.map Grid.ofRows
private theorem box30312_14_gram37_right_eq : splitChild? row30312Orientation.signs box30312_14_gram37_run32 0 0 5 11 (-82051601376288) true = box30312_14_gram37_right := by decide +kernel

private def box30312_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram37_left.bind (run row30312Orientation.signs 32 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b27692a572a5a97598a4a4927492a39243929372317276b142713120321082a6a7b572a571a57195a97574923172ba613120321086a9a7b597b5b1a5317231203210))).map Grid.toRows)
private def box30312_14_gram38_run0 : Option (Grid 12) := box30312_14_gram38_run0Rows.map Grid.ofRows
private theorem box30312_14_gram38_run0_eq : (box30312_14_gram37_left.bind (run row30312Orientation.signs 32 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b27692a572a5a97598a4a4927492a39243929372317276b142713120321082a6a7b572a571a57195a97574923172ba613120321086a9a7b597b5b1a5317231203210)) = box30312_14_gram38_run0 := by decide +kernel

private def box30312_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram38_run0.bind (run row30312Orientation.signs 32 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b276))).map Grid.toRows)
private def box30312_14_gram38_run32 : Option (Grid 12) := box30312_14_gram38_run32Rows.map Grid.ofRows
private theorem box30312_14_gram38_run32_eq : (box30312_14_gram38_run0.bind (run row30312Orientation.signs 32 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b276)) = box30312_14_gram38_run32 := by decide +kernel

private def box30312_14_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram38_run32.bind (run row30312Orientation.signs 23 0x321032a993a892a8a39831766374927482734273984387437492a392937263724372984287429342743264714271))).map Grid.toRows)
private def box30312_14_gram38_run64 : Option (Grid 12) := box30312_14_gram38_run64Rows.map Grid.ofRows
private theorem box30312_14_gram38_run64_eq : (box30312_14_gram38_run32.bind (run row30312Orientation.signs 23 0x321032a993a892a8a39831766374927482734273984387437492a392937263724372984287429342743264714271)) = box30312_14_gram38_run64 := by decide +kernel

private theorem box30312_14_gram38_run : box30312_14_gram37_left.bind (run row30312Orientation.signs 87 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b27692a572a5a97598a4a4927492a39243929372317276b142713120321082a6a7b572a571a57195a97574923172ba613120321086a9a7b597b5b1a5317231203210) = box30312_14_gram38_run64 :=
  run_from_eq row30312Orientation.signs 32 55 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b27692a572a5a97598a4a4927492a39243929372317276b142713120321082a6a7b572a571a57195a97574923172ba613120321086a9a7b597b5b1a5317231203210 box30312_14_gram38_run0_eq (run_from_eq row30312Orientation.signs 32 23 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b276 box30312_14_gram38_run32_eq (box30312_14_gram38_run64_eq))

def box30312_14_gram38 : Tree 12 := .close 87 0x321032a993a892a8a39831766374927482734273984387437492a3929372637243729842874293427432647142713120321082bab8a943a8a38482437492a39293724372317298427432a47142713120321082bab8a943a87492a392937231727432a47142713120321043a8b27692a572a5a97598a4a4927492a39243929372317276b142713120321082a6a7b572a571a57195a97574923172ba613120321086a9a7b597b5b1a5317231203210
private theorem box30312_14_gram38_checked : box30312_14_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram38_run (by decide +kernel)

private def box30312_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram37_right.bind (run row30312Orientation.signs 32 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120321085bab8a9a49882a65376b276a7b572a571a5a97598a474926372317276b185b1a4714271ba613120321081ba74b986a9a7b597b5b265b165317231203210))).map Grid.toRows)
private def box30312_14_gram39_run0 : Option (Grid 12) := box30312_14_gram39_run0Rows.map Grid.ofRows
private theorem box30312_14_gram39_run0_eq : (box30312_14_gram37_right.bind (run row30312Orientation.signs 32 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120321085bab8a9a49882a65376b276a7b572a571a5a97598a474926372317276b185b1a4714271ba613120321081ba74b986a9a7b597b5b265b165317231203210)) = box30312_14_gram39_run0 := by decide +kernel

private def box30312_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram39_run0.bind (run row30312Orientation.signs 32 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120))).map Grid.toRows)
private def box30312_14_gram39_run32 : Option (Grid 12) := box30312_14_gram39_run32Rows.map Grid.ofRows
private theorem box30312_14_gram39_run32_eq : (box30312_14_gram39_run0.bind (run row30312Orientation.signs 32 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120)) = box30312_14_gram39_run32 := by decide +kernel

private def box30312_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram39_run32.bind (run row30312Orientation.signs 32 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372))).map Grid.toRows)
private def box30312_14_gram39_run64 : Option (Grid 12) := box30312_14_gram39_run64Rows.map Grid.ofRows
private theorem box30312_14_gram39_run64_eq : (box30312_14_gram39_run32.bind (run row30312Orientation.signs 32 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372)) = box30312_14_gram39_run64 := by decide +kernel

private def box30312_14_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram39_run64.bind (run row30312Orientation.signs 10 0x8174748371838743814374924382437287428732))).map Grid.toRows)
private def box30312_14_gram39_run96 : Option (Grid 12) := box30312_14_gram39_run96Rows.map Grid.ofRows
private theorem box30312_14_gram39_run96_eq : (box30312_14_gram39_run64.bind (run row30312Orientation.signs 10 0x8174748371838743814374924382437287428732)) = box30312_14_gram39_run96 := by decide +kernel

private theorem box30312_14_gram39_run : box30312_14_gram37_right.bind (run row30312Orientation.signs 106 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120321085bab8a9a49882a65376b276a7b572a571a5a97598a474926372317276b185b1a4714271ba613120321081ba74b986a9a7b597b5b265b165317231203210) = box30312_14_gram39_run96 :=
  run_from_eq row30312Orientation.signs 32 74 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120321085bab8a9a49882a65376b276a7b572a571a5a97598a474926372317276b185b1a4714271ba613120321081ba74b986a9a7b597b5b265b165317231203210 box30312_14_gram39_run0_eq (run_from_eq row30312Orientation.signs 32 42 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120 box30312_14_gram39_run32_eq (run_from_eq row30312Orientation.signs 32 10 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372 box30312_14_gram39_run64_eq (box30312_14_gram39_run96_eq)))

def box30312_14_gram39 : Tree 12 := .close 106 0x8174748371838743814374924382437287428732743242713120321082ba81bab8a943a8a3843184b8537492b372437298427432a471427153613120321085ba82ba81bab8a943a85376b85382437492a392b372937263724372317298427432a471427153613120321085ba82bab8a943a8b27672a5a97598a4b853a4927492a3924392b37293726372317276b1427153613120321085bab8a9a49882a65376b276a7b572a571a5a97598a474926372317276b185b1a4714271ba613120321081ba74b986a9a7b597b5b265b165317231203210
private theorem box30312_14_gram39_checked : box30312_14_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram39_run (by decide +kernel)

def box30312_14_gram37 : Tree 12 := .split 40 0x317231203210317231203210317231203210317242713120321031723120321031723210b8a9317232103120321031767492637242713210317674926372329076b190a14271ba61312021a6b165a165 5 11 (-82051601376288) box30312_14_gram38 box30312_14_gram39
private theorem box30312_14_gram37_checked : box30312_14_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram37_run box30312_14_gram37_left_eq box30312_14_gram37_right_eq box30312_14_gram38_checked box30312_14_gram39_checked

def box30312_14_gram31 : Tree 12 := .split 14 0x93b7b372a0626052502172a591a5a975a765b265a265716521656152 1 6 (30470027514431) box30312_14_gram32 box30312_14_gram37
private theorem box30312_14_gram31_checked : box30312_14_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram31_run box30312_14_gram31_left_eq box30312_14_gram31_right_eq box30312_14_gram32_checked box30312_14_gram37_checked

def box30312_14_gram29 : Tree 12 := .split 7 0xb2a9a975ba6174b9a7b597b5b195 5 6 (64517108869791) box30312_14_gram30 box30312_14_gram31
private theorem box30312_14_gram29_checked : box30312_14_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram29_run box30312_14_gram29_left_eq box30312_14_gram29_right_eq box30312_14_gram30_checked box30312_14_gram31_checked

def box30312_14_gram25 : Tree 12 := .split 8 0xb372b4a964a9b2a942a9a975ba61a761 5 11 (-92706249199803) box30312_14_gram26 box30312_14_gram29
theorem box30312_14_gram25_checked : box30312_14_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram25_run box30312_14_gram25_left_eq box30312_14_gram25_right_eq box30312_14_gram26_checked box30312_14_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
