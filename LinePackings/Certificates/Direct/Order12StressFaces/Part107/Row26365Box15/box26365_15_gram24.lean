module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram23_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_15_gram24_run0 : Option (Grid 12) := box26365_15_gram24_run0Rows.map Grid.ofRows
private theorem box26365_15_gram24_run0_eq : (box26365_15_gram23_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_15_gram24_run0 := by decide +kernel

private theorem box26365_15_gram24_run : box26365_15_gram23_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_15_gram24_run0 :=
  box26365_15_gram24_run0_eq

private def box26365_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram24_run0 0 0 2 9 (-175982141581470) false).map Grid.toRows)
private def box26365_15_gram24_left : Option (Grid 12) := box26365_15_gram24_leftRows.map Grid.ofRows
private theorem box26365_15_gram24_left_eq : splitChild? row26365Orientation.signs box26365_15_gram24_run0 0 0 2 9 (-175982141581470) false = box26365_15_gram24_left := by decide +kernel

private def box26365_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram24_run0 0 0 2 9 (-175982141581470) true).map Grid.toRows)
private def box26365_15_gram24_right : Option (Grid 12) := box26365_15_gram24_rightRows.map Grid.ofRows
private theorem box26365_15_gram24_right_eq : splitChild? row26365Orientation.signs box26365_15_gram24_run0 0 0 2 9 (-175982141581470) true = box26365_15_gram24_right := by decide +kernel

private def box26365_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram24_left.bind (run row26365Orientation.signs 7 0x6194914090727042749296429132))).map Grid.toRows)
private def box26365_15_gram25_run0 : Option (Grid 12) := box26365_15_gram25_run0Rows.map Grid.ofRows
private theorem box26365_15_gram25_run0_eq : (box26365_15_gram24_left.bind (run row26365Orientation.signs 7 0x6194914090727042749296429132)) = box26365_15_gram25_run0 := by decide +kernel

private theorem box26365_15_gram25_run : box26365_15_gram24_left.bind (run row26365Orientation.signs 7 0x6194914090727042749296429132) = box26365_15_gram25_run0 :=
  box26365_15_gram25_run0_eq

private def box26365_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram25_run0 0 0 2 4 (-128178432041289) false).map Grid.toRows)
private def box26365_15_gram25_left : Option (Grid 12) := box26365_15_gram25_leftRows.map Grid.ofRows
private theorem box26365_15_gram25_left_eq : splitChild? row26365Orientation.signs box26365_15_gram25_run0 0 0 2 4 (-128178432041289) false = box26365_15_gram25_left := by decide +kernel

private def box26365_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram25_run0 0 0 2 4 (-128178432041289) true).map Grid.toRows)
private def box26365_15_gram25_right : Option (Grid 12) := box26365_15_gram25_rightRows.map Grid.ofRows
private theorem box26365_15_gram25_right_eq : splitChild? row26365Orientation.signs box26365_15_gram25_run0 0 0 2 4 (-128178432041289) true = box26365_15_gram25_right := by decide +kernel

private def box26365_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram25_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram26_run0 : Option (Grid 12) := box26365_15_gram26_run0Rows.map Grid.ofRows
private theorem box26365_15_gram26_run0_eq : (box26365_15_gram25_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram26_run0 := by decide +kernel

private theorem box26365_15_gram26_run : box26365_15_gram25_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram26_run0 :=
  box26365_15_gram26_run0_eq

def box26365_15_gram26 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram26_checked : box26365_15_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram26_run (by decide +kernel)

private def box26365_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram25_right.bind (run row26365Orientation.signs 18 0x5321a297a1655293a7427142652153216340914052937492904260428432632132402140))).map Grid.toRows)
private def box26365_15_gram27_run0 : Option (Grid 12) := box26365_15_gram27_run0Rows.map Grid.ofRows
private theorem box26365_15_gram27_run0_eq : (box26365_15_gram25_right.bind (run row26365Orientation.signs 18 0x5321a297a1655293a7427142652153216340914052937492904260428432632132402140)) = box26365_15_gram27_run0 := by decide +kernel

private theorem box26365_15_gram27_run : box26365_15_gram25_right.bind (run row26365Orientation.signs 18 0x5321a297a1655293a7427142652153216340914052937492904260428432632132402140) = box26365_15_gram27_run0 :=
  box26365_15_gram27_run0_eq

private def box26365_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram27_run0 0 0 2 9 (-181601594259465) false).map Grid.toRows)
private def box26365_15_gram27_left : Option (Grid 12) := box26365_15_gram27_leftRows.map Grid.ofRows
private theorem box26365_15_gram27_left_eq : splitChild? row26365Orientation.signs box26365_15_gram27_run0 0 0 2 9 (-181601594259465) false = box26365_15_gram27_left := by decide +kernel

private def box26365_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram27_run0 0 0 2 9 (-181601594259465) true).map Grid.toRows)
private def box26365_15_gram27_right : Option (Grid 12) := box26365_15_gram27_rightRows.map Grid.ofRows
private theorem box26365_15_gram27_right_eq : splitChild? row26365Orientation.signs box26365_15_gram27_run0 0 0 2 9 (-181601594259465) true = box26365_15_gram27_right := by decide +kernel

private def box26365_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram27_left.bind (run row26365Orientation.signs 32 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6a186b1a5a1656194529387b2b6929162a74271427042b53265a18761a261826171609140b2877196a1866194876493645293769274929072916296429042a821))).map Grid.toRows)
private def box26365_15_gram28_run0 : Option (Grid 12) := box26365_15_gram28_run0Rows.map Grid.ofRows
private theorem box26365_15_gram28_run0_eq : (box26365_15_gram27_left.bind (run row26365Orientation.signs 32 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6a186b1a5a1656194529387b2b6929162a74271427042b53265a18761a261826171609140b2877196a1866194876493645293769274929072916296429042a821)) = box26365_15_gram28_run0 := by decide +kernel

private def box26365_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram28_run0.bind (run row26365Orientation.signs 32 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6))).map Grid.toRows)
private def box26365_15_gram28_run32 : Option (Grid 12) := box26365_15_gram28_run32Rows.map Grid.ofRows
private theorem box26365_15_gram28_run32_eq : (box26365_15_gram28_run0.bind (run row26365Orientation.signs 32 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6)) = box26365_15_gram28_run32 := by decide +kernel

private def box26365_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram28_run32.bind (run row26365Orientation.signs 3 0x704171407410))).map Grid.toRows)
private def box26365_15_gram28_run64 : Option (Grid 12) := box26365_15_gram28_run64Rows.map Grid.ofRows
private theorem box26365_15_gram28_run64_eq : (box26365_15_gram28_run32.bind (run row26365Orientation.signs 3 0x704171407410)) = box26365_15_gram28_run64 := by decide +kernel

private theorem box26365_15_gram28_run : box26365_15_gram27_left.bind (run row26365Orientation.signs 67 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6a186b1a5a1656194529387b2b6929162a74271427042b53265a18761a261826171609140b2877196a1866194876493645293769274929072916296429042a821) = box26365_15_gram28_run64 :=
  run_from_eq row26365Orientation.signs 32 35 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6a186b1a5a1656194529387b2b6929162a74271427042b53265a18761a261826171609140b2877196a1866194876493645293769274929072916296429042a821 box26365_15_gram28_run0_eq (run_from_eq row26365Orientation.signs 32 3 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6 box26365_15_gram28_run32_eq (box26365_15_gram28_run64_eq))

def box26365_15_gram28 : Tree 12 := .close 67 0x70417140741071b881b771b6b1a6a186b1a5b582b53285328132b681b32185bab6a882b7b287b1a5a165529387b2b53265a1a86187618261a821b32153217140a297b287b1a6a186b1a5a1656194529387b2b6929162a74271427042b53265a18761a261826171609140b2877196a1866194876493645293769274929072916296429042a821
private theorem box26365_15_gram28_checked : box26365_15_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram28_run (by decide +kernel)

private def box26365_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram27_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321532171407130b287b1a6a186b1a5a16561945293916271427042b53265a18761532191407130b287a1866194876473645293b69276927492907291629642a821))).map Grid.toRows)
private def box26365_15_gram29_run0 : Option (Grid 12) := box26365_15_gram29_run0Rows.map Grid.ofRows
private theorem box26365_15_gram29_run0_eq : (box26365_15_gram27_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321532171407130b287b1a6a186b1a5a16561945293916271427042b53265a18761532191407130b287a1866194876473645293b69276927492907291629642a821)) = box26365_15_gram29_run0 := by decide +kernel

private def box26365_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram29_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321))).map Grid.toRows)
private def box26365_15_gram29_run32 : Option (Grid 12) := box26365_15_gram29_run32Rows.map Grid.ofRows
private theorem box26365_15_gram29_run32_eq : (box26365_15_gram29_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321)) = box26365_15_gram29_run32 := by decide +kernel

private def box26365_15_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram29_run32.bind (run row26365Orientation.signs 21 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4))).map Grid.toRows)
private def box26365_15_gram29_run64 : Option (Grid 12) := box26365_15_gram29_run64Rows.map Grid.ofRows
private theorem box26365_15_gram29_run64_eq : (box26365_15_gram29_run32.bind (run row26365Orientation.signs 21 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4)) = box26365_15_gram29_run64 := by decide +kernel

private theorem box26365_15_gram29_run : box26365_15_gram27_right.bind (run row26365Orientation.signs 85 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321532171407130b287b1a6a186b1a5a16561945293916271427042b53265a18761532191407130b287a1866194876473645293b69276927492907291629642a821) = box26365_15_gram29_run64 :=
  run_from_eq row26365Orientation.signs 32 53 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321532171407130b287b1a6a186b1a5a16561945293916271427042b53265a18761532191407130b287a1866194876473645293b69276927492907291629642a821 box26365_15_gram29_run0_eq (run_from_eq row26365Orientation.signs 32 21 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321 box26365_15_gram29_run32_eq (box26365_15_gram29_run64_eq))

def box26365_15_gram29 : Tree 12 := .close 85 0xb186b1a5a165b674b483b582b382b472b372813265a1b681b28185bab6a882b7b287a186b1a5a165b1a4b48387b2b382b5328532813265a1a8618761a821b321532182b7a297b287b1a6a186b1a5a1656194529387b2b692b9729162a742b53265a18761a2618261b321532171407130b287b1a6a186b1a5a16561945293916271427042b53265a18761532191407130b287a1866194876473645293b69276927492907291629642a821
private theorem box26365_15_gram29_checked : box26365_15_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram29_run (by decide +kernel)

def box26365_15_gram27 : Tree 12 := .split 18 0x5321a297a1655293a7427142652153216340914052937492904260428432632132402140 2 9 (-181601594259465) box26365_15_gram28 box26365_15_gram29
private theorem box26365_15_gram27_checked : box26365_15_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram27_run box26365_15_gram27_left_eq box26365_15_gram27_right_eq box26365_15_gram28_checked box26365_15_gram29_checked

def box26365_15_gram25 : Tree 12 := .split 7 0x6194914090727042749296429132 2 4 (-128178432041289) box26365_15_gram26 box26365_15_gram27
private theorem box26365_15_gram25_checked : box26365_15_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram25_run box26365_15_gram25_left_eq box26365_15_gram25_right_eq box26365_15_gram26_checked box26365_15_gram27_checked

private def box26365_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram24_right.bind (run row26365Orientation.signs 4 0x9072704274929132))).map Grid.toRows)
private def box26365_15_gram30_run0 : Option (Grid 12) := box26365_15_gram30_run0Rows.map Grid.ofRows
private theorem box26365_15_gram30_run0_eq : (box26365_15_gram24_right.bind (run row26365Orientation.signs 4 0x9072704274929132)) = box26365_15_gram30_run0 := by decide +kernel

private theorem box26365_15_gram30_run : box26365_15_gram24_right.bind (run row26365Orientation.signs 4 0x9072704274929132) = box26365_15_gram30_run0 :=
  box26365_15_gram30_run0_eq

private def box26365_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram30_run0 0 0 2 4 (-128178432041289) false).map Grid.toRows)
private def box26365_15_gram30_left : Option (Grid 12) := box26365_15_gram30_leftRows.map Grid.ofRows
private theorem box26365_15_gram30_left_eq : splitChild? row26365Orientation.signs box26365_15_gram30_run0 0 0 2 4 (-128178432041289) false = box26365_15_gram30_left := by decide +kernel

private def box26365_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram30_run0 0 0 2 4 (-128178432041289) true).map Grid.toRows)
private def box26365_15_gram30_right : Option (Grid 12) := box26365_15_gram30_rightRows.map Grid.ofRows
private theorem box26365_15_gram30_right_eq : splitChild? row26365Orientation.signs box26365_15_gram30_run0 0 0 2 4 (-128178432041289) true = box26365_15_gram30_right := by decide +kernel

private def box26365_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram30_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram31_run0 : Option (Grid 12) := box26365_15_gram31_run0Rows.map Grid.ofRows
private theorem box26365_15_gram31_run0_eq : (box26365_15_gram30_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram31_run0 := by decide +kernel

private theorem box26365_15_gram31_run : box26365_15_gram30_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram31_run0 :=
  box26365_15_gram31_run0_eq

def box26365_15_gram31 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram31_checked : box26365_15_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram31_run (by decide +kernel)

private def box26365_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram30_right.bind (run row26365Orientation.signs 13 0x53215293a82153219140a297a1655293a7429042843232402140))).map Grid.toRows)
private def box26365_15_gram32_run0 : Option (Grid 12) := box26365_15_gram32_run0Rows.map Grid.ofRows
private theorem box26365_15_gram32_run0_eq : (box26365_15_gram30_right.bind (run row26365Orientation.signs 13 0x53215293a82153219140a297a1655293a7429042843232402140)) = box26365_15_gram32_run0 := by decide +kernel

private theorem box26365_15_gram32_run : box26365_15_gram30_right.bind (run row26365Orientation.signs 13 0x53215293a82153219140a297a1655293a7429042843232402140) = box26365_15_gram32_run0 :=
  box26365_15_gram32_run0_eq

private def box26365_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram32_run0 0 0 2 9 (-170362688903475) false).map Grid.toRows)
private def box26365_15_gram32_left : Option (Grid 12) := box26365_15_gram32_leftRows.map Grid.ofRows
private theorem box26365_15_gram32_left_eq : splitChild? row26365Orientation.signs box26365_15_gram32_run0 0 0 2 9 (-170362688903475) false = box26365_15_gram32_left := by decide +kernel

private def box26365_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram32_run0 0 0 2 9 (-170362688903475) true).map Grid.toRows)
private def box26365_15_gram32_right : Option (Grid 12) := box26365_15_gram32_rightRows.map Grid.ofRows
private theorem box26365_15_gram32_right_eq : splitChild? row26365Orientation.signs box26365_15_gram32_run0 0 0 2 9 (-170362688903475) true = box26365_15_gram32_right := by decide +kernel

private def box26365_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram32_left.bind (run row26365Orientation.signs 32 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b5328261a82165219140b287a186619487645293769274929072916296429042))).map Grid.toRows)
private def box26365_15_gram33_run0 : Option (Grid 12) := box26365_15_gram33_run0Rows.map Grid.ofRows
private theorem box26365_15_gram33_run0_eq : (box26365_15_gram32_left.bind (run row26365Orientation.signs 32 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b5328261a82165219140b287a186619487645293769274929072916296429042)) = box26365_15_gram33_run0 := by decide +kernel

private def box26365_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram33_run0.bind (run row26365Orientation.signs 32 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b321))).map Grid.toRows)
private def box26365_15_gram33_run32 : Option (Grid 12) := box26365_15_gram33_run32Rows.map Grid.ofRows
private theorem box26365_15_gram33_run32_eq : (box26365_15_gram33_run0.bind (run row26365Orientation.signs 32 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b321)) = box26365_15_gram33_run32 := by decide +kernel

private def box26365_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram33_run32.bind (run row26365Orientation.signs 15 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba))).map Grid.toRows)
private def box26365_15_gram33_run64 : Option (Grid 12) := box26365_15_gram33_run64Rows.map Grid.ofRows
private theorem box26365_15_gram33_run64_eq : (box26365_15_gram33_run32.bind (run row26365Orientation.signs 15 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba)) = box26365_15_gram33_run64 := by decide +kernel

private theorem box26365_15_gram33_run : box26365_15_gram32_left.bind (run row26365Orientation.signs 79 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b5328261a82165219140b287a186619487645293769274929072916296429042) = box26365_15_gram33_run64 :=
  run_from_eq row26365Orientation.signs 32 47 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b5328261a82165219140b287a186619487645293769274929072916296429042 box26365_15_gram33_run0_eq (run_from_eq row26365Orientation.signs 32 15 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b321 box26365_15_gram33_run32_eq (box26365_15_gram33_run64_eq))

def box26365_15_gram33 : Tree 12 := .close 79 0x87b1872171b882b7b1a5b582b182b5328532b1328132b2818761b32185ba82b7b287b1a6a186b1a5a16587b2b692b382b972b532813265a18761a821b32182b7a297b287b1a6a186b1a5a165619487b2a742b53265a18761a2618261b32191407140b287b1a6a186b1a5a1657194619487b2b692b9729072916271427042b5328261a82165219140b287a186619487645293769274929072916296429042
private theorem box26365_15_gram33_checked : box26365_15_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram33_run (by decide +kernel)

private def box26365_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram32_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162b53265a18761b287a186a165619487b2532182b7b2878761a821652191407140719461945293907291627142704253219140a297876452937692749290729642))).map Grid.toRows)
private def box26365_15_gram34_run0 : Option (Grid 12) := box26365_15_gram34_run0Rows.map Grid.ofRows
private theorem box26365_15_gram34_run0_eq : (box26365_15_gram32_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162b53265a18761b287a186a165619487b2532182b7b2878761a821652191407140719461945293907291627142704253219140a297876452937692749290729642)) = box26365_15_gram34_run0 := by decide +kernel

private def box26365_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram34_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162))).map Grid.toRows)
private def box26365_15_gram34_run32 : Option (Grid 12) := box26365_15_gram34_run32Rows.map Grid.ofRows
private theorem box26365_15_gram34_run32_eq : (box26365_15_gram34_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162)) = box26365_15_gram34_run32 := by decide +kernel

private def box26365_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram34_run32.bind (run row26365Orientation.signs 9 0xb043b392b382b082b972b472b072b28182b7))).map Grid.toRows)
private def box26365_15_gram34_run64 : Option (Grid 12) := box26365_15_gram34_run64Rows.map Grid.ofRows
private theorem box26365_15_gram34_run64_eq : (box26365_15_gram34_run32.bind (run row26365Orientation.signs 9 0xb043b392b382b082b972b472b072b28182b7)) = box26365_15_gram34_run64 := by decide +kernel

private theorem box26365_15_gram34_run : box26365_15_gram32_right.bind (run row26365Orientation.signs 73 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162b53265a18761b287a186a165619487b2532182b7b2878761a821652191407140719461945293907291627142704253219140a297876452937692749290729642) = box26365_15_gram34_run64 :=
  run_from_eq row26365Orientation.signs 32 41 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162b53265a18761b287a186a165619487b2532182b7b2878761a821652191407140719461945293907291627142704253219140a297876452937692749290729642 box26365_15_gram34_run0_eq (run_from_eq row26365Orientation.signs 32 9 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162 box26365_15_gram34_run32_eq (box26365_15_gram34_run64_eq))

def box26365_15_gram34 : Tree 12 := .close 73 0xb043b392b382b082b972b472b072b28182b7b287b1a5b48387b2b582b382b281b32185ba82b7b287b1a5a16587b2b532853265a18761a821b321b287b1a6a186b1a5a1656194529387b2b692b382b9729162b53265a18761b287a186a165619487b2532182b7b2878761a821652191407140719461945293907291627142704253219140a297876452937692749290729642
private theorem box26365_15_gram34_checked : box26365_15_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram34_run (by decide +kernel)

def box26365_15_gram32 : Tree 12 := .split 13 0x53215293a82153219140a297a1655293a7429042843232402140 2 9 (-170362688903475) box26365_15_gram33 box26365_15_gram34
private theorem box26365_15_gram32_checked : box26365_15_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram32_run box26365_15_gram32_left_eq box26365_15_gram32_right_eq box26365_15_gram33_checked box26365_15_gram34_checked

def box26365_15_gram30 : Tree 12 := .split 4 0x9072704274929132 2 4 (-128178432041289) box26365_15_gram31 box26365_15_gram32
private theorem box26365_15_gram30_checked : box26365_15_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram30_run box26365_15_gram30_left_eq box26365_15_gram30_right_eq box26365_15_gram31_checked box26365_15_gram32_checked

def box26365_15_gram24 : Tree 12 := .split 2 0x32402140 2 9 (-175982141581470) box26365_15_gram25 box26365_15_gram30
theorem box26365_15_gram24_checked : box26365_15_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram24_run box26365_15_gram24_left_eq box26365_15_gram24_right_eq box26365_15_gram25_checked box26365_15_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
