module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

/-! # Gram checks for row 26365 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_9_gram21_run : box26365_9_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram5_right

private def box26365_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram5_right 0 0 2 4 (-125357851518875) false).map Grid.toRows)
private def box26365_9_gram21_left : Option (Grid 12) := box26365_9_gram21_leftRows.map Grid.ofRows
private theorem box26365_9_gram21_left_eq : splitChild? row26365Orientation.signs box26365_9_gram5_right 0 0 2 4 (-125357851518875) false = box26365_9_gram21_left := by decide +kernel

private def box26365_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram5_right 0 0 2 4 (-125357851518875) true).map Grid.toRows)
private def box26365_9_gram21_right : Option (Grid 12) := box26365_9_gram21_rightRows.map Grid.ofRows
private theorem box26365_9_gram21_right_eq : splitChild? row26365Orientation.signs box26365_9_gram5_right 0 0 2 4 (-125357851518875) true = box26365_9_gram21_right := by decide +kernel

private def box26365_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram21_left.bind (run row26365Orientation.signs 12 0x532152935321529370425321529380437492843232402140))).map Grid.toRows)
private def box26365_9_gram22_run0 : Option (Grid 12) := box26365_9_gram22_run0Rows.map Grid.ofRows
private theorem box26365_9_gram22_run0_eq : (box26365_9_gram21_left.bind (run row26365Orientation.signs 12 0x532152935321529370425321529380437492843232402140)) = box26365_9_gram22_run0 := by decide +kernel

private theorem box26365_9_gram22_run : box26365_9_gram21_left.bind (run row26365Orientation.signs 12 0x532152935321529370425321529380437492843232402140) = box26365_9_gram22_run0 :=
  box26365_9_gram22_run0_eq

private def box26365_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram22_run0 0 0 2 9 (-172951335580481) false).map Grid.toRows)
private def box26365_9_gram22_left : Option (Grid 12) := box26365_9_gram22_leftRows.map Grid.ofRows
private theorem box26365_9_gram22_left_eq : splitChild? row26365Orientation.signs box26365_9_gram22_run0 0 0 2 9 (-172951335580481) false = box26365_9_gram22_left := by decide +kernel

private def box26365_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram22_run0 0 0 2 9 (-172951335580481) true).map Grid.toRows)
private def box26365_9_gram22_right : Option (Grid 12) := box26365_9_gram22_rightRows.map Grid.ofRows
private theorem box26365_9_gram22_right_eq : splitChild? row26365Orientation.signs box26365_9_gram22_run0 0 0 2 9 (-172951335580481) true = box26365_9_gram22_right := by decide +kernel

private def box26365_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram22_left.bind (run row26365Orientation.signs 31 0xa186a821a297b28787b2a7428761a261a18671946194a8219140a297b287a16587b29072a74271427042a26165219130b287876452937692749290729642))).map Grid.toRows)
private def box26365_9_gram23_run0 : Option (Grid 12) := box26365_9_gram23_run0Rows.map Grid.ofRows
private theorem box26365_9_gram23_run0_eq : (box26365_9_gram22_left.bind (run row26365Orientation.signs 31 0xa186a821a297b28787b2a7428761a261a18671946194a8219140a297b287a16587b29072a74271427042a26165219130b287876452937692749290729642)) = box26365_9_gram23_run0 := by decide +kernel

private theorem box26365_9_gram23_run : box26365_9_gram22_left.bind (run row26365Orientation.signs 31 0xa186a821a297b28787b2a7428761a261a18671946194a8219140a297b287a16587b29072a74271427042a26165219130b287876452937692749290729642) = box26365_9_gram23_run0 :=
  box26365_9_gram23_run0_eq

private def box26365_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram23_run0 0 0 2 4 (-133763580743726) false).map Grid.toRows)
private def box26365_9_gram23_left : Option (Grid 12) := box26365_9_gram23_leftRows.map Grid.ofRows
private theorem box26365_9_gram23_left_eq : splitChild? row26365Orientation.signs box26365_9_gram23_run0 0 0 2 4 (-133763580743726) false = box26365_9_gram23_left := by decide +kernel

private def box26365_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram23_run0 0 0 2 4 (-133763580743726) true).map Grid.toRows)
private def box26365_9_gram23_right : Option (Grid 12) := box26365_9_gram23_rightRows.map Grid.ofRows
private theorem box26365_9_gram23_right_eq : splitChild? row26365Orientation.signs box26365_9_gram23_run0 0 0 2 4 (-133763580743726) true = box26365_9_gram23_right := by decide +kernel

private def box26365_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram23_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram24_run0 : Option (Grid 12) := box26365_9_gram24_run0Rows.map Grid.ofRows
private theorem box26365_9_gram24_run0_eq : (box26365_9_gram23_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram24_run0 := by decide +kernel

private theorem box26365_9_gram24_run : box26365_9_gram23_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram24_run0 :=
  box26365_9_gram24_run0_eq

def box26365_9_gram24 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram24_checked : box26365_9_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram24_run (by decide +kernel)

private def box26365_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram23_right.bind (run row26365Orientation.signs 32 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a8219140b2877196a1866194a274876487b2769274929162964271429042a261a821))).map Grid.toRows)
private def box26365_9_gram25_run0 : Option (Grid 12) := box26365_9_gram25_run0Rows.map Grid.ofRows
private theorem box26365_9_gram25_run0_eq : (box26365_9_gram23_right.bind (run row26365Orientation.signs 32 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a8219140b2877196a1866194a274876487b2769274929162964271429042a261a821)) = box26365_9_gram25_run0 := by decide +kernel

private def box26365_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram25_run0.bind (run row26365Orientation.signs 32 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321))).map Grid.toRows)
private def box26365_9_gram25_run32 : Option (Grid 12) := box26365_9_gram25_run32Rows.map Grid.ofRows
private theorem box26365_9_gram25_run32_eq : (box26365_9_gram25_run0.bind (run row26365Orientation.signs 32 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321)) = box26365_9_gram25_run32 := by decide +kernel

private def box26365_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram25_run32.bind (run row26365Orientation.signs 20 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b321))).map Grid.toRows)
private def box26365_9_gram25_run64 : Option (Grid 12) := box26365_9_gram25_run64Rows.map Grid.ofRows
private theorem box26365_9_gram25_run64_eq : (box26365_9_gram25_run32.bind (run row26365Orientation.signs 20 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b321)) = box26365_9_gram25_run64 := by decide +kernel

private theorem box26365_9_gram25_run : box26365_9_gram23_right.bind (run row26365Orientation.signs 84 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a8219140b2877196a1866194a274876487b2769274929162964271429042a261a821) = box26365_9_gram25_run64 :=
  run_from_eq row26365Orientation.signs 32 52 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a8219140b2877196a1866194a274876487b2769274929162964271429042a261a821 box26365_9_gram25_run0_eq (run_from_eq row26365Orientation.signs 32 20 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321 box26365_9_gram25_run32_eq (box26365_9_gram25_run64_eq))

def box26365_9_gram25 : Tree 12 := .close 84 0xb186b1a5b674b593b483b143b392b682b382b972b472b28182b7b287b1a5b48387b2b532b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b2818261b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a8219140b2877196a1866194a274876487b2769274929162964271429042a261a821
private theorem box26365_9_gram25_checked : box26365_9_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram25_run (by decide +kernel)

def box26365_9_gram23 : Tree 12 := .split 31 0xa186a821a297b28787b2a7428761a261a18671946194a8219140a297b287a16587b29072a74271427042a26165219130b287876452937692749290729642 2 4 (-133763580743726) box26365_9_gram24 box26365_9_gram25
private theorem box26365_9_gram23_checked : box26365_9_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram23_run box26365_9_gram23_left_eq box26365_9_gram23_right_eq box26365_9_gram24_checked box26365_9_gram25_checked

private def box26365_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram22_right.bind (run row26365Orientation.signs 14 0xa8215321a16552935321a29752936521532152939072a7429132a261))).map Grid.toRows)
private def box26365_9_gram26_run0 : Option (Grid 12) := box26365_9_gram26_run0Rows.map Grid.ofRows
private theorem box26365_9_gram26_run0_eq : (box26365_9_gram22_right.bind (run row26365Orientation.signs 14 0xa8215321a16552935321a29752936521532152939072a7429132a261)) = box26365_9_gram26_run0 := by decide +kernel

private theorem box26365_9_gram26_run : box26365_9_gram22_right.bind (run row26365Orientation.signs 14 0xa8215321a16552935321a29752936521532152939072a7429132a261) = box26365_9_gram26_run0 :=
  box26365_9_gram26_run0_eq

private def box26365_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram26_run0 0 0 2 4 (-133763580743726) false).map Grid.toRows)
private def box26365_9_gram26_left : Option (Grid 12) := box26365_9_gram26_leftRows.map Grid.ofRows
private theorem box26365_9_gram26_left_eq : splitChild? row26365Orientation.signs box26365_9_gram26_run0 0 0 2 4 (-133763580743726) false = box26365_9_gram26_left := by decide +kernel

private def box26365_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram26_run0 0 0 2 4 (-133763580743726) true).map Grid.toRows)
private def box26365_9_gram26_right : Option (Grid 12) := box26365_9_gram26_rightRows.map Grid.ofRows
private theorem box26365_9_gram26_right_eq : splitChild? row26365Orientation.signs box26365_9_gram26_run0 0 0 2 4 (-133763580743726) true = box26365_9_gram26_right := by decide +kernel

private def box26365_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram26_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram27_run0 : Option (Grid 12) := box26365_9_gram27_run0Rows.map Grid.ofRows
private theorem box26365_9_gram27_run0_eq : (box26365_9_gram26_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram27_run0 := by decide +kernel

private theorem box26365_9_gram27_run : box26365_9_gram26_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram27_run0 :=
  box26365_9_gram27_run0_eq

def box26365_9_gram27 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram27_checked : box26365_9_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram27_run (by decide +kernel)

private def box26365_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram26_right.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b53265a1b287a16587b265a1b287a16587b2a74265a18761a251b287b1a67196a186619487b276427142a8219140a297b287a186876476927492a742964290426042))).map Grid.toRows)
private def box26365_9_gram28_run0 : Option (Grid 12) := box26365_9_gram28_run0Rows.map Grid.ofRows
private theorem box26365_9_gram28_run0_eq : (box26365_9_gram26_right.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b53265a1b287a16587b265a1b287a16587b2a74265a18761a251b287b1a67196a186619487b276427142a8219140a297b287a186876476927492a742964290426042)) = box26365_9_gram28_run0 := by decide +kernel

private def box26365_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram28_run0.bind (run row26365Orientation.signs 23 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b532))).map Grid.toRows)
private def box26365_9_gram28_run32 : Option (Grid 12) := box26365_9_gram28_run32Rows.map Grid.ofRows
private theorem box26365_9_gram28_run32_eq : (box26365_9_gram28_run0.bind (run row26365Orientation.signs 23 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b532)) = box26365_9_gram28_run32 := by decide +kernel

private theorem box26365_9_gram28_run : box26365_9_gram26_right.bind (run row26365Orientation.signs 55 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b53265a1b287a16587b265a1b287a16587b2a74265a18761a251b287b1a67196a186619487b276427142a8219140a297b287a186876476927492a742964290426042) = box26365_9_gram28_run32 :=
  run_from_eq row26365Orientation.signs 32 23 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b53265a1b287a16587b265a1b287a16587b2a74265a18761a251b287b1a67196a186619487b276427142a8219140a297b287a186876476927492a742964290426042 box26365_9_gram28_run0_eq (box26365_9_gram28_run32_eq)

private def box26365_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram28_run32 0 0 2 9 (-167196184475921) false).map Grid.toRows)
private def box26365_9_gram28_left : Option (Grid 12) := box26365_9_gram28_leftRows.map Grid.ofRows
private theorem box26365_9_gram28_left_eq : splitChild? row26365Orientation.signs box26365_9_gram28_run32 0 0 2 9 (-167196184475921) false = box26365_9_gram28_left := by decide +kernel

private def box26365_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram28_run32 0 0 2 9 (-167196184475921) true).map Grid.toRows)
private def box26365_9_gram28_right : Option (Grid 12) := box26365_9_gram28_rightRows.map Grid.ofRows
private theorem box26365_9_gram28_right_eq : splitChild? row26365Orientation.signs box26365_9_gram28_run32 0 0 2 9 (-167196184475921) true = box26365_9_gram28_right := by decide +kernel

private def box26365_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram28_left.bind (run row26365Orientation.signs 32 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042b53265a1b28187618261a821b321532163409140a297b287b1a6a186b1a5a165639471946194876452937692749260929072916290629642b53265a1a821b321))).map Grid.toRows)
private def box26365_9_gram29_run0 : Option (Grid 12) := box26365_9_gram29_run0Rows.map Grid.ofRows
private theorem box26365_9_gram29_run0_eq : (box26365_9_gram28_left.bind (run row26365Orientation.signs 32 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042b53265a1b28187618261a821b321532163409140a297b287b1a6a186b1a5a165639471946194876452937692749260929072916290629642b53265a1a821b321)) = box26365_9_gram29_run0 := by decide +kernel

private def box26365_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram29_run0.bind (run row26365Orientation.signs 31 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042))).map Grid.toRows)
private def box26365_9_gram29_run32 : Option (Grid 12) := box26365_9_gram29_run32Rows.map Grid.ofRows
private theorem box26365_9_gram29_run32_eq : (box26365_9_gram29_run0.bind (run row26365Orientation.signs 31 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042)) = box26365_9_gram29_run32 := by decide +kernel

private theorem box26365_9_gram29_run : box26365_9_gram28_left.bind (run row26365Orientation.signs 63 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042b53265a1b28187618261a821b321532163409140a297b287b1a6a186b1a5a165639471946194876452937692749260929072916290629642b53265a1a821b321) = box26365_9_gram29_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042b53265a1b28187618261a821b321532163409140a297b287b1a6a186b1a5a165639471946194876452937692749260929072916290629642b53265a1a821b321 box26365_9_gram29_run0_eq (box26365_9_gram29_run32_eq)

def box26365_9_gram29 : Tree 12 := .close 63 0xb186b1a5a165b6746174b683b483b582b382b472b3728152b532853265a1b2818521b321714085ba82b7b287b1a6a186b1a5a16561947364529387b27042b53265a1b28187618261a821b321532163409140a297b287b1a6a186b1a5a165639471946194876452937692749260929072916290629642b53265a1a821b321
private theorem box26365_9_gram29_checked : box26365_9_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram29_run (by decide +kernel)

private def box26365_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram28_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a16571946194529387b29072a74271427042b53265a18761a251a8218521b32153216340914085baa297b287b1a6a18663947194619487645293769274926092907290629642a821))).map Grid.toRows)
private def box26365_9_gram30_run0 : Option (Grid 12) := box26365_9_gram30_run0Rows.map Grid.ofRows
private theorem box26365_9_gram30_run0_eq : (box26365_9_gram28_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a16571946194529387b29072a74271427042b53265a18761a251a8218521b32153216340914085baa297b287b1a6a18663947194619487645293769274926092907290629642a821)) = box26365_9_gram30_run0 := by decide +kernel

private def box26365_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram30_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a165719461945293))).map Grid.toRows)
private def box26365_9_gram30_run32 : Option (Grid 12) := box26365_9_gram30_run32Rows.map Grid.ofRows
private theorem box26365_9_gram30_run32_eq : (box26365_9_gram30_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a165719461945293)) = box26365_9_gram30_run32 := by decide +kernel

private def box26365_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram30_run32.bind (run row26365Orientation.signs 10 0xb043b392b382b082b972b472b072b281b1a982b7))).map Grid.toRows)
private def box26365_9_gram30_run64 : Option (Grid 12) := box26365_9_gram30_run64Rows.map Grid.ofRows
private theorem box26365_9_gram30_run64_eq : (box26365_9_gram30_run32.bind (run row26365Orientation.signs 10 0xb043b392b382b082b972b472b072b281b1a982b7)) = box26365_9_gram30_run64 := by decide +kernel

private theorem box26365_9_gram30_run : box26365_9_gram28_right.bind (run row26365Orientation.signs 74 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a16571946194529387b29072a74271427042b53265a18761a251a8218521b32153216340914085baa297b287b1a6a18663947194619487645293769274926092907290629642a821) = box26365_9_gram30_run64 :=
  run_from_eq row26365Orientation.signs 32 42 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a16571946194529387b29072a74271427042b53265a18761a251a8218521b32153216340914085baa297b287b1a6a18663947194619487645293769274926092907290629642a821 box26365_9_gram30_run0_eq (run_from_eq row26365Orientation.signs 32 10 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a165719461945293 box26365_9_gram30_run32_eq (box26365_9_gram30_run64_eq))

def box26365_9_gram30 : Tree 12 := .close 74 0xb043b392b382b082b972b472b072b281b1a982b7b287a186b1a591a5a1656174b483a95387b2a9628152b53265a1b2818761a251b321a32153219140714085baa297b287b1a6a386a186b1a5a16571946194529387b29072a74271427042b53265a18761a251a8218521b32153216340914085baa297b287b1a6a18663947194619487645293769274926092907290629642a821
private theorem box26365_9_gram30_checked : box26365_9_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram30_run (by decide +kernel)

def box26365_9_gram28 : Tree 12 := .split 55 0xb287b1a5a16587b2b53265a1b321b287b1a5a16587b2b53265a1b321b287b1a5a16587b265a1b287a16587b2b53265a1b287a16587b265a1b287a16587b2a74265a18761a251b287b1a67196a186619487b276427142a8219140a297b287a186876476927492a742964290426042 2 9 (-167196184475921) box26365_9_gram29 box26365_9_gram30
private theorem box26365_9_gram28_checked : box26365_9_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram28_run box26365_9_gram28_left_eq box26365_9_gram28_right_eq box26365_9_gram29_checked box26365_9_gram30_checked

def box26365_9_gram26 : Tree 12 := .split 14 0xa8215321a16552935321a29752936521532152939072a7429132a261 2 4 (-133763580743726) box26365_9_gram27 box26365_9_gram28
private theorem box26365_9_gram26_checked : box26365_9_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram26_run box26365_9_gram26_left_eq box26365_9_gram26_right_eq box26365_9_gram27_checked box26365_9_gram28_checked

def box26365_9_gram22 : Tree 12 := .split 12 0x532152935321529370425321529380437492843232402140 2 9 (-172951335580481) box26365_9_gram23 box26365_9_gram26
private theorem box26365_9_gram22_checked : box26365_9_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram22_run box26365_9_gram22_left_eq box26365_9_gram22_right_eq box26365_9_gram23_checked box26365_9_gram26_checked

private theorem box26365_9_gram31_run : box26365_9_gram21_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram21_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram21_right

private def box26365_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram21_right 0 0 2 9 (-172951335580481) false).map Grid.toRows)
private def box26365_9_gram31_left : Option (Grid 12) := box26365_9_gram31_leftRows.map Grid.ofRows
private theorem box26365_9_gram31_left_eq : splitChild? row26365Orientation.signs box26365_9_gram21_right 0 0 2 9 (-172951335580481) false = box26365_9_gram31_left := by decide +kernel

private def box26365_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram21_right 0 0 2 9 (-172951335580481) true).map Grid.toRows)
private def box26365_9_gram31_right : Option (Grid 12) := box26365_9_gram31_rightRows.map Grid.ofRows
private theorem box26365_9_gram31_right_eq : splitChild? row26365Orientation.signs box26365_9_gram21_right 0 0 2 9 (-172951335580481) true = box26365_9_gram31_right := by decide +kernel

private def box26365_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram31_left.bind (run row26365Orientation.signs 32 0xa297a742a261a186a821a29787b2a742a261b287a18687b2a821a297b28787b2a742a261b287a186a1656593a8216340a16560946593907287427042a261639474929642))).map Grid.toRows)
private def box26365_9_gram32_run0 : Option (Grid 12) := box26365_9_gram32_run0Rows.map Grid.ofRows
private theorem box26365_9_gram32_run0_eq : (box26365_9_gram31_left.bind (run row26365Orientation.signs 32 0xa297a742a261a186a821a29787b2a742a261b287a18687b2a821a297b28787b2a742a261b287a186a1656593a8216340a16560946593907287427042a261639474929642)) = box26365_9_gram32_run0 := by decide +kernel

private def box26365_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram32_run0.bind (run row26365Orientation.signs 2 0xa297a742))).map Grid.toRows)
private def box26365_9_gram32_run32 : Option (Grid 12) := box26365_9_gram32_run32Rows.map Grid.ofRows
private theorem box26365_9_gram32_run32_eq : (box26365_9_gram32_run0.bind (run row26365Orientation.signs 2 0xa297a742)) = box26365_9_gram32_run32 := by decide +kernel

private theorem box26365_9_gram32_run : box26365_9_gram31_left.bind (run row26365Orientation.signs 34 0xa297a742a261a186a821a29787b2a742a261b287a18687b2a821a297b28787b2a742a261b287a186a1656593a8216340a16560946593907287427042a261639474929642) = box26365_9_gram32_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xa297a742a261a186a821a29787b2a742a261b287a18687b2a821a297b28787b2a742a261b287a186a1656593a8216340a16560946593907287427042a261639474929642 box26365_9_gram32_run0_eq (box26365_9_gram32_run32_eq)

private def box26365_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram32_run32 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram32_left : Option (Grid 12) := box26365_9_gram32_leftRows.map Grid.ofRows
private theorem box26365_9_gram32_left_eq : splitChild? row26365Orientation.signs box26365_9_gram32_run32 0 0 2 4 (-116952122294024) false = box26365_9_gram32_left := by decide +kernel

private def box26365_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram32_run32 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram32_right : Option (Grid 12) := box26365_9_gram32_rightRows.map Grid.ofRows
private theorem box26365_9_gram32_right_eq : splitChild? row26365Orientation.signs box26365_9_gram32_run32 0 0 2 4 (-116952122294024) true = box26365_9_gram32_right := by decide +kernel

private def box26365_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram32_left.bind (run row26365Orientation.signs 32 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042a8218460934063409140b287a16560948764659387b276429042a26163409130b287a18663946094a27487647492907296427642704260428432a82132402140))).map Grid.toRows)
private def box26365_9_gram33_run0 : Option (Grid 12) := box26365_9_gram33_run0Rows.map Grid.ofRows
private theorem box26365_9_gram33_run0_eq : (box26365_9_gram32_left.bind (run row26365Orientation.signs 32 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042a8218460934063409140b287a16560948764659387b276429042a26163409130b287a18663946094a27487647492907296427642704260428432a82132402140)) = box26365_9_gram33_run0 := by decide +kernel

private def box26365_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram33_run0.bind (run row26365Orientation.signs 32 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042))).map Grid.toRows)
private def box26365_9_gram33_run32 : Option (Grid 12) := box26365_9_gram33_run32Rows.map Grid.ofRows
private theorem box26365_9_gram33_run32_eq : (box26365_9_gram33_run0.bind (run row26365Orientation.signs 32 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042)) = box26365_9_gram33_run32 := by decide +kernel

private def box26365_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram33_run32.bind (run row26365Orientation.signs 5 0x81528132528182618251))).map Grid.toRows)
private def box26365_9_gram33_run64 : Option (Grid 12) := box26365_9_gram33_run64Rows.map Grid.ofRows
private theorem box26365_9_gram33_run64_eq : (box26365_9_gram33_run32.bind (run row26365Orientation.signs 5 0x81528132528182618251)) = box26365_9_gram33_run64 := by decide +kernel

private theorem box26365_9_gram33_run : box26365_9_gram32_left.bind (run row26365Orientation.signs 69 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042a8218460934063409140b287a16560948764659387b276429042a26163409130b287a18663946094a27487647492907296427642704260428432a82132402140) = box26365_9_gram33_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042a8218460934063409140b287a16560948764659387b276429042a26163409130b287a18663946094a27487647492907296427642704260428432a82132402140 box26365_9_gram33_run0_eq (run_from_eq row26365Orientation.signs 32 5 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042 box26365_9_gram33_run32_eq (box26365_9_gram33_run64_eq))

def box26365_9_gram33 : Tree 12 := .close 69 0x81528132528182618251324085ba81a6a165659352936142b532813265a152a1a861a26182613241a82163215321934063402140b287a186a1656194219487646593529387b290626042a8218460934063409140b287a16560948764659387b276429042a26163409130b287a18663946094a27487647492907296427642704260428432a82132402140
private theorem box26365_9_gram33_checked : box26365_9_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram33_run (by decide +kernel)

private def box26365_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram32_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140b287b1a6a186a165329461942194659352938143764271428761a82187218460934063409140714091307120a1656094a2746593769274929642714290427042))).map Grid.toRows)
private def box26365_9_gram34_run0 : Option (Grid 12) := box26365_9_gram34_run0Rows.map Grid.ofRows
private theorem box26365_9_gram34_run0_eq : (box26365_9_gram32_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140b287b1a6a186a165329461942194659352938143764271428761a82187218460934063409140714091307120a1656094a2746593769274929642714290427042)) = box26365_9_gram34_run0 := by decide +kernel

private def box26365_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram34_run0.bind (run row26365Orientation.signs 16 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140))).map Grid.toRows)
private def box26365_9_gram34_run32 : Option (Grid 12) := box26365_9_gram34_run32Rows.map Grid.ofRows
private theorem box26365_9_gram34_run32_eq : (box26365_9_gram34_run0.bind (run row26365Orientation.signs 16 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140)) = box26365_9_gram34_run32 := by decide +kernel

private theorem box26365_9_gram34_run : box26365_9_gram32_right.bind (run row26365Orientation.signs 48 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140b287b1a6a186a165329461942194659352938143764271428761a82187218460934063409140714091307120a1656094a2746593769274929642714290427042) = box26365_9_gram34_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140b287b1a6a186a165329461942194659352938143764271428761a82187218460934063409140714091307120a1656094a2746593769274929642714290427042 box26365_9_gram34_run0_eq (box26365_9_gram34_run32_eq)

def box26365_9_gram34 : Tree 12 := .close 48 0x81b7b1a5a165b1827142b532813265a152a18761a26182618721532132402140b287b1a6a186a165329461942194659352938143764271428761a82187218460934063409140714091307120a1656094a2746593769274929642714290427042
private theorem box26365_9_gram34_checked : box26365_9_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram34_run (by decide +kernel)

def box26365_9_gram32 : Tree 12 := .split 34 0xa297a742a261a186a821a29787b2a742a261b287a18687b2a821a297b28787b2a742a261b287a186a1656593a8216340a16560946593907287427042a261639474929642 2 4 (-116952122294024) box26365_9_gram33 box26365_9_gram34
private theorem box26365_9_gram32_checked : box26365_9_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram32_run box26365_9_gram32_left_eq box26365_9_gram32_right_eq box26365_9_gram33_checked box26365_9_gram34_checked

private def box26365_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram31_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_9_gram35_run0 : Option (Grid 12) := box26365_9_gram35_run0Rows.map Grid.ofRows
private theorem box26365_9_gram35_run0_eq : (box26365_9_gram31_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_9_gram35_run0 := by decide +kernel

private theorem box26365_9_gram35_run : box26365_9_gram31_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_9_gram35_run0 :=
  box26365_9_gram35_run0_eq

private def box26365_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram35_run0 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram35_left : Option (Grid 12) := box26365_9_gram35_leftRows.map Grid.ofRows
private theorem box26365_9_gram35_left_eq : splitChild? row26365Orientation.signs box26365_9_gram35_run0 0 0 2 4 (-116952122294024) false = box26365_9_gram35_left := by decide +kernel

private def box26365_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram35_run0 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram35_right : Option (Grid 12) := box26365_9_gram35_rightRows.map Grid.ofRows
private theorem box26365_9_gram35_right_eq : splitChild? row26365Orientation.signs box26365_9_gram35_run0 0 0 2 4 (-116952122294024) true = box26365_9_gram35_right := by decide +kernel

private def box26365_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram35_left.bind (run row26365Orientation.signs 20 0xa16565a1a261a186a16561946593a82191409130a297a1659072a742964270426042a26132402140))).map Grid.toRows)
private def box26365_9_gram36_run0 : Option (Grid 12) := box26365_9_gram36_run0Rows.map Grid.ofRows
private theorem box26365_9_gram36_run0_eq : (box26365_9_gram35_left.bind (run row26365Orientation.signs 20 0xa16565a1a261a186a16561946593a82191409130a297a1659072a742964270426042a26132402140)) = box26365_9_gram36_run0 := by decide +kernel

private theorem box26365_9_gram36_run : box26365_9_gram35_left.bind (run row26365Orientation.signs 20 0xa16565a1a261a186a16561946593a82191409130a297a1659072a742964270426042a26132402140) = box26365_9_gram36_run0 :=
  box26365_9_gram36_run0_eq

private def box26365_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram36_run0 0 0 2 9 (-167196184475921) false).map Grid.toRows)
private def box26365_9_gram36_left : Option (Grid 12) := box26365_9_gram36_leftRows.map Grid.ofRows
private theorem box26365_9_gram36_left_eq : splitChild? row26365Orientation.signs box26365_9_gram36_run0 0 0 2 9 (-167196184475921) false = box26365_9_gram36_left := by decide +kernel

private def box26365_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram36_run0 0 0 2 9 (-167196184475921) true).map Grid.toRows)
private def box26365_9_gram36_right : Option (Grid 12) := box26365_9_gram36_rightRows.map Grid.ofRows
private theorem box26365_9_gram36_right_eq : splitChild? row26365Orientation.signs box26365_9_gram36_run0 0 0 2 9 (-167196184475921) true = box26365_9_gram36_right := by decide +kernel

private def box26365_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram36_left.bind (run row26365Orientation.signs 32 0xa162a15252a1a261a2512140a186a1652194617465935293714265a1a821532132909340634091407140a186a16563947194619421946094529376927492709290629642904265a1a821))).map Grid.toRows)
private def box26365_9_gram37_run0 : Option (Grid 12) := box26365_9_gram37_run0Rows.map Grid.ofRows
private theorem box26365_9_gram37_run0_eq : (box26365_9_gram36_left.bind (run row26365Orientation.signs 32 0xa162a15252a1a261a2512140a186a1652194617465935293714265a1a821532132909340634091407140a186a16563947194619421946094529376927492709290629642904265a1a821)) = box26365_9_gram37_run0 := by decide +kernel

private def box26365_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram37_run0.bind (run row26365Orientation.signs 5 0xa162a15252a1a261a251))).map Grid.toRows)
private def box26365_9_gram37_run32 : Option (Grid 12) := box26365_9_gram37_run32Rows.map Grid.ofRows
private theorem box26365_9_gram37_run32_eq : (box26365_9_gram37_run0.bind (run row26365Orientation.signs 5 0xa162a15252a1a261a251)) = box26365_9_gram37_run32 := by decide +kernel

private theorem box26365_9_gram37_run : box26365_9_gram36_left.bind (run row26365Orientation.signs 37 0xa162a15252a1a261a2512140a186a1652194617465935293714265a1a821532132909340634091407140a186a16563947194619421946094529376927492709290629642904265a1a821) = box26365_9_gram37_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xa162a15252a1a261a2512140a186a1652194617465935293714265a1a821532132909340634091407140a186a16563947194619421946094529376927492709290629642904265a1a821 box26365_9_gram37_run0_eq (box26365_9_gram37_run32_eq)

def box26365_9_gram37 : Tree 12 := .close 37 0xa162a15252a1a261a2512140a186a1652194617465935293714265a1a821532132909340634091407140a186a16563947194619421946094529376927492709290629642904265a1a821
private theorem box26365_9_gram37_checked : box26365_9_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram37_run (by decide +kernel)

private def box26365_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram36_right.bind (run row26365Orientation.signs 15 0x61a56593532193406340a1866194609452939042a8219140639490729642))).map Grid.toRows)
private def box26365_9_gram38_run0 : Option (Grid 12) := box26365_9_gram38_run0Rows.map Grid.ofRows
private theorem box26365_9_gram38_run0_eq : (box26365_9_gram36_right.bind (run row26365Orientation.signs 15 0x61a56593532193406340a1866194609452939042a8219140639490729642)) = box26365_9_gram38_run0 := by decide +kernel

private theorem box26365_9_gram38_run : box26365_9_gram36_right.bind (run row26365Orientation.signs 15 0x61a56593532193406340a1866194609452939042a8219140639490729642) = box26365_9_gram38_run0 :=
  box26365_9_gram38_run0_eq

def box26365_9_gram38 : Tree 12 := .close 15 0x61a56593532193406340a1866194609452939042a8219140639490729642
private theorem box26365_9_gram38_checked : box26365_9_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram38_run (by decide +kernel)

def box26365_9_gram36 : Tree 12 := .split 20 0xa16565a1a261a186a16561946593a82191409130a297a1659072a742964270426042a26132402140 2 9 (-167196184475921) box26365_9_gram37 box26365_9_gram38
private theorem box26365_9_gram36_checked : box26365_9_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram36_run box26365_9_gram36_left_eq box26365_9_gram36_right_eq box26365_9_gram37_checked box26365_9_gram38_checked

private def box26365_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram35_right.bind (run row26365Orientation.signs 32 0xa16565a3a382a162a352614252a1a861a2618261a251a82165216321532132402140a186a1656194219465935293a82132909340634091409130a297a16563946094a2646593a74296429042))).map Grid.toRows)
private def box26365_9_gram39_run0 : Option (Grid 12) := box26365_9_gram39_run0Rows.map Grid.ofRows
private theorem box26365_9_gram39_run0_eq : (box26365_9_gram35_right.bind (run row26365Orientation.signs 32 0xa16565a3a382a162a352614252a1a861a2618261a251a82165216321532132402140a186a1656194219465935293a82132909340634091409130a297a16563946094a2646593a74296429042)) = box26365_9_gram39_run0 := by decide +kernel

private def box26365_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram39_run0.bind (run row26365Orientation.signs 6 0xa16565a3a382a162a3526142))).map Grid.toRows)
private def box26365_9_gram39_run32 : Option (Grid 12) := box26365_9_gram39_run32Rows.map Grid.ofRows
private theorem box26365_9_gram39_run32_eq : (box26365_9_gram39_run0.bind (run row26365Orientation.signs 6 0xa16565a3a382a162a3526142)) = box26365_9_gram39_run32 := by decide +kernel

private theorem box26365_9_gram39_run : box26365_9_gram35_right.bind (run row26365Orientation.signs 38 0xa16565a3a382a162a352614252a1a861a2618261a251a82165216321532132402140a186a1656194219465935293a82132909340634091409130a297a16563946094a2646593a74296429042) = box26365_9_gram39_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xa16565a3a382a162a352614252a1a861a2618261a251a82165216321532132402140a186a1656194219465935293a82132909340634091409130a297a16563946094a2646593a74296429042 box26365_9_gram39_run0_eq (box26365_9_gram39_run32_eq)

def box26365_9_gram39 : Tree 12 := .close 38 0xa16565a3a382a162a352614252a1a861a2618261a251a82165216321532132402140a186a1656194219465935293a82132909340634091409130a297a16563946094a2646593a74296429042
private theorem box26365_9_gram39_checked : box26365_9_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram39_run (by decide +kernel)

def box26365_9_gram35 : Tree 12 := .split 3 0x907270427492 2 4 (-116952122294024) box26365_9_gram36 box26365_9_gram39
private theorem box26365_9_gram35_checked : box26365_9_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram35_run box26365_9_gram35_left_eq box26365_9_gram35_right_eq box26365_9_gram36_checked box26365_9_gram39_checked

def box26365_9_gram31 : Tree 12 := .split 0 0x0 2 9 (-172951335580481) box26365_9_gram32 box26365_9_gram35
private theorem box26365_9_gram31_checked : box26365_9_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram31_run box26365_9_gram31_left_eq box26365_9_gram31_right_eq box26365_9_gram32_checked box26365_9_gram35_checked

def box26365_9_gram21 : Tree 12 := .split 0 0x0 2 4 (-125357851518875) box26365_9_gram22 box26365_9_gram31
theorem box26365_9_gram21_checked : box26365_9_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram21_run box26365_9_gram21_left_eq box26365_9_gram21_right_eq box26365_9_gram22_checked box26365_9_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
