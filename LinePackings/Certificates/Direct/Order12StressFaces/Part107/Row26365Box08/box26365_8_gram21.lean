module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_8_gram21_run : box26365_8_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram5_right

private def box26365_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram5_right 0 0 2 4 (-126075666209001) false).map Grid.toRows)
private def box26365_8_gram21_left : Option (Grid 12) := box26365_8_gram21_leftRows.map Grid.ofRows
private theorem box26365_8_gram21_left_eq : splitChild? row26365Orientation.signs box26365_8_gram5_right 0 0 2 4 (-126075666209001) false = box26365_8_gram21_left := by decide +kernel

private def box26365_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram5_right 0 0 2 4 (-126075666209001) true).map Grid.toRows)
private def box26365_8_gram21_right : Option (Grid 12) := box26365_8_gram21_rightRows.map Grid.ofRows
private theorem box26365_8_gram21_right_eq : splitChild? row26365Orientation.signs box26365_8_gram5_right 0 0 2 4 (-126075666209001) true = box26365_8_gram21_right := by decide +kernel

private def box26365_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram21_left.bind (run row26365Orientation.signs 14 0x65215321a18652937042a8215321a165529374928432a26132402140))).map Grid.toRows)
private def box26365_8_gram22_run0 : Option (Grid 12) := box26365_8_gram22_run0Rows.map Grid.ofRows
private theorem box26365_8_gram22_run0_eq : (box26365_8_gram21_left.bind (run row26365Orientation.signs 14 0x65215321a18652937042a8215321a165529374928432a26132402140)) = box26365_8_gram22_run0 := by decide +kernel

private theorem box26365_8_gram22_run : box26365_8_gram21_left.bind (run row26365Orientation.signs 14 0x65215321a18652937042a8215321a165529374928432a26132402140) = box26365_8_gram22_run0 :=
  box26365_8_gram22_run0_eq

private def box26365_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram22_run0 0 0 2 9 (-172447474069130) false).map Grid.toRows)
private def box26365_8_gram22_left : Option (Grid 12) := box26365_8_gram22_leftRows.map Grid.ofRows
private theorem box26365_8_gram22_left_eq : splitChild? row26365Orientation.signs box26365_8_gram22_run0 0 0 2 9 (-172447474069130) false = box26365_8_gram22_left := by decide +kernel

private def box26365_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram22_run0 0 0 2 9 (-172447474069130) true).map Grid.toRows)
private def box26365_8_gram22_right : Option (Grid 12) := box26365_8_gram22_rightRows.map Grid.ofRows
private theorem box26365_8_gram22_right_eq : splitChild? row26365Orientation.signs box26365_8_gram22_run0 0 0 2 9 (-172447474069130) true = box26365_8_gram22_right := by decide +kernel

private def box26365_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram22_left.bind (run row26365Orientation.signs 32 0xa186a821a297b287a16587b2a7428761a261b287a1867194619487b2a82165219140a297b2879072a74271427042a2619130a165876452937692749290729642))).map Grid.toRows)
private def box26365_8_gram23_run0 : Option (Grid 12) := box26365_8_gram23_run0Rows.map Grid.ofRows
private theorem box26365_8_gram23_run0_eq : (box26365_8_gram22_left.bind (run row26365Orientation.signs 32 0xa186a821a297b287a16587b2a7428761a261b287a1867194619487b2a82165219140a297b2879072a74271427042a2619130a165876452937692749290729642)) = box26365_8_gram23_run0 := by decide +kernel

private theorem box26365_8_gram23_run : box26365_8_gram22_left.bind (run row26365Orientation.signs 32 0xa186a821a297b287a16587b2a7428761a261b287a1867194619487b2a82165219140a297b2879072a74271427042a2619130a165876452937692749290729642) = box26365_8_gram23_run0 :=
  box26365_8_gram23_run0_eq

private def box26365_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram23_run0 0 0 2 4 (-134660705873311) false).map Grid.toRows)
private def box26365_8_gram23_left : Option (Grid 12) := box26365_8_gram23_leftRows.map Grid.ofRows
private theorem box26365_8_gram23_left_eq : splitChild? row26365Orientation.signs box26365_8_gram23_run0 0 0 2 4 (-134660705873311) false = box26365_8_gram23_left := by decide +kernel

private def box26365_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram23_run0 0 0 2 4 (-134660705873311) true).map Grid.toRows)
private def box26365_8_gram23_right : Option (Grid 12) := box26365_8_gram23_rightRows.map Grid.ofRows
private theorem box26365_8_gram23_right_eq : splitChild? row26365Orientation.signs box26365_8_gram23_run0 0 0 2 4 (-134660705873311) true = box26365_8_gram23_right := by decide +kernel

private def box26365_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram23_left.bind (run row26365Orientation.signs 10 0x85baa843b532853284328261a321532132402140))).map Grid.toRows)
private def box26365_8_gram24_run0 : Option (Grid 12) := box26365_8_gram24_run0Rows.map Grid.ofRows
private theorem box26365_8_gram24_run0_eq : (box26365_8_gram23_left.bind (run row26365Orientation.signs 10 0x85baa843b532853284328261a321532132402140)) = box26365_8_gram24_run0 := by decide +kernel

private theorem box26365_8_gram24_run : box26365_8_gram23_left.bind (run row26365Orientation.signs 10 0x85baa843b532853284328261a321532132402140) = box26365_8_gram24_run0 :=
  box26365_8_gram24_run0_eq

def box26365_8_gram24 : Tree 12 := .close 10 0x85baa843b532853284328261a321532132402140
private theorem box26365_8_gram24_checked : box26365_8_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram24_run (by decide +kernel)

private def box26365_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram23_right.bind (run row26365Orientation.signs 32 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a67196a186b1a5a165619487b276427142b53265a187618261a82191407196a1866194a274769274929162964271429042a261))).map Grid.toRows)
private def box26365_8_gram25_run0 : Option (Grid 12) := box26365_8_gram25_run0Rows.map Grid.ofRows
private theorem box26365_8_gram25_run0_eq : (box26365_8_gram23_right.bind (run row26365Orientation.signs 32 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a67196a186b1a5a165619487b276427142b53265a187618261a82191407196a1866194a274769274929162964271429042a261)) = box26365_8_gram25_run0 := by decide +kernel

private def box26365_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram25_run0.bind (run row26365Orientation.signs 29 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b532))).map Grid.toRows)
private def box26365_8_gram25_run32 : Option (Grid 12) := box26365_8_gram25_run32Rows.map Grid.ofRows
private theorem box26365_8_gram25_run32_eq : (box26365_8_gram25_run0.bind (run row26365Orientation.signs 29 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b532)) = box26365_8_gram25_run32 := by decide +kernel

private theorem box26365_8_gram25_run : box26365_8_gram23_right.bind (run row26365Orientation.signs 61 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a67196a186b1a5a165619487b276427142b53265a187618261a82191407196a1866194a274769274929162964271429042a261) = box26365_8_gram25_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a67196a186b1a5a165619487b276427142b53265a187618261a82191407196a1866194a274769274929162964271429042a261 box26365_8_gram25_run0_eq (box26365_8_gram25_run32_eq)

def box26365_8_gram25 : Tree 12 := .close 61 0xb186b1a5b674b593b483b392b382b972b472b9328132b281b32182b7b287b1a5a16587b2b53265a1b281b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a67196a186b1a5a165619487b276427142b53265a187618261a82191407196a1866194a274769274929162964271429042a261
private theorem box26365_8_gram25_checked : box26365_8_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram25_run (by decide +kernel)

def box26365_8_gram23 : Tree 12 := .split 32 0xa186a821a297b287a16587b2a7428761a261b287a1867194619487b2a82165219140a297b2879072a74271427042a2619130a165876452937692749290729642 2 4 (-134660705873311) box26365_8_gram24 box26365_8_gram25
private theorem box26365_8_gram23_checked : box26365_8_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram23_run box26365_8_gram23_left_eq box26365_8_gram23_right_eq box26365_8_gram24_checked box26365_8_gram25_checked

private def box26365_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram22_right.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a2515321b287a1657194529387b265a1876153219140b287a1867194529387b271429041a821532191409130a297b287a16587645293769274929072a7429642a261))).map Grid.toRows)
private def box26365_8_gram26_run0 : Option (Grid 12) := box26365_8_gram26_run0Rows.map Grid.ofRows
private theorem box26365_8_gram26_run0_eq : (box26365_8_gram22_right.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a2515321b287a1657194529387b265a1876153219140b287a1867194529387b271429041a821532191409130a297b287a16587645293769274929072a7429642a261)) = box26365_8_gram26_run0 := by decide +kernel

private def box26365_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram26_run0.bind (run row26365Orientation.signs 19 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a251))).map Grid.toRows)
private def box26365_8_gram26_run32 : Option (Grid 12) := box26365_8_gram26_run32Rows.map Grid.ofRows
private theorem box26365_8_gram26_run32_eq : (box26365_8_gram26_run0.bind (run row26365Orientation.signs 19 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a251)) = box26365_8_gram26_run32 := by decide +kernel

private theorem box26365_8_gram26_run : box26365_8_gram22_right.bind (run row26365Orientation.signs 51 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a2515321b287a1657194529387b265a1876153219140b287a1867194529387b271429041a821532191409130a297b287a16587645293769274929072a7429642a261) = box26365_8_gram26_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a2515321b287a1657194529387b265a1876153219140b287a1867194529387b271429041a821532191409130a297b287a16587645293769274929072a7429642a261 box26365_8_gram26_run0_eq (box26365_8_gram26_run32_eq)

private def box26365_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram26_run32 0 0 2 4 (-134660705873311) false).map Grid.toRows)
private def box26365_8_gram26_left : Option (Grid 12) := box26365_8_gram26_leftRows.map Grid.ofRows
private theorem box26365_8_gram26_left_eq : splitChild? row26365Orientation.signs box26365_8_gram26_run32 0 0 2 4 (-134660705873311) false = box26365_8_gram26_left := by decide +kernel

private def box26365_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram26_run32 0 0 2 4 (-134660705873311) true).map Grid.toRows)
private def box26365_8_gram26_right : Option (Grid 12) := box26365_8_gram26_rightRows.map Grid.ofRows
private theorem box26365_8_gram26_right_eq : splitChild? row26365Orientation.signs box26365_8_gram26_run32 0 0 2 4 (-134660705873311) true = box26365_8_gram26_right := by decide +kernel

private def box26365_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram26_left.bind (run row26365Orientation.signs 14 0x32858265659352936583528396426342853282616321532132402140))).map Grid.toRows)
private def box26365_8_gram27_run0 : Option (Grid 12) := box26365_8_gram27_run0Rows.map Grid.ofRows
private theorem box26365_8_gram27_run0_eq : (box26365_8_gram26_left.bind (run row26365Orientation.signs 14 0x32858265659352936583528396426342853282616321532132402140)) = box26365_8_gram27_run0 := by decide +kernel

private theorem box26365_8_gram27_run : box26365_8_gram26_left.bind (run row26365Orientation.signs 14 0x32858265659352936583528396426342853282616321532132402140) = box26365_8_gram27_run0 :=
  box26365_8_gram27_run0_eq

def box26365_8_gram27 : Tree 12 := .close 14 0x32858265659352936583528396426342853282616321532132402140
private theorem box26365_8_gram27_checked : box26365_8_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram27_run (by decide +kernel)

private def box26365_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram26_right.bind (run row26365Orientation.signs 29 0xa297b287b1a5a16587b2a742b53265a18761a251b287b1a67196a186a16561947642714265a1876191407196a186619476927492964290426042))).map Grid.toRows)
private def box26365_8_gram28_run0 : Option (Grid 12) := box26365_8_gram28_run0Rows.map Grid.ofRows
private theorem box26365_8_gram28_run0_eq : (box26365_8_gram26_right.bind (run row26365Orientation.signs 29 0xa297b287b1a5a16587b2a742b53265a18761a251b287b1a67196a186a16561947642714265a1876191407196a186619476927492964290426042)) = box26365_8_gram28_run0 := by decide +kernel

private theorem box26365_8_gram28_run : box26365_8_gram26_right.bind (run row26365Orientation.signs 29 0xa297b287b1a5a16587b2a742b53265a18761a251b287b1a67196a186a16561947642714265a1876191407196a186619476927492964290426042) = box26365_8_gram28_run0 :=
  box26365_8_gram28_run0_eq

private def box26365_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram28_run0 0 0 2 9 (-166669918697167) false).map Grid.toRows)
private def box26365_8_gram28_left : Option (Grid 12) := box26365_8_gram28_leftRows.map Grid.ofRows
private theorem box26365_8_gram28_left_eq : splitChild? row26365Orientation.signs box26365_8_gram28_run0 0 0 2 9 (-166669918697167) false = box26365_8_gram28_left := by decide +kernel

private def box26365_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram28_run0 0 0 2 9 (-166669918697167) true).map Grid.toRows)
private def box26365_8_gram28_right : Option (Grid 12) := box26365_8_gram28_rightRows.map Grid.ofRows
private theorem box26365_8_gram28_right_eq : splitChild? row26365Orientation.signs box26365_8_gram28_run0 0 0 2 9 (-166669918697167) true = box26365_8_gram28_right := by decide +kernel

private def box26365_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram28_left.bind (run row26365Orientation.signs 19 0xb392b382b972b28182b7b287b28187618261b1a6a186b1a5719461947692749291629642b532))).map Grid.toRows)
private def box26365_8_gram29_run0 : Option (Grid 12) := box26365_8_gram29_run0Rows.map Grid.ofRows
private theorem box26365_8_gram29_run0_eq : (box26365_8_gram28_left.bind (run row26365Orientation.signs 19 0xb392b382b972b28182b7b287b28187618261b1a6a186b1a5719461947692749291629642b532)) = box26365_8_gram29_run0 := by decide +kernel

private theorem box26365_8_gram29_run : box26365_8_gram28_left.bind (run row26365Orientation.signs 19 0xb392b382b972b28182b7b287b28187618261b1a6a186b1a5719461947692749291629642b532) = box26365_8_gram29_run0 :=
  box26365_8_gram29_run0_eq

def box26365_8_gram29 : Tree 12 := .close 19 0xb392b382b972b28182b7b287b28187618261b1a6a186b1a5719461947692749291629642b532
private theorem box26365_8_gram29_checked : box26365_8_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram29_run (by decide +kernel)

private def box26365_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram28_right.bind (run row26365Orientation.signs 32 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b53285328761a251a821b321a3215321914085baa297b287b1a6a386a186b1a5a1656394719461948764529387b2769274926392907290629642b53265a1a821b321))).map Grid.toRows)
private def box26365_8_gram30_run0 : Option (Grid 12) := box26365_8_gram30_run0Rows.map Grid.ofRows
private theorem box26365_8_gram30_run0_eq : (box26365_8_gram28_right.bind (run row26365Orientation.signs 32 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b53285328761a251a821b321a3215321914085baa297b287b1a6a386a186b1a5a1656394719461948764529387b2769274926392907290629642b53265a1a821b321)) = box26365_8_gram30_run0 := by decide +kernel

private def box26365_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram30_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b532))).map Grid.toRows)
private def box26365_8_gram30_run32 : Option (Grid 12) := box26365_8_gram30_run32Rows.map Grid.ofRows
private theorem box26365_8_gram30_run32_eq : (box26365_8_gram30_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b532)) = box26365_8_gram30_run32 := by decide +kernel

private def box26365_8_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram30_run32.bind (run row26365Orientation.signs 11 0xb186b1a5a1956194b674b483b692b392b582b382b972))).map Grid.toRows)
private def box26365_8_gram30_run64 : Option (Grid 12) := box26365_8_gram30_run64Rows.map Grid.ofRows
private theorem box26365_8_gram30_run64_eq : (box26365_8_gram30_run32.bind (run row26365Orientation.signs 11 0xb186b1a5a1956194b674b483b692b392b582b382b972)) = box26365_8_gram30_run64 := by decide +kernel

private theorem box26365_8_gram30_run : box26365_8_gram28_right.bind (run row26365Orientation.signs 75 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b53285328761a251a821b321a3215321914085baa297b287b1a6a386a186b1a5a1656394719461948764529387b2769274926392907290629642b53265a1a821b321) = box26365_8_gram30_run64 :=
  run_from_eq row26365Orientation.signs 32 43 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b53285328761a251a821b321a3215321914085baa297b287b1a6a386a186b1a5a1656394719461948764529387b2769274926392907290629642b53265a1a821b321 box26365_8_gram30_run0_eq (run_from_eq row26365Orientation.signs 32 11 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b532 box26365_8_gram30_run32_eq (box26365_8_gram30_run64_eq))

def box26365_8_gram30 : Tree 12 := .close 75 0xb186b1a5a1956194b674b483b692b392b582b382b972b472a962b932b5328532b6a1b28152819341b3215321914085bab1a9a297b28782a6a186b1a591a5a19561945293a95387b29072a9628152a7427042b932b53285328761a251a821b321a3215321914085baa297b287b1a6a386a186b1a5a1656394719461948764529387b2769274926392907290629642b53265a1a821b321
private theorem box26365_8_gram30_checked : box26365_8_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram30_run (by decide +kernel)

def box26365_8_gram28 : Tree 12 := .split 29 0xa297b287b1a5a16587b2a742b53265a18761a251b287b1a67196a186a16561947642714265a1876191407196a186619476927492964290426042 2 9 (-166669918697167) box26365_8_gram29 box26365_8_gram30
private theorem box26365_8_gram28_checked : box26365_8_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram28_run box26365_8_gram28_left_eq box26365_8_gram28_right_eq box26365_8_gram29_checked box26365_8_gram30_checked

def box26365_8_gram26 : Tree 12 := .split 51 0x85bab532b28787b2b28787b2b28787b2a8215321a297b287a165529387b2a74265a18761a2515321b287a1657194529387b265a1876153219140b287a1867194529387b271429041a821532191409130a297b287a16587645293769274929072a7429642a261 2 4 (-134660705873311) box26365_8_gram27 box26365_8_gram28
private theorem box26365_8_gram26_checked : box26365_8_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram26_run box26365_8_gram26_left_eq box26365_8_gram26_right_eq box26365_8_gram27_checked box26365_8_gram28_checked

def box26365_8_gram22 : Tree 12 := .split 14 0x65215321a18652937042a8215321a165529374928432a26132402140 2 9 (-172447474069130) box26365_8_gram23 box26365_8_gram26
private theorem box26365_8_gram22_checked : box26365_8_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram22_run box26365_8_gram22_left_eq box26365_8_gram22_right_eq box26365_8_gram23_checked box26365_8_gram26_checked

private theorem box26365_8_gram31_run : box26365_8_gram21_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram21_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram21_right

private def box26365_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram21_right 0 0 2 9 (-172447474069130) false).map Grid.toRows)
private def box26365_8_gram31_left : Option (Grid 12) := box26365_8_gram31_leftRows.map Grid.ofRows
private theorem box26365_8_gram31_left_eq : splitChild? row26365Orientation.signs box26365_8_gram21_right 0 0 2 9 (-172447474069130) false = box26365_8_gram31_left := by decide +kernel

private def box26365_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram21_right 0 0 2 9 (-172447474069130) true).map Grid.toRows)
private def box26365_8_gram31_right : Option (Grid 12) := box26365_8_gram31_rightRows.map Grid.ofRows
private theorem box26365_8_gram31_right_eq : splitChild? row26365Orientation.signs box26365_8_gram21_right 0 0 2 9 (-172447474069130) true = box26365_8_gram31_right := by decide +kernel

private def box26365_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram31_left.bind (run row26365Orientation.signs 9 0xa186a821a16590727042a2616340a2747492))).map Grid.toRows)
private def box26365_8_gram32_run0 : Option (Grid 12) := box26365_8_gram32_run0Rows.map Grid.ofRows
private theorem box26365_8_gram32_run0_eq : (box26365_8_gram31_left.bind (run row26365Orientation.signs 9 0xa186a821a16590727042a2616340a2747492)) = box26365_8_gram32_run0 := by decide +kernel

private theorem box26365_8_gram32_run : box26365_8_gram31_left.bind (run row26365Orientation.signs 9 0xa186a821a16590727042a2616340a2747492) = box26365_8_gram32_run0 :=
  box26365_8_gram32_run0_eq

private def box26365_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram32_run0 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram32_left : Option (Grid 12) := box26365_8_gram32_leftRows.map Grid.ofRows
private theorem box26365_8_gram32_left_eq : splitChild? row26365Orientation.signs box26365_8_gram32_run0 0 0 2 4 (-117490626544691) false = box26365_8_gram32_left := by decide +kernel

private def box26365_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram32_run0 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram32_right : Option (Grid 12) := box26365_8_gram32_rightRows.map Grid.ofRows
private theorem box26365_8_gram32_right_eq : splitChild? row26365Orientation.signs box26365_8_gram32_run0 0 0 2 4 (-117490626544691) true = box26365_8_gram32_right := by decide +kernel

private def box26365_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram32_left.bind (run row26365Orientation.signs 27 0x61a5659363215321934063402140a18661942194529390626042a821934091409130a1656094a2746593749296429042a26132402140))).map Grid.toRows)
private def box26365_8_gram33_run0 : Option (Grid 12) := box26365_8_gram33_run0Rows.map Grid.ofRows
private theorem box26365_8_gram33_run0_eq : (box26365_8_gram32_left.bind (run row26365Orientation.signs 27 0x61a5659363215321934063402140a18661942194529390626042a821934091409130a1656094a2746593749296429042a26132402140)) = box26365_8_gram33_run0 := by decide +kernel

private theorem box26365_8_gram33_run : box26365_8_gram32_left.bind (run row26365Orientation.signs 27 0x61a5659363215321934063402140a18661942194529390626042a821934091409130a1656094a2746593749296429042a26132402140) = box26365_8_gram33_run0 :=
  box26365_8_gram33_run0_eq

def box26365_8_gram33 : Tree 12 := .close 27 0x61a5659363215321934063402140a18661942194529390626042a821934091409130a1656094a2746593749296429042a26132402140
private theorem box26365_8_gram33_checked : box26365_8_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram33_run (by decide +kernel)

private def box26365_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram32_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a1656593b1827142b532813265a152a18761a261826176216321532193406340324071402140b287b1a6a186a165329461942194659352937042604287619041a821872193409140714091307120a165a2746074a264659376927492964290427042))).map Grid.toRows)
private def box26365_8_gram34_run0 : Option (Grid 12) := box26365_8_gram34_run0Rows.map Grid.ofRows
private theorem box26365_8_gram34_run0_eq : (box26365_8_gram32_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a1656593b1827142b532813265a152a18761a261826176216321532193406340324071402140b287b1a6a186a165329461942194659352937042604287619041a821872193409140714091307120a165a2746074a264659376927492964290427042)) = box26365_8_gram34_run0 := by decide +kernel

private def box26365_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram34_run0.bind (run row26365Orientation.signs 19 0x81b7b1a5a1656593b1827142b532813265a152a18761a2618261762163215321934063403240))).map Grid.toRows)
private def box26365_8_gram34_run32 : Option (Grid 12) := box26365_8_gram34_run32Rows.map Grid.ofRows
private theorem box26365_8_gram34_run32_eq : (box26365_8_gram34_run0.bind (run row26365Orientation.signs 19 0x81b7b1a5a1656593b1827142b532813265a152a18761a2618261762163215321934063403240)) = box26365_8_gram34_run32 := by decide +kernel

private theorem box26365_8_gram34_run : box26365_8_gram32_right.bind (run row26365Orientation.signs 51 0x81b7b1a5a1656593b1827142b532813265a152a18761a261826176216321532193406340324071402140b287b1a6a186a165329461942194659352937042604287619041a821872193409140714091307120a165a2746074a264659376927492964290427042) = box26365_8_gram34_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0x81b7b1a5a1656593b1827142b532813265a152a18761a261826176216321532193406340324071402140b287b1a6a186a165329461942194659352937042604287619041a821872193409140714091307120a165a2746074a264659376927492964290427042 box26365_8_gram34_run0_eq (box26365_8_gram34_run32_eq)

def box26365_8_gram34 : Tree 12 := .close 51 0x81b7b1a5a1656593b1827142b532813265a152a18761a261826176216321532193406340324071402140b287b1a6a186a165329461942194659352937042604287619041a821872193409140714091307120a165a2746074a264659376927492964290427042
private theorem box26365_8_gram34_checked : box26365_8_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram34_run (by decide +kernel)

def box26365_8_gram32 : Tree 12 := .split 9 0xa186a821a16590727042a2616340a2747492 2 4 (-117490626544691) box26365_8_gram33 box26365_8_gram34
private theorem box26365_8_gram32_checked : box26365_8_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram32_run box26365_8_gram32_left_eq box26365_8_gram32_right_eq box26365_8_gram33_checked box26365_8_gram34_checked

private def box26365_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram31_right.bind (run row26365Orientation.signs 24 0xa297a186a742a2619041a82163409130a297a186a165609465939072a7427042a261a8216340a297a165639474929642))).map Grid.toRows)
private def box26365_8_gram35_run0 : Option (Grid 12) := box26365_8_gram35_run0Rows.map Grid.ofRows
private theorem box26365_8_gram35_run0_eq : (box26365_8_gram31_right.bind (run row26365Orientation.signs 24 0xa297a186a742a2619041a82163409130a297a186a165609465939072a7427042a261a8216340a297a165639474929642)) = box26365_8_gram35_run0 := by decide +kernel

private theorem box26365_8_gram35_run : box26365_8_gram31_right.bind (run row26365Orientation.signs 24 0xa297a186a742a2619041a82163409130a297a186a165609465939072a7427042a261a8216340a297a165639474929642) = box26365_8_gram35_run0 :=
  box26365_8_gram35_run0_eq

private def box26365_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram35_run0 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram35_left : Option (Grid 12) := box26365_8_gram35_leftRows.map Grid.ofRows
private theorem box26365_8_gram35_left_eq : splitChild? row26365Orientation.signs box26365_8_gram35_run0 0 0 2 4 (-117490626544691) false = box26365_8_gram35_left := by decide +kernel

private def box26365_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram35_run0 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram35_right : Option (Grid 12) := box26365_8_gram35_rightRows.map Grid.ofRows
private theorem box26365_8_gram35_right_eq : splitChild? row26365Orientation.signs box26365_8_gram35_run0 0 0 2 4 (-117490626544691) true = box26365_8_gram35_right := by decide +kernel

private def box26365_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram35_left.bind (run row26365Orientation.signs 32 0xa162a152614252a1a261a2512140a186a16561942194529365a1a8215321329093409140a297a186a165619421946593a7429042a2619041a82163409140a297a186a165639460946593529374929072a742964270426042a261a82132402140))).map Grid.toRows)
private def box26365_8_gram36_run0 : Option (Grid 12) := box26365_8_gram36_run0Rows.map Grid.ofRows
private theorem box26365_8_gram36_run0_eq : (box26365_8_gram35_left.bind (run row26365Orientation.signs 32 0xa162a152614252a1a261a2512140a186a16561942194529365a1a8215321329093409140a297a186a165619421946593a7429042a2619041a82163409140a297a186a165639460946593529374929072a742964270426042a261a82132402140)) = box26365_8_gram36_run0 := by decide +kernel

private def box26365_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram36_run0.bind (run row26365Orientation.signs 16 0xa162a152614252a1a261a2512140a186a16561942194529365a1a82153213290))).map Grid.toRows)
private def box26365_8_gram36_run32 : Option (Grid 12) := box26365_8_gram36_run32Rows.map Grid.ofRows
private theorem box26365_8_gram36_run32_eq : (box26365_8_gram36_run0.bind (run row26365Orientation.signs 16 0xa162a152614252a1a261a2512140a186a16561942194529365a1a82153213290)) = box26365_8_gram36_run32 := by decide +kernel

private theorem box26365_8_gram36_run : box26365_8_gram35_left.bind (run row26365Orientation.signs 48 0xa162a152614252a1a261a2512140a186a16561942194529365a1a8215321329093409140a297a186a165619421946593a7429042a2619041a82163409140a297a186a165639460946593529374929072a742964270426042a261a82132402140) = box26365_8_gram36_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xa162a152614252a1a261a2512140a186a16561942194529365a1a8215321329093409140a297a186a165619421946593a7429042a2619041a82163409140a297a186a165639460946593529374929072a742964270426042a261a82132402140 box26365_8_gram36_run0_eq (box26365_8_gram36_run32_eq)

def box26365_8_gram36 : Tree 12 := .close 48 0xa162a152614252a1a261a2512140a186a16561942194529365a1a8215321329093409140a297a186a165619421946593a7429042a2619041a82163409140a297a186a165639460946593529374929072a742964270426042a261a82132402140
private theorem box26365_8_gram36_checked : box26365_8_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram36_run (by decide +kernel)

private def box26365_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram35_right.bind (run row26365Orientation.signs 23 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329093406340914060729642764290427042))).map Grid.toRows)
private def box26365_8_gram37_run0 : Option (Grid 12) := box26365_8_gram37_run0Rows.map Grid.ofRows
private theorem box26365_8_gram37_run0_eq : (box26365_8_gram35_right.bind (run row26365Orientation.signs 23 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329093406340914060729642764290427042)) = box26365_8_gram37_run0 := by decide +kernel

private theorem box26365_8_gram37_run : box26365_8_gram35_right.bind (run row26365Orientation.signs 23 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329093406340914060729642764290427042) = box26365_8_gram37_run0 :=
  box26365_8_gram37_run0_eq

def box26365_8_gram37 : Tree 12 := .close 23 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329093406340914060729642764290427042
private theorem box26365_8_gram37_checked : box26365_8_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram37_run (by decide +kernel)

def box26365_8_gram35 : Tree 12 := .split 24 0xa297a186a742a2619041a82163409130a297a186a165609465939072a7427042a261a8216340a297a165639474929642 2 4 (-117490626544691) box26365_8_gram36 box26365_8_gram37
private theorem box26365_8_gram35_checked : box26365_8_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram35_run box26365_8_gram35_left_eq box26365_8_gram35_right_eq box26365_8_gram36_checked box26365_8_gram37_checked

def box26365_8_gram31 : Tree 12 := .split 0 0x0 2 9 (-172447474069130) box26365_8_gram32 box26365_8_gram35
private theorem box26365_8_gram31_checked : box26365_8_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram31_run box26365_8_gram31_left_eq box26365_8_gram31_right_eq box26365_8_gram32_checked box26365_8_gram35_checked

def box26365_8_gram21 : Tree 12 := .split 0 0x0 2 4 (-126075666209001) box26365_8_gram22 box26365_8_gram31
theorem box26365_8_gram21_checked : box26365_8_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram21_run box26365_8_gram21_left_eq box26365_8_gram21_right_eq box26365_8_gram22_checked box26365_8_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
