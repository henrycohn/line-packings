module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram463_run : box36647_8_gram462_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram462_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram462_left

private def box36647_8_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram462_left 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram463_left : Option (Grid 11) := box36647_8_gram463_leftRows.map Grid.ofRows
private theorem box36647_8_gram463_left_eq : splitChild? row36647Orientation.signs box36647_8_gram462_left 0 0 4 6 (-172840822932960) false = box36647_8_gram463_left := by decide +kernel

private def box36647_8_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram462_left 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram463_right : Option (Grid 11) := box36647_8_gram463_rightRows.map Grid.ofRows
private theorem box36647_8_gram463_right_eq : splitChild? row36647Orientation.signs box36647_8_gram462_left 0 0 4 6 (-172840822932960) true = box36647_8_gram463_right := by decide +kernel

private def box36647_8_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram463_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_8_gram464_run0 : Option (Grid 11) := box36647_8_gram464_run0Rows.map Grid.ofRows
private theorem box36647_8_gram464_run0_eq : (box36647_8_gram463_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_8_gram464_run0 := by decide +kernel

private theorem box36647_8_gram464_run : box36647_8_gram463_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_8_gram464_run0 :=
  box36647_8_gram464_run0_eq

private def box36647_8_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram464_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram464_left : Option (Grid 11) := box36647_8_gram464_leftRows.map Grid.ofRows
private theorem box36647_8_gram464_left_eq : splitChild? row36647Orientation.signs box36647_8_gram464_run0 0 0 5 6 (71858036567557) false = box36647_8_gram464_left := by decide +kernel

private def box36647_8_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram464_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram464_right : Option (Grid 11) := box36647_8_gram464_rightRows.map Grid.ofRows
private theorem box36647_8_gram464_right_eq : splitChild? row36647Orientation.signs box36647_8_gram464_run0 0 0 5 6 (71858036567557) true = box36647_8_gram464_right := by decide +kernel

private def box36647_8_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram464_left.bind (run row36647Orientation.signs 3 0x42a6a4659564))).map Grid.toRows)
private def box36647_8_gram465_run0 : Option (Grid 11) := box36647_8_gram465_run0Rows.map Grid.ofRows
private theorem box36647_8_gram465_run0_eq : (box36647_8_gram464_left.bind (run row36647Orientation.signs 3 0x42a6a4659564)) = box36647_8_gram465_run0 := by decide +kernel

private theorem box36647_8_gram465_run : box36647_8_gram464_left.bind (run row36647Orientation.signs 3 0x42a6a4659564) = box36647_8_gram465_run0 :=
  box36647_8_gram465_run0_eq

private def box36647_8_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram465_run0 0 0 4 5 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram465_left : Option (Grid 11) := box36647_8_gram465_leftRows.map Grid.ofRows
private theorem box36647_8_gram465_left_eq : splitChild? row36647Orientation.signs box36647_8_gram465_run0 0 0 4 5 (109726581454583) false = box36647_8_gram465_left := by decide +kernel

private def box36647_8_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram465_run0 0 0 4 5 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram465_right : Option (Grid 11) := box36647_8_gram465_rightRows.map Grid.ofRows
private theorem box36647_8_gram465_right_eq : splitChild? row36647Orientation.signs box36647_8_gram465_run0 0 0 4 5 (109726581454583) true = box36647_8_gram465_right := by decide +kernel

private def box36647_8_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram465_left.bind (run row36647Orientation.signs 8 0x61524251a9642154425121a6426561949154))).map Grid.toRows)
private def box36647_8_gram466_run0 : Option (Grid 11) := box36647_8_gram466_run0Rows.map Grid.ofRows
private theorem box36647_8_gram466_run0_eq : (box36647_8_gram465_left.bind (run row36647Orientation.signs 8 0x61524251a9642154425121a6426561949154)) = box36647_8_gram466_run0 := by decide +kernel

private def box36647_8_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram466_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_8_gram466_run8 : Option (Grid 11) := box36647_8_gram466_run8Rows.map Grid.ofRows
private theorem box36647_8_gram466_run8_eq : (box36647_8_gram466_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_8_gram466_run8 := by decide +kernel

private theorem box36647_8_gram466_run : box36647_8_gram465_left.bind (run row36647Orientation.signs 9 0x61524251a9642154425121a6426561949154) = box36647_8_gram466_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x61524251a9642154425121a6426561949154 box36647_8_gram466_run0_eq (box36647_8_gram466_run8_eq)

private def box36647_8_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram466_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram466_left : Option (Grid 11) := box36647_8_gram466_leftRows.map Grid.ofRows
private theorem box36647_8_gram466_left_eq : splitChild? row36647Orientation.signs box36647_8_gram466_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram466_left := by decide +kernel

private def box36647_8_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram466_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram466_right : Option (Grid 11) := box36647_8_gram466_rightRows.map Grid.ofRows
private theorem box36647_8_gram466_right_eq : splitChild? row36647Orientation.signs box36647_8_gram466_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram466_right := by decide +kernel

private def box36647_8_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram466_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154))).map Grid.toRows)
private def box36647_8_gram467_run0 : Option (Grid 11) := box36647_8_gram467_run0Rows.map Grid.ofRows
private theorem box36647_8_gram467_run0_eq : (box36647_8_gram466_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154)) = box36647_8_gram467_run0 := by decide +kernel

private theorem box36647_8_gram467_run : box36647_8_gram466_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154) = box36647_8_gram467_run0 :=
  box36647_8_gram467_run0_eq

private def box36647_8_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram467_run0 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram467_left : Option (Grid 11) := box36647_8_gram467_leftRows.map Grid.ofRows
private theorem box36647_8_gram467_left_eq : splitChild? row36647Orientation.signs box36647_8_gram467_run0 0 0 5 6 (59235188271882) false = box36647_8_gram467_left := by decide +kernel

private def box36647_8_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram467_run0 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram467_right : Option (Grid 11) := box36647_8_gram467_rightRows.map Grid.ofRows
private theorem box36647_8_gram467_right_eq : splitChild? row36647Orientation.signs box36647_8_gram467_run0 0 0 5 6 (59235188271882) true = box36647_8_gram467_right := by decide +kernel

private def box36647_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram467_left.bind (run row36647Orientation.signs 8 0xa0848073874270424051804181a97492a06260525042a9614051502182a992a682a6a465a2654265a16521656154))).map Grid.toRows)
private def box36647_8_gram468_run0 : Option (Grid 11) := box36647_8_gram468_run0Rows.map Grid.ofRows
private theorem box36647_8_gram468_run0_eq : (box36647_8_gram467_left.bind (run row36647Orientation.signs 8 0xa0848073874270424051804181a97492a06260525042a9614051502182a992a682a6a465a2654265a16521656154)) = box36647_8_gram468_run0 := by decide +kernel

private def box36647_8_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram468_run0.bind (run row36647Orientation.signs 8 0xa0848073874270424051804181a97492a06260525042a9614051502182a9))).map Grid.toRows)
private def box36647_8_gram468_run8 : Option (Grid 11) := box36647_8_gram468_run8Rows.map Grid.ofRows
private theorem box36647_8_gram468_run8_eq : (box36647_8_gram468_run0.bind (run row36647Orientation.signs 8 0xa0848073874270424051804181a97492a06260525042a9614051502182a9)) = box36647_8_gram468_run8 := by decide +kernel

private def box36647_8_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram468_run8.bind (run row36647Orientation.signs 7 0xa0848073874270424051804181a9))).map Grid.toRows)
private def box36647_8_gram468_run16 : Option (Grid 11) := box36647_8_gram468_run16Rows.map Grid.ofRows
private theorem box36647_8_gram468_run16_eq : (box36647_8_gram468_run8.bind (run row36647Orientation.signs 7 0xa0848073874270424051804181a9)) = box36647_8_gram468_run16 := by decide +kernel

private theorem box36647_8_gram468_run : box36647_8_gram467_left.bind (run row36647Orientation.signs 23 0xa0848073874270424051804181a97492a06260525042a9614051502182a992a682a6a465a2654265a16521656154) = box36647_8_gram468_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa0848073874270424051804181a97492a06260525042a9614051502182a992a682a6a465a2654265a16521656154 box36647_8_gram468_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa0848073874270424051804181a97492a06260525042a9614051502182a9 box36647_8_gram468_run8_eq (box36647_8_gram468_run16_eq))

def box36647_8_gram468 : Tree 11 := .close 23 0xa0848073874270424051804181a97492a06260525042a9614051502182a992a682a6a465a2654265a16521656154
private theorem box36647_8_gram468_checked : box36647_8_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram467_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram468_run (by decide +kernel)

private def box36647_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram467_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704240517492a05250424051502182a992a682a67495a465a265426521656154))).map Grid.toRows)
private def box36647_8_gram469_run0 : Option (Grid 11) := box36647_8_gram469_run0Rows.map Grid.ofRows
private theorem box36647_8_gram469_run0_eq : (box36647_8_gram467_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704240517492a05250424051502182a992a682a67495a465a265426521656154)) = box36647_8_gram469_run0 := by decide +kernel

private def box36647_8_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram469_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742704240517492a05250424051502182a9))).map Grid.toRows)
private def box36647_8_gram469_run8 : Option (Grid 11) := box36647_8_gram469_run8Rows.map Grid.ofRows
private theorem box36647_8_gram469_run8_eq : (box36647_8_gram469_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742704240517492a05250424051502182a9)) = box36647_8_gram469_run8 := by decide +kernel

private def box36647_8_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram469_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_8_gram469_run16 : Option (Grid 11) := box36647_8_gram469_run16Rows.map Grid.ofRows
private theorem box36647_8_gram469_run16_eq : (box36647_8_gram469_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_8_gram469_run16 := by decide +kernel

private theorem box36647_8_gram469_run : box36647_8_gram467_right.bind (run row36647Orientation.signs 20 0x40a8a08480738742704240517492a05250424051502182a992a682a67495a465a265426521656154) = box36647_8_gram469_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742704240517492a05250424051502182a992a682a67495a465a265426521656154 box36647_8_gram469_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742704240517492a05250424051502182a9 box36647_8_gram469_run8_eq (box36647_8_gram469_run16_eq))

def box36647_8_gram469 : Tree 11 := .close 20 0x40a8a08480738742704240517492a05250424051502182a992a682a67495a465a265426521656154
private theorem box36647_8_gram469_checked : box36647_8_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram467_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram469_run (by decide +kernel)

def box36647_8_gram467 : Tree 11 := .split 6 0xa96198649154869495646154 5 6 (59235188271882) box36647_8_gram468 box36647_8_gram469
private theorem box36647_8_gram467_checked : box36647_8_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram466_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram467_run box36647_8_gram467_left_eq box36647_8_gram467_right_eq box36647_8_gram468_checked box36647_8_gram469_checked

private def box36647_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram466_right.bind (run row36647Orientation.signs 2 0x54626542))).map Grid.toRows)
private def box36647_8_gram470_run0 : Option (Grid 11) := box36647_8_gram470_run0Rows.map Grid.ofRows
private theorem box36647_8_gram470_run0_eq : (box36647_8_gram466_right.bind (run row36647Orientation.signs 2 0x54626542)) = box36647_8_gram470_run0 := by decide +kernel

private theorem box36647_8_gram470_run : box36647_8_gram466_right.bind (run row36647Orientation.signs 2 0x54626542) = box36647_8_gram470_run0 :=
  box36647_8_gram470_run0_eq

def box36647_8_gram470 : Tree 11 := .close 2 0x54626542
private theorem box36647_8_gram470_checked : box36647_8_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram466_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram470_run (by decide +kernel)

def box36647_8_gram466 : Tree 11 := .split 9 0x61524251a9642154425121a6426561949154 4 6 (-185463671228635) box36647_8_gram467 box36647_8_gram470
private theorem box36647_8_gram466_checked : box36647_8_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram465_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram466_run box36647_8_gram466_left_eq box36647_8_gram466_right_eq box36647_8_gram467_checked box36647_8_gram470_checked

private def box36647_8_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram465_right.bind (run row36647Orientation.signs 8 0x6152425190515021216561542154425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_8_gram471_run0 : Option (Grid 11) := box36647_8_gram471_run0Rows.map Grid.ofRows
private theorem box36647_8_gram471_run0_eq : (box36647_8_gram465_right.bind (run row36647Orientation.signs 8 0x6152425190515021216561542154425121a661949154615221a6619495649154)) = box36647_8_gram471_run0 := by decide +kernel

private def box36647_8_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram471_run0.bind (run row36647Orientation.signs 8 0x61524251905150212165615421544251))).map Grid.toRows)
private def box36647_8_gram471_run8 : Option (Grid 11) := box36647_8_gram471_run8Rows.map Grid.ofRows
private theorem box36647_8_gram471_run8_eq : (box36647_8_gram471_run0.bind (run row36647Orientation.signs 8 0x61524251905150212165615421544251)) = box36647_8_gram471_run8 := by decide +kernel

private theorem box36647_8_gram471_run : box36647_8_gram465_right.bind (run row36647Orientation.signs 16 0x6152425190515021216561542154425121a661949154615221a6619495649154) = box36647_8_gram471_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6152425190515021216561542154425121a661949154615221a6619495649154 box36647_8_gram471_run0_eq (box36647_8_gram471_run8_eq)

private def box36647_8_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram471_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram471_left : Option (Grid 11) := box36647_8_gram471_leftRows.map Grid.ofRows
private theorem box36647_8_gram471_left_eq : splitChild? row36647Orientation.signs box36647_8_gram471_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram471_left := by decide +kernel

private def box36647_8_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram471_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram471_right : Option (Grid 11) := box36647_8_gram471_rightRows.map Grid.ofRows
private theorem box36647_8_gram471_right_eq : splitChild? row36647Orientation.signs box36647_8_gram471_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram471_right := by decide +kernel

private def box36647_8_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram471_left.bind (run row36647Orientation.signs 5 0xa9619864915486949564))).map Grid.toRows)
private def box36647_8_gram472_run0 : Option (Grid 11) := box36647_8_gram472_run0Rows.map Grid.ofRows
private theorem box36647_8_gram472_run0_eq : (box36647_8_gram471_left.bind (run row36647Orientation.signs 5 0xa9619864915486949564)) = box36647_8_gram472_run0 := by decide +kernel

private theorem box36647_8_gram472_run : box36647_8_gram471_left.bind (run row36647Orientation.signs 5 0xa9619864915486949564) = box36647_8_gram472_run0 :=
  box36647_8_gram472_run0_eq

private def box36647_8_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram472_run0 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram472_left : Option (Grid 11) := box36647_8_gram472_leftRows.map Grid.ofRows
private theorem box36647_8_gram472_left_eq : splitChild? row36647Orientation.signs box36647_8_gram472_run0 0 0 5 6 (59235188271882) false = box36647_8_gram472_left := by decide +kernel

private def box36647_8_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram472_run0 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram472_right : Option (Grid 11) := box36647_8_gram472_rightRows.map Grid.ofRows
private theorem box36647_8_gram472_right_eq : splitChild? row36647Orientation.signs box36647_8_gram472_run0 0 0 5 6 (59235188271882) true = box36647_8_gram472_right := by decide +kernel

private def box36647_8_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram472_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265a16521656154))).map Grid.toRows)
private def box36647_8_gram473_run0 : Option (Grid 11) := box36647_8_gram473_run0Rows.map Grid.ofRows
private theorem box36647_8_gram473_run0_eq : (box36647_8_gram472_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265a16521656154)) = box36647_8_gram473_run0 := by decide +kernel

private def box36647_8_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram473_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a961))).map Grid.toRows)
private def box36647_8_gram473_run8 : Option (Grid 11) := box36647_8_gram473_run8Rows.map Grid.ofRows
private theorem box36647_8_gram473_run8_eq : (box36647_8_gram473_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a961)) = box36647_8_gram473_run8 := by decide +kernel

private def box36647_8_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram473_run8.bind (run row36647Orientation.signs 4 0x8073874280427042))).map Grid.toRows)
private def box36647_8_gram473_run16 : Option (Grid 11) := box36647_8_gram473_run16Rows.map Grid.ofRows
private theorem box36647_8_gram473_run16_eq : (box36647_8_gram473_run8.bind (run row36647Orientation.signs 4 0x8073874280427042)) = box36647_8_gram473_run16 := by decide +kernel

private theorem box36647_8_gram473_run : box36647_8_gram472_left.bind (run row36647Orientation.signs 20 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265a16521656154) = box36647_8_gram473_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265a16521656154 box36647_8_gram473_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x8073874280427042405182a980a97492a06260525042a961 box36647_8_gram473_run8_eq (box36647_8_gram473_run16_eq))

def box36647_8_gram473 : Tree 11 := .close 20 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265a16521656154
private theorem box36647_8_gram473_checked : box36647_8_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram472_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram473_run (by decide +kernel)

private def box36647_8_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram472_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a05250424051502192a682a67495a465a265426521659564))).map Grid.toRows)
private def box36647_8_gram474_run0 : Option (Grid 11) := box36647_8_gram474_run0Rows.map Grid.ofRows
private theorem box36647_8_gram474_run0_eq : (box36647_8_gram472_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a05250424051502192a682a67495a465a265426521659564)) = box36647_8_gram474_run0 := by decide +kernel

private def box36647_8_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram474_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a052504240515021))).map Grid.toRows)
private def box36647_8_gram474_run8 : Option (Grid 11) := box36647_8_gram474_run8Rows.map Grid.ofRows
private theorem box36647_8_gram474_run8_eq : (box36647_8_gram474_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a052504240515021)) = box36647_8_gram474_run8 := by decide +kernel

private def box36647_8_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram474_run8.bind (run row36647Orientation.signs 5 0x40a8a08480738742a042))).map Grid.toRows)
private def box36647_8_gram474_run16 : Option (Grid 11) := box36647_8_gram474_run16Rows.map Grid.ofRows
private theorem box36647_8_gram474_run16_eq : (box36647_8_gram474_run8.bind (run row36647Orientation.signs 5 0x40a8a08480738742a042)) = box36647_8_gram474_run16 := by decide +kernel

private theorem box36647_8_gram474_run : box36647_8_gram472_right.bind (run row36647Orientation.signs 21 0x40a8a08480738742a0427042405182a97492a05250424051502192a682a67495a465a265426521659564) = box36647_8_gram474_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a8a08480738742a0427042405182a97492a05250424051502192a682a67495a465a265426521659564 box36647_8_gram474_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a08480738742a0427042405182a97492a052504240515021 box36647_8_gram474_run8_eq (box36647_8_gram474_run16_eq))

def box36647_8_gram474 : Tree 11 := .close 21 0x40a8a08480738742a0427042405182a97492a05250424051502192a682a67495a465a265426521659564
private theorem box36647_8_gram474_checked : box36647_8_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram472_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram474_run (by decide +kernel)

def box36647_8_gram472 : Tree 11 := .split 5 0xa9619864915486949564 5 6 (59235188271882) box36647_8_gram473 box36647_8_gram474
private theorem box36647_8_gram472_checked : box36647_8_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram471_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram472_run box36647_8_gram472_left_eq box36647_8_gram472_right_eq box36647_8_gram473_checked box36647_8_gram474_checked

private def box36647_8_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram471_right.bind (run row36647Orientation.signs 4 0x6542654142656154))).map Grid.toRows)
private def box36647_8_gram475_run0 : Option (Grid 11) := box36647_8_gram475_run0Rows.map Grid.ofRows
private theorem box36647_8_gram475_run0_eq : (box36647_8_gram471_right.bind (run row36647Orientation.signs 4 0x6542654142656154)) = box36647_8_gram475_run0 := by decide +kernel

private theorem box36647_8_gram475_run : box36647_8_gram471_right.bind (run row36647Orientation.signs 4 0x6542654142656154) = box36647_8_gram475_run0 :=
  box36647_8_gram475_run0_eq

def box36647_8_gram475 : Tree 11 := .close 4 0x6542654142656154
private theorem box36647_8_gram475_checked : box36647_8_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram471_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram475_run (by decide +kernel)

def box36647_8_gram471 : Tree 11 := .split 16 0x6152425190515021216561542154425121a661949154615221a6619495649154 4 6 (-185463671228635) box36647_8_gram472 box36647_8_gram475
private theorem box36647_8_gram471_checked : box36647_8_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram465_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram471_run box36647_8_gram471_left_eq box36647_8_gram471_right_eq box36647_8_gram472_checked box36647_8_gram475_checked

def box36647_8_gram465 : Tree 11 := .split 3 0x42a6a4659564 4 5 (109726581454583) box36647_8_gram466 box36647_8_gram471
private theorem box36647_8_gram465_checked : box36647_8_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram464_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram465_run box36647_8_gram465_left_eq box36647_8_gram465_right_eq box36647_8_gram466_checked box36647_8_gram471_checked

private theorem box36647_8_gram476_run : box36647_8_gram464_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram464_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram464_right

private def box36647_8_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram464_right 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram476_left : Option (Grid 11) := box36647_8_gram476_leftRows.map Grid.ofRows
private theorem box36647_8_gram476_left_eq : splitChild? row36647Orientation.signs box36647_8_gram464_right 0 0 5 6 (84480884863232) false = box36647_8_gram476_left := by decide +kernel

private def box36647_8_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram464_right 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram476_right : Option (Grid 11) := box36647_8_gram476_rightRows.map Grid.ofRows
private theorem box36647_8_gram476_right_eq : splitChild? row36647Orientation.signs box36647_8_gram464_right 0 0 5 6 (84480884863232) true = box36647_8_gram476_right := by decide +kernel

private def box36647_8_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram476_left.bind (run row36647Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box36647_8_gram477_run0 : Option (Grid 11) := box36647_8_gram477_run0Rows.map Grid.ofRows
private theorem box36647_8_gram477_run0_eq : (box36647_8_gram476_left.bind (run row36647Orientation.signs 3 0x82a642a6a265)) = box36647_8_gram477_run0 := by decide +kernel

private theorem box36647_8_gram477_run : box36647_8_gram476_left.bind (run row36647Orientation.signs 3 0x82a642a6a265) = box36647_8_gram477_run0 :=
  box36647_8_gram477_run0_eq

private def box36647_8_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram477_run0 0 0 4 5 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram477_left : Option (Grid 11) := box36647_8_gram477_leftRows.map Grid.ofRows
private theorem box36647_8_gram477_left_eq : splitChild? row36647Orientation.signs box36647_8_gram477_run0 0 0 4 5 (109726581454583) false = box36647_8_gram477_left := by decide +kernel

private def box36647_8_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram477_run0 0 0 4 5 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram477_right : Option (Grid 11) := box36647_8_gram477_rightRows.map Grid.ofRows
private theorem box36647_8_gram477_right_eq : splitChild? row36647Orientation.signs box36647_8_gram477_run0 0 0 4 5 (109726581454583) true = box36647_8_gram477_right := by decide +kernel

private def box36647_8_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram477_left.bind (run row36647Orientation.signs 8 0x915495619154956191549561825461546152425121a66194915442659564))).map Grid.toRows)
private def box36647_8_gram478_run0 : Option (Grid 11) := box36647_8_gram478_run0Rows.map Grid.ofRows
private theorem box36647_8_gram478_run0_eq : (box36647_8_gram477_left.bind (run row36647Orientation.signs 8 0x915495619154956191549561825461546152425121a66194915442659564)) = box36647_8_gram478_run0 := by decide +kernel

private def box36647_8_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram478_run0.bind (run row36647Orientation.signs 7 0x9154956191549561915495618254))).map Grid.toRows)
private def box36647_8_gram478_run8 : Option (Grid 11) := box36647_8_gram478_run8Rows.map Grid.ofRows
private theorem box36647_8_gram478_run8_eq : (box36647_8_gram478_run0.bind (run row36647Orientation.signs 7 0x9154956191549561915495618254)) = box36647_8_gram478_run8 := by decide +kernel

private theorem box36647_8_gram478_run : box36647_8_gram477_left.bind (run row36647Orientation.signs 15 0x915495619154956191549561825461546152425121a66194915442659564) = box36647_8_gram478_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x915495619154956191549561825461546152425121a66194915442659564 box36647_8_gram478_run0_eq (box36647_8_gram478_run8_eq)

private def box36647_8_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram478_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram478_left : Option (Grid 11) := box36647_8_gram478_leftRows.map Grid.ofRows
private theorem box36647_8_gram478_left_eq : splitChild? row36647Orientation.signs box36647_8_gram478_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram478_left := by decide +kernel

private def box36647_8_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram478_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram478_right : Option (Grid 11) := box36647_8_gram478_rightRows.map Grid.ofRows
private theorem box36647_8_gram478_right_eq : splitChild? row36647Orientation.signs box36647_8_gram478_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram478_right := by decide +kernel

private def box36647_8_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram478_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465216598649564865491546154a9619561))).map Grid.toRows)
private def box36647_8_gram479_run0 : Option (Grid 11) := box36647_8_gram479_run0Rows.map Grid.ofRows
private theorem box36647_8_gram479_run0_eq : (box36647_8_gram478_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465216598649564865491546154a9619561)) = box36647_8_gram479_run0 := by decide +kernel

private def box36647_8_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram479_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465))).map Grid.toRows)
private def box36647_8_gram479_run8 : Option (Grid 11) := box36647_8_gram479_run8Rows.map Grid.ofRows
private theorem box36647_8_gram479_run8_eq : (box36647_8_gram479_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465)) = box36647_8_gram479_run8 := by decide +kernel

private def box36647_8_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram479_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a9617651))).map Grid.toRows)
private def box36647_8_gram479_run16 : Option (Grid 11) := box36647_8_gram479_run16Rows.map Grid.ofRows
private theorem box36647_8_gram479_run16_eq : (box36647_8_gram479_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a9617651)) = box36647_8_gram479_run16 := by decide +kernel

private def box36647_8_gram479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram479_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492))).map Grid.toRows)
private def box36647_8_gram479_run24 : Option (Grid 11) := box36647_8_gram479_run24Rows.map Grid.ofRows
private theorem box36647_8_gram479_run24_eq : (box36647_8_gram479_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405142a672a5a7657492)) = box36647_8_gram479_run24 := by decide +kernel

private def box36647_8_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram479_run24.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_8_gram479_run32 : Option (Grid 11) := box36647_8_gram479_run32Rows.map Grid.ofRows
private theorem box36647_8_gram479_run32_eq : (box36647_8_gram479_run24.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_8_gram479_run32 := by decide +kernel

private theorem box36647_8_gram479_run : box36647_8_gram478_left.bind (run row36647Orientation.signs 35 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465216598649564865491546154a9619561) = box36647_8_gram479_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465216598649564865491546154a9619561 box36647_8_gram479_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465 box36647_8_gram479_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a9617651 box36647_8_gram479_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a08480738742a0427042405142a672a5a7657492 box36647_8_gram479_run24_eq (box36647_8_gram479_run32_eq))))

def box36647_8_gram479 : Tree 11 := .close 35 0x40a8a08480738742a0427042405142a672a5a7657492a062a45260525042a7917691a96176514051502182a992a642a674957195a465216598649564865491546154a9619561
private theorem box36647_8_gram479_checked : box36647_8_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram478_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram479_run (by decide +kernel)

private def box36647_8_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram478_right.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_8_gram480_run0 : Option (Grid 11) := box36647_8_gram480_run0Rows.map Grid.ofRows
private theorem box36647_8_gram480_run0_eq : (box36647_8_gram478_right.bind (run row36647Orientation.signs 1 0x6542)) = box36647_8_gram480_run0 := by decide +kernel

private theorem box36647_8_gram480_run : box36647_8_gram478_right.bind (run row36647Orientation.signs 1 0x6542) = box36647_8_gram480_run0 :=
  box36647_8_gram480_run0_eq

def box36647_8_gram480 : Tree 11 := .close 1 0x6542
private theorem box36647_8_gram480_checked : box36647_8_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram478_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram480_run (by decide +kernel)

def box36647_8_gram478 : Tree 11 := .split 15 0x915495619154956191549561825461546152425121a66194915442659564 4 6 (-185463671228635) box36647_8_gram479 box36647_8_gram480
private theorem box36647_8_gram478_checked : box36647_8_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram477_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram478_run box36647_8_gram478_left_eq box36647_8_gram478_right_eq box36647_8_gram479_checked box36647_8_gram480_checked

private def box36647_8_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram477_right.bind (run row36647Orientation.signs 8 0x618471547451904181a9716582546152a96142514051618421546152425181a921a992a6a9649154a465986495648654))).map Grid.toRows)
private def box36647_8_gram481_run0 : Option (Grid 11) := box36647_8_gram481_run0Rows.map Grid.ofRows
private theorem box36647_8_gram481_run0_eq : (box36647_8_gram477_right.bind (run row36647Orientation.signs 8 0x618471547451904181a9716582546152a96142514051618421546152425181a921a992a6a9649154a465986495648654)) = box36647_8_gram481_run0 := by decide +kernel

private def box36647_8_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram481_run0.bind (run row36647Orientation.signs 8 0x618471547451904181a9716582546152a96142514051618421546152425181a9))).map Grid.toRows)
private def box36647_8_gram481_run8 : Option (Grid 11) := box36647_8_gram481_run8Rows.map Grid.ofRows
private theorem box36647_8_gram481_run8_eq : (box36647_8_gram481_run0.bind (run row36647Orientation.signs 8 0x618471547451904181a9716582546152a96142514051618421546152425181a9)) = box36647_8_gram481_run8 := by decide +kernel

private def box36647_8_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram481_run8.bind (run row36647Orientation.signs 8 0x618471547451904181a9716582546152))).map Grid.toRows)
private def box36647_8_gram481_run16 : Option (Grid 11) := box36647_8_gram481_run16Rows.map Grid.ofRows
private theorem box36647_8_gram481_run16_eq : (box36647_8_gram481_run8.bind (run row36647Orientation.signs 8 0x618471547451904181a9716582546152)) = box36647_8_gram481_run16 := by decide +kernel

private theorem box36647_8_gram481_run : box36647_8_gram477_right.bind (run row36647Orientation.signs 24 0x618471547451904181a9716582546152a96142514051618421546152425181a921a992a6a9649154a465986495648654) = box36647_8_gram481_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x618471547451904181a9716582546152a96142514051618421546152425181a921a992a6a9649154a465986495648654 box36647_8_gram481_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x618471547451904181a9716582546152a96142514051618421546152425181a9 box36647_8_gram481_run8_eq (box36647_8_gram481_run16_eq))

private def box36647_8_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram481_run16 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram481_left : Option (Grid 11) := box36647_8_gram481_leftRows.map Grid.ofRows
private theorem box36647_8_gram481_left_eq : splitChild? row36647Orientation.signs box36647_8_gram481_run16 0 0 4 6 (-185463671228635) false = box36647_8_gram481_left := by decide +kernel

private def box36647_8_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram481_run16 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram481_right : Option (Grid 11) := box36647_8_gram481_rightRows.map Grid.ofRows
private theorem box36647_8_gram481_right_eq : splitChild? row36647Orientation.signs box36647_8_gram481_run16 0 0 4 6 (-185463671228635) true = box36647_8_gram481_right := by decide +kernel

private def box36647_8_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram481_left.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6a496a465a16521657694956486546154))).map Grid.toRows)
private def box36647_8_gram482_run0 : Option (Grid 11) := box36647_8_gram482_run0Rows.map Grid.ofRows
private theorem box36647_8_gram482_run0_eq : (box36647_8_gram481_left.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6a496a465a16521657694956486546154)) = box36647_8_gram482_run0 := by decide +kernel

private def box36647_8_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram482_run0.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6))).map Grid.toRows)
private def box36647_8_gram482_run8 : Option (Grid 11) := box36647_8_gram482_run8Rows.map Grid.ofRows
private theorem box36647_8_gram482_run8_eq : (box36647_8_gram482_run0.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6)) = box36647_8_gram482_run8 := by decide +kernel

private def box36647_8_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram482_run8.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a9))).map Grid.toRows)
private def box36647_8_gram482_run16 : Option (Grid 11) := box36647_8_gram482_run16Rows.map Grid.ofRows
private theorem box36647_8_gram482_run16_eq : (box36647_8_gram482_run8.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a9)) = box36647_8_gram482_run16 := by decide +kernel

private def box36647_8_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram482_run16.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054))).map Grid.toRows)
private def box36647_8_gram482_run24 : Option (Grid 11) := box36647_8_gram482_run24Rows.map Grid.ofRows
private theorem box36647_8_gram482_run24_eq : (box36647_8_gram482_run16.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054)) = box36647_8_gram482_run24 := by decide +kernel

private def box36647_8_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram482_run24.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a7917691))).map Grid.toRows)
private def box36647_8_gram482_run32 : Option (Grid 11) := box36647_8_gram482_run32Rows.map Grid.ofRows
private theorem box36647_8_gram482_run32_eq : (box36647_8_gram482_run24.bind (run row36647Orientation.signs 8 0xa08480738742a0428042704272a5a7657492a452a7917691)) = box36647_8_gram482_run32 := by decide +kernel

private def box36647_8_gram482_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram482_run32.bind (run row36647Orientation.signs 4 0xa08480738742a042))).map Grid.toRows)
private def box36647_8_gram482_run40 : Option (Grid 11) := box36647_8_gram482_run40Rows.map Grid.ofRows
private theorem box36647_8_gram482_run40_eq : (box36647_8_gram482_run32.bind (run row36647Orientation.signs 4 0xa08480738742a042)) = box36647_8_gram482_run40 := by decide +kernel

private theorem box36647_8_gram482_run : box36647_8_gram481_left.bind (run row36647Orientation.signs 44 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6a496a465a16521657694956486546154) = box36647_8_gram482_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6a496a465a16521657694956486546154 box36647_8_gram482_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6 box36647_8_gram482_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a9 box36647_8_gram482_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054 box36647_8_gram482_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa08480738742a0428042704272a5a7657492a452a7917691 box36647_8_gram482_run32_eq (box36647_8_gram482_run40_eq)))))

def box36647_8_gram482 : Tree 11 := .close 44 0xa08480738742a0428042704272a5a7657492a452a791769182a980a992a6749672a5716598649054a042a7917691a9614051804186a981a998649154a0525042a9614051502142a6a496a465a16521657694956486546154
private theorem box36647_8_gram482_checked : box36647_8_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram481_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram482_run (by decide +kernel)

private def box36647_8_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram481_right.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_8_gram483_run0 : Option (Grid 11) := box36647_8_gram483_run0Rows.map Grid.ofRows
private theorem box36647_8_gram483_run0_eq : (box36647_8_gram481_right.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_8_gram483_run0 := by decide +kernel

private theorem box36647_8_gram483_run : box36647_8_gram481_right.bind (run row36647Orientation.signs 2 0x51646154) = box36647_8_gram483_run0 :=
  box36647_8_gram483_run0_eq

def box36647_8_gram483 : Tree 11 := .close 2 0x51646154
private theorem box36647_8_gram483_checked : box36647_8_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram481_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram483_run (by decide +kernel)

def box36647_8_gram481 : Tree 11 := .split 24 0x618471547451904181a9716582546152a96142514051618421546152425181a921a992a6a9649154a465986495648654 4 6 (-185463671228635) box36647_8_gram482 box36647_8_gram483
private theorem box36647_8_gram481_checked : box36647_8_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram477_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram481_run box36647_8_gram481_left_eq box36647_8_gram481_right_eq box36647_8_gram482_checked box36647_8_gram483_checked

def box36647_8_gram477 : Tree 11 := .split 3 0x82a642a6a265 4 5 (109726581454583) box36647_8_gram478 box36647_8_gram481
private theorem box36647_8_gram477_checked : box36647_8_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram476_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram477_run box36647_8_gram477_left_eq box36647_8_gram477_right_eq box36647_8_gram478_checked box36647_8_gram481_checked

private def box36647_8_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram476_right.bind (run row36647Orientation.signs 8 0x21a9a964915442a69276a465a26595647652))).map Grid.toRows)
private def box36647_8_gram484_run0 : Option (Grid 11) := box36647_8_gram484_run0Rows.map Grid.ofRows
private theorem box36647_8_gram484_run0_eq : (box36647_8_gram476_right.bind (run row36647Orientation.signs 8 0x21a9a964915442a69276a465a26595647652)) = box36647_8_gram484_run0 := by decide +kernel

private def box36647_8_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram484_run0.bind (run row36647Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box36647_8_gram484_run8 : Option (Grid 11) := box36647_8_gram484_run8Rows.map Grid.ofRows
private theorem box36647_8_gram484_run8_eq : (box36647_8_gram484_run0.bind (run row36647Orientation.signs 1 0x21a9)) = box36647_8_gram484_run8 := by decide +kernel

private theorem box36647_8_gram484_run : box36647_8_gram476_right.bind (run row36647Orientation.signs 9 0x21a9a964915442a69276a465a26595647652) = box36647_8_gram484_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a9a964915442a69276a465a26595647652 box36647_8_gram484_run0_eq (box36647_8_gram484_run8_eq)

private def box36647_8_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram484_run8 0 0 4 5 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram484_left : Option (Grid 11) := box36647_8_gram484_leftRows.map Grid.ofRows
private theorem box36647_8_gram484_left_eq : splitChild? row36647Orientation.signs box36647_8_gram484_run8 0 0 4 5 (109726581454583) false = box36647_8_gram484_left := by decide +kernel

private def box36647_8_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram484_run8 0 0 4 5 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram484_right : Option (Grid 11) := box36647_8_gram484_rightRows.map Grid.ofRows
private theorem box36647_8_gram484_right_eq : splitChild? row36647Orientation.signs box36647_8_gram484_run8 0 0 4 5 (109726581454583) true = box36647_8_gram484_right := by decide +kernel

private def box36647_8_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram484_left.bind (run row36647Orientation.signs 8 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152956174517165825421546152425191542154425121a942659864956486549154))).map Grid.toRows)
private def box36647_8_gram485_run0 : Option (Grid 11) := box36647_8_gram485_run0Rows.map Grid.ofRows
private theorem box36647_8_gram485_run0_eq : (box36647_8_gram484_left.bind (run row36647Orientation.signs 8 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152956174517165825421546152425191542154425121a942659864956486549154)) = box36647_8_gram485_run0 := by decide +kernel

private def box36647_8_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_run0.bind (run row36647Orientation.signs 8 0x81a99154a961956131203210915495613120321091549561312032109154956131203210915495613120915495619154956191547154615295617451716582542154615242519154))).map Grid.toRows)
private def box36647_8_gram485_run8 : Option (Grid 11) := box36647_8_gram485_run8Rows.map Grid.ofRows
private theorem box36647_8_gram485_run8_eq : (box36647_8_gram485_run0.bind (run row36647Orientation.signs 8 0x81a99154a961956131203210915495613120321091549561312032109154956131203210915495613120915495619154956191547154615295617451716582542154615242519154)) = box36647_8_gram485_run8 := by decide +kernel

private def box36647_8_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_run8.bind (run row36647Orientation.signs 8 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152))).map Grid.toRows)
private def box36647_8_gram485_run16 : Option (Grid 11) := box36647_8_gram485_run16Rows.map Grid.ofRows
private theorem box36647_8_gram485_run16_eq : (box36647_8_gram485_run8.bind (run row36647Orientation.signs 8 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152)) = box36647_8_gram485_run16 := by decide +kernel

private def box36647_8_gram485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_run16.bind (run row36647Orientation.signs 8 0x81a99154a96195613120321091549561312032109154956131203210915495613120321091549561))).map Grid.toRows)
private def box36647_8_gram485_run24 : Option (Grid 11) := box36647_8_gram485_run24Rows.map Grid.ofRows
private theorem box36647_8_gram485_run24_eq : (box36647_8_gram485_run16.bind (run row36647Orientation.signs 8 0x81a99154a96195613120321091549561312032109154956131203210915495613120321091549561)) = box36647_8_gram485_run24 := by decide +kernel

private def box36647_8_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_run24.bind (run row36647Orientation.signs 8 0x81a99154a961956131203210915495613120321091549561))).map Grid.toRows)
private def box36647_8_gram485_run32 : Option (Grid 11) := box36647_8_gram485_run32Rows.map Grid.ofRows
private theorem box36647_8_gram485_run32_eq : (box36647_8_gram485_run24.bind (run row36647Orientation.signs 8 0x81a99154a961956131203210915495613120321091549561)) = box36647_8_gram485_run32 := by decide +kernel

private def box36647_8_gram485_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_run32.bind (run row36647Orientation.signs 4 0x81a99154a9619561))).map Grid.toRows)
private def box36647_8_gram485_run40 : Option (Grid 11) := box36647_8_gram485_run40Rows.map Grid.ofRows
private theorem box36647_8_gram485_run40_eq : (box36647_8_gram485_run32.bind (run row36647Orientation.signs 4 0x81a99154a9619561)) = box36647_8_gram485_run40 := by decide +kernel

private theorem box36647_8_gram485_run : box36647_8_gram484_left.bind (run row36647Orientation.signs 44 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152956174517165825421546152425191542154425121a942659864956486549154) = box36647_8_gram485_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152956174517165825421546152425191542154425121a942659864956486549154 box36647_8_gram485_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x81a99154a961956131203210915495613120321091549561312032109154956131203210915495613120915495619154956191547154615295617451716582542154615242519154 box36647_8_gram485_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152 box36647_8_gram485_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x81a99154a96195613120321091549561312032109154956131203210915495613120321091549561 box36647_8_gram485_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x81a99154a961956131203210915495613120321091549561 box36647_8_gram485_run32_eq (box36647_8_gram485_run40_eq)))))

private def box36647_8_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram485_run40 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram485_left : Option (Grid 11) := box36647_8_gram485_leftRows.map Grid.ofRows
private theorem box36647_8_gram485_left_eq : splitChild? row36647Orientation.signs box36647_8_gram485_run40 0 0 4 6 (-185463671228635) false = box36647_8_gram485_left := by decide +kernel

private def box36647_8_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram485_run40 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram485_right : Option (Grid 11) := box36647_8_gram485_rightRows.map Grid.ofRows
private theorem box36647_8_gram485_right_eq : splitChild? row36647Orientation.signs box36647_8_gram485_run40 0 0 4 6 (-185463671228635) true = box36647_8_gram485_right := by decide +kernel

private def box36647_8_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_left.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276a1657694618498649564865491549561))).map Grid.toRows)
private def box36647_8_gram486_run0 : Option (Grid 11) := box36647_8_gram486_run0Rows.map Grid.ofRows
private theorem box36647_8_gram486_run0_eq : (box36647_8_gram485_left.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276a1657694618498649564865491549561)) = box36647_8_gram486_run0 := by decide +kernel

private def box36647_8_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run0.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276))).map Grid.toRows)
private def box36647_8_gram486_run8 : Option (Grid 11) := box36647_8_gram486_run8Rows.map Grid.ofRows
private theorem box36647_8_gram486_run8_eq : (box36647_8_gram486_run0.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276)) = box36647_8_gram486_run8 := by decide +kernel

private def box36647_8_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run8.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165))).map Grid.toRows)
private def box36647_8_gram486_run16 : Option (Grid 11) := box36647_8_gram486_run16Rows.map Grid.ofRows
private theorem box36647_8_gram486_run16_eq : (box36647_8_gram486_run8.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165)) = box36647_8_gram486_run16 := by decide +kernel

private def box36647_8_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run16.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1))).map Grid.toRows)
private def box36647_8_gram486_run24 : Option (Grid 11) := box36647_8_gram486_run24Rows.map Grid.ofRows
private theorem box36647_8_gram486_run24_eq : (box36647_8_gram486_run16.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1)) = box36647_8_gram486_run24 := by decide +kernel

private def box36647_8_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run24.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a9))).map Grid.toRows)
private def box36647_8_gram486_run32 : Option (Grid 11) := box36647_8_gram486_run32Rows.map Grid.ofRows
private theorem box36647_8_gram486_run32_eq : (box36647_8_gram486_run24.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a9)) = box36647_8_gram486_run32 := by decide +kernel

private def box36647_8_gram486_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run32.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a531849864))).map Grid.toRows)
private def box36647_8_gram486_run40 : Option (Grid 11) := box36647_8_gram486_run40Rows.map Grid.ofRows
private theorem box36647_8_gram486_run40_eq : (box36647_8_gram486_run32.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a531849864)) = box36647_8_gram486_run40 := by decide +kernel

private def box36647_8_gram486_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run40.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a961))).map Grid.toRows)
private def box36647_8_gram486_run48 : Option (Grid 11) := box36647_8_gram486_run48Rows.map Grid.ofRows
private theorem box36647_8_gram486_run48_eq : (box36647_8_gram486_run40.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a961)) = box36647_8_gram486_run48 := by decide +kernel

private def box36647_8_gram486_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run48.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154))).map Grid.toRows)
private def box36647_8_gram486_run56 : Option (Grid 11) := box36647_8_gram486_run56Rows.map Grid.ofRows
private theorem box36647_8_gram486_run56_eq : (box36647_8_gram486_run48.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154)) = box36647_8_gram486_run56 := by decide +kernel

private def box36647_8_gram486_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run56.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a76576949154748293728732))).map Grid.toRows)
private def box36647_8_gram486_run64 : Option (Grid 11) := box36647_8_gram486_run64Rows.map Grid.ofRows
private theorem box36647_8_gram486_run64_eq : (box36647_8_gram486_run56.bind (run row36647Orientation.signs 8 0x749274828732321031a97496927672a5a76576949154748293728732)) = box36647_8_gram486_run64 := by decide +kernel

private def box36647_8_gram486_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram486_run64.bind (run row36647Orientation.signs 6 0x749274828732321031a97496))).map Grid.toRows)
private def box36647_8_gram486_run72 : Option (Grid 11) := box36647_8_gram486_run72Rows.map Grid.ofRows
private theorem box36647_8_gram486_run72_eq : (box36647_8_gram486_run64.bind (run row36647Orientation.signs 6 0x749274828732321031a97496)) = box36647_8_gram486_run72 := by decide +kernel

private theorem box36647_8_gram486_run : box36647_8_gram485_left.bind (run row36647Orientation.signs 78 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276a1657694618498649564865491549561) = box36647_8_gram486_run72 :=
  run_from_eq row36647Orientation.signs 8 70 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276a1657694618498649564865491549561 box36647_8_gram486_run0_eq (run_from_eq row36647Orientation.signs 8 62 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276 box36647_8_gram486_run8_eq (run_from_eq row36647Orientation.signs 8 54 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165 box36647_8_gram486_run16_eq (run_from_eq row36647Orientation.signs 8 46 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1 box36647_8_gram486_run24_eq (run_from_eq row36647Orientation.signs 8 38 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a9 box36647_8_gram486_run32_eq (run_from_eq row36647Orientation.signs 8 30 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a531849864 box36647_8_gram486_run40_eq (run_from_eq row36647Orientation.signs 8 22 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a961 box36647_8_gram486_run48_eq (run_from_eq row36647Orientation.signs 8 14 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154 box36647_8_gram486_run56_eq (run_from_eq row36647Orientation.signs 8 6 0x749274828732321031a97496927672a5a76576949154748293728732 box36647_8_gram486_run64_eq (box36647_8_gram486_run72_eq)))))))))

def box36647_8_gram486 : Tree 11 := .close 78 0x749274828732321031a97496927672a5a765769491547482937287329561324082a943a8927672a598649154a7927692a3929372874293a192a1a96195613120321086a982a972a5318498649154a792437292a1a9619561405186a981a982a672a598649154a792504292a1a791a96195614051502186a9a1652165986491546154a96186a942a6a4969276a1657694618498649564865491549561
private theorem box36647_8_gram486_checked : box36647_8_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram485_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram486_run (by decide +kernel)

private def box36647_8_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram485_right.bind (run row36647Orientation.signs 2 0x54616154))).map Grid.toRows)
private def box36647_8_gram487_run0 : Option (Grid 11) := box36647_8_gram487_run0Rows.map Grid.ofRows
private theorem box36647_8_gram487_run0_eq : (box36647_8_gram485_right.bind (run row36647Orientation.signs 2 0x54616154)) = box36647_8_gram487_run0 := by decide +kernel

private theorem box36647_8_gram487_run : box36647_8_gram485_right.bind (run row36647Orientation.signs 2 0x54616154) = box36647_8_gram487_run0 :=
  box36647_8_gram487_run0_eq

def box36647_8_gram487 : Tree 11 := .close 2 0x54616154
private theorem box36647_8_gram487_checked : box36647_8_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram485_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram487_run (by decide +kernel)

def box36647_8_gram485 : Tree 11 := .split 44 0x81a99154a9619561312032109154956131203210915495613120321091549561312032109154956131209154956191549561915471546152956174517165825421546152425191542154425121a942659864956486549154 4 6 (-185463671228635) box36647_8_gram486 box36647_8_gram487
private theorem box36647_8_gram485_checked : box36647_8_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram484_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram485_run box36647_8_gram485_left_eq box36647_8_gram485_right_eq box36647_8_gram486_checked box36647_8_gram487_checked

private def box36647_8_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram484_right.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a982a6a9649864956486549154a4524251))).map Grid.toRows)
private def box36647_8_gram488_run0 : Option (Grid 11) := box36647_8_gram488_run0Rows.map Grid.ofRows
private theorem box36647_8_gram488_run0_eq : (box36647_8_gram484_right.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a982a6a9649864956486549154a4524251)) = box36647_8_gram488_run0 := by decide +kernel

private def box36647_8_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run0.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a9))).map Grid.toRows)
private def box36647_8_gram488_run8 : Option (Grid 11) := box36647_8_gram488_run8Rows.map Grid.ofRows
private theorem box36647_8_gram488_run8_eq : (box36647_8_gram488_run0.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a9)) = box36647_8_gram488_run8 := by decide +kernel

private def box36647_8_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run8.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4))).map Grid.toRows)
private def box36647_8_gram488_run16 : Option (Grid 11) := box36647_8_gram488_run16Rows.map Grid.ofRows
private theorem box36647_8_gram488_run16_eq : (box36647_8_gram488_run8.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4)) = box36647_8_gram488_run16 := by decide +kernel

private def box36647_8_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run16.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562))).map Grid.toRows)
private def box36647_8_gram488_run24 : Option (Grid 11) := box36647_8_gram488_run24Rows.map Grid.ofRows
private theorem box36647_8_gram488_run24_eq : (box36647_8_gram488_run16.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562)) = box36647_8_gram488_run24 := by decide +kernel

private def box36647_8_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run24.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165))).map Grid.toRows)
private def box36647_8_gram488_run32 : Option (Grid 11) := box36647_8_gram488_run32Rows.map Grid.ofRows
private theorem box36647_8_gram488_run32_eq : (box36647_8_gram488_run24.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165)) = box36647_8_gram488_run32 := by decide +kernel

private def box36647_8_gram488_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run32.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a96195619154715495629561749692769154))).map Grid.toRows)
private def box36647_8_gram488_run40 : Option (Grid 11) := box36647_8_gram488_run40Rows.map Grid.ofRows
private theorem box36647_8_gram488_run40_eq : (box36647_8_gram488_run32.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a96195619154715495629561749692769154)) = box36647_8_gram488_run40 := by decide +kernel

private def box36647_8_gram488_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run40.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961))).map Grid.toRows)
private def box36647_8_gram488_run48 : Option (Grid 11) := box36647_8_gram488_run48Rows.map Grid.ofRows
private theorem box36647_8_gram488_run48_eq : (box36647_8_gram488_run40.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961)) = box36647_8_gram488_run48 := by decide +kernel

private def box36647_8_gram488_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run48.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296))).map Grid.toRows)
private def box36647_8_gram488_run56 : Option (Grid 11) := box36647_8_gram488_run56Rows.map Grid.ofRows
private theorem box36647_8_gram488_run56_eq : (box36647_8_gram488_run48.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296)) = box36647_8_gram488_run56 := by decide +kernel

private def box36647_8_gram488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run56.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a765))).map Grid.toRows)
private def box36647_8_gram488_run64 : Option (Grid 11) := box36647_8_gram488_run64Rows.map Grid.ofRows
private theorem box36647_8_gram488_run64_eq : (box36647_8_gram488_run56.bind (run row36647Orientation.signs 8 0x814081a940a8a475a084807374928742a042704240514296927672a5a765)) = box36647_8_gram488_run64 := by decide +kernel

private def box36647_8_gram488_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram488_run64.bind (run row36647Orientation.signs 7 0x814081a940a8a475a08480737492))).map Grid.toRows)
private def box36647_8_gram488_run72 : Option (Grid 11) := box36647_8_gram488_run72Rows.map Grid.ofRows
private theorem box36647_8_gram488_run72_eq : (box36647_8_gram488_run64.bind (run row36647Orientation.signs 7 0x814081a940a8a475a08480737492)) = box36647_8_gram488_run72 := by decide +kernel

private theorem box36647_8_gram488_run : box36647_8_gram484_right.bind (run row36647Orientation.signs 79 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a982a6a9649864956486549154a4524251) = box36647_8_gram488_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a982a6a9649864956486549154a4524251 box36647_8_gram488_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a9 box36647_8_gram488_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4 box36647_8_gram488_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562 box36647_8_gram488_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165 box36647_8_gram488_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a96195619154715495629561749692769154 box36647_8_gram488_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961 box36647_8_gram488_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296 box36647_8_gram488_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x814081a940a8a475a084807374928742a042704240514296927672a5a765 box36647_8_gram488_run64_eq (box36647_8_gram488_run72_eq)))))))))

def box36647_8_gram488 : Tree 11 := .close 79 0x814081a940a8a475a084807374928742a042704240514296927672a5a76576947492a452a052504292a174964296927672a59154956292a1a7917691a961956191547154956295617496927691547691956191547154956295617451a165716592a4769461848254915481549562a45261528542956174514251716592a4618491542154a4526152425181a921a982a6a9649864956486549154a4524251
private theorem box36647_8_gram488_checked : box36647_8_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram484_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram488_run (by decide +kernel)

def box36647_8_gram484 : Tree 11 := .split 9 0x21a9a964915442a69276a465a26595647652 4 5 (109726581454583) box36647_8_gram485 box36647_8_gram488
private theorem box36647_8_gram484_checked : box36647_8_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram476_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram484_run box36647_8_gram484_left_eq box36647_8_gram484_right_eq box36647_8_gram485_checked box36647_8_gram488_checked

def box36647_8_gram476 : Tree 11 := .split 0 0x0 5 6 (84480884863232) box36647_8_gram477 box36647_8_gram484
private theorem box36647_8_gram476_checked : box36647_8_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram464_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram476_run box36647_8_gram476_left_eq box36647_8_gram476_right_eq box36647_8_gram477_checked box36647_8_gram484_checked

def box36647_8_gram464 : Tree 11 := .split 1 0xa496 5 6 (71858036567557) box36647_8_gram465 box36647_8_gram476
private theorem box36647_8_gram464_checked : box36647_8_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram463_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram464_run box36647_8_gram464_left_eq box36647_8_gram464_right_eq box36647_8_gram465_checked box36647_8_gram476_checked

private def box36647_8_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram463_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_8_gram489_run0 : Option (Grid 11) := box36647_8_gram489_run0Rows.map Grid.ofRows
private theorem box36647_8_gram489_run0_eq : (box36647_8_gram463_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_8_gram489_run0 := by decide +kernel

private theorem box36647_8_gram489_run : box36647_8_gram463_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_8_gram489_run0 :=
  box36647_8_gram489_run0_eq

private def box36647_8_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram489_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram489_left : Option (Grid 11) := box36647_8_gram489_leftRows.map Grid.ofRows
private theorem box36647_8_gram489_left_eq : splitChild? row36647Orientation.signs box36647_8_gram489_run0 0 0 5 6 (71858036567557) false = box36647_8_gram489_left := by decide +kernel

private def box36647_8_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram489_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram489_right : Option (Grid 11) := box36647_8_gram489_rightRows.map Grid.ofRows
private theorem box36647_8_gram489_right_eq : splitChild? row36647Orientation.signs box36647_8_gram489_run0 0 0 5 6 (71858036567557) true = box36647_8_gram489_right := by decide +kernel

private def box36647_8_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram489_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_8_gram490_run0 : Option (Grid 11) := box36647_8_gram490_run0Rows.map Grid.ofRows
private theorem box36647_8_gram490_run0_eq : (box36647_8_gram489_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_8_gram490_run0 := by decide +kernel

private theorem box36647_8_gram490_run : box36647_8_gram489_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_8_gram490_run0 :=
  box36647_8_gram490_run0_eq

def box36647_8_gram490 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_8_gram490_checked : box36647_8_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram489_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram490_run (by decide +kernel)

private def box36647_8_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram489_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_8_gram491_run0 : Option (Grid 11) := box36647_8_gram491_run0Rows.map Grid.ofRows
private theorem box36647_8_gram491_run0_eq : (box36647_8_gram489_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram491_run0 := by decide +kernel

private theorem box36647_8_gram491_run : box36647_8_gram489_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram491_run0 :=
  box36647_8_gram491_run0_eq

private def box36647_8_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram491_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram491_left : Option (Grid 11) := box36647_8_gram491_leftRows.map Grid.ofRows
private theorem box36647_8_gram491_left_eq : splitChild? row36647Orientation.signs box36647_8_gram491_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram491_left := by decide +kernel

private def box36647_8_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram491_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram491_right : Option (Grid 11) := box36647_8_gram491_rightRows.map Grid.ofRows
private theorem box36647_8_gram491_right_eq : splitChild? row36647Orientation.signs box36647_8_gram491_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram491_right := by decide +kernel

private def box36647_8_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram491_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a46561949154a4969564))).map Grid.toRows)
private def box36647_8_gram492_run0 : Option (Grid 11) := box36647_8_gram492_run0Rows.map Grid.ofRows
private theorem box36647_8_gram492_run0_eq : (box36647_8_gram491_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a46561949154a4969564)) = box36647_8_gram492_run0 := by decide +kernel

private def box36647_8_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram492_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_8_gram492_run8 : Option (Grid 11) := box36647_8_gram492_run8Rows.map Grid.ofRows
private theorem box36647_8_gram492_run8_eq : (box36647_8_gram492_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_8_gram492_run8 := by decide +kernel

private theorem box36647_8_gram492_run : box36647_8_gram491_left.bind (run row36647Orientation.signs 9 0x6542425142a621a6a46561949154a4969564) = box36647_8_gram492_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425142a621a6a46561949154a4969564 box36647_8_gram492_run0_eq (box36647_8_gram492_run8_eq)

def box36647_8_gram492 : Tree 11 := .close 9 0x6542425142a621a6a46561949154a4969564
private theorem box36647_8_gram492_checked : box36647_8_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram491_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram492_run (by decide +kernel)

private def box36647_8_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram491_right.bind (run row36647Orientation.signs 7 0x425142a621a661949154a4659564))).map Grid.toRows)
private def box36647_8_gram493_run0 : Option (Grid 11) := box36647_8_gram493_run0Rows.map Grid.ofRows
private theorem box36647_8_gram493_run0_eq : (box36647_8_gram491_right.bind (run row36647Orientation.signs 7 0x425142a621a661949154a4659564)) = box36647_8_gram493_run0 := by decide +kernel

private theorem box36647_8_gram493_run : box36647_8_gram491_right.bind (run row36647Orientation.signs 7 0x425142a621a661949154a4659564) = box36647_8_gram493_run0 :=
  box36647_8_gram493_run0_eq

def box36647_8_gram493 : Tree 11 := .close 7 0x425142a621a661949154a4659564
private theorem box36647_8_gram493_checked : box36647_8_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram491_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram493_run (by decide +kernel)

def box36647_8_gram491 : Tree 11 := .split 1 0xa265 4 6 (-160217974637285) box36647_8_gram492 box36647_8_gram493
private theorem box36647_8_gram491_checked : box36647_8_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram489_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram491_run box36647_8_gram491_left_eq box36647_8_gram491_right_eq box36647_8_gram492_checked box36647_8_gram493_checked

def box36647_8_gram489 : Tree 11 := .split 1 0x42a6 5 6 (71858036567557) box36647_8_gram490 box36647_8_gram491
private theorem box36647_8_gram489_checked : box36647_8_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram463_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram489_run box36647_8_gram489_left_eq box36647_8_gram489_right_eq box36647_8_gram490_checked box36647_8_gram491_checked

def box36647_8_gram463 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram464 box36647_8_gram489
theorem box36647_8_gram463_checked : box36647_8_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram462_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram463_run box36647_8_gram463_left_eq box36647_8_gram463_right_eq box36647_8_gram464_checked box36647_8_gram489_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
