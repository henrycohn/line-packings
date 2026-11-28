module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

/-! # Gram checks for row 26365 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram5_right.bind (run row26365Orientation.signs 2 0x98649642))).map Grid.toRows)
private def box26365_7_gram15_run0 : Option (Grid 12) := box26365_7_gram15_run0Rows.map Grid.ofRows
private theorem box26365_7_gram15_run0_eq : (box26365_7_gram5_right.bind (run row26365Orientation.signs 2 0x98649642)) = box26365_7_gram15_run0 := by decide +kernel

private theorem box26365_7_gram15_run : box26365_7_gram5_right.bind (run row26365Orientation.signs 2 0x98649642) = box26365_7_gram15_run0 :=
  box26365_7_gram15_run0_eq

private def box26365_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram15_run0 0 0 2 4 (-126785036693642) false).map Grid.toRows)
private def box26365_7_gram15_left : Option (Grid 12) := box26365_7_gram15_leftRows.map Grid.ofRows
private theorem box26365_7_gram15_left_eq : splitChild? row26365Orientation.signs box26365_7_gram15_run0 0 0 2 4 (-126785036693642) false = box26365_7_gram15_left := by decide +kernel

private def box26365_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram15_run0 0 0 2 4 (-126785036693642) true).map Grid.toRows)
private def box26365_7_gram15_right : Option (Grid 12) := box26365_7_gram15_rightRows.map Grid.ofRows
private theorem box26365_7_gram15_right_eq : splitChild? row26365Orientation.signs box26365_7_gram15_run0 0 0 2 4 (-126785036693642) true = box26365_7_gram15_right := by decide +kernel

private def box26365_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram15_left.bind (run row26365Orientation.signs 10 0x5321a1657042a261652152937492843232402140))).map Grid.toRows)
private def box26365_7_gram16_run0 : Option (Grid 12) := box26365_7_gram16_run0Rows.map Grid.ofRows
private theorem box26365_7_gram16_run0_eq : (box26365_7_gram15_left.bind (run row26365Orientation.signs 10 0x5321a1657042a261652152937492843232402140)) = box26365_7_gram16_run0 := by decide +kernel

private theorem box26365_7_gram16_run : box26365_7_gram15_left.bind (run row26365Orientation.signs 10 0x5321a1657042a261652152937492843232402140) = box26365_7_gram16_run0 :=
  box26365_7_gram16_run0_eq

private def box26365_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram16_run0 0 0 2 9 (-171943976221252) false).map Grid.toRows)
private def box26365_7_gram16_left : Option (Grid 12) := box26365_7_gram16_leftRows.map Grid.ofRows
private theorem box26365_7_gram16_left_eq : splitChild? row26365Orientation.signs box26365_7_gram16_run0 0 0 2 9 (-171943976221252) false = box26365_7_gram16_left := by decide +kernel

private def box26365_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram16_run0 0 0 2 9 (-171943976221252) true).map Grid.toRows)
private def box26365_7_gram16_right : Option (Grid 12) := box26365_7_gram16_rightRows.map Grid.ofRows
private theorem box26365_7_gram16_right_eq : splitChild? row26365Orientation.signs box26365_7_gram16_run0 0 0 2 9 (-171943976221252) true = box26365_7_gram16_right := by decide +kernel

private def box26365_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram16_left.bind (run row26365Orientation.signs 32 0xb1a6a186b1a5a821a297b28787b2a742b5328761a261b287a1867194619487b28761a8219140a297b287a16571949072a74271427042a261652191409130a1868764529376927492907290629642a821))).map Grid.toRows)
private def box26365_7_gram17_run0 : Option (Grid 12) := box26365_7_gram17_run0Rows.map Grid.ofRows
private theorem box26365_7_gram17_run0_eq : (box26365_7_gram16_left.bind (run row26365Orientation.signs 32 0xb1a6a186b1a5a821a297b28787b2a742b5328761a261b287a1867194619487b28761a8219140a297b287a16571949072a74271427042a261652191409130a1868764529376927492907290629642a821)) = box26365_7_gram17_run0 := by decide +kernel

private def box26365_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram17_run0.bind (run row26365Orientation.signs 8 0xb1a6a186b1a5a821a297b28787b2a742))).map Grid.toRows)
private def box26365_7_gram17_run32 : Option (Grid 12) := box26365_7_gram17_run32Rows.map Grid.ofRows
private theorem box26365_7_gram17_run32_eq : (box26365_7_gram17_run0.bind (run row26365Orientation.signs 8 0xb1a6a186b1a5a821a297b28787b2a742)) = box26365_7_gram17_run32 := by decide +kernel

private theorem box26365_7_gram17_run : box26365_7_gram16_left.bind (run row26365Orientation.signs 40 0xb1a6a186b1a5a821a297b28787b2a742b5328761a261b287a1867194619487b28761a8219140a297b287a16571949072a74271427042a261652191409130a1868764529376927492907290629642a821) = box26365_7_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0xb1a6a186b1a5a821a297b28787b2a742b5328761a261b287a1867194619487b28761a8219140a297b287a16571949072a74271427042a261652191409130a1868764529376927492907290629642a821 box26365_7_gram17_run0_eq (box26365_7_gram17_run32_eq)

private def box26365_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram17_run32 0 0 2 4 (-135548641987090) false).map Grid.toRows)
private def box26365_7_gram17_left : Option (Grid 12) := box26365_7_gram17_leftRows.map Grid.ofRows
private theorem box26365_7_gram17_left_eq : splitChild? row26365Orientation.signs box26365_7_gram17_run32 0 0 2 4 (-135548641987090) false = box26365_7_gram17_left := by decide +kernel

private def box26365_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram17_run32 0 0 2 4 (-135548641987090) true).map Grid.toRows)
private def box26365_7_gram17_right : Option (Grid 12) := box26365_7_gram17_rightRows.map Grid.ofRows
private theorem box26365_7_gram17_right_eq : splitChild? row26365Orientation.signs box26365_7_gram17_run32 0 0 2 4 (-135548641987090) true = box26365_7_gram17_right := by decide +kernel

private def box26365_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram17_left.bind (run row26365Orientation.signs 9 0x85bab53285328261a821b321532132402140))).map Grid.toRows)
private def box26365_7_gram18_run0 : Option (Grid 12) := box26365_7_gram18_run0Rows.map Grid.ofRows
private theorem box26365_7_gram18_run0_eq : (box26365_7_gram17_left.bind (run row26365Orientation.signs 9 0x85bab53285328261a821b321532132402140)) = box26365_7_gram18_run0 := by decide +kernel

private theorem box26365_7_gram18_run : box26365_7_gram17_left.bind (run row26365Orientation.signs 9 0x85bab53285328261a821b321532132402140) = box26365_7_gram18_run0 :=
  box26365_7_gram18_run0_eq

def box26365_7_gram18 : Tree 12 := .close 9 0x85bab53285328261a821b321532132402140
private theorem box26365_7_gram18_checked : box26365_7_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram18_run (by decide +kernel)

private def box26365_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram17_right.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a6a186b1a5a165b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a18761a82191407196a1866194a27474929162964276429042))).map Grid.toRows)
private def box26365_7_gram19_run0 : Option (Grid 12) := box26365_7_gram19_run0Rows.map Grid.ofRows
private theorem box26365_7_gram19_run0_eq : (box26365_7_gram17_right.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a6a186b1a5a165b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a18761a82191407196a1866194a27474929162964276429042)) = box26365_7_gram19_run0 := by decide +kernel

private def box26365_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram19_run0.bind (run row26365Orientation.signs 5 0x82b7b28182b7b1a6a186))).map Grid.toRows)
private def box26365_7_gram19_run32 : Option (Grid 12) := box26365_7_gram19_run32Rows.map Grid.ofRows
private theorem box26365_7_gram19_run32_eq : (box26365_7_gram19_run0.bind (run row26365Orientation.signs 5 0x82b7b28182b7b1a6a186)) = box26365_7_gram19_run32 := by decide +kernel

private theorem box26365_7_gram19_run : box26365_7_gram17_right.bind (run row26365Orientation.signs 37 0x82b7b28182b7b1a6a186b1a5a165b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a18761a82191407196a1866194a27474929162964276429042) = box26365_7_gram19_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0x82b7b28182b7b1a6a186b1a5a165b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a18761a82191407196a1866194a27474929162964276429042 box26365_7_gram19_run0_eq (box26365_7_gram19_run32_eq)

def box26365_7_gram19 : Tree 12 := .close 37 0x82b7b28182b7b1a6a186b1a5a165b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a18761a82191407196a1866194a27474929162964276429042
private theorem box26365_7_gram19_checked : box26365_7_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram19_run (by decide +kernel)

def box26365_7_gram17 : Tree 12 := .split 40 0xb1a6a186b1a5a821a297b28787b2a742b5328761a261b287a1867194619487b28761a8219140a297b287a16571949072a74271427042a261652191409130a1868764529376927492907290629642a821 2 4 (-135548641987090) box26365_7_gram18 box26365_7_gram19
private theorem box26365_7_gram17_checked : box26365_7_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram17_run box26365_7_gram17_left_eq box26365_7_gram17_right_eq box26365_7_gram18_checked box26365_7_gram19_checked

private def box26365_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram16_right.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b2877196a186a165529387b265a18761a82153219140a297b2877196a1865293a7427142a2519041a821532191409130a297a186876452937692749290729642a821))).map Grid.toRows)
private def box26365_7_gram20_run0 : Option (Grid 12) := box26365_7_gram20_run0Rows.map Grid.ofRows
private theorem box26365_7_gram20_run0_eq : (box26365_7_gram16_right.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b2877196a186a165529387b265a18761a82153219140a297b2877196a1865293a7427142a2519041a821532191409130a297a186876452937692749290729642a821)) = box26365_7_gram20_run0 := by decide +kernel

private def box26365_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram20_run0.bind (run row26365Orientation.signs 18 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b287))).map Grid.toRows)
private def box26365_7_gram20_run32 : Option (Grid 12) := box26365_7_gram20_run32Rows.map Grid.ofRows
private theorem box26365_7_gram20_run32_eq : (box26365_7_gram20_run0.bind (run row26365Orientation.signs 18 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b287)) = box26365_7_gram20_run32 := by decide +kernel

private theorem box26365_7_gram20_run : box26365_7_gram16_right.bind (run row26365Orientation.signs 50 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b2877196a186a165529387b265a18761a82153219140a297b2877196a1865293a7427142a2519041a821532191409130a297a186876452937692749290729642a821) = box26365_7_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b2877196a186a165529387b265a18761a82153219140a297b2877196a1865293a7427142a2519041a821532191409130a297a186876452937692749290729642a821 box26365_7_gram20_run0_eq (box26365_7_gram20_run32_eq)

private def box26365_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram20_run32 0 0 2 4 (-135548641987090) false).map Grid.toRows)
private def box26365_7_gram20_left : Option (Grid 12) := box26365_7_gram20_leftRows.map Grid.ofRows
private theorem box26365_7_gram20_left_eq : splitChild? row26365Orientation.signs box26365_7_gram20_run32 0 0 2 4 (-135548641987090) false = box26365_7_gram20_left := by decide +kernel

private def box26365_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram20_run32 0 0 2 4 (-135548641987090) true).map Grid.toRows)
private def box26365_7_gram20_right : Option (Grid 12) := box26365_7_gram20_rightRows.map Grid.ofRows
private theorem box26365_7_gram20_right_eq : splitChild? row26365Orientation.signs box26365_7_gram20_run32 0 0 2 4 (-135548641987090) true = box26365_7_gram20_right := by decide +kernel

private def box26365_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram20_left.bind (run row26365Orientation.signs 14 0x98656593658398535382964263429832853282616321532132402140))).map Grid.toRows)
private def box26365_7_gram21_run0 : Option (Grid 12) := box26365_7_gram21_run0Rows.map Grid.ofRows
private theorem box26365_7_gram21_run0_eq : (box26365_7_gram20_left.bind (run row26365Orientation.signs 14 0x98656593658398535382964263429832853282616321532132402140)) = box26365_7_gram21_run0 := by decide +kernel

private theorem box26365_7_gram21_run : box26365_7_gram20_left.bind (run row26365Orientation.signs 14 0x98656593658398535382964263429832853282616321532132402140) = box26365_7_gram21_run0 :=
  box26365_7_gram21_run0_eq

def box26365_7_gram21 : Tree 12 := .close 14 0x98656593658398535382964263429832853282616321532132402140
private theorem box26365_7_gram21_checked : box26365_7_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram21_run (by decide +kernel)

private def box26365_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram20_right.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1a821b32185bab287b1a5a16587b2b53265a18761a821b321a297b2877196b1a5a165a7427642714265a18761a251b1a67196a186619487b27692749296427142))).map Grid.toRows)
private def box26365_7_gram22_run0 : Option (Grid 12) := box26365_7_gram22_run0Rows.map Grid.ofRows
private theorem box26365_7_gram22_run0_eq : (box26365_7_gram20_right.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1a821b32185bab287b1a5a16587b2b53265a18761a821b321a297b2877196b1a5a165a7427642714265a18761a251b1a67196a186619487b27692749296427142)) = box26365_7_gram22_run0 := by decide +kernel

private def box26365_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram22_run0.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1))).map Grid.toRows)
private def box26365_7_gram22_run32 : Option (Grid 12) := box26365_7_gram22_run32Rows.map Grid.ofRows
private theorem box26365_7_gram22_run32_eq : (box26365_7_gram22_run0.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1)) = box26365_7_gram22_run32 := by decide +kernel

private def box26365_7_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram22_run32.bind (run row26365Orientation.signs 9 0xb392b382b972b28182b7b287b1a5a1658253))).map Grid.toRows)
private def box26365_7_gram22_run64 : Option (Grid 12) := box26365_7_gram22_run64Rows.map Grid.ofRows
private theorem box26365_7_gram22_run64_eq : (box26365_7_gram22_run32.bind (run row26365Orientation.signs 9 0xb392b382b972b28182b7b287b1a5a1658253)) = box26365_7_gram22_run64 := by decide +kernel

private theorem box26365_7_gram22_run : box26365_7_gram20_right.bind (run row26365Orientation.signs 73 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1a821b32185bab287b1a5a16587b2b53265a18761a821b321a297b2877196b1a5a165a7427642714265a18761a251b1a67196a186619487b27692749296427142) = box26365_7_gram22_run64 :=
  run_from_eq row26365Orientation.signs 32 41 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1a821b32185bab287b1a5a16587b2b53265a18761a821b321a297b2877196b1a5a165a7427642714265a18761a251b1a67196a186619487b27692749296427142 box26365_7_gram22_run0_eq (run_from_eq row26365Orientation.signs 32 9 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1 box26365_7_gram22_run32_eq (box26365_7_gram22_run64_eq))

def box26365_7_gram22 : Tree 12 := .close 73 0xb392b382b972b28182b7b287b1a5a165825387b28152b53265a1b281528185bab287a186b1a5a165b1a4b48387b28152b53265a1b28152818761a821b32185bab287b1a6a186b1a5a16587b28152b53265a1a821b32185bab287b1a5a16587b2b53265a18761a821b321a297b2877196b1a5a165a7427642714265a18761a251b1a67196a186619487b27692749296427142
private theorem box26365_7_gram22_checked : box26365_7_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram22_run (by decide +kernel)

def box26365_7_gram20 : Tree 12 := .split 50 0x85bab532b28787b2b28787b2a821a297b287a165529387b2a74265a18761a2515321b2877196a186a165529387b265a18761a82153219140a297b2877196a1865293a7427142a2519041a821532191409130a297a186876452937692749290729642a821 2 4 (-135548641987090) box26365_7_gram21 box26365_7_gram22
private theorem box26365_7_gram20_checked : box26365_7_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram20_run box26365_7_gram20_left_eq box26365_7_gram20_right_eq box26365_7_gram21_checked box26365_7_gram22_checked

def box26365_7_gram16 : Tree 12 := .split 10 0x5321a1657042a261652152937492843232402140 2 9 (-171943976221252) box26365_7_gram17 box26365_7_gram20
private theorem box26365_7_gram16_checked : box26365_7_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram16_run box26365_7_gram16_left_eq box26365_7_gram16_right_eq box26365_7_gram17_checked box26365_7_gram20_checked

private theorem box26365_7_gram23_run : box26365_7_gram15_right.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram15_right :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram15_right

private def box26365_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram15_right 0 0 2 9 (-171943976221252) false).map Grid.toRows)
private def box26365_7_gram23_left : Option (Grid 12) := box26365_7_gram23_leftRows.map Grid.ofRows
private theorem box26365_7_gram23_left_eq : splitChild? row26365Orientation.signs box26365_7_gram15_right 0 0 2 9 (-171943976221252) false = box26365_7_gram23_left := by decide +kernel

private def box26365_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram15_right 0 0 2 9 (-171943976221252) true).map Grid.toRows)
private def box26365_7_gram23_right : Option (Grid 12) := box26365_7_gram23_rightRows.map Grid.ofRows
private theorem box26365_7_gram23_right_eq : splitChild? row26365Orientation.signs box26365_7_gram15_right 0 0 2 9 (-171943976221252) true = box26365_7_gram23_right := by decide +kernel

private def box26365_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram23_left.bind (run row26365Orientation.signs 13 0xa186a8216340a165609465939072704263406394a27474929642))).map Grid.toRows)
private def box26365_7_gram24_run0 : Option (Grid 12) := box26365_7_gram24_run0Rows.map Grid.ofRows
private theorem box26365_7_gram24_run0_eq : (box26365_7_gram23_left.bind (run row26365Orientation.signs 13 0xa186a8216340a165609465939072704263406394a27474929642)) = box26365_7_gram24_run0 := by decide +kernel

private theorem box26365_7_gram24_run : box26365_7_gram23_left.bind (run row26365Orientation.signs 13 0xa186a8216340a165609465939072704263406394a27474929642) = box26365_7_gram24_run0 :=
  box26365_7_gram24_run0_eq

private def box26365_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram24_run0 0 0 2 4 (-118021431400195) false).map Grid.toRows)
private def box26365_7_gram24_left : Option (Grid 12) := box26365_7_gram24_leftRows.map Grid.ofRows
private theorem box26365_7_gram24_left_eq : splitChild? row26365Orientation.signs box26365_7_gram24_run0 0 0 2 4 (-118021431400195) false = box26365_7_gram24_left := by decide +kernel

private def box26365_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram24_run0 0 0 2 4 (-118021431400195) true).map Grid.toRows)
private def box26365_7_gram24_right : Option (Grid 12) := box26365_7_gram24_rightRows.map Grid.ofRows
private theorem box26365_7_gram24_right_eq : splitChild? row26365Orientation.signs box26365_7_gram24_run0 0 0 2 4 (-118021431400195) true = box26365_7_gram24_right := by decide +kernel

private def box26365_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram24_left.bind (run row26365Orientation.signs 32 0xa195a953a382a962a35252a1a861a2618261a2513241a821a321532191402140a386a186a165619421946593529390626042a8219340634091409130a16563946094a27465937492964290426042a26132402140))).map Grid.toRows)
private def box26365_7_gram25_run0 : Option (Grid 12) := box26365_7_gram25_run0Rows.map Grid.ofRows
private theorem box26365_7_gram25_run0_eq : (box26365_7_gram24_left.bind (run row26365Orientation.signs 32 0xa195a953a382a962a35252a1a861a2618261a2513241a821a321532191402140a386a186a165619421946593529390626042a8219340634091409130a16563946094a27465937492964290426042a26132402140)) = box26365_7_gram25_run0 := by decide +kernel

private def box26365_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram25_run0.bind (run row26365Orientation.signs 10 0xa195a953a382a962a35252a1a861a2618261a251))).map Grid.toRows)
private def box26365_7_gram25_run32 : Option (Grid 12) := box26365_7_gram25_run32Rows.map Grid.ofRows
private theorem box26365_7_gram25_run32_eq : (box26365_7_gram25_run0.bind (run row26365Orientation.signs 10 0xa195a953a382a962a35252a1a861a2618261a251)) = box26365_7_gram25_run32 := by decide +kernel

private theorem box26365_7_gram25_run : box26365_7_gram24_left.bind (run row26365Orientation.signs 42 0xa195a953a382a962a35252a1a861a2618261a2513241a821a321532191402140a386a186a165619421946593529390626042a8219340634091409130a16563946094a27465937492964290426042a26132402140) = box26365_7_gram25_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0xa195a953a382a962a35252a1a861a2618261a2513241a821a321532191402140a386a186a165619421946593529390626042a8219340634091409130a16563946094a27465937492964290426042a26132402140 box26365_7_gram25_run0_eq (box26365_7_gram25_run32_eq)

def box26365_7_gram25 : Tree 12 := .close 42 0xa195a953a382a962a35252a1a861a2618261a2513241a821a321532191402140a386a186a165619421946593529390626042a8219340634091409130a16563946094a27465937492964290426042a26132402140
private theorem box26365_7_gram25_checked : box26365_7_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram25_run (by decide +kernel)

private def box26365_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram24_right.bind (run row26365Orientation.signs 22 0x61a5659363215321934063402140a18661942194529360429041a821329091306094a274a264749296429042))).map Grid.toRows)
private def box26365_7_gram26_run0 : Option (Grid 12) := box26365_7_gram26_run0Rows.map Grid.ofRows
private theorem box26365_7_gram26_run0_eq : (box26365_7_gram24_right.bind (run row26365Orientation.signs 22 0x61a5659363215321934063402140a18661942194529360429041a821329091306094a274a264749296429042)) = box26365_7_gram26_run0 := by decide +kernel

private theorem box26365_7_gram26_run : box26365_7_gram24_right.bind (run row26365Orientation.signs 22 0x61a5659363215321934063402140a18661942194529360429041a821329091306094a274a264749296429042) = box26365_7_gram26_run0 :=
  box26365_7_gram26_run0_eq

def box26365_7_gram26 : Tree 12 := .close 22 0x61a5659363215321934063402140a18661942194529360429041a821329091306094a274a264749296429042
private theorem box26365_7_gram26_checked : box26365_7_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram26_run (by decide +kernel)

def box26365_7_gram24 : Tree 12 := .split 13 0xa186a8216340a165609465939072704263406394a27474929642 2 4 (-118021431400195) box26365_7_gram25 box26365_7_gram26
private theorem box26365_7_gram24_checked : box26365_7_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram24_run box26365_7_gram24_left_eq box26365_7_gram24_right_eq box26365_7_gram25_checked box26365_7_gram26_checked

private def box26365_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram23_right.bind (run row26365Orientation.signs 28 0xa297a165a74265a1a16565a1a261a186a821a297a16561942194a742a26191409130a186659390727042a821a297a1656394659374929642))).map Grid.toRows)
private def box26365_7_gram27_run0 : Option (Grid 12) := box26365_7_gram27_run0Rows.map Grid.ofRows
private theorem box26365_7_gram27_run0_eq : (box26365_7_gram23_right.bind (run row26365Orientation.signs 28 0xa297a165a74265a1a16565a1a261a186a821a297a16561942194a742a26191409130a186659390727042a821a297a1656394659374929642)) = box26365_7_gram27_run0 := by decide +kernel

private theorem box26365_7_gram27_run : box26365_7_gram23_right.bind (run row26365Orientation.signs 28 0xa297a165a74265a1a16565a1a261a186a821a297a16561942194a742a26191409130a186659390727042a821a297a1656394659374929642) = box26365_7_gram27_run0 :=
  box26365_7_gram27_run0_eq

private def box26365_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram27_run0 0 0 2 4 (-118021431400195) false).map Grid.toRows)
private def box26365_7_gram27_left : Option (Grid 12) := box26365_7_gram27_leftRows.map Grid.ofRows
private theorem box26365_7_gram27_left_eq : splitChild? row26365Orientation.signs box26365_7_gram27_run0 0 0 2 4 (-118021431400195) false = box26365_7_gram27_left := by decide +kernel

private def box26365_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram27_run0 0 0 2 4 (-118021431400195) true).map Grid.toRows)
private def box26365_7_gram27_right : Option (Grid 12) := box26365_7_gram27_rightRows.map Grid.ofRows
private theorem box26365_7_gram27_right_eq : splitChild? row26365Orientation.signs box26365_7_gram27_run0 0 0 2 4 (-118021431400195) true = box26365_7_gram27_right := by decide +kernel

private def box26365_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram27_left.bind (run row26365Orientation.signs 31 0xa261a2512140a18661a5a16521946593529365a1a8213290934063409140a1866194219460949042a8219140a29763949072a74296427042604232402140))).map Grid.toRows)
private def box26365_7_gram28_run0 : Option (Grid 12) := box26365_7_gram28_run0Rows.map Grid.ofRows
private theorem box26365_7_gram28_run0_eq : (box26365_7_gram27_left.bind (run row26365Orientation.signs 31 0xa261a2512140a18661a5a16521946593529365a1a8213290934063409140a1866194219460949042a8219140a29763949072a74296427042604232402140)) = box26365_7_gram28_run0 := by decide +kernel

private theorem box26365_7_gram28_run : box26365_7_gram27_left.bind (run row26365Orientation.signs 31 0xa261a2512140a18661a5a16521946593529365a1a8213290934063409140a1866194219460949042a8219140a29763949072a74296427042604232402140) = box26365_7_gram28_run0 :=
  box26365_7_gram28_run0_eq

def box26365_7_gram28 : Tree 12 := .close 31 0xa261a2512140a18661a5a16521946593529365a1a8213290934063409140a1866194219460949042a8219140a29763949072a74296427042604232402140
private theorem box26365_7_gram28_checked : box26365_7_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram28_run (by decide +kernel)

private def box26365_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram27_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821))).map Grid.toRows)
private def box26365_7_gram29_run0 : Option (Grid 12) := box26365_7_gram29_run0Rows.map Grid.ofRows
private theorem box26365_7_gram29_run0_eq : (box26365_7_gram27_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821)) = box26365_7_gram29_run0 := by decide +kernel

private theorem box26365_7_gram29_run : box26365_7_gram27_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821) = box26365_7_gram29_run0 :=
  box26365_7_gram29_run0_eq

def box26365_7_gram29 : Tree 12 := .close 11 0x61a5659393406340a18663946194609496429042a821
private theorem box26365_7_gram29_checked : box26365_7_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram29_run (by decide +kernel)

def box26365_7_gram27 : Tree 12 := .split 28 0xa297a165a74265a1a16565a1a261a186a821a297a16561942194a742a26191409130a186659390727042a821a297a1656394659374929642 2 4 (-118021431400195) box26365_7_gram28 box26365_7_gram29
private theorem box26365_7_gram27_checked : box26365_7_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram27_run box26365_7_gram27_left_eq box26365_7_gram27_right_eq box26365_7_gram28_checked box26365_7_gram29_checked

def box26365_7_gram23 : Tree 12 := .split 0 0x0 2 9 (-171943976221252) box26365_7_gram24 box26365_7_gram27
private theorem box26365_7_gram23_checked : box26365_7_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram23_run box26365_7_gram23_left_eq box26365_7_gram23_right_eq box26365_7_gram24_checked box26365_7_gram27_checked

def box26365_7_gram15 : Tree 12 := .split 2 0x98649642 2 4 (-126785036693642) box26365_7_gram16 box26365_7_gram23
theorem box26365_7_gram15_checked : box26365_7_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram15_run box26365_7_gram15_left_eq box26365_7_gram15_right_eq box26365_7_gram16_checked box26365_7_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
