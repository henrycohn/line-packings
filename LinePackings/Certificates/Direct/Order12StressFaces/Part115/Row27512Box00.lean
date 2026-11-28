module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27512_0_start : Option (Grid 12) := box27512_0_startRows.map Grid.ofRows
private theorem box27512_0_start_eq : (some (angleStart row27512Pattern row27512Cuts (203787883138514, 204157319045446))) = box27512_0_start := by decide +kernel

private def box27512_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_start.bind (run row27512Orientation.signs 5 0x65b1b18696b186b19140))).map Grid.toRows)
private def box27512_0_gram0_run0 : Option (Grid 12) := box27512_0_gram0_run0Rows.map Grid.ofRows
private theorem box27512_0_gram0_run0_eq : (box27512_0_start.bind (run row27512Orientation.signs 5 0x65b1b18696b186b19140)) = box27512_0_gram0_run0 := by decide +kernel

private theorem box27512_0_gram0_run : box27512_0_start.bind (run row27512Orientation.signs 5 0x65b1b18696b186b19140) = box27512_0_gram0_run0 :=
  box27512_0_gram0_run0_eq

private def box27512_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram0_run0 0 0 3 11 (-108883598559678) false).map Grid.toRows)
private def box27512_0_gram0_left : Option (Grid 12) := box27512_0_gram0_leftRows.map Grid.ofRows
private theorem box27512_0_gram0_left_eq : splitChild? row27512Orientation.signs box27512_0_gram0_run0 0 0 3 11 (-108883598559678) false = box27512_0_gram0_left := by decide +kernel

private def box27512_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram0_run0 0 0 3 11 (-108883598559678) true).map Grid.toRows)
private def box27512_0_gram0_right : Option (Grid 12) := box27512_0_gram0_rightRows.map Grid.ofRows
private theorem box27512_0_gram0_right_eq : splitChild? row27512Orientation.signs box27512_0_gram0_run0 0 0 3 11 (-108883598559678) true = box27512_0_gram0_right := by decide +kernel

private def box27512_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1))).map Grid.toRows)
private def box27512_0_gram1_run0 : Option (Grid 12) := box27512_0_gram1_run0Rows.map Grid.ofRows
private theorem box27512_0_gram1_run0_eq : (box27512_0_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1)) = box27512_0_gram1_run0 := by decide +kernel

private theorem box27512_0_gram1_run : box27512_0_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1) = box27512_0_gram1_run0 :=
  box27512_0_gram1_run0_eq

private def box27512_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram1_run0 0 0 3 11 (-156520458802562) false).map Grid.toRows)
private def box27512_0_gram1_left : Option (Grid 12) := box27512_0_gram1_leftRows.map Grid.ofRows
private theorem box27512_0_gram1_left_eq : splitChild? row27512Orientation.signs box27512_0_gram1_run0 0 0 3 11 (-156520458802562) false = box27512_0_gram1_left := by decide +kernel

private def box27512_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram1_run0 0 0 3 11 (-156520458802562) true).map Grid.toRows)
private def box27512_0_gram1_right : Option (Grid 12) := box27512_0_gram1_rightRows.map Grid.ofRows
private theorem box27512_0_gram1_right_eq : splitChild? row27512Orientation.signs box27512_0_gram1_run0 0 0 3 11 (-156520458802562) true = box27512_0_gram1_right := by decide +kernel

private def box27512_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram1_left.bind (run row27512Orientation.signs 9 0xb193916363b9918696b498b3b49363b143b1))).map Grid.toRows)
private def box27512_0_gram2_run0 : Option (Grid 12) := box27512_0_gram2_run0Rows.map Grid.ofRows
private theorem box27512_0_gram2_run0_eq : (box27512_0_gram1_left.bind (run row27512Orientation.signs 9 0xb193916363b9918696b498b3b49363b143b1)) = box27512_0_gram2_run0 := by decide +kernel

private theorem box27512_0_gram2_run : box27512_0_gram1_left.bind (run row27512Orientation.signs 9 0xb193916363b9918696b498b3b49363b143b1) = box27512_0_gram2_run0 :=
  box27512_0_gram2_run0_eq

def box27512_0_gram2 : Tree 12 := .close 9 0xb193916363b9918696b498b3b49363b143b1
private theorem box27512_0_gram2_checked : box27512_0_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_0_gram2_run (by decide +kernel)

private def box27512_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram1_right.bind (run row27512Orientation.signs 22 0x61206031612063b963b1b3616031612063b9b163b3616031612063b99653603163b99653968163b9918698b3))).map Grid.toRows)
private def box27512_0_gram3_run0 : Option (Grid 12) := box27512_0_gram3_run0Rows.map Grid.ofRows
private theorem box27512_0_gram3_run0_eq : (box27512_0_gram1_right.bind (run row27512Orientation.signs 22 0x61206031612063b963b1b3616031612063b9b163b3616031612063b99653603163b99653968163b9918698b3)) = box27512_0_gram3_run0 := by decide +kernel

private theorem box27512_0_gram3_run : box27512_0_gram1_right.bind (run row27512Orientation.signs 22 0x61206031612063b963b1b3616031612063b9b163b3616031612063b99653603163b99653968163b9918698b3) = box27512_0_gram3_run0 :=
  box27512_0_gram3_run0_eq

def box27512_0_gram3 : Tree 12 := .close 22 0x61206031612063b963b1b3616031612063b9b163b3616031612063b99653603163b99653968163b9918698b3
private theorem box27512_0_gram3_checked : box27512_0_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_0_gram3_run (by decide +kernel)

def box27512_0_gram1 : Tree 12 := .split 2 0x43b963b1 3 11 (-156520458802562) box27512_0_gram2 box27512_0_gram3
private theorem box27512_0_gram1_checked : box27512_0_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_0_gram1_run box27512_0_gram1_left_eq box27512_0_gram1_right_eq box27512_0_gram2_checked box27512_0_gram3_checked

private theorem box27512_0_gram4_run : box27512_0_gram0_right.bind (run row27512Orientation.signs 0 0x0) = box27512_0_gram0_right :=
  run_from_zero row27512Orientation.signs 0 box27512_0_gram0_right

private def box27512_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram0_right 0 0 3 11 (-61246738316794) false).map Grid.toRows)
private def box27512_0_gram4_left : Option (Grid 12) := box27512_0_gram4_leftRows.map Grid.ofRows
private theorem box27512_0_gram4_left_eq : splitChild? row27512Orientation.signs box27512_0_gram0_right 0 0 3 11 (-61246738316794) false = box27512_0_gram4_left := by decide +kernel

private def box27512_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram0_right 0 0 3 11 (-61246738316794) true).map Grid.toRows)
private def box27512_0_gram4_right : Option (Grid 12) := box27512_0_gram4_rightRows.map Grid.ofRows
private theorem box27512_0_gram4_right_eq : splitChild? row27512Orientation.signs box27512_0_gram0_right 0 0 3 11 (-61246738316794) true = box27512_0_gram4_right := by decide +kernel

private def box27512_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram4_left.bind (run row27512Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27512_0_gram5_run0 : Option (Grid 12) := box27512_0_gram5_run0Rows.map Grid.ofRows
private theorem box27512_0_gram5_run0_eq : (box27512_0_gram4_left.bind (run row27512Orientation.signs 2 0x63b998b3)) = box27512_0_gram5_run0 := by decide +kernel

private theorem box27512_0_gram5_run : box27512_0_gram4_left.bind (run row27512Orientation.signs 2 0x63b998b3) = box27512_0_gram5_run0 :=
  box27512_0_gram5_run0_eq

private def box27512_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram5_run0 0 0 1 11 (59930355063743) false).map Grid.toRows)
private def box27512_0_gram5_left : Option (Grid 12) := box27512_0_gram5_leftRows.map Grid.ofRows
private theorem box27512_0_gram5_left_eq : splitChild? row27512Orientation.signs box27512_0_gram5_run0 0 0 1 11 (59930355063743) false = box27512_0_gram5_left := by decide +kernel

private def box27512_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram5_run0 0 0 1 11 (59930355063743) true).map Grid.toRows)
private def box27512_0_gram5_right : Option (Grid 12) := box27512_0_gram5_rightRows.map Grid.ofRows
private theorem box27512_0_gram5_right_eq : splitChild? row27512Orientation.signs box27512_0_gram5_run0 0 0 1 11 (59930355063743) true = box27512_0_gram5_right := by decide +kernel

private def box27512_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram5_left.bind (run row27512Orientation.signs 19 0xb2612160321060212160609496536021216063b9609496536021216063b96094968365b163b1))).map Grid.toRows)
private def box27512_0_gram6_run0 : Option (Grid 12) := box27512_0_gram6_run0Rows.map Grid.ofRows
private theorem box27512_0_gram6_run0_eq : (box27512_0_gram5_left.bind (run row27512Orientation.signs 19 0xb2612160321060212160609496536021216063b9609496536021216063b96094968365b163b1)) = box27512_0_gram6_run0 := by decide +kernel

private theorem box27512_0_gram6_run : box27512_0_gram5_left.bind (run row27512Orientation.signs 19 0xb2612160321060212160609496536021216063b9609496536021216063b96094968365b163b1) = box27512_0_gram6_run0 :=
  box27512_0_gram6_run0_eq

private def box27512_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram6_run0 0 0 3 11 (-85065168438236) false).map Grid.toRows)
private def box27512_0_gram6_left : Option (Grid 12) := box27512_0_gram6_leftRows.map Grid.ofRows
private theorem box27512_0_gram6_left_eq : splitChild? row27512Orientation.signs box27512_0_gram6_run0 0 0 3 11 (-85065168438236) false = box27512_0_gram6_left := by decide +kernel

private def box27512_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram6_run0 0 0 3 11 (-85065168438236) true).map Grid.toRows)
private def box27512_0_gram6_right : Option (Grid 12) := box27512_0_gram6_rightRows.map Grid.ofRows
private theorem box27512_0_gram6_right_eq : splitChild? row27512Orientation.signs box27512_0_gram6_run0 0 0 3 11 (-85065168438236) true = box27512_0_gram6_right := by decide +kernel

private def box27512_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram6_left.bind (run row27512Orientation.signs 19 0x312032612130612032b1b261603121606120603160212160612060316120603163b9965363b1))).map Grid.toRows)
private def box27512_0_gram7_run0 : Option (Grid 12) := box27512_0_gram7_run0Rows.map Grid.ofRows
private theorem box27512_0_gram7_run0_eq : (box27512_0_gram6_left.bind (run row27512Orientation.signs 19 0x312032612130612032b1b261603121606120603160212160612060316120603163b9965363b1)) = box27512_0_gram7_run0 := by decide +kernel

private theorem box27512_0_gram7_run : box27512_0_gram6_left.bind (run row27512Orientation.signs 19 0x312032612130612032b1b261603121606120603160212160612060316120603163b9965363b1) = box27512_0_gram7_run0 :=
  box27512_0_gram7_run0_eq

def box27512_0_gram7 : Tree 12 := .close 19 0x312032612130612032b1b261603121606120603160212160612060316120603163b9965363b1
private theorem box27512_0_gram7_checked : box27512_0_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_0_gram7_run (by decide +kernel)

private def box27512_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram6_right.bind (run row27512Orientation.signs 20 0x60323261632160212130321063b921b3968332b1b2612130321063b9968332b1b261213098b332b1))).map Grid.toRows)
private def box27512_0_gram8_run0 : Option (Grid 12) := box27512_0_gram8_run0Rows.map Grid.ofRows
private theorem box27512_0_gram8_run0_eq : (box27512_0_gram6_right.bind (run row27512Orientation.signs 20 0x60323261632160212130321063b921b3968332b1b2612130321063b9968332b1b261213098b332b1)) = box27512_0_gram8_run0 := by decide +kernel

private theorem box27512_0_gram8_run : box27512_0_gram6_right.bind (run row27512Orientation.signs 20 0x60323261632160212130321063b921b3968332b1b2612130321063b9968332b1b261213098b332b1) = box27512_0_gram8_run0 :=
  box27512_0_gram8_run0_eq

def box27512_0_gram8 : Tree 12 := .close 20 0x60323261632160212130321063b921b3968332b1b2612130321063b9968332b1b261213098b332b1
private theorem box27512_0_gram8_checked : box27512_0_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27512_0_gram8_run (by decide +kernel)

def box27512_0_gram6 : Tree 12 := .split 19 0xb2612160321060212160609496536021216063b9609496536021216063b96094968365b163b1 3 11 (-85065168438236) box27512_0_gram7 box27512_0_gram8
private theorem box27512_0_gram6_checked : box27512_0_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_0_gram6_run box27512_0_gram6_left_eq box27512_0_gram6_right_eq box27512_0_gram7_checked box27512_0_gram8_checked

private def box27512_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram5_right.bind (run row27512Orientation.signs 16 0x312032612160612060316021216061206031612060316120603163b9968363b1))).map Grid.toRows)
private def box27512_0_gram9_run0 : Option (Grid 12) := box27512_0_gram9_run0Rows.map Grid.ofRows
private theorem box27512_0_gram9_run0_eq : (box27512_0_gram5_right.bind (run row27512Orientation.signs 16 0x312032612160612060316021216061206031612060316120603163b9968363b1)) = box27512_0_gram9_run0 := by decide +kernel

private theorem box27512_0_gram9_run : box27512_0_gram5_right.bind (run row27512Orientation.signs 16 0x312032612160612060316021216061206031612060316120603163b9968363b1) = box27512_0_gram9_run0 :=
  box27512_0_gram9_run0_eq

def box27512_0_gram9 : Tree 12 := .close 16 0x312032612160612060316021216061206031612060316120603163b9968363b1
private theorem box27512_0_gram9_checked : box27512_0_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_0_gram9_run (by decide +kernel)

def box27512_0_gram5 : Tree 12 := .split 2 0x63b998b3 1 11 (59930355063743) box27512_0_gram6 box27512_0_gram9
private theorem box27512_0_gram5_checked : box27512_0_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_0_gram5_run box27512_0_gram5_left_eq box27512_0_gram5_right_eq box27512_0_gram6_checked box27512_0_gram9_checked

private def box27512_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram4_right.bind (run row27512Orientation.signs 26 0xa3b891b8b398ba85609498b385b3b39898b3b163965363b160212160b39898b365b36031b39898b3859363b163b8b39898b3b093))).map Grid.toRows)
private def box27512_0_gram10_run0 : Option (Grid 12) := box27512_0_gram10_run0Rows.map Grid.ofRows
private theorem box27512_0_gram10_run0_eq : (box27512_0_gram4_right.bind (run row27512Orientation.signs 26 0xa3b891b8b398ba85609498b385b3b39898b3b163965363b160212160b39898b365b36031b39898b3859363b163b8b39898b3b093)) = box27512_0_gram10_run0 := by decide +kernel

private theorem box27512_0_gram10_run : box27512_0_gram4_right.bind (run row27512Orientation.signs 26 0xa3b891b8b398ba85609498b385b3b39898b3b163965363b160212160b39898b365b36031b39898b3859363b163b8b39898b3b093) = box27512_0_gram10_run0 :=
  box27512_0_gram10_run0_eq

private def box27512_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram10_run0 0 0 1 11 (58008635864192) false).map Grid.toRows)
private def box27512_0_gram10_left : Option (Grid 12) := box27512_0_gram10_leftRows.map Grid.ofRows
private theorem box27512_0_gram10_left_eq : splitChild? row27512Orientation.signs box27512_0_gram10_run0 0 0 1 11 (58008635864192) false = box27512_0_gram10_left := by decide +kernel

private def box27512_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_0_gram10_run0 0 0 1 11 (58008635864192) true).map Grid.toRows)
private def box27512_0_gram10_right : Option (Grid 12) := box27512_0_gram10_rightRows.map Grid.ofRows
private theorem box27512_0_gram10_right_eq : splitChild? row27512Orientation.signs box27512_0_gram10_run0 0 0 1 11 (58008635864192) true = box27512_0_gram10_right := by decide +kernel

private def box27512_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram10_left.bind (run row27512Orientation.signs 16 0xb362635232b1b26152612130b210521065b363b132b150b1b261b03121603210))).map Grid.toRows)
private def box27512_0_gram11_run0 : Option (Grid 12) := box27512_0_gram11_run0Rows.map Grid.ofRows
private theorem box27512_0_gram11_run0_eq : (box27512_0_gram10_left.bind (run row27512Orientation.signs 16 0xb362635232b1b26152612130b210521065b363b132b150b1b261b03121603210)) = box27512_0_gram11_run0 := by decide +kernel

private theorem box27512_0_gram11_run : box27512_0_gram10_left.bind (run row27512Orientation.signs 16 0xb362635232b1b26152612130b210521065b363b132b150b1b261b03121603210) = box27512_0_gram11_run0 :=
  box27512_0_gram11_run0_eq

def box27512_0_gram11 : Tree 12 := .close 16 0xb362635232b1b26152612130b210521065b363b132b150b1b261b03121603210
private theorem box27512_0_gram11_checked : box27512_0_gram11.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27512_0_gram11_run (by decide +kernel)

private def box27512_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_0_gram10_right.bind (run row27512Orientation.signs 30 0x32b992a792b6a2959265b2635263925353b132b1b26152612160b2103210a9b892b66194609496b365b391b39683b163ba5363b1b261b03160212160))).map Grid.toRows)
private def box27512_0_gram12_run0 : Option (Grid 12) := box27512_0_gram12_run0Rows.map Grid.ofRows
private theorem box27512_0_gram12_run0_eq : (box27512_0_gram10_right.bind (run row27512Orientation.signs 30 0x32b992a792b6a2959265b2635263925353b132b1b26152612160b2103210a9b892b66194609496b365b391b39683b163ba5363b1b261b03160212160)) = box27512_0_gram12_run0 := by decide +kernel

private theorem box27512_0_gram12_run : box27512_0_gram10_right.bind (run row27512Orientation.signs 30 0x32b992a792b6a2959265b2635263925353b132b1b26152612160b2103210a9b892b66194609496b365b391b39683b163ba5363b1b261b03160212160) = box27512_0_gram12_run0 :=
  box27512_0_gram12_run0_eq

def box27512_0_gram12 : Tree 12 := .close 30 0x32b992a792b6a2959265b2635263925353b132b1b26152612160b2103210a9b892b66194609496b365b391b39683b163ba5363b1b261b03160212160
private theorem box27512_0_gram12_checked : box27512_0_gram12.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27512_0_gram12_run (by decide +kernel)

def box27512_0_gram10 : Tree 12 := .split 26 0xa3b891b8b398ba85609498b385b3b39898b3b163965363b160212160b39898b365b36031b39898b3859363b163b8b39898b3b093 1 11 (58008635864192) box27512_0_gram11 box27512_0_gram12
private theorem box27512_0_gram10_checked : box27512_0_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27512_0_gram10_run box27512_0_gram10_left_eq box27512_0_gram10_right_eq box27512_0_gram11_checked box27512_0_gram12_checked

def box27512_0_gram4 : Tree 12 := .split 0 0x0 3 11 (-61246738316794) box27512_0_gram5 box27512_0_gram10
private theorem box27512_0_gram4_checked : box27512_0_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_0_gram4_run box27512_0_gram4_left_eq box27512_0_gram4_right_eq box27512_0_gram5_checked box27512_0_gram10_checked

def box27512_0_gram0 : Tree 12 := .split 5 0x65b1b18696b186b19140 3 11 (-108883598559678) box27512_0_gram1 box27512_0_gram4
private theorem box27512_0_gram0_checked : box27512_0_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_0_start = true :=
  Tree.checkToFrom_split_eq box27512_0_gram0_run box27512_0_gram0_left_eq box27512_0_gram0_right_eq box27512_0_gram1_checked box27512_0_gram4_checked

def box27512_0 : CoherenceTree 12 := .box box27512_0_gram0

theorem box27512_0_checked : box27512_0.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27512_0_gram0)
    box27512_0_start_eq box27512_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
