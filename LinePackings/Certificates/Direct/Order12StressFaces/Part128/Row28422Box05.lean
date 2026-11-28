module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28422_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box28422_5_start : Option (Grid 12) := box28422_5_startRows.map Grid.ofRows
private theorem box28422_5_start_eq : (some (angleStart row28422Pattern row28422Cuts (205635062673177, 206004498580110))) = box28422_5_start := by decide +kernel

private def box28422_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_start.bind (run row28422Orientation.signs 7 0x213054a3a153a053a04390439531))).map Grid.toRows)
private def box28422_5_gram0_run0 : Option (Grid 12) := box28422_5_gram0_run0Rows.map Grid.ofRows
private theorem box28422_5_gram0_run0_eq : (box28422_5_start.bind (run row28422Orientation.signs 7 0x213054a3a153a053a04390439531)) = box28422_5_gram0_run0 := by decide +kernel

private theorem box28422_5_gram0_run : box28422_5_start.bind (run row28422Orientation.signs 7 0x213054a3a153a053a04390439531) = box28422_5_gram0_run0 :=
  box28422_5_gram0_run0_eq

private def box28422_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box28422_5_gram0_left : Option (Grid 12) := box28422_5_gram0_leftRows.map Grid.ofRows
private theorem box28422_5_gram0_left_eq : splitChild? row28422Orientation.signs box28422_5_gram0_run0 0 0 0 7 (112494026408898) false = box28422_5_gram0_left := by decide +kernel

private def box28422_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box28422_5_gram0_right : Option (Grid 12) := box28422_5_gram0_rightRows.map Grid.ofRows
private theorem box28422_5_gram0_right_eq : splitChild? row28422Orientation.signs box28422_5_gram0_run0 0 0 0 7 (112494026408898) true = box28422_5_gram0_right := by decide +kernel

private def box28422_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120))).map Grid.toRows)
private def box28422_5_gram1_run0 : Option (Grid 12) := box28422_5_gram1_run0Rows.map Grid.ofRows
private theorem box28422_5_gram1_run0_eq : (box28422_5_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120)) = box28422_5_gram1_run0 := by decide +kernel

private theorem box28422_5_gram1_run : box28422_5_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120) = box28422_5_gram1_run0 :=
  box28422_5_gram1_run0_eq

private def box28422_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram1_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box28422_5_gram1_left : Option (Grid 12) := box28422_5_gram1_leftRows.map Grid.ofRows
private theorem box28422_5_gram1_left_eq : splitChild? row28422Orientation.signs box28422_5_gram1_run0 0 0 4 7 (-112494026408898) false = box28422_5_gram1_left := by decide +kernel

private def box28422_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram1_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box28422_5_gram1_right : Option (Grid 12) := box28422_5_gram1_rightRows.map Grid.ofRows
private theorem box28422_5_gram1_right_eq : splitChild? row28422Orientation.signs box28422_5_gram1_run0 0 0 4 7 (-112494026408898) true = box28422_5_gram1_right := by decide +kernel

private def box28422_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram1_left.bind (run row28422Orientation.signs 7 0x71a4a1947190a97097a4a9749740))).map Grid.toRows)
private def box28422_5_gram2_run0 : Option (Grid 12) := box28422_5_gram2_run0Rows.map Grid.ofRows
private theorem box28422_5_gram2_run0_eq : (box28422_5_gram1_left.bind (run row28422Orientation.signs 7 0x71a4a1947190a97097a4a9749740)) = box28422_5_gram2_run0 := by decide +kernel

private theorem box28422_5_gram2_run : box28422_5_gram1_left.bind (run row28422Orientation.signs 7 0x71a4a1947190a97097a4a9749740) = box28422_5_gram2_run0 :=
  box28422_5_gram2_run0_eq

def box28422_5_gram2 : Tree 12 := .close 7 0x71a4a1947190a97097a4a9749740
private theorem box28422_5_gram2_checked : box28422_5_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram2_run (by decide +kernel)

private def box28422_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram1_right.bind (run row28422Orientation.signs 32 0xa970a9409720a08770847082a87280729281a290219092708270974082a7a2877084a89380729281a290a94082a7a893a072a290a940a287a893a072a29182912190a2879276a194a974a89376928270974092767084a974769292709740))).map Grid.toRows)
private def box28422_5_gram3_run0 : Option (Grid 12) := box28422_5_gram3_run0Rows.map Grid.ofRows
private theorem box28422_5_gram3_run0_eq : (box28422_5_gram1_right.bind (run row28422Orientation.signs 32 0xa970a9409720a08770847082a87280729281a290219092708270974082a7a2877084a89380729281a290a94082a7a893a072a290a940a287a893a072a29182912190a2879276a194a974a89376928270974092767084a974769292709740)) = box28422_5_gram3_run0 := by decide +kernel

private def box28422_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram3_run0.bind (run row28422Orientation.signs 15 0xa970a9409720a08770847082a87280729281a290219092708270974082a7))).map Grid.toRows)
private def box28422_5_gram3_run32 : Option (Grid 12) := box28422_5_gram3_run32Rows.map Grid.ofRows
private theorem box28422_5_gram3_run32_eq : (box28422_5_gram3_run0.bind (run row28422Orientation.signs 15 0xa970a9409720a08770847082a87280729281a290219092708270974082a7)) = box28422_5_gram3_run32 := by decide +kernel

private theorem box28422_5_gram3_run : box28422_5_gram1_right.bind (run row28422Orientation.signs 47 0xa970a9409720a08770847082a87280729281a290219092708270974082a7a2877084a89380729281a290a94082a7a893a072a290a940a287a893a072a29182912190a2879276a194a974a89376928270974092767084a974769292709740) = box28422_5_gram3_run32 :=
  run_from_eq row28422Orientation.signs 32 15 0xa970a9409720a08770847082a87280729281a290219092708270974082a7a2877084a89380729281a290a94082a7a893a072a290a940a287a893a072a29182912190a2879276a194a974a89376928270974092767084a974769292709740 box28422_5_gram3_run0_eq (box28422_5_gram3_run32_eq)

def box28422_5_gram3 : Tree 12 := .close 47 0xa970a9409720a08770847082a87280729281a290219092708270974082a7a2877084a89380729281a290a94082a7a893a072a290a940a287a893a072a29182912190a2879276a194a974a89376928270974092767084a974769292709740
private theorem box28422_5_gram3_checked : box28422_5_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram3_run (by decide +kernel)

def box28422_5_gram1 : Tree 12 := .split 7 0x97817190a0729781713097207120 4 7 (-112494026408898) box28422_5_gram2 box28422_5_gram3
private theorem box28422_5_gram1_checked : box28422_5_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_5_gram1_run box28422_5_gram1_left_eq box28422_5_gram1_right_eq box28422_5_gram2_checked box28422_5_gram3_checked

private theorem box28422_5_gram4_run : box28422_5_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_5_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_5_gram0_right

private def box28422_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram0_right 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box28422_5_gram4_left : Option (Grid 12) := box28422_5_gram4_leftRows.map Grid.ofRows
private theorem box28422_5_gram4_left_eq : splitChild? row28422Orientation.signs box28422_5_gram0_right 0 0 4 7 (-112494026408898) false = box28422_5_gram4_left := by decide +kernel

private def box28422_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram0_right 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box28422_5_gram4_right : Option (Grid 12) := box28422_5_gram4_rightRows.map Grid.ofRows
private theorem box28422_5_gram4_right_eq : splitChild? row28422Orientation.signs box28422_5_gram0_right 0 0 4 7 (-112494026408898) true = box28422_5_gram4_right := by decide +kernel

private def box28422_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram4_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_5_gram5_run0 : Option (Grid 12) := box28422_5_gram5_run0Rows.map Grid.ofRows
private theorem box28422_5_gram5_run0_eq : (box28422_5_gram4_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_5_gram5_run0 := by decide +kernel

private theorem box28422_5_gram5_run : box28422_5_gram4_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_5_gram5_run0 :=
  box28422_5_gram5_run0_eq

private def box28422_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram5_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box28422_5_gram5_left : Option (Grid 12) := box28422_5_gram5_leftRows.map Grid.ofRows
private theorem box28422_5_gram5_left_eq : splitChild? row28422Orientation.signs box28422_5_gram5_run0 0 0 0 7 (159249262494504) false = box28422_5_gram5_left := by decide +kernel

private def box28422_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram5_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box28422_5_gram5_right : Option (Grid 12) := box28422_5_gram5_rightRows.map Grid.ofRows
private theorem box28422_5_gram5_right_eq : splitChild? row28422Orientation.signs box28422_5_gram5_run0 0 0 0 7 (159249262494504) true = box28422_5_gram5_right := by decide +kernel

private def box28422_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130))).map Grid.toRows)
private def box28422_5_gram6_run0 : Option (Grid 12) := box28422_5_gram6_run0Rows.map Grid.ofRows
private theorem box28422_5_gram6_run0_eq : (box28422_5_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130)) = box28422_5_gram6_run0 := by decide +kernel

private theorem box28422_5_gram6_run : box28422_5_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130) = box28422_5_gram6_run0 :=
  box28422_5_gram6_run0_eq

private def box28422_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram6_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box28422_5_gram6_left : Option (Grid 12) := box28422_5_gram6_leftRows.map Grid.ofRows
private theorem box28422_5_gram6_left_eq : splitChild? row28422Orientation.signs box28422_5_gram6_run0 0 0 4 7 (-159249262494504) false = box28422_5_gram6_left := by decide +kernel

private def box28422_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram6_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box28422_5_gram6_right : Option (Grid 12) := box28422_5_gram6_rightRows.map Grid.ofRows
private theorem box28422_5_gram6_right_eq : splitChild? row28422Orientation.signs box28422_5_gram6_run0 0 0 4 7 (-159249262494504) true = box28422_5_gram6_right := by decide +kernel

private def box28422_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram6_left.bind (run row28422Orientation.signs 30 0x71b5b7a5b781ba51a1907190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a09797a4a094a974978171909740))).map Grid.toRows)
private def box28422_5_gram7_run0 : Option (Grid 12) := box28422_5_gram7_run0Rows.map Grid.ofRows
private theorem box28422_5_gram7_run0_eq : (box28422_5_gram6_left.bind (run row28422Orientation.signs 30 0x71b5b7a5b781ba51a1907190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a09797a4a094a974978171909740)) = box28422_5_gram7_run0 := by decide +kernel

private theorem box28422_5_gram7_run : box28422_5_gram6_left.bind (run row28422Orientation.signs 30 0x71b5b7a5b781ba51a1907190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a09797a4a094a974978171909740) = box28422_5_gram7_run0 :=
  box28422_5_gram7_run0_eq

def box28422_5_gram7 : Tree 12 := .close 30 0x71b5b7a5b781ba51a1907190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a09797a4a094a974978171909740
private theorem box28422_5_gram7_checked : box28422_5_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram7_run (by decide +kernel)

private def box28422_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740))).map Grid.toRows)
private def box28422_5_gram8_run0 : Option (Grid 12) := box28422_5_gram8_run0Rows.map Grid.ofRows
private theorem box28422_5_gram8_run0_eq : (box28422_5_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740)) = box28422_5_gram8_run0 := by decide +kernel

private theorem box28422_5_gram8_run : box28422_5_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740) = box28422_5_gram8_run0 :=
  box28422_5_gram8_run0_eq

def box28422_5_gram8 : Tree 12 := .close 6 0x71a4a194a9747190a9709740
private theorem box28422_5_gram8_checked : box28422_5_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram8_run (by decide +kernel)

def box28422_5_gram6 : Tree 12 := .split 4 0x9781719097817130 4 7 (-159249262494504) box28422_5_gram7 box28422_5_gram8
private theorem box28422_5_gram6_checked : box28422_5_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box28422_5_gram6_run box28422_5_gram6_left_eq box28422_5_gram6_right_eq box28422_5_gram7_checked box28422_5_gram8_checked

private def box28422_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram5_right.bind (run row28422Orientation.signs 5 0x97817190978171307320))).map Grid.toRows)
private def box28422_5_gram9_run0 : Option (Grid 12) := box28422_5_gram9_run0Rows.map Grid.ofRows
private theorem box28422_5_gram9_run0_eq : (box28422_5_gram5_right.bind (run row28422Orientation.signs 5 0x97817190978171307320)) = box28422_5_gram9_run0 := by decide +kernel

private theorem box28422_5_gram9_run : box28422_5_gram5_right.bind (run row28422Orientation.signs 5 0x97817190978171307320) = box28422_5_gram9_run0 :=
  box28422_5_gram9_run0_eq

private def box28422_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram9_run0 0 0 4 7 (-158231880242811) false).map Grid.toRows)
private def box28422_5_gram9_left : Option (Grid 12) := box28422_5_gram9_leftRows.map Grid.ofRows
private theorem box28422_5_gram9_left_eq : splitChild? row28422Orientation.signs box28422_5_gram9_run0 0 0 4 7 (-158231880242811) false = box28422_5_gram9_left := by decide +kernel

private def box28422_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram9_run0 0 0 4 7 (-158231880242811) true).map Grid.toRows)
private def box28422_5_gram9_right : Option (Grid 12) := box28422_5_gram9_rightRows.map Grid.ofRows
private theorem box28422_5_gram9_right_eq : splitChild? row28422Orientation.signs box28422_5_gram9_run0 0 0 4 7 (-158231880242811) true = box28422_5_gram9_right := by decide +kernel

private def box28422_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram9_left.bind (run row28422Orientation.signs 32 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a27352732173739170915091b7819781748195715371719082703270a94073408230813052a7a197a09797a470947184a974807475a38493978174819871719097407340))).map Grid.toRows)
private def box28422_5_gram10_run0 : Option (Grid 12) := box28422_5_gram10_run0Rows.map Grid.ofRows
private theorem box28422_5_gram10_run0_eq : (box28422_5_gram9_left.bind (run row28422Orientation.signs 32 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a27352732173739170915091b7819781748195715371719082703270a94073408230813052a7a197a09797a470947184a974807475a38493978174819871719097407340)) = box28422_5_gram10_run0 := by decide +kernel

private def box28422_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram10_run0.bind (run row28422Orientation.signs 26 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a2735273))).map Grid.toRows)
private def box28422_5_gram10_run32 : Option (Grid 12) := box28422_5_gram10_run32Rows.map Grid.ofRows
private theorem box28422_5_gram10_run32_eq : (box28422_5_gram10_run0.bind (run row28422Orientation.signs 26 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a2735273)) = box28422_5_gram10_run32 := by decide +kernel

private theorem box28422_5_gram10_run : box28422_5_gram9_left.bind (run row28422Orientation.signs 58 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a27352732173739170915091b7819781748195715371719082703270a94073408230813052a7a197a09797a470947184a974807475a38493978174819871719097407340) = box28422_5_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 26 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a27352732173739170915091b7819781748195715371719082703270a94073408230813052a7a197a09797a470947184a974807475a38493978174819871719097407340 box28422_5_gram10_run0_eq (box28422_5_gram10_run32_eq)

def box28422_5_gram10 : Tree 12 := .close 58 0x90b5b96250b1b0915091b981b081b9719571b251b05192a02130b19898a7a097b1a5ba7597a475a352a3a893b2839283a27352732173739170915091b7819781748195715371719082703270a94073408230813052a7a197a09797a470947184a974807475a38493978174819871719097407340
private theorem box28422_5_gram10_checked : box28422_5_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram10_run (by decide +kernel)

private def box28422_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram9_right.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_5_gram11_run0 : Option (Grid 12) := box28422_5_gram11_run0Rows.map Grid.ofRows
private theorem box28422_5_gram11_run0_eq : (box28422_5_gram9_right.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_5_gram11_run0 := by decide +kernel

private theorem box28422_5_gram11_run : box28422_5_gram9_right.bind (run row28422Orientation.signs 1 0x97a4) = box28422_5_gram11_run0 :=
  box28422_5_gram11_run0_eq

private def box28422_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram11_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box28422_5_gram11_left : Option (Grid 12) := box28422_5_gram11_leftRows.map Grid.ofRows
private theorem box28422_5_gram11_left_eq : splitChild? row28422Orientation.signs box28422_5_gram11_run0 0 0 0 7 (182626880537307) false = box28422_5_gram11_left := by decide +kernel

private def box28422_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram11_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box28422_5_gram11_right : Option (Grid 12) := box28422_5_gram11_rightRows.map Grid.ofRows
private theorem box28422_5_gram11_right_eq : splitChild? row28422Orientation.signs box28422_5_gram11_run0 0 0 0 7 (182626880537307) true = box28422_5_gram11_right := by decide +kernel

private def box28422_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram11_left.bind (run row28422Orientation.signs 32 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b0845491b451ba90a940a097b08495a35491b451b051a940a09795a350a35491a940a097b1a595a3a091b481a190a940a097b1a571a4a190a940a097a97471909740))).map Grid.toRows)
private def box28422_5_gram12_run0 : Option (Grid 12) := box28422_5_gram12_run0Rows.map Grid.ofRows
private theorem box28422_5_gram12_run0_eq : (box28422_5_gram11_left.bind (run row28422Orientation.signs 32 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b0845491b451ba90a940a097b08495a35491b451b051a940a09795a350a35491a940a097b1a595a3a091b481a190a940a097b1a571a4a190a940a097a97471909740)) = box28422_5_gram12_run0 := by decide +kernel

private def box28422_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram12_run0.bind (run row28422Orientation.signs 32 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b084))).map Grid.toRows)
private def box28422_5_gram12_run32 : Option (Grid 12) := box28422_5_gram12_run32Rows.map Grid.ofRows
private theorem box28422_5_gram12_run32_eq : (box28422_5_gram12_run0.bind (run row28422Orientation.signs 32 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b084)) = box28422_5_gram12_run32 := by decide +kernel

private def box28422_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram12_run32.bind (run row28422Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box28422_5_gram12_run64 : Option (Grid 12) := box28422_5_gram12_run64Rows.map Grid.ofRows
private theorem box28422_5_gram12_run64_eq : (box28422_5_gram12_run32.bind (run row28422Orientation.signs 1 0xb1a5)) = box28422_5_gram12_run64 := by decide +kernel

private theorem box28422_5_gram12_run : box28422_5_gram11_left.bind (run row28422Orientation.signs 65 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b0845491b451ba90a940a097b08495a35491b451b051a940a09795a350a35491a940a097b1a595a3a091b481a190a940a097b1a571a4a190a940a097a97471909740) = box28422_5_gram12_run64 :=
  run_from_eq row28422Orientation.signs 32 33 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b0845491b451ba90a940a097b08495a35491b451b051a940a09795a350a35491a940a097b1a595a3a091b481a190a940a097b1a571a4a190a940a097a97471909740 box28422_5_gram12_run0_eq (run_from_eq row28422Orientation.signs 32 1 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b084 box28422_5_gram12_run32_eq (box28422_5_gram12_run64_eq))

private def box28422_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram12_run64 0 0 4 7 (-135362953325855) false).map Grid.toRows)
private def box28422_5_gram12_left : Option (Grid 12) := box28422_5_gram12_leftRows.map Grid.ofRows
private theorem box28422_5_gram12_left_eq : splitChild? row28422Orientation.signs box28422_5_gram12_run64 0 0 4 7 (-135362953325855) false = box28422_5_gram12_left := by decide +kernel

private def box28422_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram12_run64 0 0 4 7 (-135362953325855) true).map Grid.toRows)
private def box28422_5_gram12_right : Option (Grid 12) := box28422_5_gram12_rightRows.map Grid.ofRows
private theorem box28422_5_gram12_right_eq : splitChild? row28422Orientation.signs box28422_5_gram12_run64 0 0 4 7 (-135362953325855) true = box28422_5_gram12_right := by decide +kernel

private def box28422_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram12_left.bind (run row28422Orientation.signs 7 0x972092b6b29697a4b981b9719270))).map Grid.toRows)
private def box28422_5_gram13_run0 : Option (Grid 12) := box28422_5_gram13_run0Rows.map Grid.ofRows
private theorem box28422_5_gram13_run0_eq : (box28422_5_gram12_left.bind (run row28422Orientation.signs 7 0x972092b6b29697a4b981b9719270)) = box28422_5_gram13_run0 := by decide +kernel

private theorem box28422_5_gram13_run : box28422_5_gram12_left.bind (run row28422Orientation.signs 7 0x972092b6b29697a4b981b9719270) = box28422_5_gram13_run0 :=
  box28422_5_gram13_run0_eq

def box28422_5_gram13 : Tree 12 := .close 7 0x972092b6b29697a4b981b9719270
private theorem box28422_5_gram13_checked : box28422_5_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram13_run (by decide +kernel)

private def box28422_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram12_right.bind (run row28422Orientation.signs 7 0x81748493819398b1b97171909740))).map Grid.toRows)
private def box28422_5_gram14_run0 : Option (Grid 12) := box28422_5_gram14_run0Rows.map Grid.ofRows
private theorem box28422_5_gram14_run0_eq : (box28422_5_gram12_right.bind (run row28422Orientation.signs 7 0x81748493819398b1b97171909740)) = box28422_5_gram14_run0 := by decide +kernel

private theorem box28422_5_gram14_run : box28422_5_gram12_right.bind (run row28422Orientation.signs 7 0x81748493819398b1b97171909740) = box28422_5_gram14_run0 :=
  box28422_5_gram14_run0_eq

def box28422_5_gram14 : Tree 12 := .close 7 0x81748493819398b1b97171909740
private theorem box28422_5_gram14_checked : box28422_5_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram14_run (by decide +kernel)

def box28422_5_gram12 : Tree 12 := .split 65 0xb1a5ba91b781b1a5ba91ba90b1a5b084b451ba90a190a940a097b1a5b084b481b451ba90a940b1a5b0845491b451ba90a097b1a5b08495a3b481b451ba90b1a5b0845491b451ba90a940a097b08495a35491b451b051a940a09795a350a35491a940a097b1a595a3a091b481a190a940a097b1a571a4a190a940a097a97471909740 4 7 (-135362953325855) box28422_5_gram13 box28422_5_gram14
private theorem box28422_5_gram12_checked : box28422_5_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box28422_5_gram12_run box28422_5_gram12_left_eq box28422_5_gram12_right_eq box28422_5_gram13_checked box28422_5_gram14_checked

private def box28422_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram11_right.bind (run row28422Orientation.signs 14 0xa08795a3a893a94042302130a097a974978171908270327073407320))).map Grid.toRows)
private def box28422_5_gram15_run0 : Option (Grid 12) := box28422_5_gram15_run0Rows.map Grid.ofRows
private theorem box28422_5_gram15_run0_eq : (box28422_5_gram11_right.bind (run row28422Orientation.signs 14 0xa08795a3a893a94042302130a097a974978171908270327073407320)) = box28422_5_gram15_run0 := by decide +kernel

private theorem box28422_5_gram15_run : box28422_5_gram11_right.bind (run row28422Orientation.signs 14 0xa08795a3a893a94042302130a097a974978171908270327073407320) = box28422_5_gram15_run0 :=
  box28422_5_gram15_run0_eq

private def box28422_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram15_run0 0 0 4 7 (-135362953325855) false).map Grid.toRows)
private def box28422_5_gram15_left : Option (Grid 12) := box28422_5_gram15_leftRows.map Grid.ofRows
private theorem box28422_5_gram15_left_eq : splitChild? row28422Orientation.signs box28422_5_gram15_run0 0 0 4 7 (-135362953325855) false = box28422_5_gram15_left := by decide +kernel

private def box28422_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram15_run0 0 0 4 7 (-135362953325855) true).map Grid.toRows)
private def box28422_5_gram15_right : Option (Grid 12) := box28422_5_gram15_rightRows.map Grid.ofRows
private theorem box28422_5_gram15_right_eq : splitChild? row28422Orientation.signs box28422_5_gram15_run0 0 0 4 7 (-135362953325855) true = box28422_5_gram15_right := by decide +kernel

private def box28422_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram15_left.bind (run row28422Orientation.signs 32 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a893849397832173769270325491509198719571537192717190a94097407340213061203210a197a0877184a974807475a3a89384939783928321737032987175905290719092703270a94097407340))).map Grid.toRows)
private def box28422_5_gram16_run0 : Option (Grid 12) := box28422_5_gram16_run0Rows.map Grid.ofRows
private theorem box28422_5_gram16_run0_eq : (box28422_5_gram15_left.bind (run row28422Orientation.signs 32 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a893849397832173769270325491509198719571537192717190a94097407340213061203210a197a0877184a974807475a3a89384939783928321737032987175905290719092703270a94097407340)) = box28422_5_gram16_run0 := by decide +kernel

private def box28422_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram16_run0.bind (run row28422Orientation.signs 32 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a8938493978321737692703254915091))).map Grid.toRows)
private def box28422_5_gram16_run32 : Option (Grid 12) := box28422_5_gram16_run32Rows.map Grid.ofRows
private theorem box28422_5_gram16_run32_eq : (box28422_5_gram16_run0.bind (run row28422Orientation.signs 32 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a8938493978321737692703254915091)) = box28422_5_gram16_run32 := by decide +kernel

private def box28422_5_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram16_run32.bind (run row28422Orientation.signs 32 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a893))).map Grid.toRows)
private def box28422_5_gram16_run64 : Option (Grid 12) := box28422_5_gram16_run64Rows.map Grid.ofRows
private theorem box28422_5_gram16_run64_eq : (box28422_5_gram16_run32.bind (run row28422Orientation.signs 32 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a893)) = box28422_5_gram16_run64 := by decide +kernel

private def box28422_5_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram16_run64.bind (run row28422Orientation.signs 5 0x605150416521502121b8))).map Grid.toRows)
private def box28422_5_gram16_run96 : Option (Grid 12) := box28422_5_gram16_run96Rows.map Grid.ofRows
private theorem box28422_5_gram16_run96_eq : (box28422_5_gram16_run64.bind (run row28422Orientation.signs 5 0x605150416521502121b8)) = box28422_5_gram16_run96 := by decide +kernel

private theorem box28422_5_gram16_run : box28422_5_gram15_left.bind (run row28422Orientation.signs 101 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a893849397832173769270325491509198719571537192717190a94097407340213061203210a197a0877184a974807475a3a89384939783928321737032987175905290719092703270a94097407340) = box28422_5_gram16_run96 :=
  run_from_eq row28422Orientation.signs 32 69 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a893849397832173769270325491509198719571537192717190a94097407340213061203210a197a0877184a974807475a3a89384939783928321737032987175905290719092703270a94097407340 box28422_5_gram16_run0_eq (run_from_eq row28422Orientation.signs 32 37 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a8938493978321737692703254915091 box28422_5_gram16_run32_eq (run_from_eq row28422Orientation.signs 32 5 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a893 box28422_5_gram16_run64_eq (box28422_5_gram16_run96_eq)))

def box28422_5_gram16 : Tree 12 := .close 101 0x605150416521502121b86197b2965296b1a552a3819392836573a27382735273607276326371537192718271b9a0ba907190b940a940974073402130321098a76197a0877184b084a89384939783217376327032a091b4716371b451b051a1907190a940974073402130321098a76197a087b1a5ba75718475a3a893849397832173769270325491509198719571537192717190a94097407340213061203210a197a0877184a974807475a3a89384939783928321737032987175905290719092703270a94097407340
private theorem box28422_5_gram16_checked : box28422_5_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram16_run (by decide +kernel)

private def box28422_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram15_right.bind (run row28422Orientation.signs 17 0xb051a940a08775a4a8935491a940a08795a3a89392835091428182717190a9409740))).map Grid.toRows)
private def box28422_5_gram17_run0 : Option (Grid 12) := box28422_5_gram17_run0Rows.map Grid.ofRows
private theorem box28422_5_gram17_run0_eq : (box28422_5_gram15_right.bind (run row28422Orientation.signs 17 0xb051a940a08775a4a8935491a940a08795a3a89392835091428182717190a9409740)) = box28422_5_gram17_run0 := by decide +kernel

private theorem box28422_5_gram17_run : box28422_5_gram15_right.bind (run row28422Orientation.signs 17 0xb051a940a08775a4a8935491a940a08795a3a89392835091428182717190a9409740) = box28422_5_gram17_run0 :=
  box28422_5_gram17_run0_eq

private def box28422_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram17_run0 0 0 0 7 (194315689558708) false).map Grid.toRows)
private def box28422_5_gram17_left : Option (Grid 12) := box28422_5_gram17_leftRows.map Grid.ofRows
private theorem box28422_5_gram17_left_eq : splitChild? row28422Orientation.signs box28422_5_gram17_run0 0 0 0 7 (194315689558708) false = box28422_5_gram17_left := by decide +kernel

private def box28422_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram17_run0 0 0 0 7 (194315689558708) true).map Grid.toRows)
private def box28422_5_gram17_right : Option (Grid 12) := box28422_5_gram17_rightRows.map Grid.ofRows
private theorem box28422_5_gram17_right_eq : splitChild? row28422Orientation.signs box28422_5_gram17_run0 0 0 0 7 (194315689558708) true = box28422_5_gram17_right := by decide +kernel

private def box28422_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram17_left.bind (run row28422Orientation.signs 32 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051ba906490a940a097b1a550a36072b06276425491a0919571ba90a190a9406120a6976497a0976097b084a97475a37692b432b471719092704270327097407340))).map Grid.toRows)
private def box28422_5_gram18_run0 : Option (Grid 12) := box28422_5_gram18_run0Rows.map Grid.ofRows
private theorem box28422_5_gram18_run0_eq : (box28422_5_gram17_left.bind (run row28422Orientation.signs 32 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051ba906490a940a097b1a550a36072b06276425491a0919571ba90a190a9406120a6976497a0976097b084a97475a37692b432b471719092704270327097407340)) = box28422_5_gram18_run0 := by decide +kernel

private def box28422_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram18_run0.bind (run row28422Orientation.signs 32 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051))).map Grid.toRows)
private def box28422_5_gram18_run32 : Option (Grid 12) := box28422_5_gram18_run32Rows.map Grid.ofRows
private theorem box28422_5_gram18_run32_eq : (box28422_5_gram18_run0.bind (run row28422Orientation.signs 32 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051)) = box28422_5_gram18_run32 := by decide +kernel

private def box28422_5_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram18_run32.bind (run row28422Orientation.signs 2 0x70627651))).map Grid.toRows)
private def box28422_5_gram18_run64 : Option (Grid 12) := box28422_5_gram18_run64Rows.map Grid.ofRows
private theorem box28422_5_gram18_run64_eq : (box28422_5_gram18_run32.bind (run row28422Orientation.signs 2 0x70627651)) = box28422_5_gram18_run64 := by decide +kernel

private theorem box28422_5_gram18_run : box28422_5_gram17_left.bind (run row28422Orientation.signs 66 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051ba906490a940a097b1a550a36072b06276425491a0919571ba90a190a9406120a6976497a0976097b084a97475a37692b432b471719092704270327097407340) = box28422_5_gram18_run64 :=
  run_from_eq row28422Orientation.signs 32 34 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051ba906490a940a097b1a550a36072b06276425491a0919571ba90a190a9406120a6976497a0976097b084a97475a37692b432b471719092704270327097407340 box28422_5_gram18_run0_eq (run_from_eq row28422Orientation.signs 32 2 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051 box28422_5_gram18_run32_eq (box28422_5_gram18_run64_eq))

def box28422_5_gram18 : Tree 12 := .close 66 0x70627651605165906190951075a960a950a995b6a6b565a360727632ba91a6515041b9a0ba90a690a190a940a340659763976197a097b1a56394b08460727642b451b051ba906490a940a097b1a550a36072b06276425491a0919571ba90a190a9406120a6976497a0976097b084a97475a37692b432b471719092704270327097407340
private theorem box28422_5_gram18_checked : box28422_5_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram18_run (by decide +kernel)

private def box28422_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram17_right.bind (run row28422Orientation.signs 32 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a89321737692607276425491509198719571927197314231a1907190a9407130213061206497a087a07475a3a89392838273217380737692987197319270427032709740734071307320))).map Grid.toRows)
private def box28422_5_gram19_run0 : Option (Grid 12) := box28422_5_gram19_run0Rows.map Grid.ofRows
private theorem box28422_5_gram19_run0_eq : (box28422_5_gram17_right.bind (run row28422Orientation.signs 32 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a89321737692607276425491509198719571927197314231a1907190a9407130213061206497a087a07475a3a89392838273217380737692987197319270427032709740734071307320)) = box28422_5_gram19_run0 := by decide +kernel

private def box28422_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram19_run0.bind (run row28422Orientation.signs 32 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a8932173769260727642))).map Grid.toRows)
private def box28422_5_gram19_run32 : Option (Grid 12) := box28422_5_gram19_run32Rows.map Grid.ofRows
private theorem box28422_5_gram19_run32_eq : (box28422_5_gram19_run0.bind (run row28422Orientation.signs 32 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a8932173769260727642)) = box28422_5_gram19_run32 := by decide +kernel

private def box28422_5_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram19_run32.bind (run row28422Orientation.signs 32 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a89392832173))).map Grid.toRows)
private def box28422_5_gram19_run64 : Option (Grid 12) := box28422_5_gram19_run64Rows.map Grid.ofRows
private theorem box28422_5_gram19_run64_eq : (box28422_5_gram19_run32.bind (run row28422Orientation.signs 32 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a89392832173)) = box28422_5_gram19_run64 := by decide +kernel

private def box28422_5_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram19_run64.bind (run row28422Orientation.signs 18 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072))).map Grid.toRows)
private def box28422_5_gram19_run96 : Option (Grid 12) := box28422_5_gram19_run96Rows.map Grid.ofRows
private theorem box28422_5_gram19_run96_eq : (box28422_5_gram19_run64.bind (run row28422Orientation.signs 18 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072)) = box28422_5_gram19_run96 := by decide +kernel

private theorem box28422_5_gram19_run : box28422_5_gram17_right.bind (run row28422Orientation.signs 114 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a89321737692607276425491509198719571927197314231a1907190a9407130213061206497a087a07475a3a89392838273217380737692987197319270427032709740734071307320) = box28422_5_gram19_run96 :=
  run_from_eq row28422Orientation.signs 32 82 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a89321737692607276425491509198719571927197314231a1907190a9407130213061206497a087a07475a3a89392838273217380737692987197319270427032709740734071307320 box28422_5_gram19_run0_eq (run_from_eq row28422Orientation.signs 32 50 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a8932173769260727642 box28422_5_gram19_run32_eq (run_from_eq row28422Orientation.signs 32 18 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a89392832173 box28422_5_gram19_run64_eq (box28422_5_gram19_run96_eq)))

def box28422_5_gram19 : Tree 12 := .close 114 0xb175b764b462b1627632b781b2816371b4514231649042106197609721b6b296b1a56072b1627632ba91b2816371b921a1906197b296b1a57632549195716371b9a0ba90a9406197a087a893b06276326371b061a94061976097a087b1a5a8939283217360727632637182719731ba907190a9406197a087b084a893849376429871b471b451b0519731423164907190a94064976097a087b1a5a89321737692607276425491509198719571927197314231a1907190a9407130213061206497a087a07475a3a89392838273217380737692987197319270427032709740734071307320
private theorem box28422_5_gram19_checked : box28422_5_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram19_run (by decide +kernel)

def box28422_5_gram17 : Tree 12 := .split 17 0xb051a940a08775a4a8935491a940a08795a3a89392835091428182717190a9409740 0 7 (194315689558708) box28422_5_gram18 box28422_5_gram19
private theorem box28422_5_gram17_checked : box28422_5_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram17_run box28422_5_gram17_left_eq box28422_5_gram17_right_eq box28422_5_gram18_checked box28422_5_gram19_checked

def box28422_5_gram15 : Tree 12 := .split 14 0xa08795a3a893a94042302130a097a974978171908270327073407320 4 7 (-135362953325855) box28422_5_gram16 box28422_5_gram17
private theorem box28422_5_gram15_checked : box28422_5_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram15_run box28422_5_gram15_left_eq box28422_5_gram15_right_eq box28422_5_gram16_checked box28422_5_gram17_checked

def box28422_5_gram11 : Tree 12 := .split 1 0x97a4 0 7 (182626880537307) box28422_5_gram12 box28422_5_gram15
private theorem box28422_5_gram11_checked : box28422_5_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram11_run box28422_5_gram11_left_eq box28422_5_gram11_right_eq box28422_5_gram12_checked box28422_5_gram15_checked

def box28422_5_gram9 : Tree 12 := .split 5 0x97817190978171307320 4 7 (-158231880242811) box28422_5_gram10 box28422_5_gram11
private theorem box28422_5_gram9_checked : box28422_5_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram9_run box28422_5_gram9_left_eq box28422_5_gram9_right_eq box28422_5_gram10_checked box28422_5_gram11_checked

def box28422_5_gram5 : Tree 12 := .split 1 0x97a4 0 7 (159249262494504) box28422_5_gram6 box28422_5_gram9
private theorem box28422_5_gram5_checked : box28422_5_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box28422_5_gram5_run box28422_5_gram5_left_eq box28422_5_gram5_right_eq box28422_5_gram6_checked box28422_5_gram9_checked

private theorem box28422_5_gram20_run : box28422_5_gram4_right.bind (run row28422Orientation.signs 0 0x0) = box28422_5_gram4_right :=
  run_from_zero row28422Orientation.signs 0 box28422_5_gram4_right

private def box28422_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram4_right 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box28422_5_gram20_left : Option (Grid 12) := box28422_5_gram20_leftRows.map Grid.ofRows
private theorem box28422_5_gram20_left_eq : splitChild? row28422Orientation.signs box28422_5_gram4_right 0 0 4 7 (-65738790323292) false = box28422_5_gram20_left := by decide +kernel

private def box28422_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram4_right 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box28422_5_gram20_right : Option (Grid 12) := box28422_5_gram20_rightRows.map Grid.ofRows
private theorem box28422_5_gram20_right_eq : splitChild? row28422Orientation.signs box28422_5_gram4_right 0 0 4 7 (-65738790323292) true = box28422_5_gram20_right := by decide +kernel

private def box28422_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram20_left.bind (run row28422Orientation.signs 6 0x97817190978197a471a47184))).map Grid.toRows)
private def box28422_5_gram21_run0 : Option (Grid 12) := box28422_5_gram21_run0Rows.map Grid.ofRows
private theorem box28422_5_gram21_run0_eq : (box28422_5_gram20_left.bind (run row28422Orientation.signs 6 0x97817190978197a471a47184)) = box28422_5_gram21_run0 := by decide +kernel

private theorem box28422_5_gram21_run : box28422_5_gram20_left.bind (run row28422Orientation.signs 6 0x97817190978197a471a47184) = box28422_5_gram21_run0 :=
  box28422_5_gram21_run0_eq

private def box28422_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram21_run0 0 0 0 7 (161546705414451) false).map Grid.toRows)
private def box28422_5_gram21_left : Option (Grid 12) := box28422_5_gram21_leftRows.map Grid.ofRows
private theorem box28422_5_gram21_left_eq : splitChild? row28422Orientation.signs box28422_5_gram21_run0 0 0 0 7 (161546705414451) false = box28422_5_gram21_left := by decide +kernel

private def box28422_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram21_run0 0 0 0 7 (161546705414451) true).map Grid.toRows)
private def box28422_5_gram21_right : Option (Grid 12) := box28422_5_gram21_rightRows.map Grid.ofRows
private theorem box28422_5_gram21_right_eq : splitChild? row28422Orientation.signs box28422_5_gram21_run0 0 0 0 7 (161546705414451) true = box28422_5_gram21_right := by decide +kernel

private def box28422_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram21_left.bind (run row28422Orientation.signs 17 0x80748043847174a0a09770919781a041a1907190a940a09771a4a194a094a9749740))).map Grid.toRows)
private def box28422_5_gram22_run0 : Option (Grid 12) := box28422_5_gram22_run0Rows.map Grid.ofRows
private theorem box28422_5_gram22_run0_eq : (box28422_5_gram21_left.bind (run row28422Orientation.signs 17 0x80748043847174a0a09770919781a041a1907190a940a09771a4a194a094a9749740)) = box28422_5_gram22_run0 := by decide +kernel

private theorem box28422_5_gram22_run : box28422_5_gram21_left.bind (run row28422Orientation.signs 17 0x80748043847174a0a09770919781a041a1907190a940a09771a4a194a094a9749740) = box28422_5_gram22_run0 :=
  box28422_5_gram22_run0_eq

def box28422_5_gram22 : Tree 12 := .close 17 0x80748043847174a0a09770919781a041a1907190a940a09771a4a194a094a9749740
private theorem box28422_5_gram22_checked : box28422_5_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram22_run (by decide +kernel)

private def box28422_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram21_right.bind (run row28422Orientation.signs 19 0xa097a940a097a940a097a940a097a940a097a940a097a094978171907184a974978171909740))).map Grid.toRows)
private def box28422_5_gram23_run0 : Option (Grid 12) := box28422_5_gram23_run0Rows.map Grid.ofRows
private theorem box28422_5_gram23_run0_eq : (box28422_5_gram21_right.bind (run row28422Orientation.signs 19 0xa097a940a097a940a097a940a097a940a097a940a097a094978171907184a974978171909740)) = box28422_5_gram23_run0 := by decide +kernel

private theorem box28422_5_gram23_run : box28422_5_gram21_right.bind (run row28422Orientation.signs 19 0xa097a940a097a940a097a940a097a940a097a940a097a094978171907184a974978171909740) = box28422_5_gram23_run0 :=
  box28422_5_gram23_run0_eq

private def box28422_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram23_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box28422_5_gram23_left : Option (Grid 12) := box28422_5_gram23_leftRows.map Grid.ofRows
private theorem box28422_5_gram23_left_eq : splitChild? row28422Orientation.signs box28422_5_gram23_run0 0 0 4 7 (-89116408366095) false = box28422_5_gram23_left := by decide +kernel

private def box28422_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram23_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box28422_5_gram23_right : Option (Grid 12) := box28422_5_gram23_rightRows.map Grid.ofRows
private theorem box28422_5_gram23_right_eq : splitChild? row28422Orientation.signs box28422_5_gram23_run0 0 0 4 7 (-89116408366095) true = box28422_5_gram23_right := by decide +kernel

private def box28422_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram23_left.bind (run row28422Orientation.signs 32 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a55491ba90a940a097b08495a3b451b1a55491ba90a940a097b08495a3b451b0515041a940a0975491a940a09795a3a091b481a940b1a597a4a174a074a1907190))).map Grid.toRows)
private def box28422_5_gram24_run0 : Option (Grid 12) := box28422_5_gram24_run0Rows.map Grid.ofRows
private theorem box28422_5_gram24_run0_eq : (box28422_5_gram23_left.bind (run row28422Orientation.signs 32 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a55491ba90a940a097b08495a3b451b1a55491ba90a940a097b08495a3b451b0515041a940a0975491a940a09795a3a091b481a940b1a597a4a174a074a1907190)) = box28422_5_gram24_run0 := by decide +kernel

private def box28422_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram24_run0.bind (run row28422Orientation.signs 21 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a5))).map Grid.toRows)
private def box28422_5_gram24_run32 : Option (Grid 12) := box28422_5_gram24_run32Rows.map Grid.ofRows
private theorem box28422_5_gram24_run32_eq : (box28422_5_gram24_run0.bind (run row28422Orientation.signs 21 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a5)) = box28422_5_gram24_run32 := by decide +kernel

private theorem box28422_5_gram24_run : box28422_5_gram23_left.bind (run row28422Orientation.signs 53 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a55491ba90a940a097b08495a3b451b1a55491ba90a940a097b08495a3b451b0515041a940a0975491a940a09795a3a091b481a940b1a597a4a174a074a1907190) = box28422_5_gram24_run32 :=
  run_from_eq row28422Orientation.signs 32 21 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a55491ba90a940a097b08495a3b451b1a55491ba90a940a097b08495a3b451b0515041a940a0975491a940a09795a3a091b481a940b1a597a4a174a074a1907190 box28422_5_gram24_run0_eq (box28422_5_gram24_run32_eq)

private def box28422_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram24_run32 0 0 0 7 (183775601997280) false).map Grid.toRows)
private def box28422_5_gram24_left : Option (Grid 12) := box28422_5_gram24_leftRows.map Grid.ofRows
private theorem box28422_5_gram24_left_eq : splitChild? row28422Orientation.signs box28422_5_gram24_run32 0 0 0 7 (183775601997280) false = box28422_5_gram24_left := by decide +kernel

private def box28422_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_5_gram24_run32 0 0 0 7 (183775601997280) true).map Grid.toRows)
private def box28422_5_gram24_right : Option (Grid 12) := box28422_5_gram24_rightRows.map Grid.ofRows
private theorem box28422_5_gram24_right_eq : splitChild? row28422Orientation.signs box28422_5_gram24_run32 0 0 0 7 (183775601997280) true = box28422_5_gram24_right := by decide +kernel

private def box28422_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram24_left.bind (run row28422Orientation.signs 9 0xb187b1a5719497b1ba91b791b78171909740))).map Grid.toRows)
private def box28422_5_gram25_run0 : Option (Grid 12) := box28422_5_gram25_run0Rows.map Grid.ofRows
private theorem box28422_5_gram25_run0_eq : (box28422_5_gram24_left.bind (run row28422Orientation.signs 9 0xb187b1a5719497b1ba91b791b78171909740)) = box28422_5_gram25_run0 := by decide +kernel

private theorem box28422_5_gram25_run : box28422_5_gram24_left.bind (run row28422Orientation.signs 9 0xb187b1a5719497b1ba91b791b78171909740) = box28422_5_gram25_run0 :=
  box28422_5_gram25_run0_eq

def box28422_5_gram25 : Tree 12 := .close 9 0xb187b1a5719497b1ba91b791b78171909740
private theorem box28422_5_gram25_checked : box28422_5_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box28422_5_gram25_run (by decide +kernel)

private def box28422_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram24_right.bind (run row28422Orientation.signs 21 0xb051b0212130b120b210321021b7b197b097b087b2969276b1a5b983ba91b791b7819871719092709740))).map Grid.toRows)
private def box28422_5_gram26_run0 : Option (Grid 12) := box28422_5_gram26_run0Rows.map Grid.ofRows
private theorem box28422_5_gram26_run0_eq : (box28422_5_gram24_right.bind (run row28422Orientation.signs 21 0xb051b0212130b120b210321021b7b197b097b087b2969276b1a5b983ba91b791b7819871719092709740)) = box28422_5_gram26_run0 := by decide +kernel

private theorem box28422_5_gram26_run : box28422_5_gram24_right.bind (run row28422Orientation.signs 21 0xb051b0212130b120b210321021b7b197b097b087b2969276b1a5b983ba91b791b7819871719092709740) = box28422_5_gram26_run0 :=
  box28422_5_gram26_run0_eq

def box28422_5_gram26 : Tree 12 := .close 21 0xb051b0212130b120b210321021b7b197b097b087b2969276b1a5b983ba91b791b7819871719092709740
private theorem box28422_5_gram26_checked : box28422_5_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram26_run (by decide +kernel)

def box28422_5_gram24 : Tree 12 := .split 53 0xb3a5b1a550a3ba91b1a5ba90b084b481b451a097b1a5ba90a190a940a097b084b481b451a940a097b1a55491ba90a940a097b08495a3b451b1a55491ba90a940a097b08495a3b451b0515041a940a0975491a940a09795a3a091b481a940b1a597a4a174a074a1907190 0 7 (183775601997280) box28422_5_gram25 box28422_5_gram26
private theorem box28422_5_gram24_checked : box28422_5_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box28422_5_gram24_run box28422_5_gram24_left_eq box28422_5_gram24_right_eq box28422_5_gram25_checked box28422_5_gram26_checked

private def box28422_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram23_right.bind (run row28422Orientation.signs 26 0x62909276609476926492647260727642709197819281428182714271423197212190813064979276718480748493987192709740))).map Grid.toRows)
private def box28422_5_gram27_run0 : Option (Grid 12) := box28422_5_gram27_run0Rows.map Grid.ofRows
private theorem box28422_5_gram27_run0_eq : (box28422_5_gram23_right.bind (run row28422Orientation.signs 26 0x62909276609476926492647260727642709197819281428182714271423197212190813064979276718480748493987192709740)) = box28422_5_gram27_run0 := by decide +kernel

private theorem box28422_5_gram27_run : box28422_5_gram23_right.bind (run row28422Orientation.signs 26 0x62909276609476926492647260727642709197819281428182714271423197212190813064979276718480748493987192709740) = box28422_5_gram27_run0 :=
  box28422_5_gram27_run0_eq

def box28422_5_gram27 : Tree 12 := .close 26 0x62909276609476926492647260727642709197819281428182714271423197212190813064979276718480748493987192709740
private theorem box28422_5_gram27_checked : box28422_5_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram27_run (by decide +kernel)

def box28422_5_gram23 : Tree 12 := .split 19 0xa097a940a097a940a097a940a097a940a097a940a097a094978171907184a974978171909740 4 7 (-89116408366095) box28422_5_gram24 box28422_5_gram27
private theorem box28422_5_gram23_checked : box28422_5_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram23_run box28422_5_gram23_left_eq box28422_5_gram23_right_eq box28422_5_gram24_checked box28422_5_gram27_checked

def box28422_5_gram21 : Tree 12 := .split 6 0x97817190978197a471a47184 0 7 (161546705414451) box28422_5_gram22 box28422_5_gram23
private theorem box28422_5_gram21_checked : box28422_5_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box28422_5_gram21_run box28422_5_gram21_left_eq box28422_5_gram21_right_eq box28422_5_gram22_checked box28422_5_gram23_checked

private def box28422_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_5_gram20_right.bind (run row28422Orientation.signs 2 0x40878074))).map Grid.toRows)
private def box28422_5_gram28_run0 : Option (Grid 12) := box28422_5_gram28_run0Rows.map Grid.ofRows
private theorem box28422_5_gram28_run0_eq : (box28422_5_gram20_right.bind (run row28422Orientation.signs 2 0x40878074)) = box28422_5_gram28_run0 := by decide +kernel

private theorem box28422_5_gram28_run : box28422_5_gram20_right.bind (run row28422Orientation.signs 2 0x40878074) = box28422_5_gram28_run0 :=
  box28422_5_gram28_run0_eq

def box28422_5_gram28 : Tree 12 := .close 2 0x40878074
private theorem box28422_5_gram28_checked : box28422_5_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box28422_5_gram28_run (by decide +kernel)

def box28422_5_gram20 : Tree 12 := .split 0 0x0 4 7 (-65738790323292) box28422_5_gram21 box28422_5_gram28
private theorem box28422_5_gram20_checked : box28422_5_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram20_run box28422_5_gram20_left_eq box28422_5_gram20_right_eq box28422_5_gram21_checked box28422_5_gram28_checked

def box28422_5_gram4 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box28422_5_gram5 box28422_5_gram20
private theorem box28422_5_gram4_checked : box28422_5_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_5_gram4_run box28422_5_gram4_left_eq box28422_5_gram4_right_eq box28422_5_gram5_checked box28422_5_gram20_checked

def box28422_5_gram0 : Tree 12 := .split 7 0x213054a3a153a053a04390439531 0 7 (112494026408898) box28422_5_gram1 box28422_5_gram4
private theorem box28422_5_gram0_checked : box28422_5_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_5_start = true :=
  Tree.checkToFrom_split_eq box28422_5_gram0_run box28422_5_gram0_left_eq box28422_5_gram0_right_eq box28422_5_gram1_checked box28422_5_gram4_checked

def box28422_5 : CoherenceTree 12 := .box box28422_5_gram0

theorem box28422_5_checked : box28422_5.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box28422_5_gram0)
    box28422_5_start_eq box28422_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
