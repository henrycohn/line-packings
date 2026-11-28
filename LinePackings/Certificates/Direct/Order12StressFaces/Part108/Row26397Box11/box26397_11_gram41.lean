module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

/-! # Gram checks for row 26397 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_11_gram41_run : box26397_11_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram23_right

private def box26397_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram23_right 0 0 2 4 (-139520220135409) false).map Grid.toRows)
private def box26397_11_gram41_left : Option (Grid 12) := box26397_11_gram41_leftRows.map Grid.ofRows
private theorem box26397_11_gram41_left_eq : splitChild? row26397Orientation.signs box26397_11_gram23_right 0 0 2 4 (-139520220135409) false = box26397_11_gram41_left := by decide +kernel

private def box26397_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram23_right 0 0 2 4 (-139520220135409) true).map Grid.toRows)
private def box26397_11_gram41_right : Option (Grid 12) := box26397_11_gram41_rightRows.map Grid.ofRows
private theorem box26397_11_gram41_right_eq : splitChild? row26397Orientation.signs box26397_11_gram23_right 0 0 2 4 (-139520220135409) true = box26397_11_gram41_right := by decide +kernel

private def box26397_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram41_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_11_gram42_run0 : Option (Grid 12) := box26397_11_gram42_run0Rows.map Grid.ofRows
private theorem box26397_11_gram42_run0_eq : (box26397_11_gram41_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_11_gram42_run0 := by decide +kernel

private theorem box26397_11_gram42_run : box26397_11_gram41_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_11_gram42_run0 :=
  box26397_11_gram42_run0_eq

def box26397_11_gram42 : Tree 12 := .close 1 0x4120
private theorem box26397_11_gram42_checked : box26397_11_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram42_run (by decide +kernel)

private theorem box26397_11_gram43_run : box26397_11_gram41_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram41_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram41_right

private def box26397_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram41_right 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box26397_11_gram43_left : Option (Grid 12) := box26397_11_gram43_leftRows.map Grid.ofRows
private theorem box26397_11_gram43_left_eq : splitChild? row26397Orientation.signs box26397_11_gram41_right 0 0 4 7 (-48336613357175) false = box26397_11_gram43_left := by decide +kernel

private def box26397_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram41_right 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box26397_11_gram43_right : Option (Grid 12) := box26397_11_gram43_rightRows.map Grid.ofRows
private theorem box26397_11_gram43_right_eq : splitChild? row26397Orientation.signs box26397_11_gram41_right 0 0 4 7 (-48336613357175) true = box26397_11_gram43_right := by decide +kernel

private theorem box26397_11_gram44_run : box26397_11_gram43_left.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram43_left :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram43_left

private def box26397_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram43_left 0 0 2 4 (-122887341488158) false).map Grid.toRows)
private def box26397_11_gram44_left : Option (Grid 12) := box26397_11_gram44_leftRows.map Grid.ofRows
private theorem box26397_11_gram44_left_eq : splitChild? row26397Orientation.signs box26397_11_gram43_left 0 0 2 4 (-122887341488158) false = box26397_11_gram44_left := by decide +kernel

private def box26397_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram43_left 0 0 2 4 (-122887341488158) true).map Grid.toRows)
private def box26397_11_gram44_right : Option (Grid 12) := box26397_11_gram44_rightRows.map Grid.ofRows
private theorem box26397_11_gram44_right_eq : splitChild? row26397Orientation.signs box26397_11_gram43_left 0 0 2 4 (-122887341488158) true = box26397_11_gram44_right := by decide +kernel

private def box26397_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram44_left.bind (run row26397Orientation.signs 9 0xb9647364b476639496747642704232402140))).map Grid.toRows)
private def box26397_11_gram45_run0 : Option (Grid 12) := box26397_11_gram45_run0Rows.map Grid.ofRows
private theorem box26397_11_gram45_run0_eq : (box26397_11_gram44_left.bind (run row26397Orientation.signs 9 0xb9647364b476639496747642704232402140)) = box26397_11_gram45_run0 := by decide +kernel

private theorem box26397_11_gram45_run : box26397_11_gram44_left.bind (run row26397Orientation.signs 9 0xb9647364b476639496747642704232402140) = box26397_11_gram45_run0 :=
  box26397_11_gram45_run0_eq

private def box26397_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram45_run0 0 0 4 7 (-59756934833213) false).map Grid.toRows)
private def box26397_11_gram45_left : Option (Grid 12) := box26397_11_gram45_leftRows.map Grid.ofRows
private theorem box26397_11_gram45_left_eq : splitChild? row26397Orientation.signs box26397_11_gram45_run0 0 0 4 7 (-59756934833213) false = box26397_11_gram45_left := by decide +kernel

private def box26397_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram45_run0 0 0 4 7 (-59756934833213) true).map Grid.toRows)
private def box26397_11_gram45_right : Option (Grid 12) := box26397_11_gram45_rightRows.map Grid.ofRows
private theorem box26397_11_gram45_right_eq : splitChild? row26397Orientation.signs box26397_11_gram45_run0 0 0 4 7 (-59756934833213) true = box26397_11_gram45_right := by decide +kernel

private def box26397_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram45_left.bind (run row26397Orientation.signs 8 0xa7b3b340b0747364b043b47663949674))).map Grid.toRows)
private def box26397_11_gram46_run0 : Option (Grid 12) := box26397_11_gram46_run0Rows.map Grid.ofRows
private theorem box26397_11_gram46_run0_eq : (box26397_11_gram45_left.bind (run row26397Orientation.signs 8 0xa7b3b340b0747364b043b47663949674)) = box26397_11_gram46_run0 := by decide +kernel

private theorem box26397_11_gram46_run : box26397_11_gram45_left.bind (run row26397Orientation.signs 8 0xa7b3b340b0747364b043b47663949674) = box26397_11_gram46_run0 :=
  box26397_11_gram46_run0_eq

private def box26397_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram46_run0 0 0 2 4 (-131203780811784) false).map Grid.toRows)
private def box26397_11_gram46_left : Option (Grid 12) := box26397_11_gram46_leftRows.map Grid.ofRows
private theorem box26397_11_gram46_left_eq : splitChild? row26397Orientation.signs box26397_11_gram46_run0 0 0 2 4 (-131203780811784) false = box26397_11_gram46_left := by decide +kernel

private def box26397_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram46_run0 0 0 2 4 (-131203780811784) true).map Grid.toRows)
private def box26397_11_gram46_right : Option (Grid 12) := box26397_11_gram46_rightRows.map Grid.ofRows
private theorem box26397_11_gram46_right_eq : splitChild? row26397Orientation.signs box26397_11_gram46_run0 0 0 2 4 (-131203780811784) true = box26397_11_gram46_right := by decide +kernel

private def box26397_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram46_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_11_gram47_run0 : Option (Grid 12) := box26397_11_gram47_run0Rows.map Grid.ofRows
private theorem box26397_11_gram47_run0_eq : (box26397_11_gram46_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_11_gram47_run0 := by decide +kernel

private theorem box26397_11_gram47_run : box26397_11_gram46_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_11_gram47_run0 :=
  box26397_11_gram47_run0_eq

def box26397_11_gram47 : Tree 12 := .close 1 0x4120
private theorem box26397_11_gram47_checked : box26397_11_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram47_run (by decide +kernel)

private def box26397_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram46_right.bind (run row26397Orientation.signs 22 0xb041b1a5ba93a132b9a898b7ba97a297a1b5ba74b974b074a7b3a293a432b340b140a297b476927473647642))).map Grid.toRows)
private def box26397_11_gram48_run0 : Option (Grid 12) := box26397_11_gram48_run0Rows.map Grid.ofRows
private theorem box26397_11_gram48_run0_eq : (box26397_11_gram46_right.bind (run row26397Orientation.signs 22 0xb041b1a5ba93a132b9a898b7ba97a297a1b5ba74b974b074a7b3a293a432b340b140a297b476927473647642)) = box26397_11_gram48_run0 := by decide +kernel

private theorem box26397_11_gram48_run : box26397_11_gram46_right.bind (run row26397Orientation.signs 22 0xb041b1a5ba93a132b9a898b7ba97a297a1b5ba74b974b074a7b3a293a432b340b140a297b476927473647642) = box26397_11_gram48_run0 :=
  box26397_11_gram48_run0_eq

def box26397_11_gram48 : Tree 12 := .close 22 0xb041b1a5ba93a132b9a898b7ba97a297a1b5ba74b974b074a7b3a293a432b340b140a297b476927473647642
private theorem box26397_11_gram48_checked : box26397_11_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram48_run (by decide +kernel)

def box26397_11_gram46 : Tree 12 := .split 8 0xa7b3b340b0747364b043b47663949674 2 4 (-131203780811784) box26397_11_gram47 box26397_11_gram48
private theorem box26397_11_gram46_checked : box26397_11_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram46_run box26397_11_gram46_left_eq box26397_11_gram46_right_eq box26397_11_gram47_checked box26397_11_gram48_checked

private def box26397_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram45_right.bind (run row26397Orientation.signs 30 0x90b5b9a550b1ba51b041a1b5b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b0439072a132a297b476639496749274a79376427340))).map Grid.toRows)
private def box26397_11_gram49_run0 : Option (Grid 12) := box26397_11_gram49_run0Rows.map Grid.ofRows
private theorem box26397_11_gram49_run0_eq : (box26397_11_gram45_right.bind (run row26397Orientation.signs 30 0x90b5b9a550b1ba51b041a1b5b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b0439072a132a297b476639496749274a79376427340)) = box26397_11_gram49_run0 := by decide +kernel

private theorem box26397_11_gram49_run : box26397_11_gram45_right.bind (run row26397Orientation.signs 30 0x90b5b9a550b1ba51b041a1b5b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b0439072a132a297b476639496749274a79376427340) = box26397_11_gram49_run0 :=
  box26397_11_gram49_run0_eq

def box26397_11_gram49 : Tree 12 := .close 30 0x90b5b9a550b1ba51b041a1b5b1a5ba93a132ba97a297a7b3ba81b340b140b974b0747364a293b0439072a132a297b476639496749274a79376427340
private theorem box26397_11_gram49_checked : box26397_11_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram49_run (by decide +kernel)

def box26397_11_gram45 : Tree 12 := .split 9 0xb9647364b476639496747642704232402140 4 7 (-59756934833213) box26397_11_gram46 box26397_11_gram49
private theorem box26397_11_gram45_checked : box26397_11_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram45_run box26397_11_gram45_left_eq box26397_11_gram45_right_eq box26397_11_gram46_checked box26397_11_gram49_checked

private def box26397_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram44_right.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_11_gram50_run0 : Option (Grid 12) := box26397_11_gram50_run0Rows.map Grid.ofRows
private theorem box26397_11_gram50_run0_eq : (box26397_11_gram44_right.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_11_gram50_run0 := by decide +kernel

private theorem box26397_11_gram50_run : box26397_11_gram44_right.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_11_gram50_run0 :=
  box26397_11_gram50_run0_eq

private def box26397_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram50_run0 0 0 4 7 (-59756934833213) false).map Grid.toRows)
private def box26397_11_gram50_left : Option (Grid 12) := box26397_11_gram50_leftRows.map Grid.ofRows
private theorem box26397_11_gram50_left_eq : splitChild? row26397Orientation.signs box26397_11_gram50_run0 0 0 4 7 (-59756934833213) false = box26397_11_gram50_left := by decide +kernel

private def box26397_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram50_run0 0 0 4 7 (-59756934833213) true).map Grid.toRows)
private def box26397_11_gram50_right : Option (Grid 12) := box26397_11_gram50_rightRows.map Grid.ofRows
private theorem box26397_11_gram50_right_eq : splitChild? row26397Orientation.signs box26397_11_gram50_run0 0 0 4 7 (-59756934833213) true = box26397_11_gram50_right := by decide +kernel

private def box26397_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram50_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_11_gram51_run0 : Option (Grid 12) := box26397_11_gram51_run0Rows.map Grid.ofRows
private theorem box26397_11_gram51_run0_eq : (box26397_11_gram50_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_11_gram51_run0 := by decide +kernel

private theorem box26397_11_gram51_run : box26397_11_gram50_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_11_gram51_run0 :=
  box26397_11_gram51_run0_eq

private def box26397_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram51_run0 0 0 2 4 (-114570902164533) false).map Grid.toRows)
private def box26397_11_gram51_left : Option (Grid 12) := box26397_11_gram51_leftRows.map Grid.ofRows
private theorem box26397_11_gram51_left_eq : splitChild? row26397Orientation.signs box26397_11_gram51_run0 0 0 2 4 (-114570902164533) false = box26397_11_gram51_left := by decide +kernel

private def box26397_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram51_run0 0 0 2 4 (-114570902164533) true).map Grid.toRows)
private def box26397_11_gram51_right : Option (Grid 12) := box26397_11_gram51_rightRows.map Grid.ofRows
private theorem box26397_11_gram51_right_eq : splitChild? row26397Orientation.signs box26397_11_gram51_run0 0 0 2 4 (-114570902164533) true = box26397_11_gram51_right := by decide +kernel

private def box26397_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram51_left.bind (run row26397Orientation.signs 32 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93b9a8ba97a1b5ba74a432a1329140b9a8a297a7b3ba73b340b140913098b7b9749874b07490747364a293b043907284b7b4766394967492747642704232402140))).map Grid.toRows)
private def box26397_11_gram52_run0 : Option (Grid 12) := box26397_11_gram52_run0Rows.map Grid.ofRows
private theorem box26397_11_gram52_run0_eq : (box26397_11_gram51_left.bind (run row26397Orientation.signs 32 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93b9a8ba97a1b5ba74a432a1329140b9a8a297a7b3ba73b340b140913098b7b9749874b07490747364a293b043907284b7b4766394967492747642704232402140)) = box26397_11_gram52_run0 := by decide +kernel

private def box26397_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram52_run0.bind (run row26397Orientation.signs 14 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93))).map Grid.toRows)
private def box26397_11_gram52_run32 : Option (Grid 12) := box26397_11_gram52_run32Rows.map Grid.ofRows
private theorem box26397_11_gram52_run32_eq : (box26397_11_gram52_run0.bind (run row26397Orientation.signs 14 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93)) = box26397_11_gram52_run32 := by decide +kernel

private theorem box26397_11_gram52_run : box26397_11_gram51_left.bind (run row26397Orientation.signs 46 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93b9a8ba97a1b5ba74a432a1329140b9a8a297a7b3ba73b340b140913098b7b9749874b07490747364a293b043907284b7b4766394967492747642704232402140) = box26397_11_gram52_run32 :=
  run_from_eq row26397Orientation.signs 32 14 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93b9a8ba97a1b5ba74a432a1329140b9a8a297a7b3ba73b340b140913098b7b9749874b07490747364a293b043907284b7b4766394967492747642704232402140 box26397_11_gram52_run0_eq (box26397_11_gram52_run32_eq)

def box26397_11_gram52 : Tree 12 := .close 46 0x54b0541050b990b5b9a3ba9350b1b951b341b041a321a1b5b1a5ba93b9a8ba97a1b5ba74a432a1329140b9a8a297a7b3ba73b340b140913098b7b9749874b07490747364a293b043907284b7b4766394967492747642704232402140
private theorem box26397_11_gram52_checked : box26397_11_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram52_run (by decide +kernel)

private def box26397_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram51_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_11_gram53_run0 : Option (Grid 12) := box26397_11_gram53_run0Rows.map Grid.ofRows
private theorem box26397_11_gram53_run0_eq : (box26397_11_gram51_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_11_gram53_run0 := by decide +kernel

private theorem box26397_11_gram53_run : box26397_11_gram51_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_11_gram53_run0 :=
  box26397_11_gram53_run0_eq

def box26397_11_gram53 : Tree 12 := .close 3 0x907490727042
private theorem box26397_11_gram53_checked : box26397_11_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram53_run (by decide +kernel)

def box26397_11_gram51 : Tree 12 := .split 1 0x9274 2 4 (-114570902164533) box26397_11_gram52 box26397_11_gram53
private theorem box26397_11_gram51_checked : box26397_11_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram51_run box26397_11_gram51_left_eq box26397_11_gram51_right_eq box26397_11_gram52_checked box26397_11_gram53_checked

private def box26397_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram50_right.bind (run row26397Orientation.signs 8 0xa293804384b7b976b476967492747642))).map Grid.toRows)
private def box26397_11_gram54_run0 : Option (Grid 12) := box26397_11_gram54_run0Rows.map Grid.ofRows
private theorem box26397_11_gram54_run0_eq : (box26397_11_gram50_right.bind (run row26397Orientation.signs 8 0xa293804384b7b976b476967492747642)) = box26397_11_gram54_run0 := by decide +kernel

private theorem box26397_11_gram54_run : box26397_11_gram50_right.bind (run row26397Orientation.signs 8 0xa293804384b7b976b476967492747642) = box26397_11_gram54_run0 :=
  box26397_11_gram54_run0_eq

private def box26397_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram54_run0 0 0 2 4 (-114570902164533) false).map Grid.toRows)
private def box26397_11_gram54_left : Option (Grid 12) := box26397_11_gram54_leftRows.map Grid.ofRows
private theorem box26397_11_gram54_left_eq : splitChild? row26397Orientation.signs box26397_11_gram54_run0 0 0 2 4 (-114570902164533) false = box26397_11_gram54_left := by decide +kernel

private def box26397_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram54_run0 0 0 2 4 (-114570902164533) true).map Grid.toRows)
private def box26397_11_gram54_right : Option (Grid 12) := box26397_11_gram54_rightRows.map Grid.ofRows
private theorem box26397_11_gram54_right_eq : splitChild? row26397Orientation.signs box26397_11_gram54_run0 0 0 2 4 (-114570902164533) true = box26397_11_gram54_right := by decide +kernel

private def box26397_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram54_left.bind (run row26397Orientation.signs 32 0xb09595a350b1b041a321a1b5b1a5ba93a132ba97a2979074a7b3ba81b340b14070b4b974b0747364a293b0439072a132a297b476639492747642704232402140))).map Grid.toRows)
private def box26397_11_gram55_run0 : Option (Grid 12) := box26397_11_gram55_run0Rows.map Grid.ofRows
private theorem box26397_11_gram55_run0_eq : (box26397_11_gram54_left.bind (run row26397Orientation.signs 32 0xb09595a350b1b041a321a1b5b1a5ba93a132ba97a2979074a7b3ba81b340b14070b4b974b0747364a293b0439072a132a297b476639492747642704232402140)) = box26397_11_gram55_run0 := by decide +kernel

private theorem box26397_11_gram55_run : box26397_11_gram54_left.bind (run row26397Orientation.signs 32 0xb09595a350b1b041a321a1b5b1a5ba93a132ba97a2979074a7b3ba81b340b14070b4b974b0747364a293b0439072a132a297b476639492747642704232402140) = box26397_11_gram55_run0 :=
  box26397_11_gram55_run0_eq

def box26397_11_gram55 : Tree 12 := .close 32 0xb09595a350b1b041a321a1b5b1a5ba93a132ba97a2979074a7b3ba81b340b14070b4b974b0747364a293b0439072a132a297b476639492747642704232402140
private theorem box26397_11_gram55_checked : box26397_11_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram55_run (by decide +kernel)

private def box26397_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram54_right.bind (run row26397Orientation.signs 3 0x10b8b0747042))).map Grid.toRows)
private def box26397_11_gram56_run0 : Option (Grid 12) := box26397_11_gram56_run0Rows.map Grid.ofRows
private theorem box26397_11_gram56_run0_eq : (box26397_11_gram54_right.bind (run row26397Orientation.signs 3 0x10b8b0747042)) = box26397_11_gram56_run0 := by decide +kernel

private theorem box26397_11_gram56_run : box26397_11_gram54_right.bind (run row26397Orientation.signs 3 0x10b8b0747042) = box26397_11_gram56_run0 :=
  box26397_11_gram56_run0_eq

def box26397_11_gram56 : Tree 12 := .close 3 0x10b8b0747042
private theorem box26397_11_gram56_checked : box26397_11_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram56_run (by decide +kernel)

def box26397_11_gram54 : Tree 12 := .split 8 0xa293804384b7b976b476967492747642 2 4 (-114570902164533) box26397_11_gram55 box26397_11_gram56
private theorem box26397_11_gram54_checked : box26397_11_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram54_run box26397_11_gram54_left_eq box26397_11_gram54_right_eq box26397_11_gram55_checked box26397_11_gram56_checked

def box26397_11_gram50 : Tree 12 := .split 4 0xb964b47696747642 4 7 (-59756934833213) box26397_11_gram51 box26397_11_gram54
private theorem box26397_11_gram50_checked : box26397_11_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram50_run box26397_11_gram50_left_eq box26397_11_gram50_right_eq box26397_11_gram51_checked box26397_11_gram54_checked

def box26397_11_gram44 : Tree 12 := .split 0 0x0 2 4 (-122887341488158) box26397_11_gram45 box26397_11_gram50
private theorem box26397_11_gram44_checked : box26397_11_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram44_run box26397_11_gram44_left_eq box26397_11_gram44_right_eq box26397_11_gram45_checked box26397_11_gram50_checked

private theorem box26397_11_gram57_run : box26397_11_gram43_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram43_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram43_right

private def box26397_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram43_right 0 0 2 4 (-122887341488158) false).map Grid.toRows)
private def box26397_11_gram57_left : Option (Grid 12) := box26397_11_gram57_leftRows.map Grid.ofRows
private theorem box26397_11_gram57_left_eq : splitChild? row26397Orientation.signs box26397_11_gram43_right 0 0 2 4 (-122887341488158) false = box26397_11_gram57_left := by decide +kernel

private def box26397_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram43_right 0 0 2 4 (-122887341488158) true).map Grid.toRows)
private def box26397_11_gram57_right : Option (Grid 12) := box26397_11_gram57_rightRows.map Grid.ofRows
private theorem box26397_11_gram57_right_eq : splitChild? row26397Orientation.signs box26397_11_gram43_right 0 0 2 4 (-122887341488158) true = box26397_11_gram57_right := by decide +kernel

private def box26397_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram57_left.bind (run row26397Orientation.signs 14 0xa132a297a793a293b0437340b4769274736476427042632132402140))).map Grid.toRows)
private def box26397_11_gram58_run0 : Option (Grid 12) := box26397_11_gram58_run0Rows.map Grid.ofRows
private theorem box26397_11_gram58_run0_eq : (box26397_11_gram57_left.bind (run row26397Orientation.signs 14 0xa132a297a793a293b0437340b4769274736476427042632132402140)) = box26397_11_gram58_run0 := by decide +kernel

private theorem box26397_11_gram58_run : box26397_11_gram57_left.bind (run row26397Orientation.signs 14 0xa132a297a793a293b0437340b4769274736476427042632132402140) = box26397_11_gram58_run0 :=
  box26397_11_gram58_run0_eq

private def box26397_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram58_run0 0 0 4 7 (-36916291881137) false).map Grid.toRows)
private def box26397_11_gram58_left : Option (Grid 12) := box26397_11_gram58_leftRows.map Grid.ofRows
private theorem box26397_11_gram58_left_eq : splitChild? row26397Orientation.signs box26397_11_gram58_run0 0 0 4 7 (-36916291881137) false = box26397_11_gram58_left := by decide +kernel

private def box26397_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram58_run0 0 0 4 7 (-36916291881137) true).map Grid.toRows)
private def box26397_11_gram58_right : Option (Grid 12) := box26397_11_gram58_rightRows.map Grid.ofRows
private theorem box26397_11_gram58_right_eq : splitChild? row26397Orientation.signs box26397_11_gram58_run0 0 0 4 7 (-36916291881137) true = box26397_11_gram58_right := by decide +kernel

private def box26397_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram58_left.bind (run row26397Orientation.signs 30 0xa182813282a132a1a231a297a1b5ba93a761b340a6b8b976a1b5b974b1746174b074b964ba8186718271b14071407130b47696749274b07473647642))).map Grid.toRows)
private def box26397_11_gram59_run0 : Option (Grid 12) := box26397_11_gram59_run0Rows.map Grid.ofRows
private theorem box26397_11_gram59_run0_eq : (box26397_11_gram58_left.bind (run row26397Orientation.signs 30 0xa182813282a132a1a231a297a1b5ba93a761b340a6b8b976a1b5b974b1746174b074b964ba8186718271b14071407130b47696749274b07473647642)) = box26397_11_gram59_run0 := by decide +kernel

private theorem box26397_11_gram59_run : box26397_11_gram58_left.bind (run row26397Orientation.signs 30 0xa182813282a132a1a231a297a1b5ba93a761b340a6b8b976a1b5b974b1746174b074b964ba8186718271b14071407130b47696749274b07473647642) = box26397_11_gram59_run0 :=
  box26397_11_gram59_run0_eq

def box26397_11_gram59 : Tree 12 := .close 30 0xa182813282a132a1a231a297a1b5ba93a761b340a6b8b976a1b5b974b1746174b074b964ba8186718271b14071407130b47696749274b07473647642
private theorem box26397_11_gram59_checked : box26397_11_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram59_run (by decide +kernel)

private def box26397_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram58_right.bind (run row26397Orientation.signs 27 0xa6b1ba71a671a761ba51a6b8a1b5b1a5a132ba818671a297b1746174a793a293a132734071407130a297b4769274a793764270427340))).map Grid.toRows)
private def box26397_11_gram60_run0 : Option (Grid 12) := box26397_11_gram60_run0Rows.map Grid.ofRows
private theorem box26397_11_gram60_run0_eq : (box26397_11_gram58_right.bind (run row26397Orientation.signs 27 0xa6b1ba71a671a761ba51a6b8a1b5b1a5a132ba818671a297b1746174a793a293a132734071407130a297b4769274a793764270427340)) = box26397_11_gram60_run0 := by decide +kernel

private theorem box26397_11_gram60_run : box26397_11_gram58_right.bind (run row26397Orientation.signs 27 0xa6b1ba71a671a761ba51a6b8a1b5b1a5a132ba818671a297b1746174a793a293a132734071407130a297b4769274a793764270427340) = box26397_11_gram60_run0 :=
  box26397_11_gram60_run0_eq

def box26397_11_gram60 : Tree 12 := .close 27 0xa6b1ba71a671a761ba51a6b8a1b5b1a5a132ba818671a297b1746174a793a293a132734071407130a297b4769274a793764270427340
private theorem box26397_11_gram60_checked : box26397_11_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram60_run (by decide +kernel)

def box26397_11_gram58 : Tree 12 := .split 14 0xa132a297a793a293b0437340b4769274736476427042632132402140 4 7 (-36916291881137) box26397_11_gram59 box26397_11_gram60
private theorem box26397_11_gram58_checked : box26397_11_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram58_run box26397_11_gram58_left_eq box26397_11_gram58_right_eq box26397_11_gram59_checked box26397_11_gram60_checked

private def box26397_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram57_right.bind (run row26397Orientation.signs 9 0x75a9a79373b4b340b074b043b47692747642))).map Grid.toRows)
private def box26397_11_gram61_run0 : Option (Grid 12) := box26397_11_gram61_run0Rows.map Grid.ofRows
private theorem box26397_11_gram61_run0_eq : (box26397_11_gram57_right.bind (run row26397Orientation.signs 9 0x75a9a79373b4b340b074b043b47692747642)) = box26397_11_gram61_run0 := by decide +kernel

private theorem box26397_11_gram61_run : box26397_11_gram57_right.bind (run row26397Orientation.signs 9 0x75a9a79373b4b340b074b043b47692747642) = box26397_11_gram61_run0 :=
  box26397_11_gram61_run0_eq

private def box26397_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram61_run0 0 0 4 7 (-36916291881137) false).map Grid.toRows)
private def box26397_11_gram61_left : Option (Grid 12) := box26397_11_gram61_leftRows.map Grid.ofRows
private theorem box26397_11_gram61_left_eq : splitChild? row26397Orientation.signs box26397_11_gram61_run0 0 0 4 7 (-36916291881137) false = box26397_11_gram61_left := by decide +kernel

private def box26397_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram61_run0 0 0 4 7 (-36916291881137) true).map Grid.toRows)
private def box26397_11_gram61_right : Option (Grid 12) := box26397_11_gram61_rightRows.map Grid.ofRows
private theorem box26397_11_gram61_right_eq : splitChild? row26397Orientation.signs box26397_11_gram61_run0 0 0 4 7 (-36916291881137) true = box26397_11_gram61_right := by decide +kernel

private def box26397_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram61_left.bind (run row26397Orientation.signs 11 0xb16565b1b974b0438043b14084b7b476b16592747642))).map Grid.toRows)
private def box26397_11_gram62_run0 : Option (Grid 12) := box26397_11_gram62_run0Rows.map Grid.ofRows
private theorem box26397_11_gram62_run0_eq : (box26397_11_gram61_left.bind (run row26397Orientation.signs 11 0xb16565b1b974b0438043b14084b7b476b16592747642)) = box26397_11_gram62_run0 := by decide +kernel

private theorem box26397_11_gram62_run : box26397_11_gram61_left.bind (run row26397Orientation.signs 11 0xb16565b1b974b0438043b14084b7b476b16592747642) = box26397_11_gram62_run0 :=
  box26397_11_gram62_run0_eq

private def box26397_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram62_run0 0 0 2 4 (-114570902164533) false).map Grid.toRows)
private def box26397_11_gram62_left : Option (Grid 12) := box26397_11_gram62_leftRows.map Grid.ofRows
private theorem box26397_11_gram62_left_eq : splitChild? row26397Orientation.signs box26397_11_gram62_run0 0 0 2 4 (-114570902164533) false = box26397_11_gram62_left := by decide +kernel

private def box26397_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram62_run0 0 0 2 4 (-114570902164533) true).map Grid.toRows)
private def box26397_11_gram62_right : Option (Grid 12) := box26397_11_gram62_rightRows.map Grid.ofRows
private theorem box26397_11_gram62_right_eq : splitChild? row26397Orientation.signs box26397_11_gram62_run0 0 0 2 4 (-114570902164533) true = box26397_11_gram62_right := by decide +kernel

private def box26397_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram62_left.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b07490745093907276427042))).map Grid.toRows)
private def box26397_11_gram63_run0 : Option (Grid 12) := box26397_11_gram63_run0Rows.map Grid.ofRows
private theorem box26397_11_gram63_run0_eq : (box26397_11_gram62_left.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b07490745093907276427042)) = box26397_11_gram63_run0 := by decide +kernel

private theorem box26397_11_gram63_run : box26397_11_gram62_left.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b07490745093907276427042) = box26397_11_gram63_run0 :=
  box26397_11_gram63_run0_eq

def box26397_11_gram63 : Tree 12 := .close 14 0xb951954154b0b940b14091409130b476b07490745093907276427042
private theorem box26397_11_gram63_checked : box26397_11_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram63_run (by decide +kernel)

private def box26397_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram62_right.bind (run row26397Orientation.signs 3 0x10b8b0747042))).map Grid.toRows)
private def box26397_11_gram64_run0 : Option (Grid 12) := box26397_11_gram64_run0Rows.map Grid.ofRows
private theorem box26397_11_gram64_run0_eq : (box26397_11_gram62_right.bind (run row26397Orientation.signs 3 0x10b8b0747042)) = box26397_11_gram64_run0 := by decide +kernel

private theorem box26397_11_gram64_run : box26397_11_gram62_right.bind (run row26397Orientation.signs 3 0x10b8b0747042) = box26397_11_gram64_run0 :=
  box26397_11_gram64_run0_eq

def box26397_11_gram64 : Tree 12 := .close 3 0x10b8b0747042
private theorem box26397_11_gram64_checked : box26397_11_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram64_run (by decide +kernel)

def box26397_11_gram62 : Tree 12 := .split 11 0xb16565b1b974b0438043b14084b7b476b16592747642 2 4 (-114570902164533) box26397_11_gram63 box26397_11_gram64
private theorem box26397_11_gram62_checked : box26397_11_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram62_run box26397_11_gram62_left_eq box26397_11_gram62_right_eq box26397_11_gram63_checked box26397_11_gram64_checked

private def box26397_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram61_right.bind (run row26397Orientation.signs 21 0x61b56594b17495b354b354717531b940b340734071407120b4765476b9749674b0749072764271427042))).map Grid.toRows)
private def box26397_11_gram65_run0 : Option (Grid 12) := box26397_11_gram65_run0Rows.map Grid.ofRows
private theorem box26397_11_gram65_run0_eq : (box26397_11_gram61_right.bind (run row26397Orientation.signs 21 0x61b56594b17495b354b354717531b940b340734071407120b4765476b9749674b0749072764271427042)) = box26397_11_gram65_run0 := by decide +kernel

private theorem box26397_11_gram65_run : box26397_11_gram61_right.bind (run row26397Orientation.signs 21 0x61b56594b17495b354b354717531b940b340734071407120b4765476b9749674b0749072764271427042) = box26397_11_gram65_run0 :=
  box26397_11_gram65_run0_eq

def box26397_11_gram65 : Tree 12 := .close 21 0x61b56594b17495b354b354717531b940b340734071407120b4765476b9749674b0749072764271427042
private theorem box26397_11_gram65_checked : box26397_11_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram65_run (by decide +kernel)

def box26397_11_gram61 : Tree 12 := .split 9 0x75a9a79373b4b340b074b043b47692747642 4 7 (-36916291881137) box26397_11_gram62 box26397_11_gram65
private theorem box26397_11_gram61_checked : box26397_11_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram61_run box26397_11_gram61_left_eq box26397_11_gram61_right_eq box26397_11_gram62_checked box26397_11_gram65_checked

def box26397_11_gram57 : Tree 12 := .split 0 0x0 2 4 (-122887341488158) box26397_11_gram58 box26397_11_gram61
private theorem box26397_11_gram57_checked : box26397_11_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram57_run box26397_11_gram57_left_eq box26397_11_gram57_right_eq box26397_11_gram58_checked box26397_11_gram61_checked

def box26397_11_gram43 : Tree 12 := .split 0 0x0 4 7 (-48336613357175) box26397_11_gram44 box26397_11_gram57
private theorem box26397_11_gram43_checked : box26397_11_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram43_run box26397_11_gram43_left_eq box26397_11_gram43_right_eq box26397_11_gram44_checked box26397_11_gram57_checked

def box26397_11_gram41 : Tree 12 := .split 0 0x0 2 4 (-139520220135409) box26397_11_gram42 box26397_11_gram43
theorem box26397_11_gram41_checked : box26397_11_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram41_run box26397_11_gram41_left_eq box26397_11_gram41_right_eq box26397_11_gram42_checked box26397_11_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
