module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_15_gram91_run : box26397_15_gram63_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram63_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram63_right

private def box26397_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram63_right 0 0 2 4 (-120012369432295) false).map Grid.toRows)
private def box26397_15_gram91_left : Option (Grid 12) := box26397_15_gram91_leftRows.map Grid.ofRows
private theorem box26397_15_gram91_left_eq : splitChild? row26397Orientation.signs box26397_15_gram63_right 0 0 2 4 (-120012369432295) false = box26397_15_gram91_left := by decide +kernel

private def box26397_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram63_right 0 0 2 4 (-120012369432295) true).map Grid.toRows)
private def box26397_15_gram91_right : Option (Grid 12) := box26397_15_gram91_rightRows.map Grid.ofRows
private theorem box26397_15_gram91_right_eq : splitChild? row26397Orientation.signs box26397_15_gram63_right 0 0 2 4 (-120012369432295) true = box26397_15_gram91_right := by decide +kernel

private def box26397_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram91_left.bind (run row26397Orientation.signs 14 0xa1327130a297a793a293734092747364764270426042632132402140))).map Grid.toRows)
private def box26397_15_gram92_run0 : Option (Grid 12) := box26397_15_gram92_run0Rows.map Grid.ofRows
private theorem box26397_15_gram92_run0_eq : (box26397_15_gram91_left.bind (run row26397Orientation.signs 14 0xa1327130a297a793a293734092747364764270426042632132402140)) = box26397_15_gram92_run0 := by decide +kernel

private theorem box26397_15_gram92_run : box26397_15_gram91_left.bind (run row26397Orientation.signs 14 0xa1327130a297a793a293734092747364764270426042632132402140) = box26397_15_gram92_run0 :=
  box26397_15_gram92_run0_eq

private def box26397_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram92_run0 0 0 4 7 (-41115277309592) false).map Grid.toRows)
private def box26397_15_gram92_left : Option (Grid 12) := box26397_15_gram92_leftRows.map Grid.ofRows
private theorem box26397_15_gram92_left_eq : splitChild? row26397Orientation.signs box26397_15_gram92_run0 0 0 4 7 (-41115277309592) false = box26397_15_gram92_left := by decide +kernel

private def box26397_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram92_run0 0 0 4 7 (-41115277309592) true).map Grid.toRows)
private def box26397_15_gram92_right : Option (Grid 12) := box26397_15_gram92_rightRows.map Grid.ofRows
private theorem box26397_15_gram92_right_eq : splitChild? row26397Orientation.signs box26397_15_gram92_run0 0 0 4 7 (-41115277309592) true = box26397_15_gram92_right := by decide +kernel

private def box26397_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram92_left.bind (run row26397Orientation.signs 32 0xa132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a1328671b1746174b964a29371407130a297b4769674927473647642))).map Grid.toRows)
private def box26397_15_gram93_run0 : Option (Grid 12) := box26397_15_gram93_run0Rows.map Grid.ofRows
private theorem box26397_15_gram93_run0_eq : (box26397_15_gram92_left.bind (run row26397Orientation.signs 32 0xa132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a1328671b1746174b964a29371407130a297b4769674927473647642)) = box26397_15_gram93_run0 := by decide +kernel

private theorem box26397_15_gram93_run : box26397_15_gram92_left.bind (run row26397Orientation.signs 32 0xa132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a1328671b1746174b964a29371407130a297b4769674927473647642) = box26397_15_gram93_run0 :=
  box26397_15_gram93_run0_eq

private def box26397_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram93_run0 0 0 2 4 (-127561983268375) false).map Grid.toRows)
private def box26397_15_gram93_left : Option (Grid 12) := box26397_15_gram93_leftRows.map Grid.ofRows
private theorem box26397_15_gram93_left_eq : splitChild? row26397Orientation.signs box26397_15_gram93_run0 0 0 2 4 (-127561983268375) false = box26397_15_gram93_left := by decide +kernel

private def box26397_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram93_run0 0 0 2 4 (-127561983268375) true).map Grid.toRows)
private def box26397_15_gram93_right : Option (Grid 12) := box26397_15_gram93_rightRows.map Grid.ofRows
private theorem box26397_15_gram93_right_eq : splitChild? row26397Orientation.signs box26397_15_gram93_run0 0 0 2 4 (-127561983268375) true = box26397_15_gram93_right := by decide +kernel

private def box26397_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram93_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram94_run0 : Option (Grid 12) := box26397_15_gram94_run0Rows.map Grid.ofRows
private theorem box26397_15_gram94_run0_eq : (box26397_15_gram93_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram94_run0 := by decide +kernel

private theorem box26397_15_gram94_run : box26397_15_gram93_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram94_run0 :=
  box26397_15_gram94_run0_eq

def box26397_15_gram94 : Tree 12 := .close 1 0x4120
private theorem box26397_15_gram94_checked : box26397_15_gram94.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram94_run (by decide +kernel)

private def box26397_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram93_right.bind (run row26397Orientation.signs 32 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5b974b274b174a293a132ba8186718271a7617140a6b8a297b976b476b176a1b5967492746174764271427042a132ba8132402140))).map Grid.toRows)
private def box26397_15_gram95_run0 : Option (Grid 12) := box26397_15_gram95_run0Rows.map Grid.ofRows
private theorem box26397_15_gram95_run0_eq : (box26397_15_gram93_right.bind (run row26397Orientation.signs 32 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5b974b274b174a293a132ba8186718271a7617140a6b8a297b976b476b176a1b5967492746174764271427042a132ba8132402140)) = box26397_15_gram95_run0 := by decide +kernel

private def box26397_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram95_run0.bind (run row26397Orientation.signs 25 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761))).map Grid.toRows)
private def box26397_15_gram95_run32 : Option (Grid 12) := box26397_15_gram95_run32Rows.map Grid.ofRows
private theorem box26397_15_gram95_run32_eq : (box26397_15_gram95_run0.bind (run row26397Orientation.signs 25 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761)) = box26397_15_gram95_run32 := by decide +kernel

private theorem box26397_15_gram95_run : box26397_15_gram93_right.bind (run row26397Orientation.signs 57 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5b974b274b174a293a132ba8186718271a7617140a6b8a297b976b476b176a1b5967492746174764271427042a132ba8132402140) = box26397_15_gram95_run32 :=
  run_from_eq row26397Orientation.signs 32 25 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5b974b274b174a293a132ba8186718271a7617140a6b8a297b976b476b176a1b5967492746174764271427042a132ba8132402140 box26397_15_gram95_run0_eq (box26397_15_gram95_run32_eq)

def box26397_15_gram95 : Tree 12 := .close 57 0x712071a821a8a297a1b671b6a1b5b1a5ba42a432a132a6b1a2b1a671a761b261ba51a321a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5b974b274b174a293a132ba8186718271a7617140a6b8a297b976b476b176a1b5967492746174764271427042a132ba8132402140
private theorem box26397_15_gram95_checked : box26397_15_gram95.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram95_run (by decide +kernel)

def box26397_15_gram93 : Tree 12 := .split 32 0xa132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a132a297a761a6b8a1b5ba81a1328671b1746174b964a29371407130a297b4769674927473647642 2 4 (-127561983268375) box26397_15_gram94 box26397_15_gram95
private theorem box26397_15_gram93_checked : box26397_15_gram93.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram93_run box26397_15_gram93_left_eq box26397_15_gram93_right_eq box26397_15_gram94_checked box26397_15_gram95_checked

private def box26397_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram92_right.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271a761a6b8a297a1b5b1746174b074a793a293b043a6829072a1328132ba818671827173407140a297b4765476b176927461746074a79376427142704273407140))).map Grid.toRows)
private def box26397_15_gram96_run0 : Option (Grid 12) := box26397_15_gram96_run0Rows.map Grid.ofRows
private theorem box26397_15_gram96_run0_eq : (box26397_15_gram92_right.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271a761a6b8a297a1b5b1746174b074a793a293b043a6829072a1328132ba818671827173407140a297b4765476b176927461746074a79376427142704273407140)) = box26397_15_gram96_run0 := by decide +kernel

private def box26397_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram96_run0.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271))).map Grid.toRows)
private def box26397_15_gram96_run32 : Option (Grid 12) := box26397_15_gram96_run32Rows.map Grid.ofRows
private theorem box26397_15_gram96_run32_eq : (box26397_15_gram96_run0.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271)) = box26397_15_gram96_run32 := by decide +kernel

private def box26397_15_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram96_run32.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132))).map Grid.toRows)
private def box26397_15_gram96_run64 : Option (Grid 12) := box26397_15_gram96_run64Rows.map Grid.ofRows
private theorem box26397_15_gram96_run64_eq : (box26397_15_gram96_run32.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132)) = box26397_15_gram96_run64 := by decide +kernel

private def box26397_15_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram96_run64.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51))).map Grid.toRows)
private def box26397_15_gram96_run96 : Option (Grid 12) := box26397_15_gram96_run96Rows.map Grid.ofRows
private theorem box26397_15_gram96_run96_eq : (box26397_15_gram96_run64.bind (run row26397Orientation.signs 32 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51)) = box26397_15_gram96_run96 := by decide +kernel

private def box26397_15_gram96_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram96_run96.bind (run row26397Orientation.signs 18 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b5))).map Grid.toRows)
private def box26397_15_gram96_run128 : Option (Grid 12) := box26397_15_gram96_run128Rows.map Grid.ofRows
private theorem box26397_15_gram96_run128_eq : (box26397_15_gram96_run96.bind (run row26397Orientation.signs 18 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b5)) = box26397_15_gram96_run128 := by decide +kernel

private theorem box26397_15_gram96_run : box26397_15_gram92_right.bind (run row26397Orientation.signs 146 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271a761a6b8a297a1b5b1746174b074a793a293b043a6829072a1328132ba818671827173407140a297b4765476b176927461746074a79376427142704273407140) = box26397_15_gram96_run128 :=
  run_from_eq row26397Orientation.signs 32 114 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271a761a6b8a297a1b5b1746174b074a793a293b043a6829072a1328132ba818671827173407140a297b4765476b176927461746074a79376427142704273407140 box26397_15_gram96_run0_eq (run_from_eq row26397Orientation.signs 32 82 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271 box26397_15_gram96_run32_eq (run_from_eq row26397Orientation.signs 32 50 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132 box26397_15_gram96_run64_eq (run_from_eq row26397Orientation.signs 32 18 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51 box26397_15_gram96_run96_eq (box26397_15_gram96_run128_eq))))

def box26397_15_gram96 : Tree 12 := .close 146 0x60a5a0746052a671a7615261a651a451504165215021a49065b754b775a6b476a076a1b521b5b17452a3a132ba61a7617561b2615261a651a0515041a621652153215021a4b8b7a865b784b754b7a297b476a1b5b1a5b174a132ba81a76175615261ba51a6b8b7a865b7a297a1b5b1a552a3a132ba81a7617561ba51756075a9a6b8a297a1b5b1a5a13265b150b1ba81a761a061ba515021a6b8a297a1b5b1a552a3a132ba818671a761ba51a621a6b8a297a1b5b1a5a1328132ba818271a761ba51a6b8a297a1b5b1a5a132ba818671a761a6b8a297a1b5a1328132ba81867184718271a761a6b8a297a1b5b1746174b074a793a293b043a6829072a1328132ba818671827173407140a297b4765476b176927461746074a79376427142704273407140
private theorem box26397_15_gram96_checked : box26397_15_gram96.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram96_run (by decide +kernel)

def box26397_15_gram92 : Tree 12 := .split 14 0xa1327130a297a793a293734092747364764270426042632132402140 4 7 (-41115277309592) box26397_15_gram93 box26397_15_gram96
private theorem box26397_15_gram92_checked : box26397_15_gram92.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram92_run box26397_15_gram92_left_eq box26397_15_gram92_right_eq box26397_15_gram93_checked box26397_15_gram96_checked

private def box26397_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram91_right.bind (run row26397Orientation.signs 2 0xb4767642))).map Grid.toRows)
private def box26397_15_gram97_run0 : Option (Grid 12) := box26397_15_gram97_run0Rows.map Grid.ofRows
private theorem box26397_15_gram97_run0_eq : (box26397_15_gram91_right.bind (run row26397Orientation.signs 2 0xb4767642)) = box26397_15_gram97_run0 := by decide +kernel

private theorem box26397_15_gram97_run : box26397_15_gram91_right.bind (run row26397Orientation.signs 2 0xb4767642) = box26397_15_gram97_run0 :=
  box26397_15_gram97_run0_eq

private def box26397_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram97_run0 0 0 4 7 (-41115277309592) false).map Grid.toRows)
private def box26397_15_gram97_left : Option (Grid 12) := box26397_15_gram97_leftRows.map Grid.ofRows
private theorem box26397_15_gram97_left_eq : splitChild? row26397Orientation.signs box26397_15_gram97_run0 0 0 4 7 (-41115277309592) false = box26397_15_gram97_left := by decide +kernel

private def box26397_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram97_run0 0 0 4 7 (-41115277309592) true).map Grid.toRows)
private def box26397_15_gram97_right : Option (Grid 12) := box26397_15_gram97_rightRows.map Grid.ofRows
private theorem box26397_15_gram97_right_eq : splitChild? row26397Orientation.signs box26397_15_gram97_run0 0 0 4 7 (-41115277309592) true = box26397_15_gram97_right := by decide +kernel

private def box26397_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram97_left.bind (run row26397Orientation.signs 7 0xb043b962b4769674b27492747642))).map Grid.toRows)
private def box26397_15_gram98_run0 : Option (Grid 12) := box26397_15_gram98_run0Rows.map Grid.ofRows
private theorem box26397_15_gram98_run0_eq : (box26397_15_gram97_left.bind (run row26397Orientation.signs 7 0xb043b962b4769674b27492747642)) = box26397_15_gram98_run0 := by decide +kernel

private theorem box26397_15_gram98_run : box26397_15_gram97_left.bind (run row26397Orientation.signs 7 0xb043b962b4769674b27492747642) = box26397_15_gram98_run0 :=
  box26397_15_gram98_run0_eq

private def box26397_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram98_run0 0 0 2 4 (-112462755596215) false).map Grid.toRows)
private def box26397_15_gram98_left : Option (Grid 12) := box26397_15_gram98_leftRows.map Grid.ofRows
private theorem box26397_15_gram98_left_eq : splitChild? row26397Orientation.signs box26397_15_gram98_run0 0 0 2 4 (-112462755596215) false = box26397_15_gram98_left := by decide +kernel

private def box26397_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram98_run0 0 0 2 4 (-112462755596215) true).map Grid.toRows)
private def box26397_15_gram98_right : Option (Grid 12) := box26397_15_gram98_rightRows.map Grid.ofRows
private theorem box26397_15_gram98_right_eq : splitChild? row26397Orientation.signs box26397_15_gram98_run0 0 0 2 4 (-112462755596215) true = box26397_15_gram98_right := by decide +kernel

private def box26397_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram98_left.bind (run row26397Orientation.signs 14 0xa793ba8173646340b976b476639496745293b9427642604232402140))).map Grid.toRows)
private def box26397_15_gram99_run0 : Option (Grid 12) := box26397_15_gram99_run0Rows.map Grid.ofRows
private theorem box26397_15_gram99_run0_eq : (box26397_15_gram98_left.bind (run row26397Orientation.signs 14 0xa793ba8173646340b976b476639496745293b9427642604232402140)) = box26397_15_gram99_run0 := by decide +kernel

private theorem box26397_15_gram99_run : box26397_15_gram98_left.bind (run row26397Orientation.signs 14 0xa793ba8173646340b976b476639496745293b9427642604232402140) = box26397_15_gram99_run0 :=
  box26397_15_gram99_run0_eq

private def box26397_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram99_run0 0 0 4 7 (-46734729987587) false).map Grid.toRows)
private def box26397_15_gram99_left : Option (Grid 12) := box26397_15_gram99_leftRows.map Grid.ofRows
private theorem box26397_15_gram99_left_eq : splitChild? row26397Orientation.signs box26397_15_gram99_run0 0 0 4 7 (-46734729987587) false = box26397_15_gram99_left := by decide +kernel

private def box26397_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram99_run0 0 0 4 7 (-46734729987587) true).map Grid.toRows)
private def box26397_15_gram99_right : Option (Grid 12) := box26397_15_gram99_rightRows.map Grid.ofRows
private theorem box26397_15_gram99_right_eq : splitChild? row26397Orientation.signs box26397_15_gram99_run0 0 0 4 7 (-46734729987587) true = box26397_15_gram99_right := by decide +kernel

private def box26397_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram99_left.bind (run row26397Orientation.signs 20 0xb1a552a3a132a297a7937364ba93b34063b4b974a293b0436340ba97b476b9749274b07460747642))).map Grid.toRows)
private def box26397_15_gram100_run0 : Option (Grid 12) := box26397_15_gram100_run0Rows.map Grid.ofRows
private theorem box26397_15_gram100_run0_eq : (box26397_15_gram99_left.bind (run row26397Orientation.signs 20 0xb1a552a3a132a297a7937364ba93b34063b4b974a293b0436340ba97b476b9749274b07460747642)) = box26397_15_gram100_run0 := by decide +kernel

private theorem box26397_15_gram100_run : box26397_15_gram99_left.bind (run row26397Orientation.signs 20 0xb1a552a3a132a297a7937364ba93b34063b4b974a293b0436340ba97b476b9749274b07460747642) = box26397_15_gram100_run0 :=
  box26397_15_gram100_run0_eq

private def box26397_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram100_run0 0 0 2 4 (-116237562514255) false).map Grid.toRows)
private def box26397_15_gram100_left : Option (Grid 12) := box26397_15_gram100_leftRows.map Grid.ofRows
private theorem box26397_15_gram100_left_eq : splitChild? row26397Orientation.signs box26397_15_gram100_run0 0 0 2 4 (-116237562514255) false = box26397_15_gram100_left := by decide +kernel

private def box26397_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram100_run0 0 0 2 4 (-116237562514255) true).map Grid.toRows)
private def box26397_15_gram100_right : Option (Grid 12) := box26397_15_gram100_rightRows.map Grid.ofRows
private theorem box26397_15_gram100_right_eq : splitChild? row26397Orientation.signs box26397_15_gram100_run0 0 0 2 4 (-116237562514255) true = box26397_15_gram100_right := by decide +kernel

private def box26397_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram100_left.bind (run row26397Orientation.signs 24 0xb7a1ba71b761ba517140a1b5b1a571b470b4b1746174ba93b041b340b14071407130b476b1a576427042a13232402140))).map Grid.toRows)
private def box26397_15_gram101_run0 : Option (Grid 12) := box26397_15_gram101_run0Rows.map Grid.ofRows
private theorem box26397_15_gram101_run0_eq : (box26397_15_gram100_left.bind (run row26397Orientation.signs 24 0xb7a1ba71b761ba517140a1b5b1a571b470b4b1746174ba93b041b340b14071407130b476b1a576427042a13232402140)) = box26397_15_gram101_run0 := by decide +kernel

private theorem box26397_15_gram101_run : box26397_15_gram100_left.bind (run row26397Orientation.signs 24 0xb7a1ba71b761ba517140a1b5b1a571b470b4b1746174ba93b041b340b14071407130b476b1a576427042a13232402140) = box26397_15_gram101_run0 :=
  box26397_15_gram101_run0_eq

def box26397_15_gram101 : Tree 12 := .close 24 0xb7a1ba71b761ba517140a1b5b1a571b470b4b1746174ba93b041b340b14071407130b476b1a576427042a13232402140
private theorem box26397_15_gram101_checked : box26397_15_gram101.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram101_run (by decide +kernel)

private def box26397_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram100_right.bind (run row26397Orientation.signs 15 0xb52152b021b0b240b14050b9b476b276b274b07490745093907276427042))).map Grid.toRows)
private def box26397_15_gram102_run0 : Option (Grid 12) := box26397_15_gram102_run0Rows.map Grid.ofRows
private theorem box26397_15_gram102_run0_eq : (box26397_15_gram100_right.bind (run row26397Orientation.signs 15 0xb52152b021b0b240b14050b9b476b276b274b07490745093907276427042)) = box26397_15_gram102_run0 := by decide +kernel

private theorem box26397_15_gram102_run : box26397_15_gram100_right.bind (run row26397Orientation.signs 15 0xb52152b021b0b240b14050b9b476b276b274b07490745093907276427042) = box26397_15_gram102_run0 :=
  box26397_15_gram102_run0_eq

def box26397_15_gram102 : Tree 12 := .close 15 0xb52152b021b0b240b14050b9b476b276b274b07490745093907276427042
private theorem box26397_15_gram102_checked : box26397_15_gram102.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram102_run (by decide +kernel)

def box26397_15_gram100 : Tree 12 := .split 20 0xb1a552a3a132a297a7937364ba93b34063b4b974a293b0436340ba97b476b9749274b07460747642 2 4 (-116237562514255) box26397_15_gram101 box26397_15_gram102
private theorem box26397_15_gram100_checked : box26397_15_gram100.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram100_run box26397_15_gram100_left_eq box26397_15_gram100_right_eq box26397_15_gram101_checked box26397_15_gram102_checked

private def box26397_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram99_right.bind (run row26397Orientation.signs 20 0xb1a5a132a297a7937364ba9363b4b974a293b043b3406340ba97b476b9749274b074607476427042))).map Grid.toRows)
private def box26397_15_gram103_run0 : Option (Grid 12) := box26397_15_gram103_run0Rows.map Grid.ofRows
private theorem box26397_15_gram103_run0_eq : (box26397_15_gram99_right.bind (run row26397Orientation.signs 20 0xb1a5a132a297a7937364ba9363b4b974a293b043b3406340ba97b476b9749274b074607476427042)) = box26397_15_gram103_run0 := by decide +kernel

private theorem box26397_15_gram103_run : box26397_15_gram99_right.bind (run row26397Orientation.signs 20 0xb1a5a132a297a7937364ba9363b4b974a293b043b3406340ba97b476b9749274b074607476427042) = box26397_15_gram103_run0 :=
  box26397_15_gram103_run0_eq

private def box26397_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram103_run0 0 0 2 4 (-116237562514255) false).map Grid.toRows)
private def box26397_15_gram103_left : Option (Grid 12) := box26397_15_gram103_leftRows.map Grid.ofRows
private theorem box26397_15_gram103_left_eq : splitChild? row26397Orientation.signs box26397_15_gram103_run0 0 0 2 4 (-116237562514255) false = box26397_15_gram103_left := by decide +kernel

private def box26397_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram103_run0 0 0 2 4 (-116237562514255) true).map Grid.toRows)
private def box26397_15_gram103_right : Option (Grid 12) := box26397_15_gram103_rightRows.map Grid.ofRows
private theorem box26397_15_gram103_right_eq : splitChild? row26397Orientation.signs box26397_15_gram103_run0 0 0 2 4 (-116237562514255) true = box26397_15_gram103_right := by decide +kernel

private def box26397_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram103_left.bind (run row26397Orientation.signs 31 0xa6b1ba71a671b761a761ba517140a1b5b1a571b470b4b1746174ba93a132b041b340b14071407130a697a297b476b1a59674927476427042a13232402140))).map Grid.toRows)
private def box26397_15_gram104_run0 : Option (Grid 12) := box26397_15_gram104_run0Rows.map Grid.ofRows
private theorem box26397_15_gram104_run0_eq : (box26397_15_gram103_left.bind (run row26397Orientation.signs 31 0xa6b1ba71a671b761a761ba517140a1b5b1a571b470b4b1746174ba93a132b041b340b14071407130a697a297b476b1a59674927476427042a13232402140)) = box26397_15_gram104_run0 := by decide +kernel

private theorem box26397_15_gram104_run : box26397_15_gram103_left.bind (run row26397Orientation.signs 31 0xa6b1ba71a671b761a761ba517140a1b5b1a571b470b4b1746174ba93a132b041b340b14071407130a697a297b476b1a59674927476427042a13232402140) = box26397_15_gram104_run0 :=
  box26397_15_gram104_run0_eq

def box26397_15_gram104 : Tree 12 := .close 31 0xa6b1ba71a671b761a761ba517140a1b5b1a571b470b4b1746174ba93a132b041b340b14071407130a697a297b476b1a59674927476427042a13232402140
private theorem box26397_15_gram104_checked : box26397_15_gram104.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram104_run (by decide +kernel)

private def box26397_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram103_right.bind (run row26397Orientation.signs 10 0xb051b041b14050b9b476b0745093907276427042))).map Grid.toRows)
private def box26397_15_gram105_run0 : Option (Grid 12) := box26397_15_gram105_run0Rows.map Grid.ofRows
private theorem box26397_15_gram105_run0_eq : (box26397_15_gram103_right.bind (run row26397Orientation.signs 10 0xb051b041b14050b9b476b0745093907276427042)) = box26397_15_gram105_run0 := by decide +kernel

private theorem box26397_15_gram105_run : box26397_15_gram103_right.bind (run row26397Orientation.signs 10 0xb051b041b14050b9b476b0745093907276427042) = box26397_15_gram105_run0 :=
  box26397_15_gram105_run0_eq

def box26397_15_gram105 : Tree 12 := .close 10 0xb051b041b14050b9b476b0745093907276427042
private theorem box26397_15_gram105_checked : box26397_15_gram105.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram105_run (by decide +kernel)

def box26397_15_gram103 : Tree 12 := .split 20 0xb1a5a132a297a7937364ba9363b4b974a293b043b3406340ba97b476b9749274b074607476427042 2 4 (-116237562514255) box26397_15_gram104 box26397_15_gram105
private theorem box26397_15_gram103_checked : box26397_15_gram103.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram103_run box26397_15_gram103_left_eq box26397_15_gram103_right_eq box26397_15_gram104_checked box26397_15_gram105_checked

def box26397_15_gram99 : Tree 12 := .split 14 0xa793ba8173646340b976b476639496745293b9427642604232402140 4 7 (-46734729987587) box26397_15_gram100 box26397_15_gram103
private theorem box26397_15_gram99_checked : box26397_15_gram99.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram99_run box26397_15_gram99_left_eq box26397_15_gram99_right_eq box26397_15_gram100_checked box26397_15_gram103_checked

private def box26397_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram98_right.bind (run row26397Orientation.signs 10 0xb7a3ba53b781b3407340b14071407130b0747042))).map Grid.toRows)
private def box26397_15_gram106_run0 : Option (Grid 12) := box26397_15_gram106_run0Rows.map Grid.ofRows
private theorem box26397_15_gram106_run0_eq : (box26397_15_gram98_right.bind (run row26397Orientation.signs 10 0xb7a3ba53b781b3407340b14071407130b0747042)) = box26397_15_gram106_run0 := by decide +kernel

private theorem box26397_15_gram106_run : box26397_15_gram98_right.bind (run row26397Orientation.signs 10 0xb7a3ba53b781b3407340b14071407130b0747042) = box26397_15_gram106_run0 :=
  box26397_15_gram106_run0_eq

def box26397_15_gram106 : Tree 12 := .close 10 0xb7a3ba53b781b3407340b14071407130b0747042
private theorem box26397_15_gram106_checked : box26397_15_gram106.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram106_run (by decide +kernel)

def box26397_15_gram98 : Tree 12 := .split 7 0xb043b962b4769674b27492747642 2 4 (-112462755596215) box26397_15_gram99 box26397_15_gram106
private theorem box26397_15_gram98_checked : box26397_15_gram98.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram98_run box26397_15_gram98_left_eq box26397_15_gram98_right_eq box26397_15_gram99_checked box26397_15_gram106_checked

private def box26397_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram97_right.bind (run row26397Orientation.signs 8 0x75a9a793734073b4b043b340b0747042))).map Grid.toRows)
private def box26397_15_gram107_run0 : Option (Grid 12) := box26397_15_gram107_run0Rows.map Grid.ofRows
private theorem box26397_15_gram107_run0_eq : (box26397_15_gram97_right.bind (run row26397Orientation.signs 8 0x75a9a793734073b4b043b340b0747042)) = box26397_15_gram107_run0 := by decide +kernel

private theorem box26397_15_gram107_run : box26397_15_gram97_right.bind (run row26397Orientation.signs 8 0x75a9a793734073b4b043b340b0747042) = box26397_15_gram107_run0 :=
  box26397_15_gram107_run0_eq

private def box26397_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram107_run0 0 0 2 4 (-112462755596215) false).map Grid.toRows)
private def box26397_15_gram107_left : Option (Grid 12) := box26397_15_gram107_leftRows.map Grid.ofRows
private theorem box26397_15_gram107_left_eq : splitChild? row26397Orientation.signs box26397_15_gram107_run0 0 0 2 4 (-112462755596215) false = box26397_15_gram107_left := by decide +kernel

private def box26397_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram107_run0 0 0 2 4 (-112462755596215) true).map Grid.toRows)
private def box26397_15_gram107_right : Option (Grid 12) := box26397_15_gram107_rightRows.map Grid.ofRows
private theorem box26397_15_gram107_right_eq : splitChild? row26397Orientation.signs box26397_15_gram107_run0 0 0 2 4 (-112462755596215) true = box26397_15_gram107_right := by decide +kernel

private def box26397_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram107_left.bind (run row26397Orientation.signs 10 0xa043a49763b4b04384b7b4769274764270426042))).map Grid.toRows)
private def box26397_15_gram108_run0 : Option (Grid 12) := box26397_15_gram108_run0Rows.map Grid.ofRows
private theorem box26397_15_gram108_run0_eq : (box26397_15_gram107_left.bind (run row26397Orientation.signs 10 0xa043a49763b4b04384b7b4769274764270426042)) = box26397_15_gram108_run0 := by decide +kernel

private theorem box26397_15_gram108_run : box26397_15_gram107_left.bind (run row26397Orientation.signs 10 0xa043a49763b4b04384b7b4769274764270426042) = box26397_15_gram108_run0 :=
  box26397_15_gram108_run0_eq

private def box26397_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram108_run0 0 0 4 7 (-35495824631597) false).map Grid.toRows)
private def box26397_15_gram108_left : Option (Grid 12) := box26397_15_gram108_leftRows.map Grid.ofRows
private theorem box26397_15_gram108_left_eq : splitChild? row26397Orientation.signs box26397_15_gram108_run0 0 0 4 7 (-35495824631597) false = box26397_15_gram108_left := by decide +kernel

private def box26397_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram108_run0 0 0 4 7 (-35495824631597) true).map Grid.toRows)
private def box26397_15_gram108_right : Option (Grid 12) := box26397_15_gram108_rightRows.map Grid.ofRows
private theorem box26397_15_gram108_right_eq : splitChild? row26397Orientation.signs box26397_15_gram108_run0 0 0 4 7 (-35495824631597) true = box26397_15_gram108_right := by decide +kernel

private def box26397_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram108_left.bind (run row26397Orientation.signs 6 0x75a9a79373646340b4769274))).map Grid.toRows)
private def box26397_15_gram109_run0 : Option (Grid 12) := box26397_15_gram109_run0Rows.map Grid.ofRows
private theorem box26397_15_gram109_run0_eq : (box26397_15_gram108_left.bind (run row26397Orientation.signs 6 0x75a9a79373646340b4769274)) = box26397_15_gram109_run0 := by decide +kernel

private theorem box26397_15_gram109_run : box26397_15_gram108_left.bind (run row26397Orientation.signs 6 0x75a9a79373646340b4769274) = box26397_15_gram109_run0 :=
  box26397_15_gram109_run0_eq

private def box26397_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram109_run0 0 0 2 4 (-116237562514255) false).map Grid.toRows)
private def box26397_15_gram109_left : Option (Grid 12) := box26397_15_gram109_leftRows.map Grid.ofRows
private theorem box26397_15_gram109_left_eq : splitChild? row26397Orientation.signs box26397_15_gram109_run0 0 0 2 4 (-116237562514255) false = box26397_15_gram109_left := by decide +kernel

private def box26397_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram109_run0 0 0 2 4 (-116237562514255) true).map Grid.toRows)
private def box26397_15_gram109_right : Option (Grid 12) := box26397_15_gram109_rightRows.map Grid.ofRows
private theorem box26397_15_gram109_right_eq : splitChild? row26397Orientation.signs box26397_15_gram109_run0 0 0 2 4 (-116237562514255) true = box26397_15_gram109_right := by decide +kernel

private def box26397_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram109_left.bind (run row26397Orientation.signs 15 0xb75475b354b3b78154717531b3407340b14071407130b476b07476427042))).map Grid.toRows)
private def box26397_15_gram110_run0 : Option (Grid 12) := box26397_15_gram110_run0Rows.map Grid.ofRows
private theorem box26397_15_gram110_run0_eq : (box26397_15_gram109_left.bind (run row26397Orientation.signs 15 0xb75475b354b3b78154717531b3407340b14071407130b476b07476427042)) = box26397_15_gram110_run0 := by decide +kernel

private theorem box26397_15_gram110_run : box26397_15_gram109_left.bind (run row26397Orientation.signs 15 0xb75475b354b3b78154717531b3407340b14071407130b476b07476427042) = box26397_15_gram110_run0 :=
  box26397_15_gram110_run0_eq

def box26397_15_gram110 : Tree 12 := .close 15 0xb75475b354b3b78154717531b3407340b14071407130b476b07476427042
private theorem box26397_15_gram110_checked : box26397_15_gram110.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram110_run (by decide +kernel)

private def box26397_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram109_right.bind (run row26397Orientation.signs 18 0xb871b7517541753154b0b7407340b14071407130b4765476b07450939072764271427042))).map Grid.toRows)
private def box26397_15_gram111_run0 : Option (Grid 12) := box26397_15_gram111_run0Rows.map Grid.ofRows
private theorem box26397_15_gram111_run0_eq : (box26397_15_gram109_right.bind (run row26397Orientation.signs 18 0xb871b7517541753154b0b7407340b14071407130b4765476b07450939072764271427042)) = box26397_15_gram111_run0 := by decide +kernel

private theorem box26397_15_gram111_run : box26397_15_gram109_right.bind (run row26397Orientation.signs 18 0xb871b7517541753154b0b7407340b14071407130b4765476b07450939072764271427042) = box26397_15_gram111_run0 :=
  box26397_15_gram111_run0_eq

def box26397_15_gram111 : Tree 12 := .close 18 0xb871b7517541753154b0b7407340b14071407130b4765476b07450939072764271427042
private theorem box26397_15_gram111_checked : box26397_15_gram111.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram111_run (by decide +kernel)

def box26397_15_gram109 : Tree 12 := .split 6 0x75a9a79373646340b4769274 2 4 (-116237562514255) box26397_15_gram110 box26397_15_gram111
private theorem box26397_15_gram109_checked : box26397_15_gram109.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram109_run box26397_15_gram109_left_eq box26397_15_gram109_right_eq box26397_15_gram110_checked box26397_15_gram111_checked

private def box26397_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram108_right.bind (run row26397Orientation.signs 32 0xb175716575a47594b1746174a7b395b365b354b3b9a3ba5365b1b78154717531a490b940b340934073406340b1407140713075a9a497a487a087b476547680b4b974b07490746074a79390727642714270427340))).map Grid.toRows)
private def box26397_15_gram112_run0 : Option (Grid 12) := box26397_15_gram112_run0Rows.map Grid.ofRows
private theorem box26397_15_gram112_run0_eq : (box26397_15_gram108_right.bind (run row26397Orientation.signs 32 0xb175716575a47594b1746174a7b395b365b354b3b9a3ba5365b1b78154717531a490b940b340934073406340b1407140713075a9a497a487a087b476547680b4b974b07490746074a79390727642714270427340)) = box26397_15_gram112_run0 := by decide +kernel

private def box26397_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram112_run0.bind (run row26397Orientation.signs 10 0xb175716575a47594b1746174a7b395b365b354b3))).map Grid.toRows)
private def box26397_15_gram112_run32 : Option (Grid 12) := box26397_15_gram112_run32Rows.map Grid.ofRows
private theorem box26397_15_gram112_run32_eq : (box26397_15_gram112_run0.bind (run row26397Orientation.signs 10 0xb175716575a47594b1746174a7b395b365b354b3)) = box26397_15_gram112_run32 := by decide +kernel

private theorem box26397_15_gram112_run : box26397_15_gram108_right.bind (run row26397Orientation.signs 42 0xb175716575a47594b1746174a7b395b365b354b3b9a3ba5365b1b78154717531a490b940b340934073406340b1407140713075a9a497a487a087b476547680b4b974b07490746074a79390727642714270427340) = box26397_15_gram112_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0xb175716575a47594b1746174a7b395b365b354b3b9a3ba5365b1b78154717531a490b940b340934073406340b1407140713075a9a497a487a087b476547680b4b974b07490746074a79390727642714270427340 box26397_15_gram112_run0_eq (box26397_15_gram112_run32_eq)

def box26397_15_gram112 : Tree 12 := .close 42 0xb175716575a47594b1746174a7b395b365b354b3b9a3ba5365b1b78154717531a490b940b340934073406340b1407140713075a9a497a487a087b476547680b4b974b07490746074a79390727642714270427340
private theorem box26397_15_gram112_checked : box26397_15_gram112.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram112_run (by decide +kernel)

def box26397_15_gram108 : Tree 12 := .split 10 0xa043a49763b4b04384b7b4769274764270426042 4 7 (-35495824631597) box26397_15_gram109 box26397_15_gram112
private theorem box26397_15_gram108_checked : box26397_15_gram108.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram108_run box26397_15_gram108_left_eq box26397_15_gram108_right_eq box26397_15_gram109_checked box26397_15_gram112_checked

private def box26397_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram107_right.bind (run row26397Orientation.signs 14 0xb75475b3b78154717531b3407340b14071407130b476b07476427042))).map Grid.toRows)
private def box26397_15_gram113_run0 : Option (Grid 12) := box26397_15_gram113_run0Rows.map Grid.ofRows
private theorem box26397_15_gram113_run0_eq : (box26397_15_gram107_right.bind (run row26397Orientation.signs 14 0xb75475b3b78154717531b3407340b14071407130b476b07476427042)) = box26397_15_gram113_run0 := by decide +kernel

private theorem box26397_15_gram113_run : box26397_15_gram107_right.bind (run row26397Orientation.signs 14 0xb75475b3b78154717531b3407340b14071407130b476b07476427042) = box26397_15_gram113_run0 :=
  box26397_15_gram113_run0_eq

def box26397_15_gram113 : Tree 12 := .close 14 0xb75475b3b78154717531b3407340b14071407130b476b07476427042
private theorem box26397_15_gram113_checked : box26397_15_gram113.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram113_run (by decide +kernel)

def box26397_15_gram107 : Tree 12 := .split 8 0x75a9a793734073b4b043b340b0747042 2 4 (-112462755596215) box26397_15_gram108 box26397_15_gram113
private theorem box26397_15_gram107_checked : box26397_15_gram107.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram107_run box26397_15_gram107_left_eq box26397_15_gram107_right_eq box26397_15_gram108_checked box26397_15_gram113_checked

def box26397_15_gram97 : Tree 12 := .split 2 0xb4767642 4 7 (-41115277309592) box26397_15_gram98 box26397_15_gram107
private theorem box26397_15_gram97_checked : box26397_15_gram97.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram97_run box26397_15_gram97_left_eq box26397_15_gram97_right_eq box26397_15_gram98_checked box26397_15_gram107_checked

def box26397_15_gram91 : Tree 12 := .split 0 0x0 2 4 (-120012369432295) box26397_15_gram92 box26397_15_gram97
theorem box26397_15_gram91_checked : box26397_15_gram91.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram91_run box26397_15_gram91_left_eq box26397_15_gram91_right_eq box26397_15_gram92_checked box26397_15_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
