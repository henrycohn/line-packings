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
private def box26397_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram28_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_15_gram40_run0 : Option (Grid 12) := box26397_15_gram40_run0Rows.map Grid.ofRows
private theorem box26397_15_gram40_run0_eq : (box26397_15_gram28_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_15_gram40_run0 := by decide +kernel

private theorem box26397_15_gram40_run : box26397_15_gram28_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_15_gram40_run0 :=
  box26397_15_gram40_run0_eq

private def box26397_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram40_run0 0 0 2 4 (-120012369432295) false).map Grid.toRows)
private def box26397_15_gram40_left : Option (Grid 12) := box26397_15_gram40_leftRows.map Grid.ofRows
private theorem box26397_15_gram40_left_eq : splitChild? row26397Orientation.signs box26397_15_gram40_run0 0 0 2 4 (-120012369432295) false = box26397_15_gram40_left := by decide +kernel

private def box26397_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram40_run0 0 0 2 4 (-120012369432295) true).map Grid.toRows)
private def box26397_15_gram40_right : Option (Grid 12) := box26397_15_gram40_rightRows.map Grid.ofRows
private theorem box26397_15_gram40_right_eq : splitChild? row26397Orientation.signs box26397_15_gram40_run0 0 0 2 4 (-120012369432295) true = box26397_15_gram40_right := by decide +kernel

private def box26397_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram40_left.bind (run row26397Orientation.signs 16 0xb964b476b4717194a042a432904163409140a297967476429042913232402140))).map Grid.toRows)
private def box26397_15_gram41_run0 : Option (Grid 12) := box26397_15_gram41_run0Rows.map Grid.ofRows
private theorem box26397_15_gram41_run0_eq : (box26397_15_gram40_left.bind (run row26397Orientation.signs 16 0xb964b476b4717194a042a432904163409140a297967476429042913232402140)) = box26397_15_gram41_run0 := by decide +kernel

private theorem box26397_15_gram41_run : box26397_15_gram40_left.bind (run row26397Orientation.signs 16 0xb964b476b4717194a042a432904163409140a297967476429042913232402140) = box26397_15_gram41_run0 :=
  box26397_15_gram41_run0_eq

private def box26397_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram41_run0 0 0 4 7 (-86070898733552) false).map Grid.toRows)
private def box26397_15_gram41_left : Option (Grid 12) := box26397_15_gram41_leftRows.map Grid.ofRows
private theorem box26397_15_gram41_left_eq : splitChild? row26397Orientation.signs box26397_15_gram41_run0 0 0 4 7 (-86070898733552) false = box26397_15_gram41_left := by decide +kernel

private def box26397_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram41_run0 0 0 4 7 (-86070898733552) true).map Grid.toRows)
private def box26397_15_gram41_right : Option (Grid 12) := box26397_15_gram41_rightRows.map Grid.ofRows
private theorem box26397_15_gram41_right_eq : splitChild? row26397Orientation.signs box26397_15_gram41_run0 0 0 4 7 (-86070898733552) true = box26397_15_gram41_right := by decide +kernel

private def box26397_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram41_left.bind (run row26397Orientation.signs 21 0xa1b5b9a8ba97b9a898b7ba74b97473649841a49063409140b476639471946094a7849674907476427042))).map Grid.toRows)
private def box26397_15_gram42_run0 : Option (Grid 12) := box26397_15_gram42_run0Rows.map Grid.ofRows
private theorem box26397_15_gram42_run0_eq : (box26397_15_gram41_left.bind (run row26397Orientation.signs 21 0xa1b5b9a8ba97b9a898b7ba74b97473649841a49063409140b476639471946094a7849674907476427042)) = box26397_15_gram42_run0 := by decide +kernel

private theorem box26397_15_gram42_run : box26397_15_gram41_left.bind (run row26397Orientation.signs 21 0xa1b5b9a8ba97b9a898b7ba74b97473649841a49063409140b476639471946094a7849674907476427042) = box26397_15_gram42_run0 :=
  box26397_15_gram42_run0_eq

private def box26397_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram42_run0 0 0 2 4 (-127561983268375) false).map Grid.toRows)
private def box26397_15_gram42_left : Option (Grid 12) := box26397_15_gram42_leftRows.map Grid.ofRows
private theorem box26397_15_gram42_left_eq : splitChild? row26397Orientation.signs box26397_15_gram42_run0 0 0 2 4 (-127561983268375) false = box26397_15_gram42_left := by decide +kernel

private def box26397_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram42_run0 0 0 2 4 (-127561983268375) true).map Grid.toRows)
private def box26397_15_gram42_right : Option (Grid 12) := box26397_15_gram42_rightRows.map Grid.ofRows
private theorem box26397_15_gram42_right_eq : splitChild? row26397Orientation.signs box26397_15_gram42_run0 0 0 2 4 (-127561983268375) true = box26397_15_gram42_right := by decide +kernel

private def box26397_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram42_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram43_run0 : Option (Grid 12) := box26397_15_gram43_run0Rows.map Grid.ofRows
private theorem box26397_15_gram43_run0_eq : (box26397_15_gram42_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram43_run0 := by decide +kernel

private theorem box26397_15_gram43_run : box26397_15_gram42_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram43_run0 :=
  box26397_15_gram43_run0_eq

def box26397_15_gram43 : Tree 12 := .close 1 0x4120
private theorem box26397_15_gram43_checked : box26397_15_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram43_run (by decide +kernel)

private def box26397_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram42_right.bind (run row26397Orientation.signs 32 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043b342a042904271328671a49063409140a4b884b7ba97a297b387b976b476b276b1766394219460949674b2749274617490747364764270426042713232402140))).map Grid.toRows)
private def box26397_15_gram44_run0 : Option (Grid 12) := box26397_15_gram44_run0Rows.map Grid.ofRows
private theorem box26397_15_gram44_run0_eq : (box26397_15_gram42_right.bind (run row26397Orientation.signs 32 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043b342a042904271328671a49063409140a4b884b7ba97a297b387b976b476b276b1766394219460949674b2749274617490747364764270426042713232402140)) = box26397_15_gram44_run0 := by decide +kernel

private def box26397_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram44_run0.bind (run row26397Orientation.signs 32 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043))).map Grid.toRows)
private def box26397_15_gram44_run32 : Option (Grid 12) := box26397_15_gram44_run32Rows.map Grid.ofRows
private theorem box26397_15_gram44_run32_eq : (box26397_15_gram44_run0.bind (run row26397Orientation.signs 32 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043)) = box26397_15_gram44_run32 := by decide +kernel

private def box26397_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram44_run32.bind (run row26397Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box26397_15_gram44_run64 : Option (Grid 12) := box26397_15_gram44_run64Rows.map Grid.ofRows
private theorem box26397_15_gram44_run64_eq : (box26397_15_gram44_run32.bind (run row26397Orientation.signs 1 0x61a8)) = box26397_15_gram44_run64 := by decide +kernel

private theorem box26397_15_gram44_run : box26397_15_gram42_right.bind (run row26397Orientation.signs 65 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043b342a042904271328671a49063409140a4b884b7ba97a297b387b976b476b276b1766394219460949674b2749274617490747364764270426042713232402140) = box26397_15_gram44_run64 :=
  run_from_eq row26397Orientation.signs 32 33 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043b342a042904271328671a49063409140a4b884b7ba97a297b387b976b476b276b1766394219460949674b2749274617490747364764270426042713232402140 box26397_15_gram44_run0_eq (run_from_eq row26397Orientation.signs 32 1 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043 box26397_15_gram44_run32_eq (box26397_15_gram44_run64_eq))

def box26397_15_gram44 : Tree 12 := .close 65 0x61a8a697a796a6b5a1b561b5b1a5a7946593ba42a13265b1a2b195a18671a761b261a690a4909140a6b8ba97b176a1b5b1a5a194b97461749364a7b3a293a093a043b342a042904271328671a49063409140a4b884b7ba97a297b387b976b476b276b1766394219460949674b2749274617490747364764270426042713232402140
private theorem box26397_15_gram44_checked : box26397_15_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram44_run (by decide +kernel)

def box26397_15_gram42 : Tree 12 := .split 21 0xa1b5b9a8ba97b9a898b7ba74b97473649841a49063409140b476639471946094a7849674907476427042 2 4 (-127561983268375) box26397_15_gram43 box26397_15_gram44
private theorem box26397_15_gram42_checked : box26397_15_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram42_run box26397_15_gram42_left_eq box26397_15_gram42_right_eq box26397_15_gram43_checked box26397_15_gram44_checked

private def box26397_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram41_right.bind (run row26397Orientation.signs 19 0xb9a8ba74a49098b7b97498747364a04284b7a697a297b4766394719496749274907476427042))).map Grid.toRows)
private def box26397_15_gram45_run0 : Option (Grid 12) := box26397_15_gram45_run0Rows.map Grid.ofRows
private theorem box26397_15_gram45_run0_eq : (box26397_15_gram41_right.bind (run row26397Orientation.signs 19 0xb9a8ba74a49098b7b97498747364a04284b7a697a297b4766394719496749274907476427042)) = box26397_15_gram45_run0 := by decide +kernel

private theorem box26397_15_gram45_run : box26397_15_gram41_right.bind (run row26397Orientation.signs 19 0xb9a8ba74a49098b7b97498747364a04284b7a697a297b4766394719496749274907476427042) = box26397_15_gram45_run0 :=
  box26397_15_gram45_run0_eq

private def box26397_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram45_run0 0 0 2 4 (-127561983268375) false).map Grid.toRows)
private def box26397_15_gram45_left : Option (Grid 12) := box26397_15_gram45_leftRows.map Grid.ofRows
private theorem box26397_15_gram45_left_eq : splitChild? row26397Orientation.signs box26397_15_gram45_run0 0 0 2 4 (-127561983268375) false = box26397_15_gram45_left := by decide +kernel

private def box26397_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram45_run0 0 0 2 4 (-127561983268375) true).map Grid.toRows)
private def box26397_15_gram45_right : Option (Grid 12) := box26397_15_gram45_rightRows.map Grid.ofRows
private theorem box26397_15_gram45_right_eq : splitChild? row26397Orientation.signs box26397_15_gram45_run0 0 0 2 4 (-127561983268375) true = box26397_15_gram45_right := by decide +kernel

private def box26397_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram45_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram46_run0 : Option (Grid 12) := box26397_15_gram46_run0Rows.map Grid.ofRows
private theorem box26397_15_gram46_run0_eq : (box26397_15_gram45_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram46_run0 := by decide +kernel

private theorem box26397_15_gram46_run : box26397_15_gram45_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram46_run0 :=
  box26397_15_gram46_run0_eq

def box26397_15_gram46 : Tree 12 := .close 1 0x4120
private theorem box26397_15_gram46_checked : box26397_15_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram46_run (by decide +kernel)

private def box26397_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram45_right.bind (run row26397Orientation.signs 32 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5ba74b9746174a7b3b043b342a13271328671a4907140b387b476b276b176b27492746174b07490747364a2937642a04270426042713232402140))).map Grid.toRows)
private def box26397_15_gram47_run0 : Option (Grid 12) := box26397_15_gram47_run0Rows.map Grid.ofRows
private theorem box26397_15_gram47_run0_eq : (box26397_15_gram45_right.bind (run row26397Orientation.signs 32 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5ba74b9746174a7b3b043b342a13271328671a4907140b387b476b276b176b27492746174b07490747364a2937642a04270426042713232402140)) = box26397_15_gram47_run0 := by decide +kernel

private def box26397_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram47_run0.bind (run row26397Orientation.signs 25 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97))).map Grid.toRows)
private def box26397_15_gram47_run32 : Option (Grid 12) := box26397_15_gram47_run32Rows.map Grid.ofRows
private theorem box26397_15_gram47_run32_eq : (box26397_15_gram47_run0.bind (run row26397Orientation.signs 25 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97)) = box26397_15_gram47_run32 := by decide +kernel

private theorem box26397_15_gram47_run : box26397_15_gram45_right.bind (run row26397Orientation.signs 57 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5ba74b9746174a7b3b043b342a13271328671a4907140b387b476b276b176b27492746174b07490747364a2937642a04270426042713232402140) = box26397_15_gram47_run32 :=
  run_from_eq row26397Orientation.signs 32 25 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5ba74b9746174a7b3b043b342a13271328671a4907140b387b476b276b176b27492746174b07490747364a2937642a04270426042713232402140 box26397_15_gram47_run0_eq (box26397_15_gram47_run32_eq)

def box26397_15_gram47 : Tree 12 := .close 57 0xb2a1b261ba51b140a297b076a1b5b1a570b4a132a2b1a761b261b041ba97a297a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5ba74b9746174a7b3b043b342a13271328671a4907140b387b476b276b176b27492746174b07490747364a2937642a04270426042713232402140
private theorem box26397_15_gram47_checked : box26397_15_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram47_run (by decide +kernel)

def box26397_15_gram45 : Tree 12 := .split 19 0xb9a8ba74a49098b7b97498747364a04284b7a697a297b4766394719496749274907476427042 2 4 (-127561983268375) box26397_15_gram46 box26397_15_gram47
private theorem box26397_15_gram45_checked : box26397_15_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram45_run box26397_15_gram45_left_eq box26397_15_gram45_right_eq box26397_15_gram46_checked box26397_15_gram47_checked

def box26397_15_gram41 : Tree 12 := .split 16 0xb964b476b4717194a042a432904163409140a297967476429042913232402140 4 7 (-86070898733552) box26397_15_gram42 box26397_15_gram45
private theorem box26397_15_gram41_checked : box26397_15_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram41_run box26397_15_gram41_left_eq box26397_15_gram41_right_eq box26397_15_gram42_checked box26397_15_gram45_checked

private def box26397_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram40_right.bind (run row26397Orientation.signs 1 0x9132))).map Grid.toRows)
private def box26397_15_gram48_run0 : Option (Grid 12) := box26397_15_gram48_run0Rows.map Grid.ofRows
private theorem box26397_15_gram48_run0_eq : (box26397_15_gram40_right.bind (run row26397Orientation.signs 1 0x9132)) = box26397_15_gram48_run0 := by decide +kernel

private theorem box26397_15_gram48_run : box26397_15_gram40_right.bind (run row26397Orientation.signs 1 0x9132) = box26397_15_gram48_run0 :=
  box26397_15_gram48_run0_eq

private def box26397_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram48_run0 0 0 4 7 (-86070898733552) false).map Grid.toRows)
private def box26397_15_gram48_left : Option (Grid 12) := box26397_15_gram48_leftRows.map Grid.ofRows
private theorem box26397_15_gram48_left_eq : splitChild? row26397Orientation.signs box26397_15_gram48_run0 0 0 4 7 (-86070898733552) false = box26397_15_gram48_left := by decide +kernel

private def box26397_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram48_run0 0 0 4 7 (-86070898733552) true).map Grid.toRows)
private def box26397_15_gram48_right : Option (Grid 12) := box26397_15_gram48_rightRows.map Grid.ofRows
private theorem box26397_15_gram48_right_eq : splitChild? row26397Orientation.signs box26397_15_gram48_run0 0 0 4 7 (-86070898733552) true = box26397_15_gram48_right := by decide +kernel

private def box26397_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram48_left.bind (run row26397Orientation.signs 15 0x7094b9649041b47690429132b471a497a2977194a7849674927471647642))).map Grid.toRows)
private def box26397_15_gram49_run0 : Option (Grid 12) := box26397_15_gram49_run0Rows.map Grid.ofRows
private theorem box26397_15_gram49_run0_eq : (box26397_15_gram48_left.bind (run row26397Orientation.signs 15 0x7094b9649041b47690429132b471a497a2977194a7849674927471647642)) = box26397_15_gram49_run0 := by decide +kernel

private theorem box26397_15_gram49_run : box26397_15_gram48_left.bind (run row26397Orientation.signs 15 0x7094b9649041b47690429132b471a497a2977194a7849674927471647642) = box26397_15_gram49_run0 :=
  box26397_15_gram49_run0_eq

private def box26397_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram49_run0 0 0 2 4 (-112462755596215) false).map Grid.toRows)
private def box26397_15_gram49_left : Option (Grid 12) := box26397_15_gram49_leftRows.map Grid.ofRows
private theorem box26397_15_gram49_left_eq : splitChild? row26397Orientation.signs box26397_15_gram49_run0 0 0 2 4 (-112462755596215) false = box26397_15_gram49_left := by decide +kernel

private def box26397_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram49_run0 0 0 2 4 (-112462755596215) true).map Grid.toRows)
private def box26397_15_gram49_right : Option (Grid 12) := box26397_15_gram49_rightRows.map Grid.ofRows
private theorem box26397_15_gram49_right_eq : splitChild? row26397Orientation.signs box26397_15_gram49_run0 0 0 2 4 (-112462755596215) true = box26397_15_gram49_right := by decide +kernel

private def box26397_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram49_left.bind (run row26397Orientation.signs 18 0xa1b5ba97b9a898b7ba74b9749841a490914084b7b47663949674b2747642a04290422140))).map Grid.toRows)
private def box26397_15_gram50_run0 : Option (Grid 12) := box26397_15_gram50_run0Rows.map Grid.ofRows
private theorem box26397_15_gram50_run0_eq : (box26397_15_gram49_left.bind (run row26397Orientation.signs 18 0xa1b5ba97b9a898b7ba74b9749841a490914084b7b47663949674b2747642a04290422140)) = box26397_15_gram50_run0 := by decide +kernel

private theorem box26397_15_gram50_run : box26397_15_gram49_left.bind (run row26397Orientation.signs 18 0xa1b5ba97b9a898b7ba74b9749841a490914084b7b47663949674b2747642a04290422140) = box26397_15_gram50_run0 :=
  box26397_15_gram50_run0_eq

private def box26397_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram50_run0 0 0 4 7 (-91690351411547) false).map Grid.toRows)
private def box26397_15_gram50_left : Option (Grid 12) := box26397_15_gram50_leftRows.map Grid.ofRows
private theorem box26397_15_gram50_left_eq : splitChild? row26397Orientation.signs box26397_15_gram50_run0 0 0 4 7 (-91690351411547) false = box26397_15_gram50_left := by decide +kernel

private def box26397_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram50_run0 0 0 4 7 (-91690351411547) true).map Grid.toRows)
private def box26397_15_gram50_right : Option (Grid 12) := box26397_15_gram50_rightRows.map Grid.ofRows
private theorem box26397_15_gram50_right_eq : splitChild? row26397Orientation.signs box26397_15_gram50_run0 0 0 4 7 (-91690351411547) true = box26397_15_gram50_right := by decide +kernel

private def box26397_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram50_left.bind (run row26397Orientation.signs 32 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784b174917461749074b043a0436072a042904270427132a49021403210a4b884b7ba97a2978297b387b476b27621947094a784b974967492749074736476427042))).map Grid.toRows)
private def box26397_15_gram51_run0 : Option (Grid 12) := box26397_15_gram51_run0Rows.map Grid.ofRows
private theorem box26397_15_gram51_run0_eq : (box26397_15_gram50_left.bind (run row26397Orientation.signs 32 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784b174917461749074b043a0436072a042904270427132a49021403210a4b884b7ba97a2978297b387b476b27621947094a784b974967492749074736476427042)) = box26397_15_gram51_run0 := by decide +kernel

private def box26397_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram51_run0.bind (run row26397Orientation.signs 28 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784))).map Grid.toRows)
private def box26397_15_gram51_run32 : Option (Grid 12) := box26397_15_gram51_run32Rows.map Grid.ofRows
private theorem box26397_15_gram51_run32_eq : (box26397_15_gram51_run0.bind (run row26397Orientation.signs 28 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784)) = box26397_15_gram51_run32 := by decide +kernel

private theorem box26397_15_gram51_run : box26397_15_gram50_left.bind (run row26397Orientation.signs 60 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784b174917461749074b043a0436072a042904270427132a49021403210a4b884b7ba97a2978297b387b476b27621947094a784b974967492749074736476427042) = box26397_15_gram51_run32 :=
  run_from_eq row26397Orientation.signs 32 28 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784b174917461749074b043a0436072a042904270427132a49021403210a4b884b7ba97a2978297b387b476b27621947094a784b974967492749074736476427042 box26397_15_gram51_run0_eq (box26397_15_gram51_run32_eq)

def box26397_15_gram51 : Tree 12 := .close 60 0x40a9a4b8a0b6b076a6b5a0b4a0946593a09393426342a0426042843265b1b041a041b021a49032403210a697a1b5b1a5a794a294a194a784b174917461749074b043a0436072a042904270427132a49021403210a4b884b7ba97a2978297b387b476b27621947094a784b974967492749074736476427042
private theorem box26397_15_gram51_checked : box26397_15_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram51_run (by decide +kernel)

private def box26397_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram50_right.bind (run row26397Orientation.signs 32 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140b9a898b7ba97b176a1b5a784b97498746174a293a04370926092a042904271323210a4b8b9a898b784b7ba97a297b476b2762194b97498749674927473647642))).map Grid.toRows)
private def box26397_15_gram52_run0 : Option (Grid 12) := box26397_15_gram52_run0Rows.map Grid.ofRows
private theorem box26397_15_gram52_run0_eq : (box26397_15_gram50_right.bind (run row26397Orientation.signs 32 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140b9a898b7ba97b176a1b5a784b97498746174a293a04370926092a042904271323210a4b8b9a898b784b7ba97a297b476b2762194b97498749674927473647642)) = box26397_15_gram52_run0 := by decide +kernel

private def box26397_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram52_run0.bind (run row26397Orientation.signs 32 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140))).map Grid.toRows)
private def box26397_15_gram52_run32 : Option (Grid 12) := box26397_15_gram52_run32Rows.map Grid.ofRows
private theorem box26397_15_gram52_run32_eq : (box26397_15_gram52_run0.bind (run row26397Orientation.signs 32 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140)) = box26397_15_gram52_run32 := by decide +kernel

private def box26397_15_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram52_run32.bind (run row26397Orientation.signs 16 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a794))).map Grid.toRows)
private def box26397_15_gram52_run64 : Option (Grid 12) := box26397_15_gram52_run64Rows.map Grid.ofRows
private theorem box26397_15_gram52_run64_eq : (box26397_15_gram52_run32.bind (run row26397Orientation.signs 16 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a794)) = box26397_15_gram52_run64 := by decide +kernel

private theorem box26397_15_gram52_run : box26397_15_gram50_right.bind (run row26397Orientation.signs 80 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140b9a898b7ba97b176a1b5a784b97498746174a293a04370926092a042904271323210a4b8b9a898b784b7ba97a297b476b2762194b97498749674927473647642) = box26397_15_gram52_run64 :=
  run_from_eq row26397Orientation.signs 32 48 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140b9a898b7ba97b176a1b5a784b97498746174a293a04370926092a042904271323210a4b8b9a898b784b7ba97a297b476b2762194b97498749674927473647642 box26397_15_gram52_run0_eq (run_from_eq row26397Orientation.signs 32 16 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140 box26397_15_gram52_run32_eq (box26397_15_gram52_run64_eq))

def box26397_15_gram52 : Tree 12 := .close 80 0xa2838273a382a2b18271b261a321ba90b9603240a29771b6b176a1b5b1a5a7942194b174917473643264a093a042a132a2b1a761b261b041a041a490634071406140a6b8ba978697a297b076a1b5b1a5a7b4a794a194a04270426042a4909140b9a898b7ba97b176a1b5a784b97498746174a293a04370926092a042904271323210a4b8b9a898b784b7ba97a297b476b2762194b97498749674927473647642
private theorem box26397_15_gram52_checked : box26397_15_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram52_run (by decide +kernel)

def box26397_15_gram50 : Tree 12 := .split 18 0xa1b5ba97b9a898b7ba74b9749841a490914084b7b47663949674b2747642a04290422140 4 7 (-91690351411547) box26397_15_gram51 box26397_15_gram52
private theorem box26397_15_gram50_checked : box26397_15_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram50_run box26397_15_gram50_left_eq box26397_15_gram50_right_eq box26397_15_gram51_checked box26397_15_gram52_checked

private def box26397_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram49_right.bind (run row26397Orientation.signs 32 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8b9a8ba97a187b9a5ba74b9749874a2936042983295328432813284718271a490324091407140214071203210b476219496749274907460727642a04290427042))).map Grid.toRows)
private def box26397_15_gram53_run0 : Option (Grid 12) := box26397_15_gram53_run0Rows.map Grid.ofRows
private theorem box26397_15_gram53_run0_eq : (box26397_15_gram49_right.bind (run row26397Orientation.signs 32 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8b9a8ba97a187b9a5ba74b9749874a2936042983295328432813284718271a490324091407140214071203210b476219496749274907460727642a04290427042)) = box26397_15_gram53_run0 := by decide +kernel

private def box26397_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram53_run0.bind (run row26397Orientation.signs 23 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8))).map Grid.toRows)
private def box26397_15_gram53_run32 : Option (Grid 12) := box26397_15_gram53_run32Rows.map Grid.ofRows
private theorem box26397_15_gram53_run32_eq : (box26397_15_gram53_run0.bind (run row26397Orientation.signs 23 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8)) = box26397_15_gram53_run32 := by decide +kernel

private theorem box26397_15_gram53_run : box26397_15_gram49_right.bind (run row26397Orientation.signs 55 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8b9a8ba97a187b9a5ba74b9749874a2936042983295328432813284718271a490324091407140214071203210b476219496749274907460727642a04290427042) = box26397_15_gram53_run32 :=
  run_from_eq row26397Orientation.signs 32 23 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8b9a8ba97a187b9a5ba74b9749874a2936042983295328432813284718271a490324091407140214071203210b476219496749274907460727642a04290427042 box26397_15_gram53_run0_eq (box26397_15_gram53_run32_eq)

def box26397_15_gram53 : Tree 12 := .close 55 0xb764b472746276b1b271b261614060a9a6b8b7a8ba97b1a5a794a194a094a784a043a042a432867161407120a4b8b9a8ba97a187b9a5ba74b9749874a2936042983295328432813284718271a490324091407140214071203210b476219496749274907460727642a04290427042
private theorem box26397_15_gram53_checked : box26397_15_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram53_run (by decide +kernel)

def box26397_15_gram49 : Tree 12 := .split 15 0x7094b9649041b47690429132b471a497a2977194a7849674927471647642 2 4 (-112462755596215) box26397_15_gram50 box26397_15_gram53
private theorem box26397_15_gram49_checked : box26397_15_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram49_run box26397_15_gram49_left_eq box26397_15_gram49_right_eq box26397_15_gram50_checked box26397_15_gram53_checked

private def box26397_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram48_right.bind (run row26397Orientation.signs 11 0xb942b4769064b962b471b27671949674927471647642))).map Grid.toRows)
private def box26397_15_gram54_run0 : Option (Grid 12) := box26397_15_gram54_run0Rows.map Grid.ofRows
private theorem box26397_15_gram54_run0_eq : (box26397_15_gram48_right.bind (run row26397Orientation.signs 11 0xb942b4769064b962b471b27671949674927471647642)) = box26397_15_gram54_run0 := by decide +kernel

private theorem box26397_15_gram54_run : box26397_15_gram48_right.bind (run row26397Orientation.signs 11 0xb942b4769064b962b471b27671949674927471647642) = box26397_15_gram54_run0 :=
  box26397_15_gram54_run0_eq

private def box26397_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram54_run0 0 0 2 4 (-112462755596215) false).map Grid.toRows)
private def box26397_15_gram54_left : Option (Grid 12) := box26397_15_gram54_leftRows.map Grid.ofRows
private theorem box26397_15_gram54_left_eq : splitChild? row26397Orientation.signs box26397_15_gram54_run0 0 0 2 4 (-112462755596215) false = box26397_15_gram54_left := by decide +kernel

private def box26397_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram54_run0 0 0 2 4 (-112462755596215) true).map Grid.toRows)
private def box26397_15_gram54_right : Option (Grid 12) := box26397_15_gram54_rightRows.map Grid.ofRows
private theorem box26397_15_gram54_right_eq : splitChild? row26397Orientation.signs box26397_15_gram54_run0 0 0 2 4 (-112462755596215) true = box26397_15_gram54_right := by decide +kernel

private def box26397_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram54_left.bind (run row26397Orientation.signs 23 0xb9a8ba74a793a49098b7b974987490747364a042a43284b7a297b476639470949674927476429042913232402140))).map Grid.toRows)
private def box26397_15_gram55_run0 : Option (Grid 12) := box26397_15_gram55_run0Rows.map Grid.ofRows
private theorem box26397_15_gram55_run0_eq : (box26397_15_gram54_left.bind (run row26397Orientation.signs 23 0xb9a8ba74a793a49098b7b974987490747364a042a43284b7a297b476639470949674927476429042913232402140)) = box26397_15_gram55_run0 := by decide +kernel

private theorem box26397_15_gram55_run : box26397_15_gram54_left.bind (run row26397Orientation.signs 23 0xb9a8ba74a793a49098b7b974987490747364a042a43284b7a297b476639470949674927476429042913232402140) = box26397_15_gram55_run0 :=
  box26397_15_gram55_run0_eq

private def box26397_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram55_run0 0 0 4 7 (-80451446055557) false).map Grid.toRows)
private def box26397_15_gram55_left : Option (Grid 12) := box26397_15_gram55_leftRows.map Grid.ofRows
private theorem box26397_15_gram55_left_eq : splitChild? row26397Orientation.signs box26397_15_gram55_run0 0 0 4 7 (-80451446055557) false = box26397_15_gram55_left := by decide +kernel

private def box26397_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram55_run0 0 0 4 7 (-80451446055557) true).map Grid.toRows)
private def box26397_15_gram55_right : Option (Grid 12) := box26397_15_gram55_rightRows.map Grid.ofRows
private theorem box26397_15_gram55_right_eq : splitChild? row26397Orientation.signs box26397_15_gram55_run0 0 0 4 7 (-80451446055557) true = box26397_15_gram55_right := by decide +kernel

private def box26397_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram55_left.bind (run row26397Orientation.signs 32 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a56174a793b043a1327132b9a898b7ba97a297b387a1b5a784b97498747364a2936340a4b8b9a898b784b7ba97b4766394719421946094b9749874967492747642))).map Grid.toRows)
private def box26397_15_gram56_run0 : Option (Grid 12) := box26397_15_gram56_run0Rows.map Grid.ofRows
private theorem box26397_15_gram56_run0_eq : (box26397_15_gram55_left.bind (run row26397Orientation.signs 32 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a56174a793b043a1327132b9a898b7ba97a297b387a1b5a784b97498747364a2936340a4b8b9a898b784b7ba97b4766394719421946094b9749874967492747642)) = box26397_15_gram56_run0 := by decide +kernel

private def box26397_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram56_run0.bind (run row26397Orientation.signs 32 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a5))).map Grid.toRows)
private def box26397_15_gram56_run32 : Option (Grid 12) := box26397_15_gram56_run32Rows.map Grid.ofRows
private theorem box26397_15_gram56_run32_eq : (box26397_15_gram56_run0.bind (run row26397Orientation.signs 32 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a5)) = box26397_15_gram56_run32 := by decide +kernel

private def box26397_15_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram56_run32.bind (run row26397Orientation.signs 14 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697))).map Grid.toRows)
private def box26397_15_gram56_run64 : Option (Grid 12) := box26397_15_gram56_run64Rows.map Grid.ofRows
private theorem box26397_15_gram56_run64_eq : (box26397_15_gram56_run32.bind (run row26397Orientation.signs 14 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697)) = box26397_15_gram56_run64 := by decide +kernel

private theorem box26397_15_gram56_run : box26397_15_gram55_left.bind (run row26397Orientation.signs 78 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a56174a793b043a1327132b9a898b7ba97a297b387a1b5a784b97498747364a2936340a4b8b9a898b784b7ba97b4766394719421946094b9749874967492747642) = box26397_15_gram56_run64 :=
  run_from_eq row26397Orientation.signs 32 46 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a56174a793b043a1327132b9a898b7ba97a297b387a1b5a784b97498747364a2936340a4b8b9a898b784b7ba97b4766394719421946094b9749874967492747642 box26397_15_gram56_run0_eq (run_from_eq row26397Orientation.signs 32 14 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a5 box26397_15_gram56_run32_eq (box26397_15_gram56_run64_eq))

def box26397_15_gram56 : Tree 12 := .close 78 0x82a1a2313210a1b5b1a52194b1749174a132a2617140a6b8ba97a697a297a1b5617470428671a7617140a6b8ba97b176a1b571b470b4b17461748671a761b0417140a6b8a1b5b1a570b4a1328671b041ba97a2978297b176a1b5b1a56174a793b043a1327132b9a898b7ba97a297b387a1b5a784b97498747364a2936340a4b8b9a898b784b7ba97b4766394719421946094b9749874967492747642
private theorem box26397_15_gram56_checked : box26397_15_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram56_run (by decide +kernel)

private def box26397_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram55_right.bind (run row26397Orientation.signs 32 0x2194917471b4a1b5b1a5a132ba97a297a793b043a1b5b9a898b7ba97b97498747364a2936340a4b8b9a884b7ba97b387b47663946094b97498749674b27492747642))).map Grid.toRows)
private def box26397_15_gram57_run0 : Option (Grid 12) := box26397_15_gram57_run0Rows.map Grid.ofRows
private theorem box26397_15_gram57_run0_eq : (box26397_15_gram55_right.bind (run row26397Orientation.signs 32 0x2194917471b4a1b5b1a5a132ba97a297a793b043a1b5b9a898b7ba97b97498747364a2936340a4b8b9a884b7ba97b387b47663946094b97498749674b27492747642)) = box26397_15_gram57_run0 := by decide +kernel

private def box26397_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram57_run0.bind (run row26397Orientation.signs 1 0x2194))).map Grid.toRows)
private def box26397_15_gram57_run32 : Option (Grid 12) := box26397_15_gram57_run32Rows.map Grid.ofRows
private theorem box26397_15_gram57_run32_eq : (box26397_15_gram57_run0.bind (run row26397Orientation.signs 1 0x2194)) = box26397_15_gram57_run32 := by decide +kernel

private theorem box26397_15_gram57_run : box26397_15_gram55_right.bind (run row26397Orientation.signs 33 0x2194917471b4a1b5b1a5a132ba97a297a793b043a1b5b9a898b7ba97b97498747364a2936340a4b8b9a884b7ba97b387b47663946094b97498749674b27492747642) = box26397_15_gram57_run32 :=
  run_from_eq row26397Orientation.signs 32 1 0x2194917471b4a1b5b1a5a132ba97a297a793b043a1b5b9a898b7ba97b97498747364a2936340a4b8b9a884b7ba97b387b47663946094b97498749674b27492747642 box26397_15_gram57_run0_eq (box26397_15_gram57_run32_eq)

private def box26397_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram57_run32 0 0 2 4 (-116237562514255) false).map Grid.toRows)
private def box26397_15_gram57_left : Option (Grid 12) := box26397_15_gram57_leftRows.map Grid.ofRows
private theorem box26397_15_gram57_left_eq : splitChild? row26397Orientation.signs box26397_15_gram57_run32 0 0 2 4 (-116237562514255) false = box26397_15_gram57_left := by decide +kernel

private def box26397_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram57_run32 0 0 2 4 (-116237562514255) true).map Grid.toRows)
private def box26397_15_gram57_right : Option (Grid 12) := box26397_15_gram57_rightRows.map Grid.ofRows
private theorem box26397_15_gram57_right_eq : splitChild? row26397Orientation.signs box26397_15_gram57_run32 0 0 2 4 (-116237562514255) true = box26397_15_gram57_right := by decide +kernel

private def box26397_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram57_left.bind (run row26397Orientation.signs 28 0xa1b5b1a5ba42a132a2b1b261ba51a321a490a297b476b276b176a1b5b1a521949274b174617476427142a0429042a1327132904132402140))).map Grid.toRows)
private def box26397_15_gram58_run0 : Option (Grid 12) := box26397_15_gram58_run0Rows.map Grid.ofRows
private theorem box26397_15_gram58_run0_eq : (box26397_15_gram57_left.bind (run row26397Orientation.signs 28 0xa1b5b1a5ba42a132a2b1b261ba51a321a490a297b476b276b176a1b5b1a521949274b174617476427142a0429042a1327132904132402140)) = box26397_15_gram58_run0 := by decide +kernel

private theorem box26397_15_gram58_run : box26397_15_gram57_left.bind (run row26397Orientation.signs 28 0xa1b5b1a5ba42a132a2b1b261ba51a321a490a297b476b276b176a1b5b1a521949274b174617476427142a0429042a1327132904132402140) = box26397_15_gram58_run0 :=
  box26397_15_gram58_run0_eq

def box26397_15_gram58 : Tree 12 := .close 28 0xa1b5b1a5ba42a132a2b1b261ba51a321a490a297b476b276b176a1b5b1a521949274b174617476427142a0429042a1327132904132402140
private theorem box26397_15_gram58_checked : box26397_15_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram58_run (by decide +kernel)

private def box26397_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram57_right.bind (run row26397Orientation.signs 27 0xb951b960b176b076b1a5617495a390426042a1323241b0419340914071402140b1762194709460949674927461747642904271329041))).map Grid.toRows)
private def box26397_15_gram59_run0 : Option (Grid 12) := box26397_15_gram59_run0Rows.map Grid.ofRows
private theorem box26397_15_gram59_run0_eq : (box26397_15_gram57_right.bind (run row26397Orientation.signs 27 0xb951b960b176b076b1a5617495a390426042a1323241b0419340914071402140b1762194709460949674927461747642904271329041)) = box26397_15_gram59_run0 := by decide +kernel

private theorem box26397_15_gram59_run : box26397_15_gram57_right.bind (run row26397Orientation.signs 27 0xb951b960b176b076b1a5617495a390426042a1323241b0419340914071402140b1762194709460949674927461747642904271329041) = box26397_15_gram59_run0 :=
  box26397_15_gram59_run0_eq

def box26397_15_gram59 : Tree 12 := .close 27 0xb951b960b176b076b1a5617495a390426042a1323241b0419340914071402140b1762194709460949674927461747642904271329041
private theorem box26397_15_gram59_checked : box26397_15_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram59_run (by decide +kernel)

def box26397_15_gram57 : Tree 12 := .split 33 0x2194917471b4a1b5b1a5a132ba97a297a793b043a1b5b9a898b7ba97b97498747364a2936340a4b8b9a884b7ba97b387b47663946094b97498749674b27492747642 2 4 (-116237562514255) box26397_15_gram58 box26397_15_gram59
private theorem box26397_15_gram57_checked : box26397_15_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram57_run box26397_15_gram57_left_eq box26397_15_gram57_right_eq box26397_15_gram58_checked box26397_15_gram59_checked

def box26397_15_gram55 : Tree 12 := .split 23 0xb9a8ba74a793a49098b7b974987490747364a042a43284b7a297b476639470949674927476429042913232402140 4 7 (-80451446055557) box26397_15_gram56 box26397_15_gram57
private theorem box26397_15_gram55_checked : box26397_15_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram55_run box26397_15_gram55_left_eq box26397_15_gram55_right_eq box26397_15_gram56_checked box26397_15_gram57_checked

private def box26397_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram54_right.bind (run row26397Orientation.signs 32 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b34298328432867184718271a4907340634032407140614021407130321021947042604291409130b9749074736470926092a0429042a432a697a297b476639470949674b27492747642))).map Grid.toRows)
private def box26397_15_gram60_run0 : Option (Grid 12) := box26397_15_gram60_run0Rows.map Grid.ofRows
private theorem box26397_15_gram60_run0_eq : (box26397_15_gram54_right.bind (run row26397Orientation.signs 32 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b34298328432867184718271a4907340634032407140614021407130321021947042604291409130b9749074736470926092a0429042a432a697a297b476639470949674b27492747642)) = box26397_15_gram60_run0 := by decide +kernel

private def box26397_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram60_run0.bind (run row26397Orientation.signs 32 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b3429832843286718471))).map Grid.toRows)
private def box26397_15_gram60_run32 : Option (Grid 12) := box26397_15_gram60_run32Rows.map Grid.ofRows
private theorem box26397_15_gram60_run32_eq : (box26397_15_gram60_run0.bind (run row26397Orientation.signs 32 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b3429832843286718471)) = box26397_15_gram60_run32 := by decide +kernel

private def box26397_15_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram60_run32.bind (run row26397Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box26397_15_gram60_run64 : Option (Grid 12) := box26397_15_gram60_run64Rows.map Grid.ofRows
private theorem box26397_15_gram60_run64_eq : (box26397_15_gram60_run32.bind (run row26397Orientation.signs 1 0xb1a7)) = box26397_15_gram60_run64 := by decide +kernel

private theorem box26397_15_gram60_run : box26397_15_gram54_right.bind (run row26397Orientation.signs 65 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b34298328432867184718271a4907340634032407140614021407130321021947042604291409130b9749074736470926092a0429042a432a697a297b476639470949674b27492747642) = box26397_15_gram60_run64 :=
  run_from_eq row26397Orientation.signs 32 33 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b34298328432867184718271a4907340634032407140614021407130321021947042604291409130b9749074736470926092a0429042a432a697a297b476639470949674b27492747642 box26397_15_gram60_run0_eq (run_from_eq row26397Orientation.signs 32 1 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b3429832843286718471 box26397_15_gram60_run32_eq (box26397_15_gram60_run64_eq))

def box26397_15_gram60 : Tree 12 := .close 65 0xb1a7ba9771a6a796a1b5a794a194a784ba93a693a490b960a6b8a4b8b9a8ba97b387a087b376b176b084ba749874807493647364a7938043b34298328432867184718271a4907340634032407140614021407130321021947042604291409130b9749074736470926092a0429042a432a697a297b476639470949674b27492747642
private theorem box26397_15_gram60_checked : box26397_15_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram60_run (by decide +kernel)

def box26397_15_gram54 : Tree 12 := .split 11 0xb942b4769064b962b471b27671949674927471647642 2 4 (-112462755596215) box26397_15_gram55 box26397_15_gram60
private theorem box26397_15_gram54_checked : box26397_15_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram54_run box26397_15_gram54_left_eq box26397_15_gram54_right_eq box26397_15_gram55_checked box26397_15_gram60_checked

def box26397_15_gram48 : Tree 12 := .split 1 0x9132 4 7 (-86070898733552) box26397_15_gram49 box26397_15_gram54
private theorem box26397_15_gram48_checked : box26397_15_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram48_run box26397_15_gram48_left_eq box26397_15_gram48_right_eq box26397_15_gram49_checked box26397_15_gram54_checked

def box26397_15_gram40 : Tree 12 := .split 1 0x9274 2 4 (-120012369432295) box26397_15_gram41 box26397_15_gram48
theorem box26397_15_gram40_checked : box26397_15_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram40_run box26397_15_gram40_left_eq box26397_15_gram40_right_eq box26397_15_gram41_checked box26397_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
