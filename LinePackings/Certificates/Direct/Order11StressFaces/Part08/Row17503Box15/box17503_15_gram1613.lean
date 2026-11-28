module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1589_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram1613_run0 : Option (Grid 11) := box17503_15_gram1613_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1613_run0_eq : (box17503_15_gram1589_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram1613_run0 := by decide +kernel

private theorem box17503_15_gram1613_run : box17503_15_gram1589_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram1613_run0 :=
  box17503_15_gram1613_run0_eq

private def box17503_15_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1613_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1613_left : Option (Grid 11) := box17503_15_gram1613_leftRows.map Grid.ofRows
private theorem box17503_15_gram1613_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1613_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1613_left := by decide +kernel

private def box17503_15_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1613_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1613_right : Option (Grid 11) := box17503_15_gram1613_rightRows.map Grid.ofRows
private theorem box17503_15_gram1613_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1613_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1613_right := by decide +kernel

private def box17503_15_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1613_left.bind (run row17503Orientation.signs 5 0xa0839083a38193818031))).map Grid.toRows)
private def box17503_15_gram1614_run0 : Option (Grid 11) := box17503_15_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1614_run0_eq : (box17503_15_gram1613_left.bind (run row17503Orientation.signs 5 0xa0839083a38193818031)) = box17503_15_gram1614_run0 := by decide +kernel

private theorem box17503_15_gram1614_run : box17503_15_gram1613_left.bind (run row17503Orientation.signs 5 0xa0839083a38193818031) = box17503_15_gram1614_run0 :=
  box17503_15_gram1614_run0_eq

private def box17503_15_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1614_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1614_left : Option (Grid 11) := box17503_15_gram1614_leftRows.map Grid.ofRows
private theorem box17503_15_gram1614_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1614_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1614_left := by decide +kernel

private def box17503_15_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1614_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1614_right : Option (Grid 11) := box17503_15_gram1614_rightRows.map Grid.ofRows
private theorem box17503_15_gram1614_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1614_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1614_right := by decide +kernel

private def box17503_15_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1614_left.bind (run row17503Orientation.signs 8 0xa25121a082a0a25121a0a25121a0954397a175a154a14381a251a94153a851a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram1615_run0 : Option (Grid 11) := box17503_15_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1615_run0_eq : (box17503_15_gram1614_left.bind (run row17503Orientation.signs 8 0xa25121a082a0a25121a0a25121a0954397a175a154a14381a251a94153a851a8918484a1a081)) = box17503_15_gram1615_run0 := by decide +kernel

private def box17503_15_gram1615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1615_run0.bind (run row17503Orientation.signs 8 0xa25121a082a0a25121a0a25121a0954397a175a154a1))).map Grid.toRows)
private def box17503_15_gram1615_run8 : Option (Grid 11) := box17503_15_gram1615_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1615_run8_eq : (box17503_15_gram1615_run0.bind (run row17503Orientation.signs 8 0xa25121a082a0a25121a0a25121a0954397a175a154a1)) = box17503_15_gram1615_run8 := by decide +kernel

private def box17503_15_gram1615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1615_run8.bind (run row17503Orientation.signs 3 0xa25121a082a0))).map Grid.toRows)
private def box17503_15_gram1615_run16 : Option (Grid 11) := box17503_15_gram1615_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1615_run16_eq : (box17503_15_gram1615_run8.bind (run row17503Orientation.signs 3 0xa25121a082a0)) = box17503_15_gram1615_run16 := by decide +kernel

private theorem box17503_15_gram1615_run : box17503_15_gram1614_left.bind (run row17503Orientation.signs 19 0xa25121a082a0a25121a0a25121a0954397a175a154a14381a251a94153a851a8918484a1a081) = box17503_15_gram1615_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121a082a0a25121a0a25121a0954397a175a154a14381a251a94153a851a8918484a1a081 box17503_15_gram1615_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a082a0a25121a0a25121a0954397a175a154a1 box17503_15_gram1615_run8_eq (box17503_15_gram1615_run16_eq))

private def box17503_15_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1615_run16 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1615_left : Option (Grid 11) := box17503_15_gram1615_leftRows.map Grid.ofRows
private theorem box17503_15_gram1615_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1615_run16 0 0 8 10 (-84448490776068) false = box17503_15_gram1615_left := by decide +kernel

private def box17503_15_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1615_run16 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1615_right : Option (Grid 11) := box17503_15_gram1615_rightRows.map Grid.ofRows
private theorem box17503_15_gram1615_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1615_run16 0 0 8 10 (-84448490776068) true = box17503_15_gram1615_right := by decide +kernel

private def box17503_15_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1615_left.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276a285918484a192a1a081a251725121a0))).map Grid.toRows)
private def box17503_15_gram1616_run0 : Option (Grid 11) := box17503_15_gram1616_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1616_run0_eq : (box17503_15_gram1615_left.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276a285918484a192a1a081a251725121a0)) = box17503_15_gram1616_run0 := by decide +kernel

private def box17503_15_gram1616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1616_run0.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276))).map Grid.toRows)
private def box17503_15_gram1616_run8 : Option (Grid 11) := box17503_15_gram1616_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1616_run8_eq : (box17503_15_gram1616_run0.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276)) = box17503_15_gram1616_run8 := by decide +kernel

private def box17503_15_gram1616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1616_run8.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a25172514251a941))).map Grid.toRows)
private def box17503_15_gram1616_run16 : Option (Grid 11) := box17503_15_gram1616_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1616_run16_eq : (box17503_15_gram1616_run8.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a25172514251a941)) = box17503_15_gram1616_run16 := by decide +kernel

private def box17503_15_gram1616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1616_run16.bind (run row17503Orientation.signs 6 0x421040982197729692769762))).map Grid.toRows)
private def box17503_15_gram1616_run24 : Option (Grid 11) := box17503_15_gram1616_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1616_run24_eq : (box17503_15_gram1616_run16.bind (run row17503Orientation.signs 6 0x421040982197729692769762)) = box17503_15_gram1616_run24 := by decide +kernel

private theorem box17503_15_gram1616_run : box17503_15_gram1615_left.bind (run row17503Orientation.signs 30 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276a285918484a192a1a081a251725121a0) = box17503_15_gram1616_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276a285918484a192a1a081a251725121a0 box17503_15_gram1616_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276 box17503_15_gram1616_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x421040982197729692769762905297a192a142a1a25172514251a941 box17503_15_gram1616_run16_eq (box17503_15_gram1616_run24_eq)))

def box17503_15_gram1616 : Tree 11 := .close 30 0x421040982197729692769762905297a192a142a1a25172514251a941502121a095a891a851a850a872969276a285918484a192a1a081a251725121a0
private theorem box17503_15_gram1616_checked : box17503_15_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1615_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1616_run (by decide +kernel)

private def box17503_15_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1615_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a87296918484a192a1a081))).map Grid.toRows)
private def box17503_15_gram1617_run0 : Option (Grid 11) := box17503_15_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1617_run0_eq : (box17503_15_gram1615_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a87296918484a192a1a081)) = box17503_15_gram1617_run0 := by decide +kernel

private def box17503_15_gram1617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1617_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251))).map Grid.toRows)
private def box17503_15_gram1617_run8 : Option (Grid 11) := box17503_15_gram1617_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1617_run8_eq : (box17503_15_gram1617_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251)) = box17503_15_gram1617_run8 := by decide +kernel

private def box17503_15_gram1617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1617_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram1617_run16 : Option (Grid 11) := box17503_15_gram1617_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1617_run16_eq : (box17503_15_gram1617_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram1617_run16 := by decide +kernel

private theorem box17503_15_gram1617_run : box17503_15_gram1615_right.bind (run row17503Orientation.signs 17 0x21a7219772969276976297a192a1a2517251a94121a051a87296918484a192a1a081) = box17503_15_gram1617_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276976297a192a1a2517251a94121a051a87296918484a192a1a081 box17503_15_gram1617_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276976297a192a1a2517251 box17503_15_gram1617_run8_eq (box17503_15_gram1617_run16_eq))

def box17503_15_gram1617 : Tree 11 := .close 17 0x21a7219772969276976297a192a1a2517251a94121a051a87296918484a192a1a081
private theorem box17503_15_gram1617_checked : box17503_15_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1615_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1617_run (by decide +kernel)

def box17503_15_gram1615 : Tree 11 := .split 19 0xa25121a082a0a25121a0a25121a0954397a175a154a14381a251a94153a851a8918484a1a081 8 10 (-84448490776068) box17503_15_gram1616 box17503_15_gram1617
private theorem box17503_15_gram1615_checked : box17503_15_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1614_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1615_run box17503_15_gram1615_left_eq box17503_15_gram1615_right_eq box17503_15_gram1616_checked box17503_15_gram1617_checked

private def box17503_15_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1614_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a0a25121a075a193814381a25191a851a884a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1618_run0 : Option (Grid 11) := box17503_15_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1618_run0_eq : (box17503_15_gram1614_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a0a25121a075a193814381a25191a851a884a1a381a081a941)) = box17503_15_gram1618_run0 := by decide +kernel

private def box17503_15_gram1618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1618_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a0a25121a075a19381))).map Grid.toRows)
private def box17503_15_gram1618_run8 : Option (Grid 11) := box17503_15_gram1618_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1618_run8_eq : (box17503_15_gram1618_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a0a25121a075a19381)) = box17503_15_gram1618_run8 := by decide +kernel

private def box17503_15_gram1618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1618_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_15_gram1618_run16 : Option (Grid 11) := box17503_15_gram1618_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1618_run16_eq : (box17503_15_gram1618_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_15_gram1618_run16 := by decide +kernel

private theorem box17503_15_gram1618_run : box17503_15_gram1614_right.bind (run row17503Orientation.signs 18 0xa25121a093a8a943a25121a0a25121a075a193814381a25191a851a884a1a381a081a941) = box17503_15_gram1618_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a093a8a943a25121a0a25121a075a193814381a25191a851a884a1a381a081a941 box17503_15_gram1618_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a093a8a943a25121a0a25121a075a19381 box17503_15_gram1618_run8_eq (box17503_15_gram1618_run16_eq))

private def box17503_15_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1618_run16 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1618_left : Option (Grid 11) := box17503_15_gram1618_leftRows.map Grid.ofRows
private theorem box17503_15_gram1618_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1618_run16 0 0 8 10 (-84448490776068) false = box17503_15_gram1618_left := by decide +kernel

private def box17503_15_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1618_run16 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1618_right : Option (Grid 11) := box17503_15_gram1618_rightRows.map Grid.ofRows
private theorem box17503_15_gram1618_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1618_run16 0 0 8 10 (-84448490776068) true = box17503_15_gram1618_right := by decide +kernel

private def box17503_15_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1618_left.bind (run row17503Orientation.signs 8 0xa251725121a093a875a1a251a94121a091a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram1619_run0 : Option (Grid 11) := box17503_15_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1619_run0_eq : (box17503_15_gram1618_left.bind (run row17503Orientation.signs 8 0xa251725121a093a875a1a251a94121a091a851a8918484a1a381a081)) = box17503_15_gram1619_run0 := by decide +kernel

private def box17503_15_gram1619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1619_run0.bind (run row17503Orientation.signs 6 0xa251725121a093a875a1a251))).map Grid.toRows)
private def box17503_15_gram1619_run8 : Option (Grid 11) := box17503_15_gram1619_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1619_run8_eq : (box17503_15_gram1619_run0.bind (run row17503Orientation.signs 6 0xa251725121a093a875a1a251)) = box17503_15_gram1619_run8 := by decide +kernel

private theorem box17503_15_gram1619_run : box17503_15_gram1618_left.bind (run row17503Orientation.signs 14 0xa251725121a093a875a1a251a94121a091a851a8918484a1a381a081) = box17503_15_gram1619_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa251725121a093a875a1a251a94121a091a851a8918484a1a381a081 box17503_15_gram1619_run0_eq (box17503_15_gram1619_run8_eq)

private def box17503_15_gram1619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1619_run8 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1619_left : Option (Grid 11) := box17503_15_gram1619_leftRows.map Grid.ofRows
private theorem box17503_15_gram1619_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1619_run8 0 0 1 8 (183193870188513) false = box17503_15_gram1619_left := by decide +kernel

private def box17503_15_gram1619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1619_run8 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1619_right : Option (Grid 11) := box17503_15_gram1619_rightRows.map Grid.ofRows
private theorem box17503_15_gram1619_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1619_run8 0 0 1 8 (183193870188513) true = box17503_15_gram1619_right := by decide +kernel

private def box17503_15_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1619_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a3814381))).map Grid.toRows)
private def box17503_15_gram1620_run0 : Option (Grid 11) := box17503_15_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1620_run0_eq : (box17503_15_gram1619_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a3814381)) = box17503_15_gram1620_run0 := by decide +kernel

private def box17503_15_gram1620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1620_run0.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_15_gram1620_run8 : Option (Grid 11) := box17503_15_gram1620_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1620_run8_eq : (box17503_15_gram1620_run0.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_15_gram1620_run8 := by decide +kernel

private theorem box17503_15_gram1620_run : box17503_15_gram1619_left.bind (run row17503Orientation.signs 10 0x321032a921a993a89276918497a3a943a3814381) = box17503_15_gram1620_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a89276918497a3a943a3814381 box17503_15_gram1620_run0_eq (box17503_15_gram1620_run8_eq)

def box17503_15_gram1620 : Tree 11 := .close 10 0x321032a921a993a89276918497a3a943a3814381
private theorem box17503_15_gram1620_checked : box17503_15_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1619_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1620_run (by decide +kernel)

private def box17503_15_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1619_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a89276918497a3a94384a1a3814381))).map Grid.toRows)
private def box17503_15_gram1621_run0 : Option (Grid 11) := box17503_15_gram1621_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1621_run0_eq : (box17503_15_gram1619_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a89276918497a3a94384a1a3814381)) = box17503_15_gram1621_run0 := by decide +kernel

private def box17503_15_gram1621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1621_run0.bind (run row17503Orientation.signs 5 0xa9212130321032a921a9))).map Grid.toRows)
private def box17503_15_gram1621_run8 : Option (Grid 11) := box17503_15_gram1621_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1621_run8_eq : (box17503_15_gram1621_run0.bind (run row17503Orientation.signs 5 0xa9212130321032a921a9)) = box17503_15_gram1621_run8 := by decide +kernel

private theorem box17503_15_gram1621_run : box17503_15_gram1619_right.bind (run row17503Orientation.signs 13 0xa9212130321032a921a993a89276918497a3a94384a1a3814381) = box17503_15_gram1621_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa9212130321032a921a993a89276918497a3a94384a1a3814381 box17503_15_gram1621_run0_eq (box17503_15_gram1621_run8_eq)

def box17503_15_gram1621 : Tree 11 := .close 13 0xa9212130321032a921a993a89276918497a3a94384a1a3814381
private theorem box17503_15_gram1621_checked : box17503_15_gram1621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1619_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1621_run (by decide +kernel)

def box17503_15_gram1619 : Tree 11 := .split 14 0xa251725121a093a875a1a251a94121a091a851a8918484a1a381a081 1 8 (183193870188513) box17503_15_gram1620 box17503_15_gram1621
private theorem box17503_15_gram1619_checked : box17503_15_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1618_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1619_run box17503_15_gram1619_left_eq box17503_15_gram1619_right_eq box17503_15_gram1620_checked box17503_15_gram1621_checked

private def box17503_15_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1618_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a891849084a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1622_run0 : Option (Grid 11) := box17503_15_gram1622_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run0_eq : (box17503_15_gram1618_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a891849084a94384a140a1a381a081a25121a0)) = box17503_15_gram1622_run0 := by decide +kernel

private def box17503_15_gram1622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1622_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a89184))).map Grid.toRows)
private def box17503_15_gram1622_run8 : Option (Grid 11) := box17503_15_gram1622_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run8_eq : (box17503_15_gram1622_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a89184)) = box17503_15_gram1622_run8 := by decide +kernel

private def box17503_15_gram1622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1622_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a941))).map Grid.toRows)
private def box17503_15_gram1622_run16 : Option (Grid 11) := box17503_15_gram1622_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run16_eq : (box17503_15_gram1622_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a941)) = box17503_15_gram1622_run16 := by decide +kernel

private def box17503_15_gram1622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1622_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943))).map Grid.toRows)
private def box17503_15_gram1622_run24 : Option (Grid 11) := box17503_15_gram1622_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run24_eq : (box17503_15_gram1622_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943)) = box17503_15_gram1622_run24 := by decide +kernel

private def box17503_15_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1622_run24.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a92040987296927697629052))).map Grid.toRows)
private def box17503_15_gram1622_run32 : Option (Grid 11) := box17503_15_gram1622_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run32_eq : (box17503_15_gram1622_run24.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a04121a09180a92040987296927697629052)) = box17503_15_gram1622_run32 := by decide +kernel

private def box17503_15_gram1622_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1622_run32.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a041))).map Grid.toRows)
private def box17503_15_gram1622_run40 : Option (Grid 11) := box17503_15_gram1622_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run40_eq : (box17503_15_gram1622_run32.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a271a251a941a041)) = box17503_15_gram1622_run40 := by decide +kernel

private def box17503_15_gram1622_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1622_run40.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_15_gram1622_run48 : Option (Grid 11) := box17503_15_gram1622_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1622_run48_eq : (box17503_15_gram1622_run40.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_15_gram1622_run48 := by decide +kernel

private theorem box17503_15_gram1622_run : box17503_15_gram1618_right.bind (run row17503Orientation.signs 49 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a891849084a94384a140a1a381a081a25121a0) = box17503_15_gram1622_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a891849084a94384a140a1a381a081a25121a0 box17503_15_gram1622_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a89184 box17503_15_gram1622_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a941 box17503_15_gram1622_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943 box17503_15_gram1622_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a092905292a190a1a271a251a941a04121a09180a92040987296927697629052 box17503_15_gram1622_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a092905292a190a1a271a251a941a041 box17503_15_gram1622_run40_eq (box17503_15_gram1622_run48_eq))))))

def box17503_15_gram1622 : Tree 11 := .close 49 0x90a2a092905292a190a1a271a251a941a04121a09180a9204098729692769762905297a192a1a2517251502121a09276a943954397a175a154a14381a2517251a94121a095a893a853a891a851a850a891849084a94384a140a1a381a081a25121a0
private theorem box17503_15_gram1622_checked : box17503_15_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1618_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1622_run (by decide +kernel)

def box17503_15_gram1618 : Tree 11 := .split 18 0xa25121a093a8a943a25121a0a25121a075a193814381a25191a851a884a1a381a081a941 8 10 (-84448490776068) box17503_15_gram1619 box17503_15_gram1622
private theorem box17503_15_gram1618_checked : box17503_15_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1614_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1618_run box17503_15_gram1618_left_eq box17503_15_gram1618_right_eq box17503_15_gram1619_checked box17503_15_gram1622_checked

def box17503_15_gram1614 : Tree 11 := .split 5 0xa0839083a38193818031 1 10 (109005771662428) box17503_15_gram1615 box17503_15_gram1618
private theorem box17503_15_gram1614_checked : box17503_15_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1613_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1614_run box17503_15_gram1614_left_eq box17503_15_gram1614_right_eq box17503_15_gram1615_checked box17503_15_gram1618_checked

private def box17503_15_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1613_right.bind (run row17503Orientation.signs 8 0xa0414031438153a851a884a1a3818031))).map Grid.toRows)
private def box17503_15_gram1623_run0 : Option (Grid 11) := box17503_15_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1623_run0_eq : (box17503_15_gram1613_right.bind (run row17503Orientation.signs 8 0xa0414031438153a851a884a1a3818031)) = box17503_15_gram1623_run0 := by decide +kernel

private theorem box17503_15_gram1623_run : box17503_15_gram1613_right.bind (run row17503Orientation.signs 8 0xa0414031438153a851a884a1a3818031) = box17503_15_gram1623_run0 :=
  box17503_15_gram1623_run0_eq

private def box17503_15_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1623_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1623_left : Option (Grid 11) := box17503_15_gram1623_leftRows.map Grid.ofRows
private theorem box17503_15_gram1623_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1623_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1623_left := by decide +kernel

private def box17503_15_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1623_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1623_right : Option (Grid 11) := box17503_15_gram1623_rightRows.map Grid.ofRows
private theorem box17503_15_gram1623_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1623_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1623_right := by decide +kernel

private theorem box17503_15_gram1624_run : box17503_15_gram1623_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1623_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1623_left

private def box17503_15_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1623_left 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1624_left : Option (Grid 11) := box17503_15_gram1624_leftRows.map Grid.ofRows
private theorem box17503_15_gram1624_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1623_left 0 0 8 10 (-84448490776068) false = box17503_15_gram1624_left := by decide +kernel

private def box17503_15_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1623_left 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1624_right : Option (Grid 11) := box17503_15_gram1624_rightRows.map Grid.ofRows
private theorem box17503_15_gram1624_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1623_left 0 0 8 10 (-84448490776068) true = box17503_15_gram1624_right := by decide +kernel

private def box17503_15_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1624_left.bind (run row17503Orientation.signs 8 0x93a875a1a251a94191a851a884a1a081))).map Grid.toRows)
private def box17503_15_gram1625_run0 : Option (Grid 11) := box17503_15_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1625_run0_eq : (box17503_15_gram1624_left.bind (run row17503Orientation.signs 8 0x93a875a1a251a94191a851a884a1a081)) = box17503_15_gram1625_run0 := by decide +kernel

private theorem box17503_15_gram1625_run : box17503_15_gram1624_left.bind (run row17503Orientation.signs 8 0x93a875a1a251a94191a851a884a1a081) = box17503_15_gram1625_run0 :=
  box17503_15_gram1625_run0_eq

private def box17503_15_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1625_run0 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1625_left : Option (Grid 11) := box17503_15_gram1625_leftRows.map Grid.ofRows
private theorem box17503_15_gram1625_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1625_run0 0 0 1 8 (195128340053689) false = box17503_15_gram1625_left := by decide +kernel

private def box17503_15_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1625_run0 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1625_right : Option (Grid 11) := box17503_15_gram1625_rightRows.map Grid.ofRows
private theorem box17503_15_gram1625_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1625_run0 0 0 1 8 (195128340053689) true = box17503_15_gram1625_right := by decide +kernel

private def box17503_15_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1625_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a887a3a943a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1626_run0 : Option (Grid 11) := box17503_15_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1626_run0_eq : (box17503_15_gram1625_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a887a3a943a3814381a081a251803121a0)) = box17503_15_gram1626_run0 := by decide +kernel

private def box17503_15_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1626_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8))).map Grid.toRows)
private def box17503_15_gram1626_run8 : Option (Grid 11) := box17503_15_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1626_run8_eq : (box17503_15_gram1626_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8)) = box17503_15_gram1626_run8 := by decide +kernel

private theorem box17503_15_gram1626_run : box17503_15_gram1625_left.bind (run row17503Orientation.signs 16 0x927692a1a251725121a097a875a851a887a3a943a3814381a081a251803121a0) = box17503_15_gram1626_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a1a251725121a097a875a851a887a3a943a3814381a081a251803121a0 box17503_15_gram1626_run0_eq (box17503_15_gram1626_run8_eq)

def box17503_15_gram1626 : Tree 11 := .close 16 0x927692a1a251725121a097a875a851a887a3a943a3814381a081a251803121a0
private theorem box17503_15_gram1626_checked : box17503_15_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1625_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1626_run (by decide +kernel)

private def box17503_15_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1625_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3a94384a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1627_run0 : Option (Grid 11) := box17503_15_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1627_run0_eq : (box17503_15_gram1625_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3a94384a1a3814381a081a251803121a0)) = box17503_15_gram1627_run0 := by decide +kernel

private def box17503_15_gram1627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1627_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3))).map Grid.toRows)
private def box17503_15_gram1627_run8 : Option (Grid 11) := box17503_15_gram1627_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1627_run8_eq : (box17503_15_gram1627_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3)) = box17503_15_gram1627_run8 := by decide +kernel

private def box17503_15_gram1627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1627_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5a94392a1))).map Grid.toRows)
private def box17503_15_gram1627_run16 : Option (Grid 11) := box17503_15_gram1627_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1627_run16_eq : (box17503_15_gram1627_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5a94392a1)) = box17503_15_gram1627_run16 := by decide +kernel

private def box17503_15_gram1627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1627_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram1627_run24 : Option (Grid 11) := box17503_15_gram1627_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1627_run24_eq : (box17503_15_gram1627_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram1627_run24 := by decide +kernel

private theorem box17503_15_gram1627_run : box17503_15_gram1625_right.bind (run row17503Orientation.signs 25 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3a94384a1a3814381a081a251803121a0) = box17503_15_gram1627_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3a94384a1a3814381a081a251803121a0 box17503_15_gram1627_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3 box17503_15_gram1627_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a298927682a5a94392a1 box17503_15_gram1627_run16_eq (box17503_15_gram1627_run24_eq)))

def box17503_15_gram1627 : Tree 11 := .close 25 0x321032a921a993a8a298927682a5a94392a1a251725121a097a893a851a8918487a3a94384a1a3814381a081a251803121a0
private theorem box17503_15_gram1627_checked : box17503_15_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1625_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1627_run (by decide +kernel)

def box17503_15_gram1625 : Tree 11 := .split 8 0x93a875a1a251a94191a851a884a1a081 1 8 (195128340053689) box17503_15_gram1626 box17503_15_gram1627
private theorem box17503_15_gram1625_checked : box17503_15_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1624_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1625_run box17503_15_gram1625_left_eq box17503_15_gram1625_right_eq box17503_15_gram1626_checked box17503_15_gram1627_checked

private def box17503_15_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1624_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram1628_run0 : Option (Grid 11) := box17503_15_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1628_run0_eq : (box17503_15_gram1624_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081)) = box17503_15_gram1628_run0 := by decide +kernel

private def box17503_15_gram1628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1628_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a875a154a1))).map Grid.toRows)
private def box17503_15_gram1628_run8 : Option (Grid 11) := box17503_15_gram1628_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1628_run8_eq : (box17503_15_gram1628_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a875a154a1)) = box17503_15_gram1628_run8 := by decide +kernel

private def box17503_15_gram1628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1628_run8.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_15_gram1628_run16 : Option (Grid 11) := box17503_15_gram1628_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1628_run16_eq : (box17503_15_gram1628_run8.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_15_gram1628_run16 := by decide +kernel

private theorem box17503_15_gram1628_run : box17503_15_gram1624_right.bind (run row17503Orientation.signs 19 0xa25121a0a25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081) = box17503_15_gram1628_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081 box17503_15_gram1628_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25121a093a875a154a1 box17503_15_gram1628_run8_eq (box17503_15_gram1628_run16_eq))

private def box17503_15_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1628_run16 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1628_left : Option (Grid 11) := box17503_15_gram1628_leftRows.map Grid.ofRows
private theorem box17503_15_gram1628_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1628_run16 0 0 1 8 (195128340053689) false = box17503_15_gram1628_left := by decide +kernel

private def box17503_15_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1628_run16 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1628_right : Option (Grid 11) := box17503_15_gram1628_rightRows.map Grid.ofRows
private theorem box17503_15_gram1628_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1628_run16 0 0 1 8 (195128340053689) true = box17503_15_gram1628_right := by decide +kernel

private def box17503_15_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1628_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a38143817251))).map Grid.toRows)
private def box17503_15_gram1629_run0 : Option (Grid 11) := box17503_15_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1629_run0_eq : (box17503_15_gram1628_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a38143817251)) = box17503_15_gram1629_run0 := by decide +kernel

private def box17503_15_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1629_run0.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_15_gram1629_run8 : Option (Grid 11) := box17503_15_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1629_run8_eq : (box17503_15_gram1629_run0.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_15_gram1629_run8 := by decide +kernel

private theorem box17503_15_gram1629_run : box17503_15_gram1628_left.bind (run row17503Orientation.signs 12 0x312032a921a993a89276918497a3a94384a1a38143817251) = box17503_15_gram1629_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a89276918497a3a94384a1a38143817251 box17503_15_gram1629_run0_eq (box17503_15_gram1629_run8_eq)

def box17503_15_gram1629 : Tree 11 := .close 12 0x312032a921a993a89276918497a3a94384a1a38143817251
private theorem box17503_15_gram1629_checked : box17503_15_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1628_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1629_run (by decide +kernel)

private def box17503_15_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1628_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a943954384a140a1a3814381a0817251803121a0))).map Grid.toRows)
private def box17503_15_gram1630_run0 : Option (Grid 11) := box17503_15_gram1630_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1630_run0_eq : (box17503_15_gram1628_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a943954384a140a1a3814381a0817251803121a0)) = box17503_15_gram1630_run0 := by decide +kernel

private def box17503_15_gram1630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1630_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a9439543))).map Grid.toRows)
private def box17503_15_gram1630_run8 : Option (Grid 11) := box17503_15_gram1630_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1630_run8_eq : (box17503_15_gram1630_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a9439543)) = box17503_15_gram1630_run8 := by decide +kernel

private def box17503_15_gram1630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1630_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a8))).map Grid.toRows)
private def box17503_15_gram1630_run16 : Option (Grid 11) := box17503_15_gram1630_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1630_run16_eq : (box17503_15_gram1630_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a8)) = box17503_15_gram1630_run16 := by decide +kernel

private def box17503_15_gram1630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1630_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1630_run24 : Option (Grid 11) := box17503_15_gram1630_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1630_run24_eq : (box17503_15_gram1630_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1630_run24 := by decide +kernel

private theorem box17503_15_gram1630_run : box17503_15_gram1628_right.bind (run row17503Orientation.signs 25 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a943954384a140a1a3814381a0817251803121a0) = box17503_15_gram1630_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a943954384a140a1a3814381a0817251803121a0 box17503_15_gram1630_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a9439543 box17503_15_gram1630_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905292a1a251502121a095a893a8 box17503_15_gram1630_run16_eq (box17503_15_gram1630_run24_eq)))

def box17503_15_gram1630 : Tree 11 := .close 25 0x80944093905292a1a251502121a095a893a891a851a850a89276918497a3a943954384a140a1a3814381a0817251803121a0
private theorem box17503_15_gram1630_checked : box17503_15_gram1630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1628_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1630_run (by decide +kernel)

def box17503_15_gram1628 : Tree 11 := .split 19 0xa25121a0a25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081 1 8 (195128340053689) box17503_15_gram1629 box17503_15_gram1630
private theorem box17503_15_gram1628_checked : box17503_15_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1624_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1628_run box17503_15_gram1628_left_eq box17503_15_gram1628_right_eq box17503_15_gram1629_checked box17503_15_gram1630_checked

def box17503_15_gram1624 : Tree 11 := .split 0 0x0 8 10 (-84448490776068) box17503_15_gram1625 box17503_15_gram1628
private theorem box17503_15_gram1624_checked : box17503_15_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1623_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1624_run box17503_15_gram1624_left_eq box17503_15_gram1624_right_eq box17503_15_gram1625_checked box17503_15_gram1628_checked

private def box17503_15_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1623_right.bind (run row17503Orientation.signs 6 0x54a151a891a451a4954354a1))).map Grid.toRows)
private def box17503_15_gram1631_run0 : Option (Grid 11) := box17503_15_gram1631_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1631_run0_eq : (box17503_15_gram1623_right.bind (run row17503Orientation.signs 6 0x54a151a891a451a4954354a1)) = box17503_15_gram1631_run0 := by decide +kernel

private theorem box17503_15_gram1631_run : box17503_15_gram1623_right.bind (run row17503Orientation.signs 6 0x54a151a891a451a4954354a1) = box17503_15_gram1631_run0 :=
  box17503_15_gram1631_run0_eq

private def box17503_15_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1631_run0 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1631_left : Option (Grid 11) := box17503_15_gram1631_leftRows.map Grid.ofRows
private theorem box17503_15_gram1631_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1631_run0 0 0 8 10 (-84448490776068) false = box17503_15_gram1631_left := by decide +kernel

private def box17503_15_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1631_run0 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1631_right : Option (Grid 11) := box17503_15_gram1631_rightRows.map Grid.ofRows
private theorem box17503_15_gram1631_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1631_run0 0 0 8 10 (-84448490776068) true = box17503_15_gram1631_right := by decide +kernel

private def box17503_15_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1631_left.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a941215053a891a851a850a887a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1632_run0 : Option (Grid 11) := box17503_15_gram1632_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1632_run0_eq : (box17503_15_gram1631_left.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a941215053a891a851a850a887a184a1a381a081)) = box17503_15_gram1632_run0 := by decide +kernel

private def box17503_15_gram1632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_run0.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a9412150))).map Grid.toRows)
private def box17503_15_gram1632_run8 : Option (Grid 11) := box17503_15_gram1632_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1632_run8_eq : (box17503_15_gram1632_run0.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a9412150)) = box17503_15_gram1632_run8 := by decide +kernel

private def box17503_15_gram1632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041))).map Grid.toRows)
private def box17503_15_gram1632_run16 : Option (Grid 11) := box17503_15_gram1632_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1632_run16_eq : (box17503_15_gram1632_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041)) = box17503_15_gram1632_run16 := by decide +kernel

private def box17503_15_gram1632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_run16.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1632_run24 : Option (Grid 11) := box17503_15_gram1632_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1632_run24_eq : (box17503_15_gram1632_run16.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a251)) = box17503_15_gram1632_run24 := by decide +kernel

private def box17503_15_gram1632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_run24.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130))).map Grid.toRows)
private def box17503_15_gram1632_run32 : Option (Grid 11) := box17503_15_gram1632_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1632_run32_eq : (box17503_15_gram1632_run24.bind (run row17503Orientation.signs 8 0x3251213032103251213032512130321032512130)) = box17503_15_gram1632_run32 := by decide +kernel

private def box17503_15_gram1632_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_run32.bind (run row17503Orientation.signs 2 0x32512130))).map Grid.toRows)
private def box17503_15_gram1632_run40 : Option (Grid 11) := box17503_15_gram1632_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1632_run40_eq : (box17503_15_gram1632_run32.bind (run row17503Orientation.signs 2 0x32512130)) = box17503_15_gram1632_run40 := by decide +kernel

private theorem box17503_15_gram1632_run : box17503_15_gram1631_left.bind (run row17503Orientation.signs 42 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a941215053a891a851a850a887a184a1a381a081) = box17503_15_gram1632_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a941215053a891a851a850a887a184a1a381a081 box17503_15_gram1632_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a9412150 box17503_15_gram1632_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041 box17503_15_gram1632_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a251 box17503_15_gram1632_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x3251213032103251213032512130321032512130 box17503_15_gram1632_run32_eq (box17503_15_gram1632_run40_eq)))))

private def box17503_15_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1632_run40 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1632_left : Option (Grid 11) := box17503_15_gram1632_leftRows.map Grid.ofRows
private theorem box17503_15_gram1632_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1632_run40 0 0 1 8 (195128340053689) false = box17503_15_gram1632_left := by decide +kernel

private def box17503_15_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1632_run40 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1632_right : Option (Grid 11) := box17503_15_gram1632_rightRows.map Grid.ofRows
private theorem box17503_15_gram1632_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1632_run40 0 0 1 8 (195128340053689) true = box17503_15_gram1632_right := by decide +kernel

private def box17503_15_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_left.bind (run row17503Orientation.signs 8 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a94384a1a3814381a081a251803121303210))).map Grid.toRows)
private def box17503_15_gram1633_run0 : Option (Grid 11) := box17503_15_gram1633_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1633_run0_eq : (box17503_15_gram1632_left.bind (run row17503Orientation.signs 8 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a94384a1a3814381a081a251803121303210)) = box17503_15_gram1633_run0 := by decide +kernel

private def box17503_15_gram1633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1633_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a943))).map Grid.toRows)
private def box17503_15_gram1633_run8 : Option (Grid 11) := box17503_15_gram1633_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1633_run8_eq : (box17503_15_gram1633_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a943)) = box17503_15_gram1633_run8 := by decide +kernel

private def box17503_15_gram1633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1633_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768254429354a192a142a14381a25172514251325121a0))).map Grid.toRows)
private def box17503_15_gram1633_run16 : Option (Grid 11) := box17503_15_gram1633_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1633_run16_eq : (box17503_15_gram1633_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768254429354a192a142a14381a25172514251325121a0)) = box17503_15_gram1633_run16 := by decide +kernel

private def box17503_15_gram1633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1633_run16.bind (run row17503Orientation.signs 7 0x429882a7729692768254429354a1))).map Grid.toRows)
private def box17503_15_gram1633_run24 : Option (Grid 11) := box17503_15_gram1633_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1633_run24_eq : (box17503_15_gram1633_run16.bind (run row17503Orientation.signs 7 0x429882a7729692768254429354a1)) = box17503_15_gram1633_run24 := by decide +kernel

private theorem box17503_15_gram1633_run : box17503_15_gram1632_left.bind (run row17503Orientation.signs 31 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a94384a1a3814381a081a251803121303210) = box17503_15_gram1633_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a94384a1a3814381a081a251803121303210 box17503_15_gram1633_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a943 box17503_15_gram1633_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a7729692768254429354a192a142a14381a25172514251325121a0 box17503_15_gram1633_run16_eq (box17503_15_gram1633_run24_eq)))

def box17503_15_gram1633 : Tree 11 := .close 31 0x429882a7729692768254429354a192a142a14381a25172514251325121a0321097a875a893a851a8918487a3a94384a1a3814381a081a251803121303210
private theorem box17503_15_gram1633_checked : box17503_15_gram1633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1632_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1633_run (by decide +kernel)

private def box17503_15_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1632_right.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a851a8a943a38143813251843121303210))).map Grid.toRows)
private def box17503_15_gram1634_run0 : Option (Grid 11) := box17503_15_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1634_run0_eq : (box17503_15_gram1632_right.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a851a8a943a38143813251843121303210)) = box17503_15_gram1634_run0 := by decide +kernel

private def box17503_15_gram1634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1634_run0.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a8))).map Grid.toRows)
private def box17503_15_gram1634_run8 : Option (Grid 11) := box17503_15_gram1634_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1634_run8_eq : (box17503_15_gram1634_run0.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a8)) = box17503_15_gram1634_run8 := by decide +kernel

private def box17503_15_gram1634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1634_run8.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1))).map Grid.toRows)
private def box17503_15_gram1634_run16 : Option (Grid 11) := box17503_15_gram1634_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1634_run16_eq : (box17503_15_gram1634_run8.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1)) = box17503_15_gram1634_run16 := by decide +kernel

private def box17503_15_gram1634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1634_run16.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a17261435172513251))).map Grid.toRows)
private def box17503_15_gram1634_run24 : Option (Grid 11) := box17503_15_gram1634_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1634_run24_eq : (box17503_15_gram1634_run16.bind (run row17503Orientation.signs 8 0x321021766194325442936453637292a142a17261435172513251)) = box17503_15_gram1634_run24 := by decide +kernel

private def box17503_15_gram1634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1634_run24.bind (run row17503Orientation.signs 5 0x32102176619432544293))).map Grid.toRows)
private def box17503_15_gram1634_run32 : Option (Grid 11) := box17503_15_gram1634_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1634_run32_eq : (box17503_15_gram1634_run24.bind (run row17503Orientation.signs 5 0x32102176619432544293)) = box17503_15_gram1634_run32 := by decide +kernel

private theorem box17503_15_gram1634_run : box17503_15_gram1632_right.bind (run row17503Orientation.signs 37 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a851a8a943a38143813251843121303210) = box17503_15_gram1634_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a851a8a943a38143813251843121303210 box17503_15_gram1634_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a8 box17503_15_gram1634_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1 box17503_15_gram1634_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321021766194325442936453637292a142a17261435172513251 box17503_15_gram1634_run24_eq (box17503_15_gram1634_run32_eq))))

def box17503_15_gram1634 : Tree 11 := .close 37 0x321021766194325442936453637292a142a1726143517251325165212130321093a86194a94375a154a1435132512130321064a953a891a861a851a8a943a38143813251843121303210
private theorem box17503_15_gram1634_checked : box17503_15_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1632_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1634_run (by decide +kernel)

def box17503_15_gram1632 : Tree 11 := .split 42 0x3251213032103251213032512130321032512130325121303210325121a0a25121a0a25121a0a251a041403121a04351a251a041403121a093a854a14351a251a941215053a891a851a850a887a184a1a381a081 1 8 (195128340053689) box17503_15_gram1633 box17503_15_gram1634
private theorem box17503_15_gram1632_checked : box17503_15_gram1632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1631_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1632_run box17503_15_gram1632_left_eq box17503_15_gram1632_right_eq box17503_15_gram1633_checked box17503_15_gram1634_checked

private def box17503_15_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1631_right.bind (run row17503Orientation.signs 8 0xa25121a093a875a154a1a251a941215091a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1635_run0 : Option (Grid 11) := box17503_15_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1635_run0_eq : (box17503_15_gram1631_right.bind (run row17503Orientation.signs 8 0xa25121a093a875a154a1a251a941215091a851a850a884a1a381a081)) = box17503_15_gram1635_run0 := by decide +kernel

private def box17503_15_gram1635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1635_run0.bind (run row17503Orientation.signs 6 0xa25121a093a875a154a1a251))).map Grid.toRows)
private def box17503_15_gram1635_run8 : Option (Grid 11) := box17503_15_gram1635_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1635_run8_eq : (box17503_15_gram1635_run0.bind (run row17503Orientation.signs 6 0xa25121a093a875a154a1a251)) = box17503_15_gram1635_run8 := by decide +kernel

private theorem box17503_15_gram1635_run : box17503_15_gram1631_right.bind (run row17503Orientation.signs 14 0xa25121a093a875a154a1a251a941215091a851a850a884a1a381a081) = box17503_15_gram1635_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a093a875a154a1a251a941215091a851a850a884a1a381a081 box17503_15_gram1635_run0_eq (box17503_15_gram1635_run8_eq)

private def box17503_15_gram1635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1635_run8 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1635_left : Option (Grid 11) := box17503_15_gram1635_leftRows.map Grid.ofRows
private theorem box17503_15_gram1635_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1635_run8 0 0 1 8 (195128340053689) false = box17503_15_gram1635_left := by decide +kernel

private def box17503_15_gram1635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1635_run8 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1635_right : Option (Grid 11) := box17503_15_gram1635_rightRows.map Grid.ofRows
private theorem box17503_15_gram1635_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1635_run8 0 0 1 8 (195128340053689) true = box17503_15_gram1635_right := by decide +kernel

private def box17503_15_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1635_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1636_run0 : Option (Grid 11) := box17503_15_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1636_run0_eq : (box17503_15_gram1635_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a384a1a381a081)) = box17503_15_gram1636_run0 := by decide +kernel

private def box17503_15_gram1636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1636_run0.bind (run row17503Orientation.signs 5 0x927692a1a251725121a0))).map Grid.toRows)
private def box17503_15_gram1636_run8 : Option (Grid 11) := box17503_15_gram1636_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1636_run8_eq : (box17503_15_gram1636_run0.bind (run row17503Orientation.signs 5 0x927692a1a251725121a0)) = box17503_15_gram1636_run8 := by decide +kernel

private theorem box17503_15_gram1636_run : box17503_15_gram1635_left.bind (run row17503Orientation.signs 13 0x927692a1a251725121a097a875a851a8918487a384a1a381a081) = box17503_15_gram1636_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a1a251725121a097a875a851a8918487a384a1a381a081 box17503_15_gram1636_run0_eq (box17503_15_gram1636_run8_eq)

def box17503_15_gram1636 : Tree 11 := .close 13 0x927692a1a251725121a097a875a851a8918487a384a1a381a081
private theorem box17503_15_gram1636_checked : box17503_15_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1635_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1636_run (by decide +kernel)

private def box17503_15_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1635_right.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a94384a140a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1637_run0 : Option (Grid 11) := box17503_15_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1637_run0_eq : (box17503_15_gram1635_right.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a94384a140a1a3814381a081a251803121a0)) = box17503_15_gram1637_run0 := by decide +kernel

private def box17503_15_gram1637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1637_run0.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a943))).map Grid.toRows)
private def box17503_15_gram1637_run8 : Option (Grid 11) := box17503_15_gram1637_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1637_run8_eq : (box17503_15_gram1637_run0.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a943)) = box17503_15_gram1637_run8 := by decide +kernel

private def box17503_15_gram1637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1637_run8.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a8))).map Grid.toRows)
private def box17503_15_gram1637_run16 : Option (Grid 11) := box17503_15_gram1637_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1637_run16_eq : (box17503_15_gram1637_run8.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a8)) = box17503_15_gram1637_run16 := by decide +kernel

private def box17503_15_gram1637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1637_run16.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a1))).map Grid.toRows)
private def box17503_15_gram1637_run24 : Option (Grid 11) := box17503_15_gram1637_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1637_run24_eq : (box17503_15_gram1637_run16.bind (run row17503Orientation.signs 8 0x842082a94098927682a54293a943905292a142a1)) = box17503_15_gram1637_run24 := by decide +kernel

private def box17503_15_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1637_run24.bind (run row17503Orientation.signs 2 0x842082a9))).map Grid.toRows)
private def box17503_15_gram1637_run32 : Option (Grid 11) := box17503_15_gram1637_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1637_run32_eq : (box17503_15_gram1637_run24.bind (run row17503Orientation.signs 2 0x842082a9)) = box17503_15_gram1637_run32 := by decide +kernel

private theorem box17503_15_gram1637_run : box17503_15_gram1635_right.bind (run row17503Orientation.signs 34 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a94384a140a1a3814381a081a251803121a0) = box17503_15_gram1637_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a94384a140a1a3814381a081a251803121a0 box17503_15_gram1637_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a943 box17503_15_gram1637_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a8 box17503_15_gram1637_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x842082a94098927682a54293a943905292a142a1 box17503_15_gram1637_run24_eq (box17503_15_gram1637_run32_eq))))

def box17503_15_gram1637 : Tree 11 := .close 34 0x842082a94098927682a54293a943905292a142a14351a25172514251502121a0321097a895a893a853a891a851a850a887a3a94384a140a1a3814381a081a251803121a0
private theorem box17503_15_gram1637_checked : box17503_15_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1635_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1637_run (by decide +kernel)

def box17503_15_gram1635 : Tree 11 := .split 14 0xa25121a093a875a154a1a251a941215091a851a850a884a1a381a081 1 8 (195128340053689) box17503_15_gram1636 box17503_15_gram1637
private theorem box17503_15_gram1635_checked : box17503_15_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1631_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1635_run box17503_15_gram1635_left_eq box17503_15_gram1635_right_eq box17503_15_gram1636_checked box17503_15_gram1637_checked

def box17503_15_gram1631 : Tree 11 := .split 6 0x54a151a891a451a4954354a1 8 10 (-84448490776068) box17503_15_gram1632 box17503_15_gram1635
private theorem box17503_15_gram1631_checked : box17503_15_gram1631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1623_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1631_run box17503_15_gram1631_left_eq box17503_15_gram1631_right_eq box17503_15_gram1632_checked box17503_15_gram1635_checked

def box17503_15_gram1623 : Tree 11 := .split 8 0xa0414031438153a851a884a1a3818031 1 10 (109005771662428) box17503_15_gram1624 box17503_15_gram1631
private theorem box17503_15_gram1623_checked : box17503_15_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1613_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1623_run box17503_15_gram1623_left_eq box17503_15_gram1623_right_eq box17503_15_gram1624_checked box17503_15_gram1631_checked

def box17503_15_gram1613 : Tree 11 := .split 1 0x91a8 1 8 (189161105121101) box17503_15_gram1614 box17503_15_gram1623
theorem box17503_15_gram1613_checked : box17503_15_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1589_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1613_run box17503_15_gram1613_left_eq box17503_15_gram1613_right_eq box17503_15_gram1614_checked box17503_15_gram1623_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
