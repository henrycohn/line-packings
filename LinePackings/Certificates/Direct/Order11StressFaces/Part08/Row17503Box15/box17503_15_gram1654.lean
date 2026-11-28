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
private theorem box17503_15_gram1654_run : box17503_15_gram1638_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1638_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1638_right

private def box17503_15_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1638_right 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1654_left : Option (Grid 11) := box17503_15_gram1654_leftRows.map Grid.ofRows
private theorem box17503_15_gram1654_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1638_right 0 0 1 8 (189161105121101) false = box17503_15_gram1654_left := by decide +kernel

private def box17503_15_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1638_right 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1654_right : Option (Grid 11) := box17503_15_gram1654_rightRows.map Grid.ofRows
private theorem box17503_15_gram1654_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1638_right 0 0 1 8 (189161105121101) true = box17503_15_gram1654_right := by decide +kernel

private def box17503_15_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1654_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381938143818031))).map Grid.toRows)
private def box17503_15_gram1655_run0 : Option (Grid 11) := box17503_15_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1655_run0_eq : (box17503_15_gram1654_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381938143818031)) = box17503_15_gram1655_run0 := by decide +kernel

private def box17503_15_gram1655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1655_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_15_gram1655_run8 : Option (Grid 11) := box17503_15_gram1655_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1655_run8_eq : (box17503_15_gram1655_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_15_gram1655_run8 := by decide +kernel

private theorem box17503_15_gram1655_run : box17503_15_gram1654_left.bind (run row17503Orientation.signs 9 0x954354a1903153a851a8a381938143818031) = box17503_15_gram1655_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1903153a851a8a381938143818031 box17503_15_gram1655_run0_eq (box17503_15_gram1655_run8_eq)

private def box17503_15_gram1655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1655_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1655_left : Option (Grid 11) := box17503_15_gram1655_leftRows.map Grid.ofRows
private theorem box17503_15_gram1655_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1655_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1655_left := by decide +kernel

private def box17503_15_gram1655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1655_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1655_right : Option (Grid 11) := box17503_15_gram1655_rightRows.map Grid.ofRows
private theorem box17503_15_gram1655_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1655_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1655_right := by decide +kernel

private def box17503_15_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1655_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_15_gram1656_run0 : Option (Grid 11) := box17503_15_gram1656_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1656_run0_eq : (box17503_15_gram1655_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_15_gram1656_run0 := by decide +kernel

private theorem box17503_15_gram1656_run : box17503_15_gram1655_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_15_gram1656_run0 :=
  box17503_15_gram1656_run0_eq

private def box17503_15_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1656_run0 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1656_left : Option (Grid 11) := box17503_15_gram1656_leftRows.map Grid.ofRows
private theorem box17503_15_gram1656_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1656_run0 0 0 8 10 (-84448490776068) false = box17503_15_gram1656_left := by decide +kernel

private def box17503_15_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1656_run0 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1656_right : Option (Grid 11) := box17503_15_gram1656_rightRows.map Grid.ofRows
private theorem box17503_15_gram1656_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1656_run0 0 0 8 10 (-84448490776068) true = box17503_15_gram1656_right := by decide +kernel

private def box17503_15_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1656_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a251a94121a091a851a884a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1657_run0 : Option (Grid 11) := box17503_15_gram1657_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1657_run0_eq : (box17503_15_gram1656_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a251a94121a091a851a884a1a381a081a251)) = box17503_15_gram1657_run0 := by decide +kernel

private def box17503_15_gram1657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1657_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a251))).map Grid.toRows)
private def box17503_15_gram1657_run8 : Option (Grid 11) := box17503_15_gram1657_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1657_run8_eq : (box17503_15_gram1657_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a251)) = box17503_15_gram1657_run8 := by decide +kernel

private theorem box17503_15_gram1657_run : box17503_15_gram1656_left.bind (run row17503Orientation.signs 16 0xa25121a0a25121a0a25121a093a8a251a94121a091a851a884a1a381a081a251) = box17503_15_gram1657_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a25121a093a8a251a94121a091a851a884a1a381a081a251 box17503_15_gram1657_run0_eq (box17503_15_gram1657_run8_eq)

private def box17503_15_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1657_run8 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1657_left : Option (Grid 11) := box17503_15_gram1657_leftRows.map Grid.ofRows
private theorem box17503_15_gram1657_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1657_run8 0 0 1 8 (183193870188513) false = box17503_15_gram1657_left := by decide +kernel

private def box17503_15_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1657_run8 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1657_right : Option (Grid 11) := box17503_15_gram1657_rightRows.map Grid.ofRows
private theorem box17503_15_gram1657_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1657_run8 0 0 1 8 (183193870188513) true = box17503_15_gram1657_right := by decide +kernel

private def box17503_15_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1657_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a095a851a850a89184a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1658_run0 : Option (Grid 11) := box17503_15_gram1658_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1658_run0_eq : (box17503_15_gram1657_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a095a851a850a89184a94384a140a1a3814381a0818031)) = box17503_15_gram1658_run0 := by decide +kernel

private def box17503_15_gram1658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1658_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a095a851a850a8))).map Grid.toRows)
private def box17503_15_gram1658_run8 : Option (Grid 11) := box17503_15_gram1658_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1658_run8_eq : (box17503_15_gram1658_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a095a851a850a8)) = box17503_15_gram1658_run8 := by decide +kernel

private def box17503_15_gram1658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1658_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1658_run16 : Option (Grid 11) := box17503_15_gram1658_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1658_run16_eq : (box17503_15_gram1658_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1658_run16 := by decide +kernel

private theorem box17503_15_gram1658_run : box17503_15_gram1657_left.bind (run row17503Orientation.signs 17 0x8094905292a1a251502121a095a851a850a89184a94384a140a1a3814381a0818031) = box17503_15_gram1658_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a251502121a095a851a850a89184a94384a140a1a3814381a0818031 box17503_15_gram1658_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a251502121a095a851a850a8 box17503_15_gram1658_run8_eq (box17503_15_gram1658_run16_eq))

def box17503_15_gram1658 : Tree 11 := .close 17 0x8094905292a1a251502121a095a851a850a89184a94384a140a1a3814381a0818031
private theorem box17503_15_gram1658_checked : box17503_15_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1657_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1658_run (by decide +kernel)

private def box17503_15_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1657_right.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a184a1a3814381a081a251803121a03210))).map Grid.toRows)
private def box17503_15_gram1659_run0 : Option (Grid 11) := box17503_15_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1659_run0_eq : (box17503_15_gram1657_right.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a184a1a3814381a081a251803121a03210)) = box17503_15_gram1659_run0 := by decide +kernel

private def box17503_15_gram1659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1659_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a1))).map Grid.toRows)
private def box17503_15_gram1659_run8 : Option (Grid 11) := box17503_15_gram1659_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1659_run8_eq : (box17503_15_gram1659_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a1)) = box17503_15_gram1659_run8 := by decide +kernel

private def box17503_15_gram1659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1659_run8.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a097a875a8))).map Grid.toRows)
private def box17503_15_gram1659_run16 : Option (Grid 11) := box17503_15_gram1659_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1659_run16_eq : (box17503_15_gram1659_run8.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a097a875a8)) = box17503_15_gram1659_run16 := by decide +kernel

private def box17503_15_gram1659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1659_run16.bind (run row17503Orientation.signs 7 0x32a7729692763254429354a192a1))).map Grid.toRows)
private def box17503_15_gram1659_run24 : Option (Grid 11) := box17503_15_gram1659_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1659_run24_eq : (box17503_15_gram1659_run16.bind (run row17503Orientation.signs 7 0x32a7729692763254429354a192a1)) = box17503_15_gram1659_run24 := by decide +kernel

private theorem box17503_15_gram1659_run : box17503_15_gram1657_right.bind (run row17503Orientation.signs 31 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a184a1a3814381a081a251803121a03210) = box17503_15_gram1659_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a184a1a3814381a081a251803121a03210 box17503_15_gram1659_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a1 box17503_15_gram1659_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x32a7729692763254429354a192a14381a25172514251325121a097a875a8 box17503_15_gram1659_run16_eq (box17503_15_gram1659_run24_eq)))

def box17503_15_gram1659 : Tree 11 := .close 31 0x32a7729692763254429354a192a14381a25172514251325121a097a875a893a853a891a851a8918487a3a94387a184a1a3814381a081a251803121a03210
private theorem box17503_15_gram1659_checked : box17503_15_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1657_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1659_run (by decide +kernel)

def box17503_15_gram1657 : Tree 11 := .split 16 0xa25121a0a25121a0a25121a093a8a251a94121a091a851a884a1a381a081a251 1 8 (183193870188513) box17503_15_gram1658 box17503_15_gram1659
private theorem box17503_15_gram1657_checked : box17503_15_gram1657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1656_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1657_run box17503_15_gram1657_left_eq box17503_15_gram1657_right_eq box17503_15_gram1658_checked box17503_15_gram1659_checked

private def box17503_15_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1656_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a14381a251a94121a091a851a8918484a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1660_run0 : Option (Grid 11) := box17503_15_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1660_run0_eq : (box17503_15_gram1656_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a14381a251a94121a091a851a8918484a1a381a081a251)) = box17503_15_gram1660_run0 := by decide +kernel

private def box17503_15_gram1660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1660_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a14381a251a941))).map Grid.toRows)
private def box17503_15_gram1660_run8 : Option (Grid 11) := box17503_15_gram1660_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1660_run8_eq : (box17503_15_gram1660_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a875a14381a251a941)) = box17503_15_gram1660_run8 := by decide +kernel

private def box17503_15_gram1660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1660_run8.bind (run row17503Orientation.signs 3 0xa25121a093a8))).map Grid.toRows)
private def box17503_15_gram1660_run16 : Option (Grid 11) := box17503_15_gram1660_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1660_run16_eq : (box17503_15_gram1660_run8.bind (run row17503Orientation.signs 3 0xa25121a093a8)) = box17503_15_gram1660_run16 := by decide +kernel

private theorem box17503_15_gram1660_run : box17503_15_gram1656_right.bind (run row17503Orientation.signs 19 0xa25121a093a8a943a25121a093a875a14381a251a94121a091a851a8918484a1a381a081a251) = box17503_15_gram1660_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121a093a8a943a25121a093a875a14381a251a94121a091a851a8918484a1a381a081a251 box17503_15_gram1660_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a093a8a943a25121a093a875a14381a251a941 box17503_15_gram1660_run8_eq (box17503_15_gram1660_run16_eq))

private def box17503_15_gram1660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1660_run16 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1660_left : Option (Grid 11) := box17503_15_gram1660_leftRows.map Grid.ofRows
private theorem box17503_15_gram1660_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1660_run16 0 0 1 8 (183193870188513) false = box17503_15_gram1660_left := by decide +kernel

private def box17503_15_gram1660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1660_run16 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1660_right : Option (Grid 11) := box17503_15_gram1660_rightRows.map Grid.ofRows
private theorem box17503_15_gram1660_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1660_run16 0 0 1 8 (183193870188513) true = box17503_15_gram1660_right := by decide +kernel

private def box17503_15_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1660_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a38143817251))).map Grid.toRows)
private def box17503_15_gram1661_run0 : Option (Grid 11) := box17503_15_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1661_run0_eq : (box17503_15_gram1660_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a38143817251)) = box17503_15_gram1661_run0 := by decide +kernel

private def box17503_15_gram1661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1661_run0.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_15_gram1661_run8 : Option (Grid 11) := box17503_15_gram1661_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1661_run8_eq : (box17503_15_gram1661_run0.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_15_gram1661_run8 := by decide +kernel

private theorem box17503_15_gram1661_run : box17503_15_gram1660_left.bind (run row17503Orientation.signs 12 0x321032a921a993a89276918497a3a94384a1a38143817251) = box17503_15_gram1661_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a89276918497a3a94384a1a38143817251 box17503_15_gram1661_run0_eq (box17503_15_gram1661_run8_eq)

def box17503_15_gram1661 : Tree 11 := .close 12 0x321032a921a993a89276918497a3a94384a1a38143817251
private theorem box17503_15_gram1661_checked : box17503_15_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1660_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1661_run (by decide +kernel)

private def box17503_15_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1660_right.bind (run row17503Orientation.signs 8 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1a3814381a081a2517251803121a03210))).map Grid.toRows)
private def box17503_15_gram1662_run0 : Option (Grid 11) := box17503_15_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1662_run0_eq : (box17503_15_gram1660_right.bind (run row17503Orientation.signs 8 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1a3814381a081a2517251803121a03210)) = box17503_15_gram1662_run0 := by decide +kernel

private def box17503_15_gram1662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1662_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1))).map Grid.toRows)
private def box17503_15_gram1662_run8 : Option (Grid 11) := box17503_15_gram1662_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1662_run8_eq : (box17503_15_gram1662_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1)) = box17503_15_gram1662_run8 := by decide +kernel

private def box17503_15_gram1662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1662_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a2515021213032a995a893a8))).map Grid.toRows)
private def box17503_15_gram1662_run16 : Option (Grid 11) := box17503_15_gram1662_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1662_run16_eq : (box17503_15_gram1662_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a2515021213032a995a893a8)) = box17503_15_gram1662_run16 := by decide +kernel

private def box17503_15_gram1662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1662_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram1662_run24 : Option (Grid 11) := box17503_15_gram1662_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1662_run24_eq : (box17503_15_gram1662_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram1662_run24 := by decide +kernel

private theorem box17503_15_gram1662_run : box17503_15_gram1660_right.bind (run row17503Orientation.signs 25 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1a3814381a081a2517251803121a03210) = box17503_15_gram1662_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1a3814381a081a2517251803121a03210 box17503_15_gram1662_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1 box17503_15_gram1662_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a1a2515021213032a995a893a8 box17503_15_gram1662_run16_eq (box17503_15_gram1662_run24_eq)))

def box17503_15_gram1662 : Tree 11 := .close 25 0x905292a190a1a2515021213032a995a893a891a851a850a89276918497a3a94384a1a3814381a081a2517251803121a03210
private theorem box17503_15_gram1662_checked : box17503_15_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1660_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1662_run (by decide +kernel)

def box17503_15_gram1660 : Tree 11 := .split 19 0xa25121a093a8a943a25121a093a875a14381a251a94121a091a851a8918484a1a381a081a251 1 8 (183193870188513) box17503_15_gram1661 box17503_15_gram1662
private theorem box17503_15_gram1660_checked : box17503_15_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1656_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1660_run box17503_15_gram1660_left_eq box17503_15_gram1660_right_eq box17503_15_gram1661_checked box17503_15_gram1662_checked

def box17503_15_gram1656 : Tree 11 := .split 1 0xa031 8 10 (-84448490776068) box17503_15_gram1657 box17503_15_gram1660
private theorem box17503_15_gram1656_checked : box17503_15_gram1656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1655_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1656_run box17503_15_gram1656_left_eq box17503_15_gram1656_right_eq box17503_15_gram1657_checked box17503_15_gram1660_checked

private def box17503_15_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1655_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215051a850a891a4a081a031))).map Grid.toRows)
private def box17503_15_gram1663_run0 : Option (Grid 11) := box17503_15_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1663_run0_eq : (box17503_15_gram1655_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215051a850a891a4a081a031)) = box17503_15_gram1663_run0 := by decide +kernel

private def box17503_15_gram1663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1663_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1663_run8 : Option (Grid 11) := box17503_15_gram1663_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1663_run8_eq : (box17503_15_gram1663_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251)) = box17503_15_gram1663_run8 := by decide +kernel

private theorem box17503_15_gram1663_run : box17503_15_gram1655_right.bind (run row17503Orientation.signs 15 0xa25121a0a25121a0a25121a0a25121a0a251215051a850a891a4a081a031) = box17503_15_gram1663_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a0a25121a0a251215051a850a891a4a081a031 box17503_15_gram1663_run0_eq (box17503_15_gram1663_run8_eq)

private def box17503_15_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1663_run8 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1663_left : Option (Grid 11) := box17503_15_gram1663_leftRows.map Grid.ofRows
private theorem box17503_15_gram1663_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1663_run8 0 0 8 10 (-84448490776068) false = box17503_15_gram1663_left := by decide +kernel

private def box17503_15_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1663_run8 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1663_right : Option (Grid 11) := box17503_15_gram1663_rightRows.map Grid.ofRows
private theorem box17503_15_gram1663_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1663_run8 0 0 8 10 (-84448490776068) true = box17503_15_gram1663_right := by decide +kernel

private def box17503_15_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1663_left.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a891a851a884a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1664_run0 : Option (Grid 11) := box17503_15_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run0_eq : (box17503_15_gram1663_left.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a891a851a884a140a1a381a081a25121a0)) = box17503_15_gram1664_run0 := by decide +kernel

private def box17503_15_gram1664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run0.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a8))).map Grid.toRows)
private def box17503_15_gram1664_run8 : Option (Grid 11) := box17503_15_gram1664_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run8_eq : (box17503_15_gram1664_run0.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a8)) = box17503_15_gram1664_run8 := by decide +kernel

private def box17503_15_gram1664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run8.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a8))).map Grid.toRows)
private def box17503_15_gram1664_run16 : Option (Grid 11) := box17503_15_gram1664_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run16_eq : (box17503_15_gram1664_run8.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a8)) = box17503_15_gram1664_run16 := by decide +kernel

private def box17503_15_gram1664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run16.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a2856052325121303210))).map Grid.toRows)
private def box17503_15_gram1664_run24 : Option (Grid 11) := box17503_15_gram1664_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run24_eq : (box17503_15_gram1664_run16.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a2856052325121303210)) = box17503_15_gram1664_run24 := by decide +kernel

private def box17503_15_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run24.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210))).map Grid.toRows)
private def box17503_15_gram1664_run32 : Option (Grid 11) := box17503_15_gram1664_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run32_eq : (box17503_15_gram1664_run24.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210)) = box17503_15_gram1664_run32 := by decide +kernel

private def box17503_15_gram1664_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run32.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a25132515021))).map Grid.toRows)
private def box17503_15_gram1664_run40 : Option (Grid 11) := box17503_15_gram1664_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run40_eq : (box17503_15_gram1664_run32.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a25132515021)) = box17503_15_gram1664_run40 := by decide +kernel

private def box17503_15_gram1664_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run40.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120))).map Grid.toRows)
private def box17503_15_gram1664_run48 : Option (Grid 11) := box17503_15_gram1664_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run48_eq : (box17503_15_gram1664_run40.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120)) = box17503_15_gram1664_run48 := by decide +kernel

private def box17503_15_gram1664_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run48.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451))).map Grid.toRows)
private def box17503_15_gram1664_run56 : Option (Grid 11) := box17503_15_gram1664_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run56_eq : (box17503_15_gram1664_run48.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451)) = box17503_15_gram1664_run56 := by decide +kernel

private def box17503_15_gram1664_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run56.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120))).map Grid.toRows)
private def box17503_15_gram1664_run64 : Option (Grid 11) := box17503_15_gram1664_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run64_eq : (box17503_15_gram1664_run56.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120)) = box17503_15_gram1664_run64 := by decide +kernel

private def box17503_15_gram1664_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run64.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451))).map Grid.toRows)
private def box17503_15_gram1664_run72 : Option (Grid 11) := box17503_15_gram1664_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run72_eq : (box17503_15_gram1664_run64.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451)) = box17503_15_gram1664_run72 := by decide +kernel

private def box17503_15_gram1664_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run72.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a8))).map Grid.toRows)
private def box17503_15_gram1664_run80 : Option (Grid 11) := box17503_15_gram1664_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run80_eq : (box17503_15_gram1664_run72.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a8)) = box17503_15_gram1664_run80 := by decide +kernel

private def box17503_15_gram1664_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run80.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251))).map Grid.toRows)
private def box17503_15_gram1664_run88 : Option (Grid 11) := box17503_15_gram1664_run88Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run88_eq : (box17503_15_gram1664_run80.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251)) = box17503_15_gram1664_run88 := by decide +kernel

private def box17503_15_gram1664_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run88.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172))).map Grid.toRows)
private def box17503_15_gram1664_run96 : Option (Grid 11) := box17503_15_gram1664_run96Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run96_eq : (box17503_15_gram1664_run88.bind (run row17503Orientation.signs 8 0x61a7a697a68586946194718397a287a2649264829172)) = box17503_15_gram1664_run96 := by decide +kernel

private def box17503_15_gram1664_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1664_run96.bind (run row17503Orientation.signs 3 0x61a7a697a685))).map Grid.toRows)
private def box17503_15_gram1664_run104 : Option (Grid 11) := box17503_15_gram1664_run104Rows.map Grid.ofRows
private theorem box17503_15_gram1664_run104_eq : (box17503_15_gram1664_run96.bind (run row17503Orientation.signs 3 0x61a7a697a685)) = box17503_15_gram1664_run104 := by decide +kernel

private theorem box17503_15_gram1664_run : box17503_15_gram1663_left.bind (run row17503Orientation.signs 107 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a891a851a884a140a1a381a081a25121a0) = box17503_15_gram1664_run104 :=
  run_from_eq row17503Orientation.signs 8 99 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a891a851a884a140a1a381a081a25121a0 box17503_15_gram1664_run0_eq (run_from_eq row17503Orientation.signs 8 91 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a8 box17503_15_gram1664_run8_eq (run_from_eq row17503Orientation.signs 8 83 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a8 box17503_15_gram1664_run16_eq (run_from_eq row17503Orientation.signs 8 75 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a2856052325121303210 box17503_15_gram1664_run24_eq (run_from_eq row17503Orientation.signs 8 67 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210 box17503_15_gram1664_run32_eq (run_from_eq row17503Orientation.signs 8 59 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a25132515021 box17503_15_gram1664_run40_eq (run_from_eq row17503Orientation.signs 8 51 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120 box17503_15_gram1664_run48_eq (run_from_eq row17503Orientation.signs 8 43 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451 box17503_15_gram1664_run56_eq (run_from_eq row17503Orientation.signs 8 35 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120 box17503_15_gram1664_run64_eq (run_from_eq row17503Orientation.signs 8 27 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451 box17503_15_gram1664_run72_eq (run_from_eq row17503Orientation.signs 8 19 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a8 box17503_15_gram1664_run80_eq (run_from_eq row17503Orientation.signs 8 11 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251 box17503_15_gram1664_run88_eq (run_from_eq row17503Orientation.signs 8 3 0x61a7a697a68586946194718397a287a2649264829172 box17503_15_gram1664_run96_eq (box17503_15_gram1664_run104_eq)))))))))))))

def box17503_15_gram1664 : Tree 11 := .close 107 0x61a7a697a68586946194718397a287a2649264829172976292a142a16571a2717261a2517251a9416521849091802130321032a861a84296a685a28561948692905292a16451a251a941823165215021918021306120321082a95098a2856194905292a16451a2513251a94165215021918021306120321082a96592905292a1a2513251502121303210325121303210325121303210325121303210a28560523251213032108295619450434351325121a064a995a875a154a192a19081a251a94121a053a891a851a884a140a1a381a081a25121a0
private theorem box17503_15_gram1664_checked : box17503_15_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1663_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1664_run (by decide +kernel)

private def box17503_15_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1663_right.bind (run row17503Orientation.signs 8 0x93a8a25121a0a251a94191a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1665_run0 : Option (Grid 11) := box17503_15_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1665_run0_eq : (box17503_15_gram1663_right.bind (run row17503Orientation.signs 8 0x93a8a25121a0a251a94191a851a884a1a381a081)) = box17503_15_gram1665_run0 := by decide +kernel

private def box17503_15_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1665_run0.bind (run row17503Orientation.signs 2 0x93a8a251))).map Grid.toRows)
private def box17503_15_gram1665_run8 : Option (Grid 11) := box17503_15_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1665_run8_eq : (box17503_15_gram1665_run0.bind (run row17503Orientation.signs 2 0x93a8a251)) = box17503_15_gram1665_run8 := by decide +kernel

private theorem box17503_15_gram1665_run : box17503_15_gram1663_right.bind (run row17503Orientation.signs 10 0x93a8a25121a0a251a94191a851a884a1a381a081) = box17503_15_gram1665_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a25121a0a251a94191a851a884a1a381a081 box17503_15_gram1665_run0_eq (box17503_15_gram1665_run8_eq)

private def box17503_15_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1665_run8 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1665_left : Option (Grid 11) := box17503_15_gram1665_leftRows.map Grid.ofRows
private theorem box17503_15_gram1665_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1665_run8 0 0 1 8 (183193870188513) false = box17503_15_gram1665_left := by decide +kernel

private def box17503_15_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1665_run8 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1665_right : Option (Grid 11) := box17503_15_gram1665_rightRows.map Grid.ofRows
private theorem box17503_15_gram1665_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1665_run8 0 0 1 8 (183193870188513) true = box17503_15_gram1665_right := by decide +kernel

private def box17503_15_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1665_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a851a850a89184a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1666_run0 : Option (Grid 11) := box17503_15_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1666_run0_eq : (box17503_15_gram1665_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a851a850a89184a94384a140a1a3814381a0818031)) = box17503_15_gram1666_run0 := by decide +kernel

private def box17503_15_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1666_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a851a850a8))).map Grid.toRows)
private def box17503_15_gram1666_run8 : Option (Grid 11) := box17503_15_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1666_run8_eq : (box17503_15_gram1666_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a851a850a8)) = box17503_15_gram1666_run8 := by decide +kernel

private def box17503_15_gram1666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1666_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_15_gram1666_run16 : Option (Grid 11) := box17503_15_gram1666_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1666_run16_eq : (box17503_15_gram1666_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_15_gram1666_run16 := by decide +kernel

private theorem box17503_15_gram1666_run : box17503_15_gram1665_left.bind (run row17503Orientation.signs 18 0x80944093905292a1a251502121a093a851a850a89184a94384a140a1a3814381a0818031) = box17503_15_gram1666_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1a251502121a093a851a850a89184a94384a140a1a3814381a0818031 box17503_15_gram1666_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1a251502121a093a851a850a8 box17503_15_gram1666_run8_eq (box17503_15_gram1666_run16_eq))

def box17503_15_gram1666 : Tree 11 := .close 18 0x80944093905292a1a251502121a093a851a850a89184a94384a140a1a3814381a0818031
private theorem box17503_15_gram1666_checked : box17503_15_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1665_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1666_run (by decide +kernel)

private def box17503_15_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1665_right.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3a94387a184a192a1a3814381a25121a0))).map Grid.toRows)
private def box17503_15_gram1667_run0 : Option (Grid 11) := box17503_15_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1667_run0_eq : (box17503_15_gram1665_right.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3a94387a184a192a1a3814381a25121a0)) = box17503_15_gram1667_run0 := by decide +kernel

private def box17503_15_gram1667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1667_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3))).map Grid.toRows)
private def box17503_15_gram1667_run8 : Option (Grid 11) := box17503_15_gram1667_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1667_run8_eq : (box17503_15_gram1667_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3)) = box17503_15_gram1667_run8 := by decide +kernel

private def box17503_15_gram1667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1667_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295a251725121303210))).map Grid.toRows)
private def box17503_15_gram1667_run16 : Option (Grid 11) := box17503_15_gram1667_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1667_run16_eq : (box17503_15_gram1667_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a298927682a58295a251725121303210)) = box17503_15_gram1667_run16 := by decide +kernel

private def box17503_15_gram1667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1667_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_15_gram1667_run24 : Option (Grid 11) := box17503_15_gram1667_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1667_run24_eq : (box17503_15_gram1667_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_15_gram1667_run24 := by decide +kernel

private theorem box17503_15_gram1667_run : box17503_15_gram1665_right.bind (run row17503Orientation.signs 27 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3a94387a184a192a1a3814381a25121a0) = box17503_15_gram1667_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3a94387a184a192a1a3814381a25121a0 box17503_15_gram1667_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3 box17503_15_gram1667_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a298927682a58295a251725121303210 box17503_15_gram1667_run16_eq (box17503_15_gram1667_run24_eq)))

def box17503_15_gram1667 : Tree 11 := .close 27 0x321032a921a9a298927682a58295a25172512130321032a997a895a875a893a851a8918487a3a94387a184a192a1a3814381a25121a0
private theorem box17503_15_gram1667_checked : box17503_15_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1665_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1667_run (by decide +kernel)

def box17503_15_gram1665 : Tree 11 := .split 10 0x93a8a25121a0a251a94191a851a884a1a381a081 1 8 (183193870188513) box17503_15_gram1666 box17503_15_gram1667
private theorem box17503_15_gram1665_checked : box17503_15_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1663_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1665_run box17503_15_gram1665_left_eq box17503_15_gram1665_right_eq box17503_15_gram1666_checked box17503_15_gram1667_checked

def box17503_15_gram1663 : Tree 11 := .split 15 0xa25121a0a25121a0a25121a0a25121a0a251215051a850a891a4a081a031 8 10 (-84448490776068) box17503_15_gram1664 box17503_15_gram1665
private theorem box17503_15_gram1663_checked : box17503_15_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1655_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1663_run box17503_15_gram1663_left_eq box17503_15_gram1663_right_eq box17503_15_gram1664_checked box17503_15_gram1665_checked

def box17503_15_gram1655 : Tree 11 := .split 9 0x954354a1903153a851a8a381938143818031 1 10 (121284412105608) box17503_15_gram1656 box17503_15_gram1663
private theorem box17503_15_gram1655_checked : box17503_15_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1654_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1655_run box17503_15_gram1655_left_eq box17503_15_gram1655_right_eq box17503_15_gram1656_checked box17503_15_gram1663_checked

private def box17503_15_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1654_right.bind (run row17503Orientation.signs 8 0x954354a153a851a887a1a38193814381))).map Grid.toRows)
private def box17503_15_gram1668_run0 : Option (Grid 11) := box17503_15_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1668_run0_eq : (box17503_15_gram1654_right.bind (run row17503Orientation.signs 8 0x954354a153a851a887a1a38193814381)) = box17503_15_gram1668_run0 := by decide +kernel

private theorem box17503_15_gram1668_run : box17503_15_gram1654_right.bind (run row17503Orientation.signs 8 0x954354a153a851a887a1a38193814381) = box17503_15_gram1668_run0 :=
  box17503_15_gram1668_run0_eq

private def box17503_15_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1668_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1668_left : Option (Grid 11) := box17503_15_gram1668_leftRows.map Grid.ofRows
private theorem box17503_15_gram1668_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1668_run0 0 0 1 10 (121284412105608) false = box17503_15_gram1668_left := by decide +kernel

private def box17503_15_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1668_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1668_right : Option (Grid 11) := box17503_15_gram1668_rightRows.map Grid.ofRows
private theorem box17503_15_gram1668_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1668_run0 0 0 1 10 (121284412105608) true = box17503_15_gram1668_right := by decide +kernel

private def box17503_15_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1668_left.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_15_gram1669_run0 : Option (Grid 11) := box17503_15_gram1669_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1669_run0_eq : (box17503_15_gram1668_left.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_15_gram1669_run0 := by decide +kernel

private theorem box17503_15_gram1669_run : box17503_15_gram1668_left.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_15_gram1669_run0 :=
  box17503_15_gram1669_run0_eq

private def box17503_15_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1669_run0 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1669_left : Option (Grid 11) := box17503_15_gram1669_leftRows.map Grid.ofRows
private theorem box17503_15_gram1669_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1669_run0 0 0 8 10 (-84448490776068) false = box17503_15_gram1669_left := by decide +kernel

private def box17503_15_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1669_run0 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1669_right : Option (Grid 11) := box17503_15_gram1669_rightRows.map Grid.ofRows
private theorem box17503_15_gram1669_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1669_run0 0 0 8 10 (-84448490776068) true = box17503_15_gram1669_right := by decide +kernel

private def box17503_15_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1669_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403161944351a251215064a995a85043a94153a891a851a840a1a381a081))).map Grid.toRows)
private def box17503_15_gram1670_run0 : Option (Grid 11) := box17503_15_gram1670_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1670_run0_eq : (box17503_15_gram1669_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403161944351a251215064a995a85043a94153a891a851a840a1a381a081)) = box17503_15_gram1670_run0 := by decide +kernel

private def box17503_15_gram1670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1670_run0.bind (run row17503Orientation.signs 8 0xa25121a0a041403161944351a251215064a995a8))).map Grid.toRows)
private def box17503_15_gram1670_run8 : Option (Grid 11) := box17503_15_gram1670_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1670_run8_eq : (box17503_15_gram1670_run0.bind (run row17503Orientation.signs 8 0xa25121a0a041403161944351a251215064a995a8)) = box17503_15_gram1670_run8 := by decide +kernel

private def box17503_15_gram1670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1670_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_15_gram1670_run16 : Option (Grid 11) := box17503_15_gram1670_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1670_run16_eq : (box17503_15_gram1670_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_15_gram1670_run16 := by decide +kernel

private theorem box17503_15_gram1670_run : box17503_15_gram1669_left.bind (run row17503Orientation.signs 18 0xa25121a0a041403161944351a251215064a995a85043a94153a891a851a840a1a381a081) = box17503_15_gram1670_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a0a041403161944351a251215064a995a85043a94153a891a851a840a1a381a081 box17503_15_gram1670_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a041403161944351a251215064a995a8 box17503_15_gram1670_run8_eq (box17503_15_gram1670_run16_eq))

private def box17503_15_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1670_run16 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1670_left : Option (Grid 11) := box17503_15_gram1670_leftRows.map Grid.ofRows
private theorem box17503_15_gram1670_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1670_run16 0 0 1 8 (195128340053689) false = box17503_15_gram1670_left := by decide +kernel

private def box17503_15_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1670_run16 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1670_right : Option (Grid 11) := box17503_15_gram1670_rightRows.map Grid.ofRows
private theorem box17503_15_gram1670_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1670_run16 0 0 1 8 (195128340053689) true = box17503_15_gram1670_right := by decide +kernel

private def box17503_15_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1670_left.bind (run row17503Orientation.signs 8 0x3210327621766194635464536153635143517251652121306120321075a154a1325121a053a851a8a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1671_run0 : Option (Grid 11) := box17503_15_gram1671_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1671_run0_eq : (box17503_15_gram1670_left.bind (run row17503Orientation.signs 8 0x3210327621766194635464536153635143517251652121306120321075a154a1325121a053a851a8a381a081a251803121a0)) = box17503_15_gram1671_run0 := by decide +kernel

private def box17503_15_gram1671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1671_run0.bind (run row17503Orientation.signs 8 0x3210327621766194635464536153635143517251652121306120321075a154a13251))).map Grid.toRows)
private def box17503_15_gram1671_run8 : Option (Grid 11) := box17503_15_gram1671_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1671_run8_eq : (box17503_15_gram1671_run0.bind (run row17503Orientation.signs 8 0x3210327621766194635464536153635143517251652121306120321075a154a13251)) = box17503_15_gram1671_run8 := by decide +kernel

private def box17503_15_gram1671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1671_run8.bind (run row17503Orientation.signs 8 0x321032762176619463546453615363514351))).map Grid.toRows)
private def box17503_15_gram1671_run16 : Option (Grid 11) := box17503_15_gram1671_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1671_run16_eq : (box17503_15_gram1671_run8.bind (run row17503Orientation.signs 8 0x321032762176619463546453615363514351)) = box17503_15_gram1671_run16 := by decide +kernel

private def box17503_15_gram1671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1671_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram1671_run24 : Option (Grid 11) := box17503_15_gram1671_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1671_run24_eq : (box17503_15_gram1671_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram1671_run24 := by decide +kernel

private theorem box17503_15_gram1671_run : box17503_15_gram1670_left.bind (run row17503Orientation.signs 25 0x3210327621766194635464536153635143517251652121306120321075a154a1325121a053a851a8a381a081a251803121a0) = box17503_15_gram1671_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x3210327621766194635464536153635143517251652121306120321075a154a1325121a053a851a8a381a081a251803121a0 box17503_15_gram1671_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x3210327621766194635464536153635143517251652121306120321075a154a13251 box17503_15_gram1671_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032762176619463546453615363514351 box17503_15_gram1671_run16_eq (box17503_15_gram1671_run24_eq)))

def box17503_15_gram1671 : Tree 11 := .close 25 0x3210327621766194635464536153635143517251652121306120321075a154a1325121a053a851a8a381a081a251803121a0
private theorem box17503_15_gram1671_checked : box17503_15_gram1671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1670_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1671_run (by decide +kernel)

private def box17503_15_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1670_right.bind (run row17503Orientation.signs 8 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0a21091a85198a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1672_run0 : Option (Grid 11) := box17503_15_gram1672_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1672_run0_eq : (box17503_15_gram1670_right.bind (run row17503Orientation.signs 8 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0a21091a85198a381a081a251803121a0)) = box17503_15_gram1672_run0 := by decide +kernel

private def box17503_15_gram1672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1672_run0.bind (run row17503Orientation.signs 8 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0))).map Grid.toRows)
private def box17503_15_gram1672_run8 : Option (Grid 11) := box17503_15_gram1672_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1672_run8_eq : (box17503_15_gram1672_run0.bind (run row17503Orientation.signs 8 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0)) = box17503_15_gram1672_run8 := by decide +kernel

private def box17503_15_gram1672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1672_run8.bind (run row17503Orientation.signs 8 0x32102194429392a142a19381a25132808230))).map Grid.toRows)
private def box17503_15_gram1672_run16 : Option (Grid 11) := box17503_15_gram1672_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1672_run16_eq : (box17503_15_gram1672_run8.bind (run row17503Orientation.signs 8 0x32102194429392a142a19381a25132808230)) = box17503_15_gram1672_run16 := by decide +kernel

private def box17503_15_gram1672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1672_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram1672_run24 : Option (Grid 11) := box17503_15_gram1672_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1672_run24_eq : (box17503_15_gram1672_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram1672_run24 := by decide +kernel

private theorem box17503_15_gram1672_run : box17503_15_gram1670_right.bind (run row17503Orientation.signs 25 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0a21091a85198a381a081a251803121a0) = box17503_15_gram1672_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0a21091a85198a381a081a251803121a0 box17503_15_gram1672_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0 box17503_15_gram1672_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x32102194429392a142a19381a25132808230 box17503_15_gram1672_run16_eq (box17503_15_gram1672_run24_eq)))

def box17503_15_gram1672 : Tree 11 := .close 25 0x32102194429392a142a19381a251328082302130321032a8519882a5a251425121a0a21091a85198a381a081a251803121a0
private theorem box17503_15_gram1672_checked : box17503_15_gram1672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1670_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1672_run (by decide +kernel)

def box17503_15_gram1670 : Tree 11 := .split 18 0xa25121a0a041403161944351a251215064a995a85043a94153a891a851a840a1a381a081 1 8 (195128340053689) box17503_15_gram1671 box17503_15_gram1672
private theorem box17503_15_gram1670_checked : box17503_15_gram1670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1669_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1670_run box17503_15_gram1670_left_eq box17503_15_gram1670_right_eq box17503_15_gram1671_checked box17503_15_gram1672_checked

private def box17503_15_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1669_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351a941503153a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1673_run0 : Option (Grid 11) := box17503_15_gram1673_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1673_run0_eq : (box17503_15_gram1669_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351a941503153a891a851a884a1a381a081)) = box17503_15_gram1673_run0 := by decide +kernel

private def box17503_15_gram1673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1673_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351))).map Grid.toRows)
private def box17503_15_gram1673_run8 : Option (Grid 11) := box17503_15_gram1673_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1673_run8_eq : (box17503_15_gram1673_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351)) = box17503_15_gram1673_run8 := by decide +kernel

private def box17503_15_gram1673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1673_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351))).map Grid.toRows)
private def box17503_15_gram1673_run16 : Option (Grid 11) := box17503_15_gram1673_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1673_run16_eq : (box17503_15_gram1673_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351)) = box17503_15_gram1673_run16 := by decide +kernel

private def box17503_15_gram1673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1673_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1673_run24 : Option (Grid 11) := box17503_15_gram1673_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1673_run24_eq : (box17503_15_gram1673_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_15_gram1673_run24 := by decide +kernel

private theorem box17503_15_gram1673_run : box17503_15_gram1669_right.bind (run row17503Orientation.signs 28 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351a941503153a891a851a884a1a381a081) = box17503_15_gram1673_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351a941503153a891a851a884a1a381a081 box17503_15_gram1673_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351 box17503_15_gram1673_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a285829592a1a251a041403121a04351 box17503_15_gram1673_run16_eq (box17503_15_gram1673_run24_eq)))

private def box17503_15_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1673_run24 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1673_left : Option (Grid 11) := box17503_15_gram1673_leftRows.map Grid.ofRows
private theorem box17503_15_gram1673_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1673_run24 0 0 1 8 (195128340053689) false = box17503_15_gram1673_left := by decide +kernel

private def box17503_15_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1673_run24 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1673_right : Option (Grid 11) := box17503_15_gram1673_rightRows.map Grid.ofRows
private theorem box17503_15_gram1673_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1673_run24 0 0 1 8 (195128340053689) true = box17503_15_gram1673_right := by decide +kernel

private def box17503_15_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1673_left.bind (run row17503Orientation.signs 8 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a94384a140a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1674_run0 : Option (Grid 11) := box17503_15_gram1674_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1674_run0_eq : (box17503_15_gram1673_left.bind (run row17503Orientation.signs 8 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a94384a140a1a3814381a081a251803121a0)) = box17503_15_gram1674_run0 := by decide +kernel

private def box17503_15_gram1674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1674_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a943))).map Grid.toRows)
private def box17503_15_gram1674_run8 : Option (Grid 11) := box17503_15_gram1674_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1674_run8_eq : (box17503_15_gram1674_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a943)) = box17503_15_gram1674_run8 := by decide +kernel

private def box17503_15_gram1674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1674_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a8))).map Grid.toRows)
private def box17503_15_gram1674_run16 : Option (Grid 11) := box17503_15_gram1674_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1674_run16_eq : (box17503_15_gram1674_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a8)) = box17503_15_gram1674_run16 := by decide +kernel

private def box17503_15_gram1674_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1674_run16.bind (run row17503Orientation.signs 7 0x9320321032a993a89276a9439043))).map Grid.toRows)
private def box17503_15_gram1674_run24 : Option (Grid 11) := box17503_15_gram1674_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1674_run24_eq : (box17503_15_gram1674_run16.bind (run row17503Orientation.signs 7 0x9320321032a993a89276a9439043)) = box17503_15_gram1674_run24 := by decide +kernel

private theorem box17503_15_gram1674_run : box17503_15_gram1673_left.bind (run row17503Orientation.signs 31 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a94384a140a1a3814381a081a251803121a0) = box17503_15_gram1674_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a94384a140a1a3814381a081a251803121a0 box17503_15_gram1674_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a943 box17503_15_gram1674_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a8 box17503_15_gram1674_run16_eq (box17503_15_gram1674_run24_eq)))

def box17503_15_gram1674 : Tree 11 := .close 31 0x9320321032a993a89276a9439043905292a14381a2517251502121a097a895a875a893a851a850a8918487a3a94384a140a1a3814381a081a251803121a0
private theorem box17503_15_gram1674_checked : box17503_15_gram1674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1673_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1674_run (by decide +kernel)

private def box17503_15_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1673_right.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a21093a853a851a850a8a943a381a0818031))).map Grid.toRows)
private def box17503_15_gram1675_run0 : Option (Grid 11) := box17503_15_gram1675_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1675_run0_eq : (box17503_15_gram1673_right.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a21093a853a851a850a8a943a381a0818031)) = box17503_15_gram1675_run0 := by decide +kernel

private def box17503_15_gram1675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1675_run0.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a210))).map Grid.toRows)
private def box17503_15_gram1675_run8 : Option (Grid 11) := box17503_15_gram1675_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1675_run8_eq : (box17503_15_gram1675_run0.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a210)) = box17503_15_gram1675_run8 := by decide +kernel

private def box17503_15_gram1675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1675_run8.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a251502121303210))).map Grid.toRows)
private def box17503_15_gram1675_run16 : Option (Grid 11) := box17503_15_gram1675_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1675_run16_eq : (box17503_15_gram1675_run8.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a251502121303210)) = box17503_15_gram1675_run16 := by decide +kernel

private def box17503_15_gram1675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1675_run16.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043))).map Grid.toRows)
private def box17503_15_gram1675_run24 : Option (Grid 11) := box17503_15_gram1675_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1675_run24_eq : (box17503_15_gram1675_run16.bind (run row17503Orientation.signs 8 0xa941a9219280918082302130a210321082a9a09832544293a9439043)) = box17503_15_gram1675_run24 := by decide +kernel

private def box17503_15_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1675_run24.bind (run row17503Orientation.signs 6 0xa941a9219280918082302130))).map Grid.toRows)
private def box17503_15_gram1675_run32 : Option (Grid 11) := box17503_15_gram1675_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1675_run32_eq : (box17503_15_gram1675_run24.bind (run row17503Orientation.signs 6 0xa941a9219280918082302130)) = box17503_15_gram1675_run32 := by decide +kernel

private theorem box17503_15_gram1675_run : box17503_15_gram1673_right.bind (run row17503Orientation.signs 38 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a21093a853a851a850a8a943a381a0818031) = box17503_15_gram1675_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a21093a853a851a850a8a943a381a0818031 box17503_15_gram1675_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a210 box17503_15_gram1675_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a251502121303210 box17503_15_gram1675_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a9219280918082302130a210321082a9a09832544293a9439043 box17503_15_gram1675_run24_eq (box17503_15_gram1675_run32_eq))))

def box17503_15_gram1675 : Tree 11 := .close 38 0xa941a9219280918082302130a210321082a9a09832544293a9439043905292a142a14351a25150212130321095a893a8a94354a14351325121a0a21093a853a851a850a8a943a381a0818031
private theorem box17503_15_gram1675_checked : box17503_15_gram1675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1673_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1675_run (by decide +kernel)

def box17503_15_gram1673 : Tree 11 := .split 28 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a893a854a14351a941503153a891a851a884a1a381a081 1 8 (195128340053689) box17503_15_gram1674 box17503_15_gram1675
private theorem box17503_15_gram1673_checked : box17503_15_gram1673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1669_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1673_run box17503_15_gram1673_left_eq box17503_15_gram1673_right_eq box17503_15_gram1674_checked box17503_15_gram1675_checked

def box17503_15_gram1669 : Tree 11 := .split 2 0x54a151a8 8 10 (-84448490776068) box17503_15_gram1670 box17503_15_gram1673
private theorem box17503_15_gram1669_checked : box17503_15_gram1669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1668_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1669_run box17503_15_gram1669_left_eq box17503_15_gram1669_right_eq box17503_15_gram1670_checked box17503_15_gram1673_checked

private def box17503_15_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1668_right.bind (run row17503Orientation.signs 8 0xa041403121505043435154a153a851a891a451a440a1a381a081a031))).map Grid.toRows)
private def box17503_15_gram1676_run0 : Option (Grid 11) := box17503_15_gram1676_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1676_run0_eq : (box17503_15_gram1668_right.bind (run row17503Orientation.signs 8 0xa041403121505043435154a153a851a891a451a440a1a381a081a031)) = box17503_15_gram1676_run0 := by decide +kernel

private def box17503_15_gram1676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1676_run0.bind (run row17503Orientation.signs 6 0xa041403121505043435154a1))).map Grid.toRows)
private def box17503_15_gram1676_run8 : Option (Grid 11) := box17503_15_gram1676_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1676_run8_eq : (box17503_15_gram1676_run0.bind (run row17503Orientation.signs 6 0xa041403121505043435154a1)) = box17503_15_gram1676_run8 := by decide +kernel

private theorem box17503_15_gram1676_run : box17503_15_gram1668_right.bind (run row17503Orientation.signs 14 0xa041403121505043435154a153a851a891a451a440a1a381a081a031) = box17503_15_gram1676_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa041403121505043435154a153a851a891a451a440a1a381a081a031 box17503_15_gram1676_run0_eq (box17503_15_gram1676_run8_eq)

private def box17503_15_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1676_run8 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1676_left : Option (Grid 11) := box17503_15_gram1676_leftRows.map Grid.ofRows
private theorem box17503_15_gram1676_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1676_run8 0 0 8 10 (-84448490776068) false = box17503_15_gram1676_left := by decide +kernel

private def box17503_15_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1676_run8 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1676_right : Option (Grid 11) := box17503_15_gram1676_rightRows.map Grid.ofRows
private theorem box17503_15_gram1676_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1676_run8 0 0 8 10 (-84448490776068) true = box17503_15_gram1676_right := by decide +kernel

private def box17503_15_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1676_left.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a94121a0a21053a891a851a8a381a081a251))).map Grid.toRows)
private def box17503_15_gram1677_run0 : Option (Grid 11) := box17503_15_gram1677_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1677_run0_eq : (box17503_15_gram1676_left.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a94121a0a21053a891a851a8a381a081a251)) = box17503_15_gram1677_run0 := by decide +kernel

private def box17503_15_gram1677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1677_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a941))).map Grid.toRows)
private def box17503_15_gram1677_run8 : Option (Grid 11) := box17503_15_gram1677_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1677_run8_eq : (box17503_15_gram1677_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a941)) = box17503_15_gram1677_run8 := by decide +kernel

private def box17503_15_gram1677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1677_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a5829592a1))).map Grid.toRows)
private def box17503_15_gram1677_run16 : Option (Grid 11) := box17503_15_gram1677_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1677_run16_eq : (box17503_15_gram1677_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a2512130321032a882a5829592a1)) = box17503_15_gram1677_run16 := by decide +kernel

private def box17503_15_gram1677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1677_run16.bind (run row17503Orientation.signs 5 0x321032942194429392a1))).map Grid.toRows)
private def box17503_15_gram1677_run24 : Option (Grid 11) := box17503_15_gram1677_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1677_run24_eq : (box17503_15_gram1677_run16.bind (run row17503Orientation.signs 5 0x321032942194429392a1)) = box17503_15_gram1677_run24 := by decide +kernel

private theorem box17503_15_gram1677_run : box17503_15_gram1676_left.bind (run row17503Orientation.signs 29 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a94121a0a21053a891a851a8a381a081a251) = box17503_15_gram1677_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a94121a0a21053a891a851a8a381a081a251 box17503_15_gram1677_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a941 box17503_15_gram1677_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032942194429392a142a1a2512130321032a882a5829592a1 box17503_15_gram1677_run16_eq (box17503_15_gram1677_run24_eq)))

def box17503_15_gram1677 : Tree 11 := .close 29 0x321032942194429392a142a1a2512130321032a882a5829592a1a2512130321095a893a842513251a94121a0a21053a891a851a8a381a081a251
private theorem box17503_15_gram1677_checked : box17503_15_gram1677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1676_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1677_run (by decide +kernel)

private def box17503_15_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1676_right.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251a941215053a891a851a850a886a7a381))).map Grid.toRows)
private def box17503_15_gram1678_run0 : Option (Grid 11) := box17503_15_gram1678_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run0_eq : (box17503_15_gram1676_right.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251a941215053a891a851a850a886a7a381)) = box17503_15_gram1678_run0 := by decide +kernel

private def box17503_15_gram1678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1678_run0.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251))).map Grid.toRows)
private def box17503_15_gram1678_run8 : Option (Grid 11) := box17503_15_gram1678_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run8_eq : (box17503_15_gram1678_run0.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251)) = box17503_15_gram1678_run8 := by decide +kernel

private def box17503_15_gram1678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1678_run8.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043))).map Grid.toRows)
private def box17503_15_gram1678_run16 : Option (Grid 11) := box17503_15_gram1678_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run16_eq : (box17503_15_gram1678_run8.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043)) = box17503_15_gram1678_run16 := by decide +kernel

private def box17503_15_gram1678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1678_run16.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a251425132516521213061203210325121303210325121303210))).map Grid.toRows)
private def box17503_15_gram1678_run24 : Option (Grid 11) := box17503_15_gram1678_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run24_eq : (box17503_15_gram1678_run16.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a251425132516521213061203210325121303210325121303210)) = box17503_15_gram1678_run24 := by decide +kernel

private def box17503_15_gram1678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1678_run24.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130))).map Grid.toRows)
private def box17503_15_gram1678_run32 : Option (Grid 11) := box17503_15_gram1678_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run32_eq : (box17503_15_gram1678_run24.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130)) = box17503_15_gram1678_run32 := by decide +kernel

private def box17503_15_gram1678_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1678_run32.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254))).map Grid.toRows)
private def box17503_15_gram1678_run40 : Option (Grid 11) := box17503_15_gram1678_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run40_eq : (box17503_15_gram1678_run32.bind (run row17503Orientation.signs 8 0x3210329421944293914242a1a2512130321042963254)) = box17503_15_gram1678_run40 := by decide +kernel

private def box17503_15_gram1678_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1678_run40.bind (run row17503Orientation.signs 3 0x321032942194))).map Grid.toRows)
private def box17503_15_gram1678_run48 : Option (Grid 11) := box17503_15_gram1678_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1678_run48_eq : (box17503_15_gram1678_run40.bind (run row17503Orientation.signs 3 0x321032942194)) = box17503_15_gram1678_run48 := by decide +kernel

private theorem box17503_15_gram1678_run : box17503_15_gram1676_right.bind (run row17503Orientation.signs 51 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251a941215053a891a851a850a886a7a381) = box17503_15_gram1678_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251a941215053a891a851a850a886a7a381 box17503_15_gram1678_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251 box17503_15_gram1678_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043 box17503_15_gram1678_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x3210329421944293914242a1a2512130321042963254429392a16451a251425132516521213061203210325121303210325121303210 box17503_15_gram1678_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130 box17503_15_gram1678_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x3210329421944293914242a1a2512130321042963254 box17503_15_gram1678_run40_eq (box17503_15_gram1678_run48_eq))))))

def box17503_15_gram1678 : Tree 11 := .close 51 0x3210329421944293914242a1a2512130321042963254429392a16451a2514251325165212130612032103251213032103251213032103295605292a1a25121a0659861945043a041403164a995a893a854a14351a251a941215053a891a851a850a886a7a381
private theorem box17503_15_gram1678_checked : box17503_15_gram1678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1676_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1678_run (by decide +kernel)

def box17503_15_gram1676 : Tree 11 := .split 14 0xa041403121505043435154a153a851a891a451a440a1a381a081a031 8 10 (-84448490776068) box17503_15_gram1677 box17503_15_gram1678
private theorem box17503_15_gram1676_checked : box17503_15_gram1676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1668_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1676_run box17503_15_gram1676_left_eq box17503_15_gram1676_right_eq box17503_15_gram1677_checked box17503_15_gram1678_checked

def box17503_15_gram1668 : Tree 11 := .split 8 0x954354a153a851a887a1a38193814381 1 10 (121284412105608) box17503_15_gram1669 box17503_15_gram1676
private theorem box17503_15_gram1668_checked : box17503_15_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1654_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1668_run box17503_15_gram1668_left_eq box17503_15_gram1668_right_eq box17503_15_gram1669_checked box17503_15_gram1676_checked

def box17503_15_gram1654 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram1655 box17503_15_gram1668
theorem box17503_15_gram1654_checked : box17503_15_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1638_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1654_run box17503_15_gram1654_left_eq box17503_15_gram1654_right_eq box17503_15_gram1655_checked box17503_15_gram1668_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
