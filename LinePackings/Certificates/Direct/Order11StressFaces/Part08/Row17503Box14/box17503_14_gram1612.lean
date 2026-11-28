module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1611_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_14_gram1612_run0 : Option (Grid 11) := box17503_14_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1612_run0_eq : (box17503_14_gram1611_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_14_gram1612_run0 := by decide +kernel

private theorem box17503_14_gram1612_run : box17503_14_gram1611_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_14_gram1612_run0 :=
  box17503_14_gram1612_run0_eq

private def box17503_14_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1612_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1612_left : Option (Grid 11) := box17503_14_gram1612_leftRows.map Grid.ofRows
private theorem box17503_14_gram1612_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1612_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1612_left := by decide +kernel

private def box17503_14_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1612_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1612_right : Option (Grid 11) := box17503_14_gram1612_rightRows.map Grid.ofRows
private theorem box17503_14_gram1612_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1612_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1612_right := by decide +kernel

private def box17503_14_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1612_left.bind (run row17503Orientation.signs 8 0x7453954375a154a14381903153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1613_run0 : Option (Grid 11) := box17503_14_gram1613_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1613_run0_eq : (box17503_14_gram1612_left.bind (run row17503Orientation.signs 8 0x7453954375a154a14381903153a851a884a1a38193818031)) = box17503_14_gram1613_run0 := by decide +kernel

private def box17503_14_gram1613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1613_run0.bind (run row17503Orientation.signs 4 0x7453954375a154a1))).map Grid.toRows)
private def box17503_14_gram1613_run8 : Option (Grid 11) := box17503_14_gram1613_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1613_run8_eq : (box17503_14_gram1613_run0.bind (run row17503Orientation.signs 4 0x7453954375a154a1)) = box17503_14_gram1613_run8 := by decide +kernel

private theorem box17503_14_gram1613_run : box17503_14_gram1612_left.bind (run row17503Orientation.signs 12 0x7453954375a154a14381903153a851a884a1a38193818031) = box17503_14_gram1613_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x7453954375a154a14381903153a851a884a1a38193818031 box17503_14_gram1613_run0_eq (box17503_14_gram1613_run8_eq)

private def box17503_14_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1613_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1613_left : Option (Grid 11) := box17503_14_gram1613_leftRows.map Grid.ofRows
private theorem box17503_14_gram1613_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1613_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1613_left := by decide +kernel

private def box17503_14_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1613_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1613_right : Option (Grid 11) := box17503_14_gram1613_rightRows.map Grid.ofRows
private theorem box17503_14_gram1613_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1613_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1613_right := by decide +kernel

private def box17503_14_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1613_left.bind (run row17503Orientation.signs 8 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a25121a051a89184a94384a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1614_run0 : Option (Grid 11) := box17503_14_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1614_run0_eq : (box17503_14_gram1613_left.bind (run row17503Orientation.signs 8 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a25121a051a89184a94384a1a381a081a251)) = box17503_14_gram1614_run0 := by decide +kernel

private def box17503_14_gram1614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1614_run0.bind (run row17503Orientation.signs 8 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a251))).map Grid.toRows)
private def box17503_14_gram1614_run8 : Option (Grid 11) := box17503_14_gram1614_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1614_run8_eq : (box17503_14_gram1614_run0.bind (run row17503Orientation.signs 8 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a251)) = box17503_14_gram1614_run8 := by decide +kernel

private def box17503_14_gram1614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1614_run8.bind (run row17503Orientation.signs 8 0x93a8a94397a182a093a8a285a94382a0))).map Grid.toRows)
private def box17503_14_gram1614_run16 : Option (Grid 11) := box17503_14_gram1614_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1614_run16_eq : (box17503_14_gram1614_run8.bind (run row17503Orientation.signs 8 0x93a8a94397a182a093a8a285a94382a0)) = box17503_14_gram1614_run16 := by decide +kernel

private theorem box17503_14_gram1614_run : box17503_14_gram1613_left.bind (run row17503Orientation.signs 24 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a25121a051a89184a94384a1a381a081a251) = box17503_14_gram1614_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a25121a051a89184a94384a1a381a081a251 box17503_14_gram1614_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a251 box17503_14_gram1614_run8_eq (box17503_14_gram1614_run16_eq))

private def box17503_14_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1614_run16 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1614_left : Option (Grid 11) := box17503_14_gram1614_leftRows.map Grid.ofRows
private theorem box17503_14_gram1614_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1614_run16 0 0 8 10 (-71218503672276) false = box17503_14_gram1614_left := by decide +kernel

private def box17503_14_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1614_run16 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1614_right : Option (Grid 11) := box17503_14_gram1614_rightRows.map Grid.ofRows
private theorem box17503_14_gram1614_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1614_run16 0 0 8 10 (-71218503672276) true = box17503_14_gram1614_right := by decide +kernel

private def box17503_14_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1614_left.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184908487a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1615_run0 : Option (Grid 11) := box17503_14_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1615_run0_eq : (box17503_14_gram1614_left.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184908487a3a94387a184a140a1a381a081)) = box17503_14_gram1615_run0 := by decide +kernel

private def box17503_14_gram1615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1615_run0.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_14_gram1615_run8 : Option (Grid 11) := box17503_14_gram1615_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1615_run8_eq : (box17503_14_gram1615_run0.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184)) = box17503_14_gram1615_run8 := by decide +kernel

private def box17503_14_gram1615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1615_run8.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a89276a943905292a14381a25172515021))).map Grid.toRows)
private def box17503_14_gram1615_run16 : Option (Grid 11) := box17503_14_gram1615_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1615_run16_eq : (box17503_14_gram1615_run8.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a89276a943905292a14381a25172515021)) = box17503_14_gram1615_run16 := by decide +kernel

private def box17503_14_gram1615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1615_run16.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a8))).map Grid.toRows)
private def box17503_14_gram1615_run24 : Option (Grid 11) := box17503_14_gram1615_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1615_run24_eq : (box17503_14_gram1615_run16.bind (run row17503Orientation.signs 8 0xa941a921918091302130321032a921a993a8)) = box17503_14_gram1615_run24 := by decide +kernel

private def box17503_14_gram1615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1615_run24.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_14_gram1615_run32 : Option (Grid 11) := box17503_14_gram1615_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1615_run32_eq : (box17503_14_gram1615_run24.bind (run row17503Orientation.signs 1 0xa941)) = box17503_14_gram1615_run32 := by decide +kernel

private theorem box17503_14_gram1615_run : box17503_14_gram1614_left.bind (run row17503Orientation.signs 33 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184908487a3a94387a184a140a1a381a081) = box17503_14_gram1615_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184908487a3a94387a184a140a1a381a081 box17503_14_gram1615_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184 box17503_14_gram1615_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a921918091302130321032a921a993a89276a943905292a14381a25172515021 box17503_14_gram1615_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a921918091302130321032a921a993a8 box17503_14_gram1615_run24_eq (box17503_14_gram1615_run32_eq))))

def box17503_14_gram1615 : Tree 11 := .close 33 0xa941a921918091302130321032a921a993a89276a943905292a14381a2517251502121a097a893a891a851a850a8a2859184908487a3a94387a184a140a1a381a081
private theorem box17503_14_gram1615_checked : box17503_14_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1614_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1615_run (by decide +kernel)

private def box17503_14_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1614_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285918487a3a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1616_run0 : Option (Grid 11) := box17503_14_gram1616_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1616_run0_eq : (box17503_14_gram1614_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285918487a3a94387a184a1a381a08182a0)) = box17503_14_gram1616_run0 := by decide +kernel

private def box17503_14_gram1616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1616_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285))).map Grid.toRows)
private def box17503_14_gram1616_run8 : Option (Grid 11) := box17503_14_gram1616_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1616_run8_eq : (box17503_14_gram1616_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285)) = box17503_14_gram1616_run8 := by decide +kernel

private def box17503_14_gram1616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1616_run8.bind (run row17503Orientation.signs 7 0x21a9a29882a721a772969276a285))).map Grid.toRows)
private def box17503_14_gram1616_run16 : Option (Grid 11) := box17503_14_gram1616_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1616_run16_eq : (box17503_14_gram1616_run8.bind (run row17503Orientation.signs 7 0x21a9a29882a721a772969276a285)) = box17503_14_gram1616_run16 := by decide +kernel

private theorem box17503_14_gram1616_run : box17503_14_gram1614_right.bind (run row17503Orientation.signs 23 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285918487a3a94387a184a1a381a08182a0) = box17503_14_gram1616_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285918487a3a94387a184a1a381a08182a0 box17503_14_gram1616_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285 box17503_14_gram1616_run8_eq (box17503_14_gram1616_run16_eq))

def box17503_14_gram1616 : Tree 11 := .close 23 0x21a9a29882a721a772969276a28592a1a251725182a021a097a851a8a285918487a3a94387a184a1a381a08182a0
private theorem box17503_14_gram1616_checked : box17503_14_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1614_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1616_run (by decide +kernel)

def box17503_14_gram1614 : Tree 11 := .split 24 0x93a8a94397a182a093a8a285a94382a0a25121a0a25121a093a875a14381a25121a051a89184a94384a1a381a081a251 8 10 (-71218503672276) box17503_14_gram1615 box17503_14_gram1616
private theorem box17503_14_gram1614_checked : box17503_14_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1613_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1614_run box17503_14_gram1614_left_eq box17503_14_gram1614_right_eq box17503_14_gram1615_checked box17503_14_gram1616_checked

private def box17503_14_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1613_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a9434381a251215051a850a884a174a1a381a081))).map Grid.toRows)
private def box17503_14_gram1617_run0 : Option (Grid 11) := box17503_14_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1617_run0_eq : (box17503_14_gram1613_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a9434381a251215051a850a884a174a1a381a081)) = box17503_14_gram1617_run0 := by decide +kernel

private def box17503_14_gram1617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1617_run0.bind (run row17503Orientation.signs 5 0xa25121a093a8a9434381))).map Grid.toRows)
private def box17503_14_gram1617_run8 : Option (Grid 11) := box17503_14_gram1617_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1617_run8_eq : (box17503_14_gram1617_run0.bind (run row17503Orientation.signs 5 0xa25121a093a8a9434381)) = box17503_14_gram1617_run8 := by decide +kernel

private theorem box17503_14_gram1617_run : box17503_14_gram1613_right.bind (run row17503Orientation.signs 13 0xa25121a093a8a9434381a251215051a850a884a174a1a381a081) = box17503_14_gram1617_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a093a8a9434381a251215051a850a884a174a1a381a081 box17503_14_gram1617_run0_eq (box17503_14_gram1617_run8_eq)

private def box17503_14_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1617_run8 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1617_left : Option (Grid 11) := box17503_14_gram1617_leftRows.map Grid.ofRows
private theorem box17503_14_gram1617_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1617_run8 0 0 8 10 (-71218503672276) false = box17503_14_gram1617_left := by decide +kernel

private def box17503_14_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1617_run8 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1617_right : Option (Grid 11) := box17503_14_gram1617_rightRows.map Grid.ofRows
private theorem box17503_14_gram1617_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1617_run8 0 0 8 10 (-71218503672276) true = box17503_14_gram1617_right := by decide +kernel

private def box17503_14_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1617_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1618_run0 : Option (Grid 11) := box17503_14_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run0_eq : (box17503_14_gram1617_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3a94387a184a140a1a381a081a25121a0)) = box17503_14_gram1618_run0 := by decide +kernel

private def box17503_14_gram1618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3))).map Grid.toRows)
private def box17503_14_gram1618_run8 : Option (Grid 11) := box17503_14_gram1618_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run8_eq : (box17503_14_gram1618_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3)) = box17503_14_gram1618_run8 := by decide +kernel

private def box17503_14_gram1618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a251))).map Grid.toRows)
private def box17503_14_gram1618_run16 : Option (Grid 11) := box17503_14_gram1618_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run16_eq : (box17503_14_gram1618_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a251)) = box17503_14_gram1618_run16 := by decide +kernel

private def box17503_14_gram1618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a0))).map Grid.toRows)
private def box17503_14_gram1618_run24 : Option (Grid 11) := box17503_14_gram1618_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run24_eq : (box17503_14_gram1618_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a0)) = box17503_14_gram1618_run24 := by decide +kernel

private def box17503_14_gram1618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a09180))).map Grid.toRows)
private def box17503_14_gram1618_run32 : Option (Grid 11) := box17503_14_gram1618_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run32_eq : (box17503_14_gram1618_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a09180)) = box17503_14_gram1618_run32 := by decide +kernel

private def box17503_14_gram1618_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a87296))).map Grid.toRows)
private def box17503_14_gram1618_run40 : Option (Grid 11) := box17503_14_gram1618_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run40_eq : (box17503_14_gram1618_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a87296)) = box17503_14_gram1618_run40 := by decide +kernel

private def box17503_14_gram1618_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run40.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1))).map Grid.toRows)
private def box17503_14_gram1618_run48 : Option (Grid 11) := box17503_14_gram1618_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run48_eq : (box17503_14_gram1618_run40.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1)) = box17503_14_gram1618_run48 := by decide +kernel

private def box17503_14_gram1618_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run48.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a0))).map Grid.toRows)
private def box17503_14_gram1618_run56 : Option (Grid 11) := box17503_14_gram1618_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run56_eq : (box17503_14_gram1618_run48.bind (run row17503Orientation.signs 8 0xa251a2412130321032542154429392a14381a251a94121a0)) = box17503_14_gram1618_run56 := by decide +kernel

private def box17503_14_gram1618_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1618_run56.bind (run row17503Orientation.signs 4 0xa251a24121303210))).map Grid.toRows)
private def box17503_14_gram1618_run64 : Option (Grid 11) := box17503_14_gram1618_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1618_run64_eq : (box17503_14_gram1618_run56.bind (run row17503Orientation.signs 4 0xa251a24121303210)) = box17503_14_gram1618_run64 := by decide +kernel

private theorem box17503_14_gram1618_run : box17503_14_gram1617_left.bind (run row17503Orientation.signs 68 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3a94387a184a140a1a381a081a25121a0) = box17503_14_gram1618_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3a94387a184a140a1a381a081a25121a0 box17503_14_gram1618_run0_eq (run_from_eq row17503Orientation.signs 8 52 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3 box17503_14_gram1618_run8_eq (run_from_eq row17503Orientation.signs 8 44 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a251 box17503_14_gram1618_run16_eq (run_from_eq row17503Orientation.signs 8 36 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a0 box17503_14_gram1618_run24_eq (run_from_eq row17503Orientation.signs 8 28 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a09180 box17503_14_gram1618_run32_eq (run_from_eq row17503Orientation.signs 8 20 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a87296 box17503_14_gram1618_run40_eq (run_from_eq row17503Orientation.signs 8 12 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1 box17503_14_gram1618_run48_eq (run_from_eq row17503Orientation.signs 8 4 0xa251a2412130321032542154429392a14381a251a94121a0 box17503_14_gram1618_run56_eq (box17503_14_gram1618_run64_eq))))))))

def box17503_14_gram1618 : Tree 11 := .close 68 0xa251a2412130321032542154429392a14381a251a94121a084909180321093a84276a285905292a1a2517251a94121a0918064a995a872968295905292a1a251a941502121a0918095a8a9439043905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a8918487a3a94387a184a140a1a381a081a25121a0
private theorem box17503_14_gram1618_checked : box17503_14_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1617_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1618_run (by decide +kernel)

private def box17503_14_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1617_right.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285918487a3a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1619_run0 : Option (Grid 11) := box17503_14_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1619_run0_eq : (box17503_14_gram1617_right.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285918487a3a94384a140a1a381a08182a0)) = box17503_14_gram1619_run0 := by decide +kernel

private def box17503_14_gram1619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1619_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1619_run8 : Option (Grid 11) := box17503_14_gram1619_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1619_run8_eq : (box17503_14_gram1619_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285)) = box17503_14_gram1619_run8 := by decide +kernel

private def box17503_14_gram1619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1619_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1))).map Grid.toRows)
private def box17503_14_gram1619_run16 : Option (Grid 11) := box17503_14_gram1619_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1619_run16_eq : (box17503_14_gram1619_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1)) = box17503_14_gram1619_run16 := by decide +kernel

private def box17503_14_gram1619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1619_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a0))).map Grid.toRows)
private def box17503_14_gram1619_run24 : Option (Grid 11) := box17503_14_gram1619_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1619_run24_eq : (box17503_14_gram1619_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a0)) = box17503_14_gram1619_run24 := by decide +kernel

private def box17503_14_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1619_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a041918042984098729692768295))).map Grid.toRows)
private def box17503_14_gram1619_run32 : Option (Grid 11) := box17503_14_gram1619_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1619_run32_eq : (box17503_14_gram1619_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251a941a041918042984098729692768295)) = box17503_14_gram1619_run32 := by decide +kernel

private def box17503_14_gram1619_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1619_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251))).map Grid.toRows)
private def box17503_14_gram1619_run40 : Option (Grid 11) := box17503_14_gram1619_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1619_run40_eq : (box17503_14_gram1619_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a2714251)) = box17503_14_gram1619_run40 := by decide +kernel

private theorem box17503_14_gram1619_run : box17503_14_gram1617_right.bind (run row17503Orientation.signs 48 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285918487a3a94384a140a1a381a08182a0) = box17503_14_gram1619_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285918487a3a94384a140a1a381a08182a0 box17503_14_gram1619_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285 box17503_14_gram1619_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1 box17503_14_gram1619_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a0 box17503_14_gram1619_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504292a190a150a140a1a2714251a941a041918042984098729692768295 box17503_14_gram1619_run32_eq (box17503_14_gram1619_run40_eq)))))

def box17503_14_gram1619 : Tree 11 := .close 48 0x9052504292a190a150a140a1a2714251a941a04191804298409872969276829592859043905292a1a251725182a021a097a895a893a8a285a943504375a154a1438182a093a853a891a851a850a8a285918487a3a94384a140a1a381a08182a0
private theorem box17503_14_gram1619_checked : box17503_14_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1617_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1619_run (by decide +kernel)

def box17503_14_gram1617 : Tree 11 := .split 13 0xa25121a093a8a9434381a251215051a850a884a174a1a381a081 8 10 (-71218503672276) box17503_14_gram1618 box17503_14_gram1619
private theorem box17503_14_gram1617_checked : box17503_14_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1613_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1617_run box17503_14_gram1617_left_eq box17503_14_gram1617_right_eq box17503_14_gram1618_checked box17503_14_gram1619_checked

def box17503_14_gram1613 : Tree 11 := .split 12 0x7453954375a154a14381903153a851a884a1a38193818031 1 10 (120531725100087) box17503_14_gram1614 box17503_14_gram1617
private theorem box17503_14_gram1613_checked : box17503_14_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1612_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1613_run box17503_14_gram1613_left_eq box17503_14_gram1613_right_eq box17503_14_gram1614_checked box17503_14_gram1617_checked

private def box17503_14_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1612_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram1620_run0 : Option (Grid 11) := box17503_14_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1620_run0_eq : (box17503_14_gram1612_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031)) = box17503_14_gram1620_run0 := by decide +kernel

private def box17503_14_gram1620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1620_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_14_gram1620_run8 : Option (Grid 11) := box17503_14_gram1620_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1620_run8_eq : (box17503_14_gram1620_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_14_gram1620_run8 := by decide +kernel

private theorem box17503_14_gram1620_run : box17503_14_gram1612_right.bind (run row17503Orientation.signs 10 0x954354a19381438153a891a851a884a1a3818031) = box17503_14_gram1620_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a19381438153a891a851a884a1a3818031 box17503_14_gram1620_run0_eq (box17503_14_gram1620_run8_eq)

private def box17503_14_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1620_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1620_left : Option (Grid 11) := box17503_14_gram1620_leftRows.map Grid.ofRows
private theorem box17503_14_gram1620_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1620_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1620_left := by decide +kernel

private def box17503_14_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1620_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1620_right : Option (Grid 11) := box17503_14_gram1620_rightRows.map Grid.ofRows
private theorem box17503_14_gram1620_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1620_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1620_right := by decide +kernel

private theorem box17503_14_gram1621_run : box17503_14_gram1620_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1620_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1620_left

private def box17503_14_gram1621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1620_left 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1621_left : Option (Grid 11) := box17503_14_gram1621_leftRows.map Grid.ofRows
private theorem box17503_14_gram1621_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1620_left 0 0 8 10 (-71218503672276) false = box17503_14_gram1621_left := by decide +kernel

private def box17503_14_gram1621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1620_left 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1621_right : Option (Grid 11) := box17503_14_gram1621_rightRows.map Grid.ofRows
private theorem box17503_14_gram1621_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1620_left 0 0 8 10 (-71218503672276) true = box17503_14_gram1621_right := by decide +kernel

private def box17503_14_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1621_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a095a893a8a9434351a25154a153a851a850a887a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1622_run0 : Option (Grid 11) := box17503_14_gram1622_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1622_run0_eq : (box17503_14_gram1621_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a095a893a8a9434351a25154a153a851a850a887a184a1a381a081)) = box17503_14_gram1622_run0 := by decide +kernel

private def box17503_14_gram1622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1622_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a095a893a8a9434351a251))).map Grid.toRows)
private def box17503_14_gram1622_run8 : Option (Grid 11) := box17503_14_gram1622_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1622_run8_eq : (box17503_14_gram1622_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a095a893a8a9434351a251)) = box17503_14_gram1622_run8 := by decide +kernel

private def box17503_14_gram1622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1622_run8.bind (run row17503Orientation.signs 3 0xa25121a093a8))).map Grid.toRows)
private def box17503_14_gram1622_run16 : Option (Grid 11) := box17503_14_gram1622_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1622_run16_eq : (box17503_14_gram1622_run8.bind (run row17503Orientation.signs 3 0xa25121a093a8)) = box17503_14_gram1622_run16 := by decide +kernel

private theorem box17503_14_gram1622_run : box17503_14_gram1621_left.bind (run row17503Orientation.signs 19 0xa25121a093a8a943a25121a095a893a8a9434351a25154a153a851a850a887a184a1a381a081) = box17503_14_gram1622_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121a093a8a943a25121a095a893a8a9434351a25154a153a851a850a887a184a1a381a081 box17503_14_gram1622_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a093a8a943a25121a095a893a8a9434351a251 box17503_14_gram1622_run8_eq (box17503_14_gram1622_run16_eq))

private def box17503_14_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1622_run16 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1622_left : Option (Grid 11) := box17503_14_gram1622_leftRows.map Grid.ofRows
private theorem box17503_14_gram1622_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1622_run16 0 0 1 8 (194676495040075) false = box17503_14_gram1622_left := by decide +kernel

private def box17503_14_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1622_run16 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1622_right : Option (Grid 11) := box17503_14_gram1622_rightRows.map Grid.ofRows
private theorem box17503_14_gram1622_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1622_run16 0 0 1 8 (194676495040075) true = box17503_14_gram1622_right := by decide +kernel

private def box17503_14_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1622_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1a3814381a081a2514251803121a03210))).map Grid.toRows)
private def box17503_14_gram1623_run0 : Option (Grid 11) := box17503_14_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1623_run0_eq : (box17503_14_gram1622_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1a3814381a081a2514251803121a03210)) = box17503_14_gram1623_run0 := by decide +kernel

private def box17503_14_gram1623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1623_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1))).map Grid.toRows)
private def box17503_14_gram1623_run8 : Option (Grid 11) := box17503_14_gram1623_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1623_run8_eq : (box17503_14_gram1623_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1)) = box17503_14_gram1623_run8 := by decide +kernel

private def box17503_14_gram1623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1623_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296))).map Grid.toRows)
private def box17503_14_gram1623_run16 : Option (Grid 11) := box17503_14_gram1623_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1623_run16_eq : (box17503_14_gram1623_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296)) = box17503_14_gram1623_run16 := by decide +kernel

private def box17503_14_gram1623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1623_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251))).map Grid.toRows)
private def box17503_14_gram1623_run24 : Option (Grid 11) := box17503_14_gram1623_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1623_run24_eq : (box17503_14_gram1623_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251)) = box17503_14_gram1623_run24 := by decide +kernel

private theorem box17503_14_gram1623_run : box17503_14_gram1622_left.bind (run row17503Orientation.signs 32 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1a3814381a081a2514251803121a03210) = box17503_14_gram1623_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1a3814381a081a2514251803121a03210 box17503_14_gram1623_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1 box17503_14_gram1623_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296 box17503_14_gram1623_run16_eq (box17503_14_gram1623_run24_eq)))

def box17503_14_gram1623 : Tree 11 := .close 32 0x907370929762905292a190a1a2517251502121a097a875a893a851a870a87296918497a387a3a9439243905284a192a1a3814381a081a2514251803121a03210
private theorem box17503_14_gram1623_checked : box17503_14_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1622_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1623_run (by decide +kernel)

private def box17503_14_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1622_right.bind (run row17503Orientation.signs 8 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a94387a184a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1624_run0 : Option (Grid 11) := box17503_14_gram1624_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1624_run0_eq : (box17503_14_gram1622_right.bind (run row17503Orientation.signs 8 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a94387a184a1a3814381a081a251803121a0)) = box17503_14_gram1624_run0 := by decide +kernel

private def box17503_14_gram1624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1624_run0.bind (run row17503Orientation.signs 8 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a943))).map Grid.toRows)
private def box17503_14_gram1624_run8 : Option (Grid 11) := box17503_14_gram1624_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1624_run8_eq : (box17503_14_gram1624_run0.bind (run row17503Orientation.signs 8 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a943)) = box17503_14_gram1624_run8 := by decide +kernel

private def box17503_14_gram1624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1624_run8.bind (run row17503Orientation.signs 8 0x429882a772969276829592a142a1a2517251425121a0))).map Grid.toRows)
private def box17503_14_gram1624_run16 : Option (Grid 11) := box17503_14_gram1624_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1624_run16_eq : (box17503_14_gram1624_run8.bind (run row17503Orientation.signs 8 0x429882a772969276829592a142a1a2517251425121a0)) = box17503_14_gram1624_run16 := by decide +kernel

private def box17503_14_gram1624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1624_run16.bind (run row17503Orientation.signs 3 0x429882a77296))).map Grid.toRows)
private def box17503_14_gram1624_run24 : Option (Grid 11) := box17503_14_gram1624_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1624_run24_eq : (box17503_14_gram1624_run16.bind (run row17503Orientation.signs 3 0x429882a77296)) = box17503_14_gram1624_run24 := by decide +kernel

private theorem box17503_14_gram1624_run : box17503_14_gram1622_right.bind (run row17503Orientation.signs 27 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a94387a184a1a3814381a081a251803121a0) = box17503_14_gram1624_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a94387a184a1a3814381a081a251803121a0 box17503_14_gram1624_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a943 box17503_14_gram1624_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a772969276829592a142a1a2517251425121a0 box17503_14_gram1624_run16_eq (box17503_14_gram1624_run24_eq)))

def box17503_14_gram1624 : Tree 11 := .close 27 0x429882a772969276829592a142a1a2517251425121a097a895a875a891a851a8918487a3a94387a184a1a3814381a081a251803121a0
private theorem box17503_14_gram1624_checked : box17503_14_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1622_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1624_run (by decide +kernel)

def box17503_14_gram1622 : Tree 11 := .split 19 0xa25121a093a8a943a25121a095a893a8a9434351a25154a153a851a850a887a184a1a381a081 1 8 (194676495040075) box17503_14_gram1623 box17503_14_gram1624
private theorem box17503_14_gram1622_checked : box17503_14_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1621_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1622_run box17503_14_gram1622_left_eq box17503_14_gram1622_right_eq box17503_14_gram1623_checked box17503_14_gram1624_checked

private def box17503_14_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1621_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0a25121a093a8a25121a0a94375a14381a25151a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1625_run0 : Option (Grid 11) := box17503_14_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1625_run0_eq : (box17503_14_gram1621_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0a25121a093a8a25121a0a94375a14381a25151a884a1a381a081)) = box17503_14_gram1625_run0 := by decide +kernel

private def box17503_14_gram1625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1625_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0a25121a093a8a25121a0))).map Grid.toRows)
private def box17503_14_gram1625_run8 : Option (Grid 11) := box17503_14_gram1625_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1625_run8_eq : (box17503_14_gram1625_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0a25121a093a8a25121a0)) = box17503_14_gram1625_run8 := by decide +kernel

private def box17503_14_gram1625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1625_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_14_gram1625_run16 : Option (Grid 11) := box17503_14_gram1625_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1625_run16_eq : (box17503_14_gram1625_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_14_gram1625_run16 := by decide +kernel

private theorem box17503_14_gram1625_run : box17503_14_gram1621_right.bind (run row17503Orientation.signs 17 0x93a8a943a25121a0a25121a093a8a25121a0a94375a14381a25151a884a1a381a081) = box17503_14_gram1625_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a943a25121a0a25121a093a8a25121a0a94375a14381a25151a884a1a381a081 box17503_14_gram1625_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a943a25121a0a25121a093a8a25121a0 box17503_14_gram1625_run8_eq (box17503_14_gram1625_run16_eq))

private def box17503_14_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1625_run16 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1625_left : Option (Grid 11) := box17503_14_gram1625_leftRows.map Grid.ofRows
private theorem box17503_14_gram1625_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1625_run16 0 0 1 8 (194676495040075) false = box17503_14_gram1625_left := by decide +kernel

private def box17503_14_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1625_run16 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1625_right : Option (Grid 11) := box17503_14_gram1625_rightRows.map Grid.ofRows
private theorem box17503_14_gram1625_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1625_run16 0 0 1 8 (194676495040075) true = box17503_14_gram1625_right := by decide +kernel

private def box17503_14_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1625_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381a251725121a0))).map Grid.toRows)
private def box17503_14_gram1626_run0 : Option (Grid 11) := box17503_14_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1626_run0_eq : (box17503_14_gram1625_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381a251725121a0)) = box17503_14_gram1626_run0 := by decide +kernel

private def box17503_14_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1626_run0.bind (run row17503Orientation.signs 6 0x321032a921a993a892769184))).map Grid.toRows)
private def box17503_14_gram1626_run8 : Option (Grid 11) := box17503_14_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1626_run8_eq : (box17503_14_gram1626_run0.bind (run row17503Orientation.signs 6 0x321032a921a993a892769184)) = box17503_14_gram1626_run8 := by decide +kernel

private theorem box17503_14_gram1626_run : box17503_14_gram1625_left.bind (run row17503Orientation.signs 14 0x321032a921a993a89276918497a3a94384a1a3814381a251725121a0) = box17503_14_gram1626_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a89276918497a3a94384a1a3814381a251725121a0 box17503_14_gram1626_run0_eq (box17503_14_gram1626_run8_eq)

def box17503_14_gram1626 : Tree 11 := .close 14 0x321032a921a993a89276918497a3a94384a1a3814381a251725121a0
private theorem box17503_14_gram1626_checked : box17503_14_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1625_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1626_run (by decide +kernel)

private def box17503_14_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1625_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a94384a140a1a3814381a0817251803121a0))).map Grid.toRows)
private def box17503_14_gram1627_run0 : Option (Grid 11) := box17503_14_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1627_run0_eq : (box17503_14_gram1625_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a94384a140a1a3814381a0817251803121a0)) = box17503_14_gram1627_run0 := by decide +kernel

private def box17503_14_gram1627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1627_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a943))).map Grid.toRows)
private def box17503_14_gram1627_run8 : Option (Grid 11) := box17503_14_gram1627_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1627_run8_eq : (box17503_14_gram1627_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a943)) = box17503_14_gram1627_run8 := by decide +kernel

private def box17503_14_gram1627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1627_run8.bind (run row17503Orientation.signs 8 0x9043905292a14381a25150212130321032a995a8))).map Grid.toRows)
private def box17503_14_gram1627_run16 : Option (Grid 11) := box17503_14_gram1627_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1627_run16_eq : (box17503_14_gram1627_run8.bind (run row17503Orientation.signs 8 0x9043905292a14381a25150212130321032a995a8)) = box17503_14_gram1627_run16 := by decide +kernel

private def box17503_14_gram1627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1627_run16.bind (run row17503Orientation.signs 2 0x90439052))).map Grid.toRows)
private def box17503_14_gram1627_run24 : Option (Grid 11) := box17503_14_gram1627_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1627_run24_eq : (box17503_14_gram1627_run16.bind (run row17503Orientation.signs 2 0x90439052)) = box17503_14_gram1627_run24 := by decide +kernel

private theorem box17503_14_gram1627_run : box17503_14_gram1625_right.bind (run row17503Orientation.signs 26 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a94384a140a1a3814381a0817251803121a0) = box17503_14_gram1627_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a94384a140a1a3814381a0817251803121a0 box17503_14_gram1627_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a943 box17503_14_gram1627_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9043905292a14381a25150212130321032a995a8 box17503_14_gram1627_run16_eq (box17503_14_gram1627_run24_eq)))

def box17503_14_gram1627 : Tree 11 := .close 26 0x9043905292a14381a25150212130321032a995a893a891a851a850a89276918497a3a94384a140a1a3814381a0817251803121a0
private theorem box17503_14_gram1627_checked : box17503_14_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1625_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1627_run (by decide +kernel)

def box17503_14_gram1625 : Tree 11 := .split 17 0x93a8a943a25121a0a25121a093a8a25121a0a94375a14381a25151a884a1a381a081 1 8 (194676495040075) box17503_14_gram1626 box17503_14_gram1627
private theorem box17503_14_gram1625_checked : box17503_14_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1621_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1625_run box17503_14_gram1625_left_eq box17503_14_gram1625_right_eq box17503_14_gram1626_checked box17503_14_gram1627_checked

def box17503_14_gram1621 : Tree 11 := .split 0 0x0 8 10 (-71218503672276) box17503_14_gram1622 box17503_14_gram1625
private theorem box17503_14_gram1621_checked : box17503_14_gram1621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1620_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1621_run box17503_14_gram1621_left_eq box17503_14_gram1621_right_eq box17503_14_gram1622_checked box17503_14_gram1625_checked

private def box17503_14_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1620_right.bind (run row17503Orientation.signs 2 0x51a4a031))).map Grid.toRows)
private def box17503_14_gram1628_run0 : Option (Grid 11) := box17503_14_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1628_run0_eq : (box17503_14_gram1620_right.bind (run row17503Orientation.signs 2 0x51a4a031)) = box17503_14_gram1628_run0 := by decide +kernel

private theorem box17503_14_gram1628_run : box17503_14_gram1620_right.bind (run row17503Orientation.signs 2 0x51a4a031) = box17503_14_gram1628_run0 :=
  box17503_14_gram1628_run0_eq

private def box17503_14_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1628_run0 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1628_left : Option (Grid 11) := box17503_14_gram1628_leftRows.map Grid.ofRows
private theorem box17503_14_gram1628_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1628_run0 0 0 8 10 (-71218503672276) false = box17503_14_gram1628_left := by decide +kernel

private def box17503_14_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1628_run0 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1628_right : Option (Grid 11) := box17503_14_gram1628_rightRows.map Grid.ofRows
private theorem box17503_14_gram1628_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1628_run0 0 0 8 10 (-71218503672276) true = box17503_14_gram1628_right := by decide +kernel

private def box17503_14_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1628_left.bind (run row17503Orientation.signs 8 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251a94153a891a851a887a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1629_run0 : Option (Grid 11) := box17503_14_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1629_run0_eq : (box17503_14_gram1628_left.bind (run row17503Orientation.signs 8 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251a94153a891a851a887a184a1a381a081)) = box17503_14_gram1629_run0 := by decide +kernel

private def box17503_14_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1629_run0.bind (run row17503Orientation.signs 8 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251))).map Grid.toRows)
private def box17503_14_gram1629_run8 : Option (Grid 11) := box17503_14_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1629_run8_eq : (box17503_14_gram1629_run0.bind (run row17503Orientation.signs 8 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251)) = box17503_14_gram1629_run8 := by decide +kernel

private def box17503_14_gram1629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1629_run8.bind (run row17503Orientation.signs 8 0x93a8a285a943a25121a0829592a1a25121a095a8))).map Grid.toRows)
private def box17503_14_gram1629_run16 : Option (Grid 11) := box17503_14_gram1629_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1629_run16_eq : (box17503_14_gram1629_run8.bind (run row17503Orientation.signs 8 0x93a8a285a943a25121a0829592a1a25121a095a8)) = box17503_14_gram1629_run16 := by decide +kernel

private def box17503_14_gram1629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1629_run16.bind (run row17503Orientation.signs 2 0x93a8a285))).map Grid.toRows)
private def box17503_14_gram1629_run24 : Option (Grid 11) := box17503_14_gram1629_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1629_run24_eq : (box17503_14_gram1629_run16.bind (run row17503Orientation.signs 2 0x93a8a285)) = box17503_14_gram1629_run24 := by decide +kernel

private theorem box17503_14_gram1629_run : box17503_14_gram1628_left.bind (run row17503Orientation.signs 26 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251a94153a891a851a887a184a1a381a081) = box17503_14_gram1629_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251a94153a891a851a887a184a1a381a081 box17503_14_gram1629_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251 box17503_14_gram1629_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a285a943a25121a0829592a1a25121a095a8 box17503_14_gram1629_run16_eq (box17503_14_gram1629_run24_eq)))

private def box17503_14_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1629_run24 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1629_left : Option (Grid 11) := box17503_14_gram1629_leftRows.map Grid.ofRows
private theorem box17503_14_gram1629_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1629_run24 0 0 1 8 (194676495040075) false = box17503_14_gram1629_left := by decide +kernel

private def box17503_14_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1629_run24 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1629_right : Option (Grid 11) := box17503_14_gram1629_rightRows.map Grid.ofRows
private theorem box17503_14_gram1629_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1629_run24 0 0 1 8 (194676495040075) true = box17503_14_gram1629_right := by decide +kernel

private def box17503_14_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1629_left.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3a94384a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1630_run0 : Option (Grid 11) := box17503_14_gram1630_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1630_run0_eq : (box17503_14_gram1629_left.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3a94384a1a3814381a081a251803121a0)) = box17503_14_gram1630_run0 := by decide +kernel

private def box17503_14_gram1630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1630_run0.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3))).map Grid.toRows)
private def box17503_14_gram1630_run8 : Option (Grid 11) := box17503_14_gram1630_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1630_run8_eq : (box17503_14_gram1630_run0.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3)) = box17503_14_gram1630_run8 := by decide +kernel

private def box17503_14_gram1630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1630_run8.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14381a251))).map Grid.toRows)
private def box17503_14_gram1630_run16 : Option (Grid 11) := box17503_14_gram1630_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1630_run16_eq : (box17503_14_gram1630_run8.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14381a251)) = box17503_14_gram1630_run16 := by decide +kernel

private theorem box17503_14_gram1630_run : box17503_14_gram1629_left.bind (run row17503Orientation.signs 24 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3a94384a1a3814381a081a251803121a0) = box17503_14_gram1630_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3a94384a1a3814381a081a251803121a0 box17503_14_gram1630_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3 box17503_14_gram1630_run8_eq (box17503_14_gram1630_run16_eq))

def box17503_14_gram1630 : Tree 11 := .close 24 0xa29882a772969276a94392a14381a251725121a097a875a893a851a8918487a3a94384a1a3814381a081a251803121a0
private theorem box17503_14_gram1630_checked : box17503_14_gram1630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1629_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1630_run (by decide +kernel)

private def box17503_14_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1629_right.bind (run row17503Orientation.signs 8 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a893a853a851a8a943a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1631_run0 : Option (Grid 11) := box17503_14_gram1631_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1631_run0_eq : (box17503_14_gram1629_right.bind (run row17503Orientation.signs 8 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a893a853a851a8a943a3814381a0818031)) = box17503_14_gram1631_run0 := by decide +kernel

private def box17503_14_gram1631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1631_run0.bind (run row17503Orientation.signs 8 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a8))).map Grid.toRows)
private def box17503_14_gram1631_run8 : Option (Grid 11) := box17503_14_gram1631_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1631_run8_eq : (box17503_14_gram1631_run0.bind (run row17503Orientation.signs 8 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a8)) = box17503_14_gram1631_run8 := by decide +kernel

private def box17503_14_gram1631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1631_run8.bind (run row17503Orientation.signs 8 0x21a44293a25142512130321093a892a832a8))).map Grid.toRows)
private def box17503_14_gram1631_run16 : Option (Grid 11) := box17503_14_gram1631_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1631_run16_eq : (box17503_14_gram1631_run8.bind (run row17503Orientation.signs 8 0x21a44293a25142512130321093a892a832a8)) = box17503_14_gram1631_run16 := by decide +kernel

private def box17503_14_gram1631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1631_run16.bind (run row17503Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box17503_14_gram1631_run24 : Option (Grid 11) := box17503_14_gram1631_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1631_run24_eq : (box17503_14_gram1631_run16.bind (run row17503Orientation.signs 1 0x21a4)) = box17503_14_gram1631_run24 := by decide +kernel

private theorem box17503_14_gram1631_run : box17503_14_gram1629_right.bind (run row17503Orientation.signs 25 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a893a853a851a8a943a3814381a0818031) = box17503_14_gram1631_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a893a853a851a8a943a3814381a0818031 box17503_14_gram1631_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a8 box17503_14_gram1631_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a44293a25142512130321093a892a832a8 box17503_14_gram1631_run16_eq (box17503_14_gram1631_run24_eq)))

def box17503_14_gram1631 : Tree 11 := .close 25 0x21a44293a25142512130321093a892a832a882a58295a94392a14351a25121a095a893a853a851a8a943a3814381a0818031
private theorem box17503_14_gram1631_checked : box17503_14_gram1631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1629_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1631_run (by decide +kernel)

def box17503_14_gram1629 : Tree 11 := .split 26 0x93a8a285a943a25121a0829592a1a25121a095a893a8a9434351a25121a093a854a1a251a94153a891a851a887a184a1a381a081 1 8 (194676495040075) box17503_14_gram1630 box17503_14_gram1631
private theorem box17503_14_gram1629_checked : box17503_14_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1628_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1629_run box17503_14_gram1629_left_eq box17503_14_gram1629_right_eq box17503_14_gram1630_checked box17503_14_gram1631_checked

private def box17503_14_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1628_right.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1a251215053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1632_run0 : Option (Grid 11) := box17503_14_gram1632_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1632_run0_eq : (box17503_14_gram1628_right.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1a251215053a851a850a884a1a381a081)) = box17503_14_gram1632_run0 := by decide +kernel

private def box17503_14_gram1632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1632_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1))).map Grid.toRows)
private def box17503_14_gram1632_run8 : Option (Grid 11) := box17503_14_gram1632_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1632_run8_eq : (box17503_14_gram1632_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1)) = box17503_14_gram1632_run8 := by decide +kernel

private def box17503_14_gram1632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1632_run8.bind (run row17503Orientation.signs 5 0x928595a893a882a5a943))).map Grid.toRows)
private def box17503_14_gram1632_run16 : Option (Grid 11) := box17503_14_gram1632_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1632_run16_eq : (box17503_14_gram1632_run8.bind (run row17503Orientation.signs 5 0x928595a893a882a5a943)) = box17503_14_gram1632_run16 := by decide +kernel

private theorem box17503_14_gram1632_run : box17503_14_gram1628_right.bind (run row17503Orientation.signs 21 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1a251215053a851a850a884a1a381a081) = box17503_14_gram1632_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1a251215053a851a850a884a1a381a081 box17503_14_gram1632_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1 box17503_14_gram1632_run8_eq (box17503_14_gram1632_run16_eq))

private def box17503_14_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1632_run16 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1632_left : Option (Grid 11) := box17503_14_gram1632_leftRows.map Grid.ofRows
private theorem box17503_14_gram1632_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1632_run16 0 0 1 8 (194676495040075) false = box17503_14_gram1632_left := by decide +kernel

private def box17503_14_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1632_run16 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1632_right : Option (Grid 11) := box17503_14_gram1632_rightRows.map Grid.ofRows
private theorem box17503_14_gram1632_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1632_run16 0 0 1 8 (194676495040075) true = box17503_14_gram1632_right := by decide +kernel

private def box17503_14_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1632_left.bind (run row17503Orientation.signs 8 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943905284a140a1a3814381a08180313210))).map Grid.toRows)
private def box17503_14_gram1633_run0 : Option (Grid 11) := box17503_14_gram1633_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1633_run0_eq : (box17503_14_gram1632_left.bind (run row17503Orientation.signs 8 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943905284a140a1a3814381a08180313210)) = box17503_14_gram1633_run0 := by decide +kernel

private def box17503_14_gram1633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1633_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943))).map Grid.toRows)
private def box17503_14_gram1633_run8 : Option (Grid 11) := box17503_14_gram1633_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1633_run8_eq : (box17503_14_gram1633_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943)) = box17503_14_gram1633_run8 := by decide +kernel

private def box17503_14_gram1633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1633_run8.bind (run row17503Orientation.signs 8 0x205442935092905254a192a14381a2514251))).map Grid.toRows)
private def box17503_14_gram1633_run16 : Option (Grid 11) := box17503_14_gram1633_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1633_run16_eq : (box17503_14_gram1633_run8.bind (run row17503Orientation.signs 8 0x205442935092905254a192a14381a2514251)) = box17503_14_gram1633_run16 := by decide +kernel

private def box17503_14_gram1633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1633_run16.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_14_gram1633_run24 : Option (Grid 11) := box17503_14_gram1633_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1633_run24_eq : (box17503_14_gram1633_run16.bind (run row17503Orientation.signs 1 0x2054)) = box17503_14_gram1633_run24 := by decide +kernel

private theorem box17503_14_gram1633_run : box17503_14_gram1632_left.bind (run row17503Orientation.signs 25 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943905284a140a1a3814381a08180313210) = box17503_14_gram1633_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943905284a140a1a3814381a08180313210 box17503_14_gram1633_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943 box17503_14_gram1633_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x205442935092905254a192a14381a2514251 box17503_14_gram1633_run16_eq (box17503_14_gram1633_run24_eq)))

def box17503_14_gram1633 : Tree 11 := .close 25 0x205442935092905254a192a14381a2514251502121a093a851a890a850a89184a943905284a140a1a3814381a08180313210
private theorem box17503_14_gram1633_checked : box17503_14_gram1633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1632_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1633_run (by decide +kernel)

private def box17503_14_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1632_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081))).map Grid.toRows)
private def box17503_14_gram1634_run0 : Option (Grid 11) := box17503_14_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1634_run0_eq : (box17503_14_gram1632_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081)) = box17503_14_gram1634_run0 := by decide +kernel

private def box17503_14_gram1634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1634_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a03210))).map Grid.toRows)
private def box17503_14_gram1634_run8 : Option (Grid 11) := box17503_14_gram1634_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1634_run8_eq : (box17503_14_gram1634_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a03210)) = box17503_14_gram1634_run8 := by decide +kernel

private def box17503_14_gram1634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1634_run8.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_14_gram1634_run16 : Option (Grid 11) := box17503_14_gram1634_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1634_run16_eq : (box17503_14_gram1634_run8.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_14_gram1634_run16 := by decide +kernel

private theorem box17503_14_gram1634_run : box17503_14_gram1632_right.bind (run row17503Orientation.signs 19 0x321032542154429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081) = box17503_14_gram1634_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032542154429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081 box17503_14_gram1634_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032542154429354a192a14351a251425121a03210 box17503_14_gram1634_run8_eq (box17503_14_gram1634_run16_eq))

def box17503_14_gram1634 : Tree 11 := .close 19 0x321032542154429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081
private theorem box17503_14_gram1634_checked : box17503_14_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1632_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1634_run (by decide +kernel)

def box17503_14_gram1632 : Tree 11 := .split 21 0x928595a893a882a5a943a25121a093a8a9434351a25121a054a1a251215053a851a850a884a1a381a081 1 8 (194676495040075) box17503_14_gram1633 box17503_14_gram1634
private theorem box17503_14_gram1632_checked : box17503_14_gram1632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1628_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1632_run box17503_14_gram1632_left_eq box17503_14_gram1632_right_eq box17503_14_gram1633_checked box17503_14_gram1634_checked

def box17503_14_gram1628 : Tree 11 := .split 2 0x51a4a031 8 10 (-71218503672276) box17503_14_gram1629 box17503_14_gram1632
private theorem box17503_14_gram1628_checked : box17503_14_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1620_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1628_run box17503_14_gram1628_left_eq box17503_14_gram1628_right_eq box17503_14_gram1629_checked box17503_14_gram1632_checked

def box17503_14_gram1620 : Tree 11 := .split 10 0x954354a19381438153a891a851a884a1a3818031 1 10 (120531725100087) box17503_14_gram1621 box17503_14_gram1628
private theorem box17503_14_gram1620_checked : box17503_14_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1612_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1620_run box17503_14_gram1620_left_eq box17503_14_gram1620_right_eq box17503_14_gram1621_checked box17503_14_gram1628_checked

def box17503_14_gram1612 : Tree 11 := .split 2 0xa94191a8 1 8 (188687280159868) box17503_14_gram1613 box17503_14_gram1620
theorem box17503_14_gram1612_checked : box17503_14_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1611_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1612_run box17503_14_gram1612_left_eq box17503_14_gram1612_right_eq box17503_14_gram1613_checked box17503_14_gram1620_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
