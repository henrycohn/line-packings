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
private def box17503_14_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1653_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_14_gram1669_run0 : Option (Grid 11) := box17503_14_gram1669_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1669_run0_eq : (box17503_14_gram1653_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_14_gram1669_run0 := by decide +kernel

private theorem box17503_14_gram1669_run : box17503_14_gram1653_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_14_gram1669_run0 :=
  box17503_14_gram1669_run0_eq

private def box17503_14_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1669_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1669_left : Option (Grid 11) := box17503_14_gram1669_leftRows.map Grid.ofRows
private theorem box17503_14_gram1669_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1669_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1669_left := by decide +kernel

private def box17503_14_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1669_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1669_right : Option (Grid 11) := box17503_14_gram1669_rightRows.map Grid.ofRows
private theorem box17503_14_gram1669_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1669_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1669_right := by decide +kernel

private def box17503_14_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1669_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1670_run0 : Option (Grid 11) := box17503_14_gram1670_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1670_run0_eq : (box17503_14_gram1669_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031)) = box17503_14_gram1670_run0 := by decide +kernel

private def box17503_14_gram1670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1670_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a0954354a1))).map Grid.toRows)
private def box17503_14_gram1670_run8 : Option (Grid 11) := box17503_14_gram1670_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1670_run8_eq : (box17503_14_gram1670_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a0954354a1)) = box17503_14_gram1670_run8 := by decide +kernel

private theorem box17503_14_gram1670_run : box17503_14_gram1669_left.bind (run row17503Orientation.signs 16 0xa28582a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031) = box17503_14_gram1670_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031 box17503_14_gram1670_run0_eq (box17503_14_gram1670_run8_eq)

private def box17503_14_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1670_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1670_left : Option (Grid 11) := box17503_14_gram1670_leftRows.map Grid.ofRows
private theorem box17503_14_gram1670_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1670_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1670_left := by decide +kernel

private def box17503_14_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1670_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1670_right : Option (Grid 11) := box17503_14_gram1670_rightRows.map Grid.ofRows
private theorem box17503_14_gram1670_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1670_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1670_right := by decide +kernel

private def box17503_14_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1670_left.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098a285905292a182a021a050a891849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1671_run0 : Option (Grid 11) := box17503_14_gram1671_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1671_run0_eq : (box17503_14_gram1670_left.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098a285905292a182a021a050a891849084a94384a140a1a381a081)) = box17503_14_gram1671_run0 := by decide +kernel

private def box17503_14_gram1671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1671_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098a285905292a182a021a0))).map Grid.toRows)
private def box17503_14_gram1671_run8 : Option (Grid 11) := box17503_14_gram1671_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1671_run8_eq : (box17503_14_gram1671_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098a285905292a182a021a0)) = box17503_14_gram1671_run8 := by decide +kernel

private def box17503_14_gram1671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1671_run8.bind (run row17503Orientation.signs 4 0x908490a2a941a041))).map Grid.toRows)
private def box17503_14_gram1671_run16 : Option (Grid 11) := box17503_14_gram1671_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1671_run16_eq : (box17503_14_gram1671_run8.bind (run row17503Orientation.signs 4 0x908490a2a941a041)) = box17503_14_gram1671_run16 := by decide +kernel

private theorem box17503_14_gram1671_run : box17503_14_gram1670_left.bind (run row17503Orientation.signs 20 0x908490a2a941a041849091804098a285905292a182a021a050a891849084a94384a140a1a381a081) = box17503_14_gram1671_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x908490a2a941a041849091804098a285905292a182a021a050a891849084a94384a140a1a381a081 box17503_14_gram1671_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a2a941a041849091804098a285905292a182a021a0 box17503_14_gram1671_run8_eq (box17503_14_gram1671_run16_eq))

def box17503_14_gram1671 : Tree 11 := .close 20 0x908490a2a941a041849091804098a285905292a182a021a050a891849084a94384a140a1a381a081
private theorem box17503_14_gram1671_checked : box17503_14_gram1671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1670_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1671_run (by decide +kernel)

private def box17503_14_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1670_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a091a850a891849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1672_run0 : Option (Grid 11) := box17503_14_gram1672_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1672_run0_eq : (box17503_14_gram1670_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a091a850a891849084a94384a140a1a381a081)) = box17503_14_gram1672_run0 := by decide +kernel

private def box17503_14_gram1672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1672_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a091a8))).map Grid.toRows)
private def box17503_14_gram1672_run8 : Option (Grid 11) := box17503_14_gram1672_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1672_run8_eq : (box17503_14_gram1672_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a182a021a091a8)) = box17503_14_gram1672_run8 := by decide +kernel

private def box17503_14_gram1672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1672_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_14_gram1672_run16 : Option (Grid 11) := box17503_14_gram1672_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1672_run16_eq : (box17503_14_gram1672_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_14_gram1672_run16 := by decide +kernel

private theorem box17503_14_gram1672_run : box17503_14_gram1670_right.bind (run row17503Orientation.signs 18 0x809490a2a9419180a285905292a182a021a091a850a891849084a94384a140a1a381a081) = box17503_14_gram1672_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2a9419180a285905292a182a021a091a850a891849084a94384a140a1a381a081 box17503_14_gram1672_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2a9419180a285905292a182a021a091a8 box17503_14_gram1672_run8_eq (box17503_14_gram1672_run16_eq))

def box17503_14_gram1672 : Tree 11 := .close 18 0x809490a2a9419180a285905292a182a021a091a850a891849084a94384a140a1a381a081
private theorem box17503_14_gram1672_checked : box17503_14_gram1672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1670_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1672_run (by decide +kernel)

def box17503_14_gram1670 : Tree 11 := .split 16 0xa28582a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031 1 10 (132860030457040) box17503_14_gram1671 box17503_14_gram1672
private theorem box17503_14_gram1670_checked : box17503_14_gram1670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1669_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1670_run box17503_14_gram1670_left_eq box17503_14_gram1670_right_eq box17503_14_gram1671_checked box17503_14_gram1672_checked

private def box17503_14_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1669_right.bind (run row17503Orientation.signs 8 0x954354a1438175a853a851a887a184a1a3818031))).map Grid.toRows)
private def box17503_14_gram1673_run0 : Option (Grid 11) := box17503_14_gram1673_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1673_run0_eq : (box17503_14_gram1669_right.bind (run row17503Orientation.signs 8 0x954354a1438175a853a851a887a184a1a3818031)) = box17503_14_gram1673_run0 := by decide +kernel

private def box17503_14_gram1673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1673_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_14_gram1673_run8 : Option (Grid 11) := box17503_14_gram1673_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1673_run8_eq : (box17503_14_gram1673_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_14_gram1673_run8 := by decide +kernel

private theorem box17503_14_gram1673_run : box17503_14_gram1669_right.bind (run row17503Orientation.signs 10 0x954354a1438175a853a851a887a184a1a3818031) = box17503_14_gram1673_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a1438175a853a851a887a184a1a3818031 box17503_14_gram1673_run0_eq (box17503_14_gram1673_run8_eq)

private def box17503_14_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1673_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1673_left : Option (Grid 11) := box17503_14_gram1673_leftRows.map Grid.ofRows
private theorem box17503_14_gram1673_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1673_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1673_left := by decide +kernel

private def box17503_14_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1673_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1673_right : Option (Grid 11) := box17503_14_gram1673_rightRows.map Grid.ofRows
private theorem box17503_14_gram1673_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1673_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1673_right := by decide +kernel

private def box17503_14_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1673_left.bind (run row17503Orientation.signs 8 0x43817451a25121a075a184a1a081a251))).map Grid.toRows)
private def box17503_14_gram1674_run0 : Option (Grid 11) := box17503_14_gram1674_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1674_run0_eq : (box17503_14_gram1673_left.bind (run row17503Orientation.signs 8 0x43817451a25121a075a184a1a081a251)) = box17503_14_gram1674_run0 := by decide +kernel

private theorem box17503_14_gram1674_run : box17503_14_gram1673_left.bind (run row17503Orientation.signs 8 0x43817451a25121a075a184a1a081a251) = box17503_14_gram1674_run0 :=
  box17503_14_gram1674_run0_eq

private def box17503_14_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1674_run0 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1674_left : Option (Grid 11) := box17503_14_gram1674_leftRows.map Grid.ofRows
private theorem box17503_14_gram1674_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1674_run0 0 0 8 10 (-83546809029229) false = box17503_14_gram1674_left := by decide +kernel

private def box17503_14_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1674_run0 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1674_right : Option (Grid 11) := box17503_14_gram1674_rightRows.map Grid.ofRows
private theorem box17503_14_gram1674_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1674_run0 0 0 8 10 (-83546809029229) true = box17503_14_gram1674_right := by decide +kernel

private def box17503_14_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1674_left.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a850a887a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1675_run0 : Option (Grid 11) := box17503_14_gram1675_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run0_eq : (box17503_14_gram1674_left.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a850a887a3a94387a184a140a1a381a081)) = box17503_14_gram1675_run0 := by decide +kernel

private def box17503_14_gram1675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram1675_run8 : Option (Grid 11) := box17503_14_gram1675_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run8_eq : (box17503_14_gram1675_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a8)) = box17503_14_gram1675_run8 := by decide +kernel

private def box17503_14_gram1675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a943))).map Grid.toRows)
private def box17503_14_gram1675_run16 : Option (Grid 11) := box17503_14_gram1675_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run16_eq : (box17503_14_gram1675_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a943)) = box17503_14_gram1675_run16 := by decide +kernel

private def box17503_14_gram1675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run16.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a8))).map Grid.toRows)
private def box17503_14_gram1675_run24 : Option (Grid 11) := box17503_14_gram1675_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run24_eq : (box17503_14_gram1675_run16.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a8)) = box17503_14_gram1675_run24 := by decide +kernel

private def box17503_14_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run24.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a88295))).map Grid.toRows)
private def box17503_14_gram1675_run32 : Option (Grid 11) := box17503_14_gram1675_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run32_eq : (box17503_14_gram1675_run24.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a88295)) = box17503_14_gram1675_run32 := by decide +kernel

private def box17503_14_gram1675_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run32.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a9))).map Grid.toRows)
private def box17503_14_gram1675_run40 : Option (Grid 11) := box17503_14_gram1675_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run40_eq : (box17503_14_gram1675_run32.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a9)) = box17503_14_gram1675_run40 := by decide +kernel

private def box17503_14_gram1675_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run40.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0))).map Grid.toRows)
private def box17503_14_gram1675_run48 : Option (Grid 11) := box17503_14_gram1675_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run48_eq : (box17503_14_gram1675_run40.bind (run row17503Orientation.signs 8 0x321021a432544293a25121a0324032a84276a2517251425182a021a0)) = box17503_14_gram1675_run48 := by decide +kernel

private def box17503_14_gram1675_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1675_run48.bind (run row17503Orientation.signs 6 0x321021a432544293a25121a0))).map Grid.toRows)
private def box17503_14_gram1675_run56 : Option (Grid 11) := box17503_14_gram1675_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1675_run56_eq : (box17503_14_gram1675_run48.bind (run row17503Orientation.signs 6 0x321021a432544293a25121a0)) = box17503_14_gram1675_run56 := by decide +kernel

private theorem box17503_14_gram1675_run : box17503_14_gram1674_left.bind (run row17503Orientation.signs 62 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a850a887a3a94387a184a140a1a381a081) = box17503_14_gram1675_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a850a887a3a94387a184a140a1a381a081 box17503_14_gram1675_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a8 box17503_14_gram1675_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a943 box17503_14_gram1675_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a8 box17503_14_gram1675_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a88295 box17503_14_gram1675_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a9 box17503_14_gram1675_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a432544293a25121a0324032a84276a2517251425182a021a0 box17503_14_gram1675_run48_eq (box17503_14_gram1675_run56_eq)))))))

def box17503_14_gram1675 : Tree 11 := .close 62 0x321021a432544293a25121a0324032a84276a2517251425182a021a0729675a174a192a1a25121a0918064a997a8a2857183a943905287a193a882957183a94387a192a1a251502121a095a893a87183a943904387a193a87183a94354a14381a25121a093a853a891a851a850a887a3a94387a184a140a1a381a081
private theorem box17503_14_gram1675_checked : box17503_14_gram1675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1674_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1675_run (by decide +kernel)

private def box17503_14_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1674_right.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1676_run0 : Option (Grid 11) := box17503_14_gram1676_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1676_run0_eq : (box17503_14_gram1674_right.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8a2859184a94384a140a1a381a08182a0)) = box17503_14_gram1676_run0 := by decide +kernel

private def box17503_14_gram1676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1676_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram1676_run8 : Option (Grid 11) := box17503_14_gram1676_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1676_run8_eq : (box17503_14_gram1676_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8)) = box17503_14_gram1676_run8 := by decide +kernel

private def box17503_14_gram1676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1676_run8.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943))).map Grid.toRows)
private def box17503_14_gram1676_run16 : Option (Grid 11) := box17503_14_gram1676_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1676_run16_eq : (box17503_14_gram1676_run8.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943)) = box17503_14_gram1676_run16 := by decide +kernel

private def box17503_14_gram1676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1676_run16.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a8))).map Grid.toRows)
private def box17503_14_gram1676_run24 : Option (Grid 11) := box17503_14_gram1676_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1676_run24_eq : (box17503_14_gram1676_run16.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a8)) = box17503_14_gram1676_run24 := by decide +kernel

private theorem box17503_14_gram1676_run : box17503_14_gram1674_right.bind (run row17503Orientation.signs 32 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8a2859184a94384a140a1a381a08182a0) = box17503_14_gram1676_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8a2859184a94384a140a1a381a08182a0 box17503_14_gram1676_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8 box17503_14_gram1676_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943 box17503_14_gram1676_run16_eq (box17503_14_gram1676_run24_eq)))

def box17503_14_gram1676 : Tree 11 := .close 32 0x908490a2a941a04184909140913093a84098904390a2905292a121a0a285a943504354a1438182a093a853a891a851a8a2859184a94384a140a1a381a08182a0
private theorem box17503_14_gram1676_checked : box17503_14_gram1676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1674_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1676_run (by decide +kernel)

def box17503_14_gram1674 : Tree 11 := .split 8 0x43817451a25121a075a184a1a081a251 8 10 (-83546809029229) box17503_14_gram1675 box17503_14_gram1676
private theorem box17503_14_gram1674_checked : box17503_14_gram1674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1673_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1674_run box17503_14_gram1674_left_eq box17503_14_gram1674_right_eq box17503_14_gram1675_checked box17503_14_gram1676_checked

private def box17503_14_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1673_right.bind (run row17503Orientation.signs 8 0x93a87453a94375a193814381a251215075a853a891a851a850a891a487a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1677_run0 : Option (Grid 11) := box17503_14_gram1677_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1677_run0_eq : (box17503_14_gram1673_right.bind (run row17503Orientation.signs 8 0x93a87453a94375a193814381a251215075a853a891a851a850a891a487a184a1a381a081)) = box17503_14_gram1677_run0 := by decide +kernel

private def box17503_14_gram1677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1677_run0.bind (run row17503Orientation.signs 8 0x93a87453a94375a193814381a251215075a853a8))).map Grid.toRows)
private def box17503_14_gram1677_run8 : Option (Grid 11) := box17503_14_gram1677_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1677_run8_eq : (box17503_14_gram1677_run0.bind (run row17503Orientation.signs 8 0x93a87453a94375a193814381a251215075a853a8)) = box17503_14_gram1677_run8 := by decide +kernel

private def box17503_14_gram1677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1677_run8.bind (run row17503Orientation.signs 2 0x93a87453))).map Grid.toRows)
private def box17503_14_gram1677_run16 : Option (Grid 11) := box17503_14_gram1677_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1677_run16_eq : (box17503_14_gram1677_run8.bind (run row17503Orientation.signs 2 0x93a87453)) = box17503_14_gram1677_run16 := by decide +kernel

private theorem box17503_14_gram1677_run : box17503_14_gram1673_right.bind (run row17503Orientation.signs 18 0x93a87453a94375a193814381a251215075a853a891a851a850a891a487a184a1a381a081) = box17503_14_gram1677_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a87453a94375a193814381a251215075a853a891a851a850a891a487a184a1a381a081 box17503_14_gram1677_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a87453a94375a193814381a251215075a853a8 box17503_14_gram1677_run8_eq (box17503_14_gram1677_run16_eq))

private def box17503_14_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1677_run16 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1677_left : Option (Grid 11) := box17503_14_gram1677_leftRows.map Grid.ofRows
private theorem box17503_14_gram1677_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1677_run16 0 0 8 10 (-83546809029229) false = box17503_14_gram1677_left := by decide +kernel

private def box17503_14_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1677_run16 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1677_right : Option (Grid 11) := box17503_14_gram1677_rightRows.map Grid.ofRows
private theorem box17503_14_gram1677_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1677_run16 0 0 8 10 (-83546809029229) true = box17503_14_gram1677_right := by decide +kernel

private def box17503_14_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1677_left.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1678_run0 : Option (Grid 11) := box17503_14_gram1678_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run0_eq : (box17503_14_gram1677_left.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8a94387a184a140a1a381a081a25121a0)) = box17503_14_gram1678_run0 := by decide +kernel

private def box17503_14_gram1678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run0.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram1678_run8 : Option (Grid 11) := box17503_14_gram1678_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run8_eq : (box17503_14_gram1678_run0.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8)) = box17503_14_gram1678_run8 := by decide +kernel

private def box17503_14_gram1678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run8.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a1))).map Grid.toRows)
private def box17503_14_gram1678_run16 : Option (Grid 11) := box17503_14_gram1678_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run16_eq : (box17503_14_gram1678_run8.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a1)) = box17503_14_gram1678_run16 := by decide +kernel

private def box17503_14_gram1678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run16.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a251))).map Grid.toRows)
private def box17503_14_gram1678_run24 : Option (Grid 11) := box17503_14_gram1678_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run24_eq : (box17503_14_gram1678_run16.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a251)) = box17503_14_gram1678_run24 := by decide +kernel

private def box17503_14_gram1678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run24.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a8))).map Grid.toRows)
private def box17503_14_gram1678_run32 : Option (Grid 11) := box17503_14_gram1678_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run32_eq : (box17503_14_gram1678_run24.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a8)) = box17503_14_gram1678_run32 := by decide +kernel

private def box17503_14_gram1678_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run32.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a94365929052))).map Grid.toRows)
private def box17503_14_gram1678_run40 : Option (Grid 11) := box17503_14_gram1678_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run40_eq : (box17503_14_gram1678_run32.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a94365929052)) = box17503_14_gram1678_run40 := by decide +kernel

private def box17503_14_gram1678_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run40.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a9))).map Grid.toRows)
private def box17503_14_gram1678_run48 : Option (Grid 11) := box17503_14_gram1678_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run48_eq : (box17503_14_gram1678_run40.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251725182316521918021306120321082a9)) = box17503_14_gram1678_run48 := by decide +kernel

private def box17503_14_gram1678_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1678_run48.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251))).map Grid.toRows)
private def box17503_14_gram1678_run56 : Option (Grid 11) := box17503_14_gram1678_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1678_run56_eq : (box17503_14_gram1678_run48.bind (run row17503Orientation.signs 8 0x321032a821766194718361526451a251)) = box17503_14_gram1678_run56 := by decide +kernel

private theorem box17503_14_gram1678_run : box17503_14_gram1677_left.bind (run row17503Orientation.signs 64 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8a94387a184a140a1a381a081a25121a0) = box17503_14_gram1678_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8a94387a184a140a1a381a081a25121a0 box17503_14_gram1678_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8 box17503_14_gram1678_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a1 box17503_14_gram1678_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a251 box17503_14_gram1678_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a8 box17503_14_gram1678_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a94365929052 box17503_14_gram1678_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a821766194718361526451a251725182316521918021306120321082a9 box17503_14_gram1678_run48_eq (box17503_14_gram1678_run56_eq)))))))

def box17503_14_gram1678 : Tree 11 := .close 64 0x321032a821766194718361526451a251725182316521918021306120321082a932a887a582a582956194a9436592905275a192a1a25150212130321064a995a893a832a882a582957183a9436052a2512130321095a893a8a943504354a192a143819081325121a093a853a891a851a8a94387a184a140a1a381a081a25121a0
private theorem box17503_14_gram1678_checked : box17503_14_gram1678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1677_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1678_run (by decide +kernel)

private def box17503_14_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1677_right.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a887a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1679_run0 : Option (Grid 11) := box17503_14_gram1679_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run0_eq : (box17503_14_gram1677_right.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a887a3a94384a140a1a381a081a25121a0)) = box17503_14_gram1679_run0 := by decide +kernel

private def box17503_14_gram1679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run0.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a8))).map Grid.toRows)
private def box17503_14_gram1679_run8 : Option (Grid 11) := box17503_14_gram1679_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run8_eq : (box17503_14_gram1679_run0.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a8)) = box17503_14_gram1679_run8 := by decide +kernel

private def box17503_14_gram1679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run8.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a9436052))).map Grid.toRows)
private def box17503_14_gram1679_run16 : Option (Grid 11) := box17503_14_gram1679_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run16_eq : (box17503_14_gram1679_run8.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a9436052)) = box17503_14_gram1679_run16 := by decide +kernel

private def box17503_14_gram1679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run16.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a251))).map Grid.toRows)
private def box17503_14_gram1679_run24 : Option (Grid 11) := box17503_14_gram1679_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run24_eq : (box17503_14_gram1679_run16.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a251)) = box17503_14_gram1679_run24 := by decide +kernel

private def box17503_14_gram1679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run24.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295))).map Grid.toRows)
private def box17503_14_gram1679_run32 : Option (Grid 11) := box17503_14_gram1679_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run32_eq : (box17503_14_gram1679_run24.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295)) = box17503_14_gram1679_run32 := by decide +kernel

private def box17503_14_gram1679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run32.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a0))).map Grid.toRows)
private def box17503_14_gram1679_run40 : Option (Grid 11) := box17503_14_gram1679_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run40_eq : (box17503_14_gram1679_run32.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a0)) = box17503_14_gram1679_run40 := by decide +kernel

private def box17503_14_gram1679_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run40.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a28692))).map Grid.toRows)
private def box17503_14_gram1679_run48 : Option (Grid 11) := box17503_14_gram1679_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run48_eq : (box17503_14_gram1679_run40.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a28692)) = box17503_14_gram1679_run48 := by decide +kernel

private def box17503_14_gram1679_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run48.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a25172518231652184909180213061203210))).map Grid.toRows)
private def box17503_14_gram1679_run56 : Option (Grid 11) := box17503_14_gram1679_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run56_eq : (box17503_14_gram1679_run48.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a25172518231652184909180213061203210)) = box17503_14_gram1679_run56 := by decide +kernel

private def box17503_14_gram1679_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1679_run56.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a251))).map Grid.toRows)
private def box17503_14_gram1679_run64 : Option (Grid 11) := box17503_14_gram1679_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1679_run64_eq : (box17503_14_gram1679_run56.bind (run row17503Orientation.signs 8 0x2176619491846482615242a16451a251)) = box17503_14_gram1679_run64 := by decide +kernel

private theorem box17503_14_gram1679_run : box17503_14_gram1677_right.bind (run row17503Orientation.signs 72 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a887a3a94384a140a1a381a081a25121a0) = box17503_14_gram1679_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a887a3a94384a140a1a381a081a25121a0 box17503_14_gram1679_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a8 box17503_14_gram1679_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a9436052 box17503_14_gram1679_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a251 box17503_14_gram1679_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295 box17503_14_gram1679_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a0 box17503_14_gram1679_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a28692 box17503_14_gram1679_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619491846482615242a16451a25172518231652184909180213061203210 box17503_14_gram1679_run56_eq (box17503_14_gram1679_run64_eq))))))))

def box17503_14_gram1679 : Tree 11 := .close 72 0x2176619491846482615242a16451a2517251823165218490918021306120321082a932a8427682a58295619490a286926592905292a1a25172514251502182a091802130321064a995a832a872968295a285a9439043905275a174a192a1a25121a095a893a88295a2857183a943605254a192a1438182a095a893a851a850a887a3a94384a140a1a381a081a25121a0
private theorem box17503_14_gram1679_checked : box17503_14_gram1679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1677_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1679_run (by decide +kernel)

def box17503_14_gram1677 : Tree 11 := .split 18 0x93a87453a94375a193814381a251215075a853a891a851a850a891a487a184a1a381a081 8 10 (-83546809029229) box17503_14_gram1678 box17503_14_gram1679
private theorem box17503_14_gram1677_checked : box17503_14_gram1677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1673_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1677_run box17503_14_gram1677_left_eq box17503_14_gram1677_right_eq box17503_14_gram1678_checked box17503_14_gram1679_checked

def box17503_14_gram1673 : Tree 11 := .split 10 0x954354a1438175a853a851a887a184a1a3818031 1 10 (132860030457040) box17503_14_gram1674 box17503_14_gram1677
private theorem box17503_14_gram1673_checked : box17503_14_gram1673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1669_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1673_run box17503_14_gram1673_left_eq box17503_14_gram1673_right_eq box17503_14_gram1674_checked box17503_14_gram1677_checked

def box17503_14_gram1669 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164730420639040) box17503_14_gram1670 box17503_14_gram1673
theorem box17503_14_gram1669_checked : box17503_14_gram1669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1653_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1669_run box17503_14_gram1669_left_eq box17503_14_gram1669_right_eq box17503_14_gram1670_checked box17503_14_gram1673_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
