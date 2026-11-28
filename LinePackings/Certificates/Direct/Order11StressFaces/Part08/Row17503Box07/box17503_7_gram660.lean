module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram659_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_7_gram660_run0 : Option (Grid 11) := box17503_7_gram660_run0Rows.map Grid.ofRows
private theorem box17503_7_gram660_run0_eq : (box17503_7_gram659_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_7_gram660_run0 := by decide +kernel

private theorem box17503_7_gram660_run : box17503_7_gram659_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_7_gram660_run0 :=
  box17503_7_gram660_run0_eq

private def box17503_7_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram660_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram660_left : Option (Grid 11) := box17503_7_gram660_leftRows.map Grid.ofRows
private theorem box17503_7_gram660_left_eq : splitChild? row17503Orientation.signs box17503_7_gram660_run0 0 0 1 8 (173097215861337) false = box17503_7_gram660_left := by decide +kernel

private def box17503_7_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram660_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram660_right : Option (Grid 11) := box17503_7_gram660_rightRows.map Grid.ofRows
private theorem box17503_7_gram660_right_eq : splitChild? row17503Orientation.signs box17503_7_gram660_run0 0 0 1 8 (173097215861337) true = box17503_7_gram660_right := by decide +kernel

private def box17503_7_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram660_left.bind (run row17503Orientation.signs 4 0x75a851a893818031))).map Grid.toRows)
private def box17503_7_gram661_run0 : Option (Grid 11) := box17503_7_gram661_run0Rows.map Grid.ofRows
private theorem box17503_7_gram661_run0_eq : (box17503_7_gram660_left.bind (run row17503Orientation.signs 4 0x75a851a893818031)) = box17503_7_gram661_run0 := by decide +kernel

private theorem box17503_7_gram661_run : box17503_7_gram660_left.bind (run row17503Orientation.signs 4 0x75a851a893818031) = box17503_7_gram661_run0 :=
  box17503_7_gram661_run0_eq

private def box17503_7_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram661_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram661_left : Option (Grid 11) := box17503_7_gram661_leftRows.map Grid.ofRows
private theorem box17503_7_gram661_left_eq : splitChild? row17503Orientation.signs box17503_7_gram661_run0 0 0 1 10 (108957103927980) false = box17503_7_gram661_left := by decide +kernel

private def box17503_7_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram661_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram661_right : Option (Grid 11) := box17503_7_gram661_rightRows.map Grid.ofRows
private theorem box17503_7_gram661_right_eq : splitChild? row17503Orientation.signs box17503_7_gram661_run0 0 0 1 10 (108957103927980) true = box17503_7_gram661_right := by decide +kernel

private def box17503_7_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram661_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_7_gram662_run0 : Option (Grid 11) := box17503_7_gram662_run0Rows.map Grid.ofRows
private theorem box17503_7_gram662_run0_eq : (box17503_7_gram661_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_7_gram662_run0 := by decide +kernel

private theorem box17503_7_gram662_run : box17503_7_gram661_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_7_gram662_run0 :=
  box17503_7_gram662_run0_eq

private def box17503_7_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram662_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram662_left : Option (Grid 11) := box17503_7_gram662_leftRows.map Grid.ofRows
private theorem box17503_7_gram662_left_eq : splitChild? row17503Orientation.signs box17503_7_gram662_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram662_left := by decide +kernel

private def box17503_7_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram662_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram662_right : Option (Grid 11) := box17503_7_gram662_rightRows.map Grid.ofRows
private theorem box17503_7_gram662_right_eq : splitChild? row17503Orientation.signs box17503_7_gram662_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram662_right := by decide +kernel

private def box17503_7_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram662_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a8a28584a1a381))).map Grid.toRows)
private def box17503_7_gram663_run0 : Option (Grid 11) := box17503_7_gram663_run0Rows.map Grid.ofRows
private theorem box17503_7_gram663_run0_eq : (box17503_7_gram662_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a8a28584a1a381)) = box17503_7_gram663_run0 := by decide +kernel

private theorem box17503_7_gram663_run : box17503_7_gram662_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a8a28584a1a381) = box17503_7_gram663_run0 :=
  box17503_7_gram663_run0_eq

private def box17503_7_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram663_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram663_left : Option (Grid 11) := box17503_7_gram663_leftRows.map Grid.ofRows
private theorem box17503_7_gram663_left_eq : splitChild? row17503Orientation.signs box17503_7_gram663_run0 0 0 1 8 (160817496562848) false = box17503_7_gram663_left := by decide +kernel

private def box17503_7_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram663_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram663_right : Option (Grid 11) := box17503_7_gram663_rightRows.map Grid.ofRows
private theorem box17503_7_gram663_right_eq : splitChild? row17503Orientation.signs box17503_7_gram663_run0 0 0 1 8 (160817496562848) true = box17503_7_gram663_right := by decide +kernel

private def box17503_7_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram663_left.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram664_run0 : Option (Grid 11) := box17503_7_gram664_run0Rows.map Grid.ofRows
private theorem box17503_7_gram664_run0_eq : (box17503_7_gram663_left.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483954387a184a1a38193814381a0818031)) = box17503_7_gram664_run0 := by decide +kernel

private def box17503_7_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram664_run0.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483))).map Grid.toRows)
private def box17503_7_gram664_run8 : Option (Grid 11) := box17503_7_gram664_run8Rows.map Grid.ofRows
private theorem box17503_7_gram664_run8_eq : (box17503_7_gram664_run0.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483)) = box17503_7_gram664_run8 := by decide +kernel

private def box17503_7_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram664_run8.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8))).map Grid.toRows)
private def box17503_7_gram664_run16 : Option (Grid 11) := box17503_7_gram664_run16Rows.map Grid.ofRows
private theorem box17503_7_gram664_run16_eq : (box17503_7_gram664_run8.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8)) = box17503_7_gram664_run16 := by decide +kernel

private def box17503_7_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram664_run16.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a1))).map Grid.toRows)
private def box17503_7_gram664_run24 : Option (Grid 11) := box17503_7_gram664_run24Rows.map Grid.ofRows
private theorem box17503_7_gram664_run24_eq : (box17503_7_gram664_run16.bind (run row17503Orientation.signs 8 0x5198954375a154a1519864a7954374a1)) = box17503_7_gram664_run24 := by decide +kernel

private theorem box17503_7_gram664_run : box17503_7_gram663_left.bind (run row17503Orientation.signs 32 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483954387a184a1a38193814381a0818031) = box17503_7_gram664_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483954387a184a1a38193814381a0818031 box17503_7_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483 box17503_7_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8 box17503_7_gram664_run16_eq (box17503_7_gram664_run24_eq)))

private def box17503_7_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram664_run24 0 0 1 10 (102621421747242) false).map Grid.toRows)
private def box17503_7_gram664_left : Option (Grid 11) := box17503_7_gram664_leftRows.map Grid.ofRows
private theorem box17503_7_gram664_left_eq : splitChild? row17503Orientation.signs box17503_7_gram664_run24 0 0 1 10 (102621421747242) false = box17503_7_gram664_left := by decide +kernel

private def box17503_7_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram664_run24 0 0 1 10 (102621421747242) true).map Grid.toRows)
private def box17503_7_gram664_right : Option (Grid 11) := box17503_7_gram664_rightRows.map Grid.ofRows
private theorem box17503_7_gram664_right_eq : splitChild? row17503Orientation.signs box17503_7_gram664_run24 0 0 1 10 (102621421747242) true = box17503_7_gram664_right := by decide +kernel

private def box17503_7_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram664_left.bind (run row17503Orientation.signs 8 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a192a1a381a081a2517251a941a04121a0))).map Grid.toRows)
private def box17503_7_gram665_run0 : Option (Grid 11) := box17503_7_gram665_run0Rows.map Grid.ofRows
private theorem box17503_7_gram665_run0_eq : (box17503_7_gram664_left.bind (run row17503Orientation.signs 8 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a192a1a381a081a2517251a941a04121a0)) = box17503_7_gram665_run0 := by decide +kernel

private def box17503_7_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram665_run0.bind (run row17503Orientation.signs 8 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a1))).map Grid.toRows)
private def box17503_7_gram665_run8 : Option (Grid 11) := box17503_7_gram665_run8Rows.map Grid.ofRows
private theorem box17503_7_gram665_run8_eq : (box17503_7_gram665_run0.bind (run row17503Orientation.signs 8 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a1)) = box17503_7_gram665_run8 := by decide +kernel

private def box17503_7_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram665_run8.bind (run row17503Orientation.signs 8 0x93525342953254a192a14381a2514251325121a051203210))).map Grid.toRows)
private def box17503_7_gram665_run16 : Option (Grid 11) := box17503_7_gram665_run16Rows.map Grid.ofRows
private theorem box17503_7_gram665_run16_eq : (box17503_7_gram665_run8.bind (run row17503Orientation.signs 8 0x93525342953254a192a14381a2514251325121a051203210)) = box17503_7_gram665_run16 := by decide +kernel

private def box17503_7_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram665_run16.bind (run row17503Orientation.signs 4 0x93525342953254a1))).map Grid.toRows)
private def box17503_7_gram665_run24 : Option (Grid 11) := box17503_7_gram665_run24Rows.map Grid.ofRows
private theorem box17503_7_gram665_run24_eq : (box17503_7_gram665_run16.bind (run row17503Orientation.signs 4 0x93525342953254a1)) = box17503_7_gram665_run24 := by decide +kernel

private theorem box17503_7_gram665_run : box17503_7_gram664_left.bind (run row17503Orientation.signs 28 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a192a1a381a081a2517251a941a04121a0) = box17503_7_gram665_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a192a1a381a081a2517251a941a04121a0 box17503_7_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a1 box17503_7_gram665_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93525342953254a192a14381a2514251325121a051203210 box17503_7_gram665_run16_eq (box17503_7_gram665_run24_eq)))

def box17503_7_gram665 : Tree 11 := .close 28 0x93525342953254a192a14381a2514251325121a05120321021a953a851a850a84296927697a184a192a1a381a081a2517251a941a04121a0
private theorem box17503_7_gram665_checked : box17503_7_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram664_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram665_run (by decide +kernel)

private def box17503_7_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram664_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a1a381a081))).map Grid.toRows)
private def box17503_7_gram666_run0 : Option (Grid 11) := box17503_7_gram666_run0Rows.map Grid.ofRows
private theorem box17503_7_gram666_run0_eq : (box17503_7_gram664_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a1a381a081)) = box17503_7_gram666_run0 := by decide +kernel

private def box17503_7_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram666_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941))).map Grid.toRows)
private def box17503_7_gram666_run8 : Option (Grid 11) := box17503_7_gram666_run8Rows.map Grid.ofRows
private theorem box17503_7_gram666_run8_eq : (box17503_7_gram666_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941)) = box17503_7_gram666_run8 := by decide +kernel

private def box17503_7_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram666_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram666_run16 : Option (Grid 11) := box17503_7_gram666_run16Rows.map Grid.ofRows
private theorem box17503_7_gram666_run16_eq : (box17503_7_gram666_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram666_run16 := by decide +kernel

private theorem box17503_7_gram666_run : box17503_7_gram664_right.bind (run row17503Orientation.signs 17 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a1a381a081) = box17503_7_gram666_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a1a381a081 box17503_7_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927697a19381a2517251a941 box17503_7_gram666_run8_eq (box17503_7_gram666_run16_eq))

def box17503_7_gram666 : Tree 11 := .close 17 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a1a381a081
private theorem box17503_7_gram666_checked : box17503_7_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram666_run (by decide +kernel)

def box17503_7_gram664 : Tree 11 := .split 32 0x5198954375a154a1519864a7954374a154a153a8718387a1a341a041403151a8519871a4954374a154a1438151987483954387a184a1a38193814381a0818031 1 10 (102621421747242) box17503_7_gram665 box17503_7_gram666
private theorem box17503_7_gram664_checked : box17503_7_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram663_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram664_run box17503_7_gram664_left_eq box17503_7_gram664_right_eq box17503_7_gram665_checked box17503_7_gram666_checked

private def box17503_7_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram663_right.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a474837183954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_7_gram667_run0 : Option (Grid 11) := box17503_7_gram667_run0Rows.map Grid.ofRows
private theorem box17503_7_gram667_run0_eq : (box17503_7_gram663_right.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a474837183954387a184a1a38193814381a08184318031)) = box17503_7_gram667_run0 := by decide +kernel

private def box17503_7_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram667_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a4748371839543))).map Grid.toRows)
private def box17503_7_gram667_run8 : Option (Grid 11) := box17503_7_gram667_run8Rows.map Grid.ofRows
private theorem box17503_7_gram667_run8_eq : (box17503_7_gram667_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a4748371839543)) = box17503_7_gram667_run8 := by decide +kernel

private def box17503_7_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram667_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041))).map Grid.toRows)
private def box17503_7_gram667_run16 : Option (Grid 11) := box17503_7_gram667_run16Rows.map Grid.ofRows
private theorem box17503_7_gram667_run16_eq : (box17503_7_gram667_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041)) = box17503_7_gram667_run16 := by decide +kernel

private def box17503_7_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram667_run16.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183))).map Grid.toRows)
private def box17503_7_gram667_run24 : Option (Grid 11) := box17503_7_gram667_run24Rows.map Grid.ofRows
private theorem box17503_7_gram667_run24_eq : (box17503_7_gram667_run16.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183)) = box17503_7_gram667_run24 := by decide +kernel

private def box17503_7_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram667_run24.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a1))).map Grid.toRows)
private def box17503_7_gram667_run32 : Option (Grid 11) := box17503_7_gram667_run32Rows.map Grid.ofRows
private theorem box17503_7_gram667_run32_eq : (box17503_7_gram667_run24.bind (run row17503Orientation.signs 8 0xa285824342a1a2512130a210321032a921a94296927697a1)) = box17503_7_gram667_run32 := by decide +kernel

private def box17503_7_gram667_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram667_run32.bind (run row17503Orientation.signs 4 0xa285824342a1a251))).map Grid.toRows)
private def box17503_7_gram667_run40 : Option (Grid 11) := box17503_7_gram667_run40Rows.map Grid.ofRows
private theorem box17503_7_gram667_run40_eq : (box17503_7_gram667_run32.bind (run row17503Orientation.signs 4 0xa285824342a1a251)) = box17503_7_gram667_run40 := by decide +kernel

private theorem box17503_7_gram667_run : box17503_7_gram663_right.bind (run row17503Orientation.signs 44 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a474837183954387a184a1a38193814381a08184318031) = box17503_7_gram667_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a474837183954387a184a1a38193814381a08184318031 box17503_7_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a4748371839543 box17503_7_gram667_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041 box17503_7_gram667_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183 box17503_7_gram667_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa285824342a1a2512130a210321032a921a94296927697a1 box17503_7_gram667_run32_eq (box17503_7_gram667_run40_eq)))))

def box17503_7_gram667 : Tree 11 := .close 44 0xa285824342a1a2512130a210321032a921a94296927697a192a1a2517251425121a064a951987183954387a175a154a193814381a941a041403191a851a8519871a474837183954387a184a1a38193814381a08184318031
private theorem box17503_7_gram667_checked : box17503_7_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram667_run (by decide +kernel)

def box17503_7_gram663 : Tree 11 := .split 7 0x54a153a891a851a8a28584a1a381 1 8 (160817496562848) box17503_7_gram664 box17503_7_gram667
private theorem box17503_7_gram663_checked : box17503_7_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram662_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram663_run box17503_7_gram663_left_eq box17503_7_gram663_right_eq box17503_7_gram664_checked box17503_7_gram667_checked

private def box17503_7_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram662_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_7_gram668_run0 : Option (Grid 11) := box17503_7_gram668_run0Rows.map Grid.ofRows
private theorem box17503_7_gram668_run0_eq : (box17503_7_gram662_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_7_gram668_run0 := by decide +kernel

private theorem box17503_7_gram668_run : box17503_7_gram662_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_7_gram668_run0 :=
  box17503_7_gram668_run0_eq

private def box17503_7_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram668_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram668_left : Option (Grid 11) := box17503_7_gram668_leftRows.map Grid.ofRows
private theorem box17503_7_gram668_left_eq : splitChild? row17503Orientation.signs box17503_7_gram668_run0 0 0 1 8 (160817496562848) false = box17503_7_gram668_left := by decide +kernel

private def box17503_7_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram668_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram668_right : Option (Grid 11) := box17503_7_gram668_rightRows.map Grid.ofRows
private theorem box17503_7_gram668_right_eq : splitChild? row17503Orientation.signs box17503_7_gram668_run0 0 0 1 8 (160817496562848) true = box17503_7_gram668_right := by decide +kernel

private def box17503_7_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram668_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a851a887a3a083908384a1a38193818031))).map Grid.toRows)
private def box17503_7_gram669_run0 : Option (Grid 11) := box17503_7_gram669_run0Rows.map Grid.ofRows
private theorem box17503_7_gram669_run0_eq : (box17503_7_gram668_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a851a887a3a083908384a1a38193818031)) = box17503_7_gram669_run0 := by decide +kernel

private def box17503_7_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram669_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a8))).map Grid.toRows)
private def box17503_7_gram669_run8 : Option (Grid 11) := box17503_7_gram669_run8Rows.map Grid.ofRows
private theorem box17503_7_gram669_run8_eq : (box17503_7_gram669_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a8)) = box17503_7_gram669_run8 := by decide +kernel

private def box17503_7_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram669_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a8))).map Grid.toRows)
private def box17503_7_gram669_run16 : Option (Grid 11) := box17503_7_gram669_run16Rows.map Grid.ofRows
private theorem box17503_7_gram669_run16_eq : (box17503_7_gram669_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a8)) = box17503_7_gram669_run16 := by decide +kernel

private def box17503_7_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram669_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0))).map Grid.toRows)
private def box17503_7_gram669_run24 : Option (Grid 11) := box17503_7_gram669_run24Rows.map Grid.ofRows
private theorem box17503_7_gram669_run24_eq : (box17503_7_gram669_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a192a1a2517251425182a021a0)) = box17503_7_gram669_run24 := by decide +kernel

private def box17503_7_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram669_run24.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_7_gram669_run32 : Option (Grid 11) := box17503_7_gram669_run32Rows.map Grid.ofRows
private theorem box17503_7_gram669_run32_eq : (box17503_7_gram669_run24.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_7_gram669_run32 := by decide +kernel

private theorem box17503_7_gram669_run : box17503_7_gram668_left.bind (run row17503Orientation.signs 37 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a851a887a3a083908384a1a38193818031) = box17503_7_gram669_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a851a887a3a083908384a1a38193818031 box17503_7_gram669_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a8 box17503_7_gram669_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a8 box17503_7_gram669_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a772969276a28597a192a1a2517251425182a021a0 box17503_7_gram669_run24_eq (box17503_7_gram669_run32_eq))))

def box17503_7_gram669 : Tree 11 := .close 37 0x429882a742a772969276a28597a192a1a2517251425182a021a0a980a28587a175a174a1908182a051a85198954354a190a174814381a08153a851a887a3a083908384a1a38193818031
private theorem box17503_7_gram669_checked : box17503_7_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram669_run (by decide +kernel)

private def box17503_7_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram668_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a19381438153a891a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_7_gram670_run0 : Option (Grid 11) := box17503_7_gram670_run0Rows.map Grid.ofRows
private theorem box17503_7_gram670_run0_eq : (box17503_7_gram668_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a19381438153a891a851a884a1a381a08184318031)) = box17503_7_gram670_run0 := by decide +kernel

private def box17503_7_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram670_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a193814381))).map Grid.toRows)
private def box17503_7_gram670_run8 : Option (Grid 11) := box17503_7_gram670_run8Rows.map Grid.ofRows
private theorem box17503_7_gram670_run8_eq : (box17503_7_gram670_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a193814381)) = box17503_7_gram670_run8 := by decide +kernel

private def box17503_7_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram670_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341))).map Grid.toRows)
private def box17503_7_gram670_run16 : Option (Grid 11) := box17503_7_gram670_run16Rows.map Grid.ofRows
private theorem box17503_7_gram670_run16_eq : (box17503_7_gram670_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341)) = box17503_7_gram670_run16 := by decide +kernel

private def box17503_7_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram670_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a075a1))).map Grid.toRows)
private def box17503_7_gram670_run24 : Option (Grid 11) := box17503_7_gram670_run24Rows.map Grid.ofRows
private theorem box17503_7_gram670_run24_eq : (box17503_7_gram670_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a075a1)) = box17503_7_gram670_run24 := by decide +kernel

private theorem box17503_7_gram670_run : box17503_7_gram668_right.bind (run row17503Orientation.signs 31 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a19381438153a891a851a884a1a381a08184318031) = box17503_7_gram670_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a19381438153a891a851a884a1a381a08184318031 box17503_7_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a193814381 box17503_7_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341 box17503_7_gram670_run16_eq (box17503_7_gram670_run24_eq)))

private def box17503_7_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram670_run24 0 0 1 10 (102621421747242) false).map Grid.toRows)
private def box17503_7_gram670_left : Option (Grid 11) := box17503_7_gram670_leftRows.map Grid.ofRows
private theorem box17503_7_gram670_left_eq : splitChild? row17503Orientation.signs box17503_7_gram670_run24 0 0 1 10 (102621421747242) false = box17503_7_gram670_left := by decide +kernel

private def box17503_7_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram670_run24 0 0 1 10 (102621421747242) true).map Grid.toRows)
private def box17503_7_gram670_right : Option (Grid 11) := box17503_7_gram670_rightRows.map Grid.ofRows
private theorem box17503_7_gram670_right_eq : splitChild? row17503Orientation.signs box17503_7_gram670_run24 0 0 1 10 (102621421747242) true = box17503_7_gram670_right := by decide +kernel

private def box17503_7_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram670_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a051a871a497a1a081a251a941a041))).map Grid.toRows)
private def box17503_7_gram671_run0 : Option (Grid 11) := box17503_7_gram671_run0Rows.map Grid.ofRows
private theorem box17503_7_gram671_run0_eq : (box17503_7_gram670_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a051a871a497a1a081a251a941a041)) = box17503_7_gram671_run0 := by decide +kernel

private def box17503_7_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram671_run0.bind (run row17503Orientation.signs 6 0x321032a921a99276a2517251))).map Grid.toRows)
private def box17503_7_gram671_run8 : Option (Grid 11) := box17503_7_gram671_run8Rows.map Grid.ofRows
private theorem box17503_7_gram671_run8_eq : (box17503_7_gram671_run0.bind (run row17503Orientation.signs 6 0x321032a921a99276a2517251)) = box17503_7_gram671_run8 := by decide +kernel

private theorem box17503_7_gram671_run : box17503_7_gram670_left.bind (run row17503Orientation.signs 14 0x321032a921a99276a251725121a051a871a497a1a081a251a941a041) = box17503_7_gram671_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321032a921a99276a251725121a051a871a497a1a081a251a941a041 box17503_7_gram671_run0_eq (box17503_7_gram671_run8_eq)

def box17503_7_gram671 : Tree 11 := .close 14 0x321032a921a99276a251725121a051a871a497a1a081a251a941a041
private theorem box17503_7_gram671_checked : box17503_7_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram670_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram671_run (by decide +kernel)

private def box17503_7_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram670_right.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_7_gram672_run0 : Option (Grid 11) := box17503_7_gram672_run0Rows.map Grid.ofRows
private theorem box17503_7_gram672_run0_eq : (box17503_7_gram670_right.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4718387a184a140a1a381a081a25121a0)) = box17503_7_gram672_run0 := by decide +kernel

private def box17503_7_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram672_run0.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4))).map Grid.toRows)
private def box17503_7_gram672_run8 : Option (Grid 11) := box17503_7_gram672_run8Rows.map Grid.ofRows
private theorem box17503_7_gram672_run8_eq : (box17503_7_gram672_run0.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4)) = box17503_7_gram672_run8 := by decide +kernel

private def box17503_7_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram672_run8.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251))).map Grid.toRows)
private def box17503_7_gram672_run16 : Option (Grid 11) := box17503_7_gram672_run16Rows.map Grid.ofRows
private theorem box17503_7_gram672_run16_eq : (box17503_7_gram672_run8.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251)) = box17503_7_gram672_run16 := by decide +kernel

private def box17503_7_gram672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram672_run16.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a951989276))).map Grid.toRows)
private def box17503_7_gram672_run24 : Option (Grid 11) := box17503_7_gram672_run24Rows.map Grid.ofRows
private theorem box17503_7_gram672_run24_eq : (box17503_7_gram672_run16.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121305120a210321032a921a951989276)) = box17503_7_gram672_run24 := by decide +kernel

private def box17503_7_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram672_run24.bind (run row17503Orientation.signs 5 0x953292a1a25132515321))).map Grid.toRows)
private def box17503_7_gram672_run32 : Option (Grid 11) := box17503_7_gram672_run32Rows.map Grid.ofRows
private theorem box17503_7_gram672_run32_eq : (box17503_7_gram672_run24.bind (run row17503Orientation.signs 5 0x953292a1a25132515321)) = box17503_7_gram672_run32 := by decide +kernel

private theorem box17503_7_gram672_run : box17503_7_gram670_right.bind (run row17503Orientation.signs 37 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4718387a184a140a1a381a081a25121a0) = box17503_7_gram672_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4718387a184a140a1a381a081a25121a0 box17503_7_gram672_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4 box17503_7_gram672_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251 box17503_7_gram672_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x953292a1a2513251532121305120a210321032a921a951989276 box17503_7_gram672_run24_eq (box17503_7_gram672_run32_eq))))

def box17503_7_gram672 : Tree 11 := .close 37 0x953292a1a2513251532121305120a210321032a921a9519892769543504397a154a193814381a2517251a94121a053a891a851a8519891a471a4718387a184a140a1a381a081a25121a0
private theorem box17503_7_gram672_checked : box17503_7_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram670_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram672_run (by decide +kernel)

def box17503_7_gram670 : Tree 11 := .split 31 0xa25121a0a25121a0a25121a075a1a251519871a4954374a154a17451a341a041403151a85198954354a19381438153a891a851a884a1a381a08184318031 1 10 (102621421747242) box17503_7_gram671 box17503_7_gram672
private theorem box17503_7_gram670_checked : box17503_7_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram668_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram670_run box17503_7_gram670_left_eq box17503_7_gram670_right_eq box17503_7_gram671_checked box17503_7_gram672_checked

def box17503_7_gram668 : Tree 11 := .split 2 0xa94191a8 1 8 (160817496562848) box17503_7_gram669 box17503_7_gram670
private theorem box17503_7_gram668_checked : box17503_7_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram662_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram668_run box17503_7_gram668_left_eq box17503_7_gram668_right_eq box17503_7_gram669_checked box17503_7_gram670_checked

def box17503_7_gram662 : Tree 11 := .split 1 0x75a1 8 10 (-134299832650934) box17503_7_gram663 box17503_7_gram668
private theorem box17503_7_gram662_checked : box17503_7_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram661_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram662_run box17503_7_gram662_left_eq box17503_7_gram662_right_eq box17503_7_gram663_checked box17503_7_gram668_checked

private def box17503_7_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram661_right.bind (run row17503Orientation.signs 6 0x903191a891a451a484a1a081))).map Grid.toRows)
private def box17503_7_gram673_run0 : Option (Grid 11) := box17503_7_gram673_run0Rows.map Grid.ofRows
private theorem box17503_7_gram673_run0_eq : (box17503_7_gram661_right.bind (run row17503Orientation.signs 6 0x903191a891a451a484a1a081)) = box17503_7_gram673_run0 := by decide +kernel

private theorem box17503_7_gram673_run : box17503_7_gram661_right.bind (run row17503Orientation.signs 6 0x903191a891a451a484a1a081) = box17503_7_gram673_run0 :=
  box17503_7_gram673_run0_eq

private def box17503_7_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram673_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram673_left : Option (Grid 11) := box17503_7_gram673_leftRows.map Grid.ofRows
private theorem box17503_7_gram673_left_eq : splitChild? row17503Orientation.signs box17503_7_gram673_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram673_left := by decide +kernel

private def box17503_7_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram673_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram673_right : Option (Grid 11) := box17503_7_gram673_rightRows.map Grid.ofRows
private theorem box17503_7_gram673_right_eq : splitChild? row17503Orientation.signs box17503_7_gram673_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram673_right := by decide +kernel

private def box17503_7_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram673_left.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8718387a184a190a140a1a981a381a081))).map Grid.toRows)
private def box17503_7_gram674_run0 : Option (Grid 11) := box17503_7_gram674_run0Rows.map Grid.ofRows
private theorem box17503_7_gram674_run0_eq : (box17503_7_gram673_left.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8718387a184a190a140a1a981a381a081)) = box17503_7_gram674_run0 := by decide +kernel

private def box17503_7_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram674_run0.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8))).map Grid.toRows)
private def box17503_7_gram674_run8 : Option (Grid 11) := box17503_7_gram674_run8Rows.map Grid.ofRows
private theorem box17503_7_gram674_run8_eq : (box17503_7_gram674_run0.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8)) = box17503_7_gram674_run8 := by decide +kernel

private def box17503_7_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram674_run8.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a1))).map Grid.toRows)
private def box17503_7_gram674_run16 : Option (Grid 11) := box17503_7_gram674_run16Rows.map Grid.ofRows
private theorem box17503_7_gram674_run16_eq : (box17503_7_gram674_run8.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a1)) = box17503_7_gram674_run16 := by decide +kernel

private def box17503_7_gram674_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram674_run16.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1))).map Grid.toRows)
private def box17503_7_gram674_run24 : Option (Grid 11) := box17503_7_gram674_run24Rows.map Grid.ofRows
private theorem box17503_7_gram674_run24_eq : (box17503_7_gram674_run16.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1)) = box17503_7_gram674_run24 := by decide +kernel

private def box17503_7_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram674_run24.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a1))).map Grid.toRows)
private def box17503_7_gram674_run32 : Option (Grid 11) := box17503_7_gram674_run32Rows.map Grid.ofRows
private theorem box17503_7_gram674_run32_eq : (box17503_7_gram674_run24.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a1)) = box17503_7_gram674_run32 := by decide +kernel

private def box17503_7_gram674_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram674_run32.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194))).map Grid.toRows)
private def box17503_7_gram674_run40 : Option (Grid 11) := box17503_7_gram674_run40Rows.map Grid.ofRows
private theorem box17503_7_gram674_run40_eq : (box17503_7_gram674_run32.bind (run row17503Orientation.signs 8 0xa210a0962176907661946052a671657164806120509890766194)) = box17503_7_gram674_run40 := by decide +kernel

private def box17503_7_gram674_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram674_run40.bind (run row17503Orientation.signs 5 0xa210a096217690766194))).map Grid.toRows)
private def box17503_7_gram674_run48 : Option (Grid 11) := box17503_7_gram674_run48Rows.map Grid.ofRows
private theorem box17503_7_gram674_run48_eq : (box17503_7_gram674_run40.bind (run row17503Orientation.signs 5 0xa210a096217690766194)) = box17503_7_gram674_run48 := by decide +kernel

private theorem box17503_7_gram674_run : box17503_7_gram673_left.bind (run row17503Orientation.signs 53 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8718387a184a190a140a1a981a381a081) = box17503_7_gram674_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8718387a184a190a140a1a981a381a081 box17503_7_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8 box17503_7_gram674_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a1 box17503_7_gram674_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1 box17503_7_gram674_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a1 box17503_7_gram674_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa210a0962176907661946052a671657164806120509890766194 box17503_7_gram674_run40_eq (box17503_7_gram674_run48_eq))))))

def box17503_7_gram674 : Tree 11 := .close 53 0xa210a0962176907661946052a671657164806120509890766194605265717251648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a193814381a941703153a891a851a8718387a184a190a140a1a981a381a081
private theorem box17503_7_gram674_checked : box17503_7_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram673_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram674_run (by decide +kernel)

private def box17503_7_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram673_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a851a8a381))).map Grid.toRows)
private def box17503_7_gram675_run0 : Option (Grid 11) := box17503_7_gram675_run0Rows.map Grid.ofRows
private theorem box17503_7_gram675_run0_eq : (box17503_7_gram673_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a851a8a381)) = box17503_7_gram675_run0 := by decide +kernel

private theorem box17503_7_gram675_run : box17503_7_gram673_right.bind (run row17503Orientation.signs 6 0x54a190a1a94153a851a8a381) = box17503_7_gram675_run0 :=
  box17503_7_gram675_run0_eq

private def box17503_7_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram675_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram675_left : Option (Grid 11) := box17503_7_gram675_leftRows.map Grid.ofRows
private theorem box17503_7_gram675_left_eq : splitChild? row17503Orientation.signs box17503_7_gram675_run0 0 0 1 8 (160817496562848) false = box17503_7_gram675_left := by decide +kernel

private def box17503_7_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram675_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram675_right : Option (Grid 11) := box17503_7_gram675_rightRows.map Grid.ofRows
private theorem box17503_7_gram675_right_eq : splitChild? row17503Orientation.signs box17503_7_gram675_run0 0 0 1 8 (160817496562848) true = box17503_7_gram675_right := by decide +kernel

private def box17503_7_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram675_left.bind (run row17503Orientation.signs 8 0x5198954375a154a143814081745153a851a851987183954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram676_run0 : Option (Grid 11) := box17503_7_gram676_run0Rows.map Grid.ofRows
private theorem box17503_7_gram676_run0_eq : (box17503_7_gram675_left.bind (run row17503Orientation.signs 8 0x5198954375a154a143814081745153a851a851987183954387a184a1a38193814381a0818031)) = box17503_7_gram676_run0 := by decide +kernel

private def box17503_7_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram676_run0.bind (run row17503Orientation.signs 8 0x5198954375a154a143814081745153a851a851987183))).map Grid.toRows)
private def box17503_7_gram676_run8 : Option (Grid 11) := box17503_7_gram676_run8Rows.map Grid.ofRows
private theorem box17503_7_gram676_run8_eq : (box17503_7_gram676_run0.bind (run row17503Orientation.signs 8 0x5198954375a154a143814081745153a851a851987183)) = box17503_7_gram676_run8 := by decide +kernel

private def box17503_7_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram676_run8.bind (run row17503Orientation.signs 3 0x5198954375a1))).map Grid.toRows)
private def box17503_7_gram676_run16 : Option (Grid 11) := box17503_7_gram676_run16Rows.map Grid.ofRows
private theorem box17503_7_gram676_run16_eq : (box17503_7_gram676_run8.bind (run row17503Orientation.signs 3 0x5198954375a1)) = box17503_7_gram676_run16 := by decide +kernel

private theorem box17503_7_gram676_run : box17503_7_gram675_left.bind (run row17503Orientation.signs 19 0x5198954375a154a143814081745153a851a851987183954387a184a1a38193814381a0818031) = box17503_7_gram676_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x5198954375a154a143814081745153a851a851987183954387a184a1a38193814381a0818031 box17503_7_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x5198954375a154a143814081745153a851a851987183 box17503_7_gram676_run8_eq (box17503_7_gram676_run16_eq))

private def box17503_7_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram676_run16 0 0 1 10 (115292786108718) false).map Grid.toRows)
private def box17503_7_gram676_left : Option (Grid 11) := box17503_7_gram676_leftRows.map Grid.ofRows
private theorem box17503_7_gram676_left_eq : splitChild? row17503Orientation.signs box17503_7_gram676_run16 0 0 1 10 (115292786108718) false = box17503_7_gram676_left := by decide +kernel

private def box17503_7_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram676_run16 0 0 1 10 (115292786108718) true).map Grid.toRows)
private def box17503_7_gram676_right : Option (Grid 11) := box17503_7_gram676_rightRows.map Grid.ofRows
private theorem box17503_7_gram676_right_eq : splitChild? row17503Orientation.signs box17503_7_gram676_run16 0 0 1 10 (115292786108718) true = box17503_7_gram676_right := by decide +kernel

private def box17503_7_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram676_left.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a184a174a154a192a140a1a381a251a941))).map Grid.toRows)
private def box17503_7_gram677_run0 : Option (Grid 11) := box17503_7_gram677_run0Rows.map Grid.ofRows
private theorem box17503_7_gram677_run0_eq : (box17503_7_gram676_left.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a184a174a154a192a140a1a381a251a941)) = box17503_7_gram677_run0 := by decide +kernel

private def box17503_7_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram677_run0.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a1))).map Grid.toRows)
private def box17503_7_gram677_run8 : Option (Grid 11) := box17503_7_gram677_run8Rows.map Grid.ofRows
private theorem box17503_7_gram677_run8_eq : (box17503_7_gram677_run0.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a1)) = box17503_7_gram677_run8 := by decide +kernel

private def box17503_7_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram677_run8.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031))).map Grid.toRows)
private def box17503_7_gram677_run16 : Option (Grid 11) := box17503_7_gram677_run16Rows.map Grid.ofRows
private theorem box17503_7_gram677_run16_eq : (box17503_7_gram677_run8.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031)) = box17503_7_gram677_run16 := by decide +kernel

private def box17503_7_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram677_run16.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a9429692764253))).map Grid.toRows)
private def box17503_7_gram677_run24 : Option (Grid 11) := box17503_7_gram677_run24Rows.map Grid.ofRows
private theorem box17503_7_gram677_run24_eq : (box17503_7_gram677_run16.bind (run row17503Orientation.signs 8 0xa5212180824021305120a210321032a921a9429692764253)) = box17503_7_gram677_run24 := by decide +kernel

private def box17503_7_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram677_run24.bind (run row17503Orientation.signs 4 0xa521218082402130))).map Grid.toRows)
private def box17503_7_gram677_run32 : Option (Grid 11) := box17503_7_gram677_run32Rows.map Grid.ofRows
private theorem box17503_7_gram677_run32_eq : (box17503_7_gram677_run24.bind (run row17503Orientation.signs 4 0xa521218082402130)) = box17503_7_gram677_run32 := by decide +kernel

private theorem box17503_7_gram677_run : box17503_7_gram676_left.bind (run row17503Orientation.signs 36 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a184a174a154a192a140a1a381a251a941) = box17503_7_gram677_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a184a174a154a192a140a1a381a251a941 box17503_7_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a1 box17503_7_gram677_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031 box17503_7_gram677_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa5212180824021305120a210321032a921a9429692764253 box17503_7_gram677_run24_eq (box17503_7_gram677_run32_eq))))

def box17503_7_gram677 : Tree 11 := .close 36 0xa5212180824021305120a210321032a921a942969276425350434381a0814081a25172514251a031215053a851a864a771a4504397a175a184a174a154a192a140a1a381a251a941
private theorem box17503_7_gram677_checked : box17503_7_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram676_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram677_run (by decide +kernel)

private def box17503_7_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram676_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183504387a154a1))).map Grid.toRows)
private def box17503_7_gram678_run0 : Option (Grid 11) := box17503_7_gram678_run0Rows.map Grid.ofRows
private theorem box17503_7_gram678_run0_eq : (box17503_7_gram676_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183504387a154a1)) = box17503_7_gram678_run0 := by decide +kernel

private def box17503_7_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram678_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150))).map Grid.toRows)
private def box17503_7_gram678_run8 : Option (Grid 11) := box17503_7_gram678_run8Rows.map Grid.ofRows
private theorem box17503_7_gram678_run8_eq : (box17503_7_gram678_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150)) = box17503_7_gram678_run8 := by decide +kernel

private def box17503_7_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram678_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram678_run16 : Option (Grid 11) := box17503_7_gram678_run16Rows.map Grid.ofRows
private theorem box17503_7_gram678_run16_eq : (box17503_7_gram678_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram678_run16 := by decide +kernel

private theorem box17503_7_gram678_run : box17503_7_gram676_right.bind (run row17503Orientation.signs 18 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183504387a154a1) = box17503_7_gram678_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183504387a154a1 box17503_7_gram678_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9927697a19381a2517251a9412150 box17503_7_gram678_run8_eq (box17503_7_gram678_run16_eq))

def box17503_7_gram678 : Tree 11 := .close 18 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183504387a154a1
private theorem box17503_7_gram678_checked : box17503_7_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram676_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram678_run (by decide +kernel)

def box17503_7_gram676 : Tree 11 := .split 19 0x5198954375a154a143814081745153a851a851987183954387a184a1a38193814381a0818031 1 10 (115292786108718) box17503_7_gram677 box17503_7_gram678
private theorem box17503_7_gram676_checked : box17503_7_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram675_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram676_run box17503_7_gram676_left_eq box17503_7_gram676_right_eq box17503_7_gram677_checked box17503_7_gram678_checked

private def box17503_7_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram675_right.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a140a1a38193814381a081908184318031))).map Grid.toRows)
private def box17503_7_gram679_run0 : Option (Grid 11) := box17503_7_gram679_run0Rows.map Grid.ofRows
private theorem box17503_7_gram679_run0_eq : (box17503_7_gram675_right.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a140a1a38193814381a081908184318031)) = box17503_7_gram679_run0 := by decide +kernel

private def box17503_7_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram679_run0.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a1))).map Grid.toRows)
private def box17503_7_gram679_run8 : Option (Grid 11) := box17503_7_gram679_run8Rows.map Grid.ofRows
private theorem box17503_7_gram679_run8_eq : (box17503_7_gram679_run0.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a1)) = box17503_7_gram679_run8 := by decide +kernel

private def box17503_7_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram679_run8.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a9414031))).map Grid.toRows)
private def box17503_7_gram679_run16 : Option (Grid 11) := box17503_7_gram679_run16Rows.map Grid.ofRows
private theorem box17503_7_gram679_run16_eq : (box17503_7_gram679_run8.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a9414031)) = box17503_7_gram679_run16 := by decide +kernel

private def box17503_7_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram679_run16.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543))).map Grid.toRows)
private def box17503_7_gram679_run24 : Option (Grid 11) := box17503_7_gram679_run24Rows.map Grid.ofRows
private theorem box17503_7_gram679_run24_eq : (box17503_7_gram679_run16.bind (run row17503Orientation.signs 8 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543)) = box17503_7_gram679_run24 := by decide +kernel

private def box17503_7_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram679_run24.bind (run row17503Orientation.signs 8 0x9680864086306310907661526052657161205198619450436052))).map Grid.toRows)
private def box17503_7_gram679_run32 : Option (Grid 11) := box17503_7_gram679_run32Rows.map Grid.ofRows
private theorem box17503_7_gram679_run32_eq : (box17503_7_gram679_run24.bind (run row17503Orientation.signs 8 0x9680864086306310907661526052657161205198619450436052)) = box17503_7_gram679_run32 := by decide +kernel

private def box17503_7_gram679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram679_run32.bind (run row17503Orientation.signs 5 0x96808640863063109076))).map Grid.toRows)
private def box17503_7_gram679_run40 : Option (Grid 11) := box17503_7_gram679_run40Rows.map Grid.ofRows
private theorem box17503_7_gram679_run40_eq : (box17503_7_gram679_run32.bind (run row17503Orientation.signs 5 0x96808640863063109076)) = box17503_7_gram679_run40 := by decide +kernel

private theorem box17503_7_gram679_run : box17503_7_gram675_right.bind (run row17503Orientation.signs 45 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a140a1a38193814381a081908184318031) = box17503_7_gram679_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a140a1a38193814381a081908184318031 box17503_7_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a1 box17503_7_gram679_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a9414031 box17503_7_gram679_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543 box17503_7_gram679_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9680864086306310907661526052657161205198619450436052 box17503_7_gram679_run32_eq (box17503_7_gram679_run40_eq)))))

def box17503_7_gram679 : Tree 11 := .close 45 0x968086408630631090766152605265716120519861945043605275a154a14031215064a995a851989543504397a154a170a197814381a941403153a891a851a851987183954387a184a140a1a38193814381a081908184318031
private theorem box17503_7_gram679_checked : box17503_7_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram675_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram679_run (by decide +kernel)

def box17503_7_gram675 : Tree 11 := .split 6 0x54a190a1a94153a851a8a381 1 8 (160817496562848) box17503_7_gram676 box17503_7_gram679
private theorem box17503_7_gram675_checked : box17503_7_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram673_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram675_run box17503_7_gram675_left_eq box17503_7_gram675_right_eq box17503_7_gram676_checked box17503_7_gram679_checked

def box17503_7_gram673 : Tree 11 := .split 6 0x903191a891a451a484a1a081 8 10 (-134299832650934) box17503_7_gram674 box17503_7_gram675
private theorem box17503_7_gram673_checked : box17503_7_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram661_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram673_run box17503_7_gram673_left_eq box17503_7_gram673_right_eq box17503_7_gram674_checked box17503_7_gram675_checked

def box17503_7_gram661 : Tree 11 := .split 4 0x75a851a893818031 1 10 (108957103927980) box17503_7_gram662 box17503_7_gram673
private theorem box17503_7_gram661_checked : box17503_7_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram660_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram661_run box17503_7_gram661_left_eq box17503_7_gram661_right_eq box17503_7_gram662_checked box17503_7_gram673_checked

private def box17503_7_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram660_right.bind (run row17503Orientation.signs 3 0x438184a18431))).map Grid.toRows)
private def box17503_7_gram680_run0 : Option (Grid 11) := box17503_7_gram680_run0Rows.map Grid.ofRows
private theorem box17503_7_gram680_run0_eq : (box17503_7_gram660_right.bind (run row17503Orientation.signs 3 0x438184a18431)) = box17503_7_gram680_run0 := by decide +kernel

private theorem box17503_7_gram680_run : box17503_7_gram660_right.bind (run row17503Orientation.signs 3 0x438184a18431) = box17503_7_gram680_run0 :=
  box17503_7_gram680_run0_eq

private def box17503_7_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram680_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram680_left : Option (Grid 11) := box17503_7_gram680_leftRows.map Grid.ofRows
private theorem box17503_7_gram680_left_eq : splitChild? row17503Orientation.signs box17503_7_gram680_run0 0 0 1 10 (108957103927980) false = box17503_7_gram680_left := by decide +kernel

private def box17503_7_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram680_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram680_right : Option (Grid 11) := box17503_7_gram680_rightRows.map Grid.ofRows
private theorem box17503_7_gram680_right_eq : splitChild? row17503Orientation.signs box17503_7_gram680_run0 0 0 1 10 (108957103927980) true = box17503_7_gram680_right := by decide +kernel

private def box17503_7_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram680_left.bind (run row17503Orientation.signs 8 0xa041403171a474a14381748387a184a1))).map Grid.toRows)
private def box17503_7_gram681_run0 : Option (Grid 11) := box17503_7_gram681_run0Rows.map Grid.ofRows
private theorem box17503_7_gram681_run0_eq : (box17503_7_gram680_left.bind (run row17503Orientation.signs 8 0xa041403171a474a14381748387a184a1)) = box17503_7_gram681_run0 := by decide +kernel

private theorem box17503_7_gram681_run : box17503_7_gram680_left.bind (run row17503Orientation.signs 8 0xa041403171a474a14381748387a184a1) = box17503_7_gram681_run0 :=
  box17503_7_gram681_run0_eq

private def box17503_7_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram681_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram681_left : Option (Grid 11) := box17503_7_gram681_leftRows.map Grid.ofRows
private theorem box17503_7_gram681_left_eq : splitChild? row17503Orientation.signs box17503_7_gram681_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram681_left := by decide +kernel

private def box17503_7_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram681_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram681_right : Option (Grid 11) := box17503_7_gram681_rightRows.map Grid.ofRows
private theorem box17503_7_gram681_right_eq : splitChild? row17503Orientation.signs box17503_7_gram681_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram681_right := by decide +kernel

private def box17503_7_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram681_left.bind (run row17503Orientation.signs 8 0x31828132328182312130321032a882a521a0a310a210a285a081))).map Grid.toRows)
private def box17503_7_gram682_run0 : Option (Grid 11) := box17503_7_gram682_run0Rows.map Grid.ofRows
private theorem box17503_7_gram682_run0_eq : (box17503_7_gram681_left.bind (run row17503Orientation.signs 8 0x31828132328182312130321032a882a521a0a310a210a285a081)) = box17503_7_gram682_run0 := by decide +kernel

private def box17503_7_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram682_run0.bind (run row17503Orientation.signs 5 0x31828132328182312130))).map Grid.toRows)
private def box17503_7_gram682_run8 : Option (Grid 11) := box17503_7_gram682_run8Rows.map Grid.ofRows
private theorem box17503_7_gram682_run8_eq : (box17503_7_gram682_run0.bind (run row17503Orientation.signs 5 0x31828132328182312130)) = box17503_7_gram682_run8 := by decide +kernel

private theorem box17503_7_gram682_run : box17503_7_gram681_left.bind (run row17503Orientation.signs 13 0x31828132328182312130321032a882a521a0a310a210a285a081) = box17503_7_gram682_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x31828132328182312130321032a882a521a0a310a210a285a081 box17503_7_gram682_run0_eq (box17503_7_gram682_run8_eq)

def box17503_7_gram682 : Tree 11 := .close 13 0x31828132328182312130321032a882a521a0a310a210a285a081
private theorem box17503_7_gram682_checked : box17503_7_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram682_run (by decide +kernel)

private def box17503_7_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram681_right.bind (run row17503Orientation.signs 8 0x619464a995a8954354a19381a94153a891a851a8))).map Grid.toRows)
private def box17503_7_gram683_run0 : Option (Grid 11) := box17503_7_gram683_run0Rows.map Grid.ofRows
private theorem box17503_7_gram683_run0_eq : (box17503_7_gram681_right.bind (run row17503Orientation.signs 8 0x619464a995a8954354a19381a94153a891a851a8)) = box17503_7_gram683_run0 := by decide +kernel

private def box17503_7_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram683_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_7_gram683_run8 : Option (Grid 11) := box17503_7_gram683_run8Rows.map Grid.ofRows
private theorem box17503_7_gram683_run8_eq : (box17503_7_gram683_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_7_gram683_run8 := by decide +kernel

private theorem box17503_7_gram683_run : box17503_7_gram681_right.bind (run row17503Orientation.signs 10 0x619464a995a8954354a19381a94153a891a851a8) = box17503_7_gram683_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a995a8954354a19381a94153a891a851a8 box17503_7_gram683_run0_eq (box17503_7_gram683_run8_eq)

private def box17503_7_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram683_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram683_left : Option (Grid 11) := box17503_7_gram683_leftRows.map Grid.ofRows
private theorem box17503_7_gram683_left_eq : splitChild? row17503Orientation.signs box17503_7_gram683_run8 0 0 1 8 (185376935159826) false = box17503_7_gram683_left := by decide +kernel

private def box17503_7_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram683_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram683_right : Option (Grid 11) := box17503_7_gram683_rightRows.map Grid.ofRows
private theorem box17503_7_gram683_right_eq : splitChild? row17503Orientation.signs box17503_7_gram683_run8 0 0 1 8 (185376935159826) true = box17503_7_gram683_right := by decide +kernel

private def box17503_7_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram683_left.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram684_run0 : Option (Grid 11) := box17503_7_gram684_run0Rows.map Grid.ofRows
private theorem box17503_7_gram684_run0_eq : (box17503_7_gram683_left.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a38193814381a0818031)) = box17503_7_gram684_run0 := by decide +kernel

private def box17503_7_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram684_run0.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a851987183))).map Grid.toRows)
private def box17503_7_gram684_run8 : Option (Grid 11) := box17503_7_gram684_run8Rows.map Grid.ofRows
private theorem box17503_7_gram684_run8_eq : (box17503_7_gram684_run0.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a851987183)) = box17503_7_gram684_run8 := by decide +kernel

private def box17503_7_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram684_run8.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a1))).map Grid.toRows)
private def box17503_7_gram684_run16 : Option (Grid 11) := box17503_7_gram684_run16Rows.map Grid.ofRows
private theorem box17503_7_gram684_run16_eq : (box17503_7_gram684_run8.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a1)) = box17503_7_gram684_run16 := by decide +kernel

private def box17503_7_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram684_run16.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a2517251))).map Grid.toRows)
private def box17503_7_gram684_run24 : Option (Grid 11) := box17503_7_gram684_run24Rows.map Grid.ofRows
private theorem box17503_7_gram684_run24_eq : (box17503_7_gram684_run16.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a2517251)) = box17503_7_gram684_run24 := by decide +kernel

private def box17503_7_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram684_run24.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120))).map Grid.toRows)
private def box17503_7_gram684_run32 : Option (Grid 11) := box17503_7_gram684_run32Rows.map Grid.ofRows
private theorem box17503_7_gram684_run32_eq : (box17503_7_gram684_run24.bind (run row17503Orientation.signs 8 0x312032a992762176a2856194824342a1a251725121a064806120)) = box17503_7_gram684_run32 := by decide +kernel

private def box17503_7_gram684_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram684_run32.bind (run row17503Orientation.signs 5 0x312032a992762176a285))).map Grid.toRows)
private def box17503_7_gram684_run40 : Option (Grid 11) := box17503_7_gram684_run40Rows.map Grid.ofRows
private theorem box17503_7_gram684_run40_eq : (box17503_7_gram684_run32.bind (run row17503Orientation.signs 5 0x312032a992762176a285)) = box17503_7_gram684_run40 := by decide +kernel

private theorem box17503_7_gram684_run : box17503_7_gram683_left.bind (run row17503Orientation.signs 45 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a38193814381a0818031) = box17503_7_gram684_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a38193814381a0818031 box17503_7_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a851987183 box17503_7_gram684_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a1 box17503_7_gram684_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a2517251 box17503_7_gram684_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a992762176a2856194824342a1a251725121a064806120 box17503_7_gram684_run32_eq (box17503_7_gram684_run40_eq)))))

def box17503_7_gram684 : Tree 11 := .close 45 0x312032a992762176a2856194824342a1a251725121a064806120321042969276605292a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a38193814381a0818031
private theorem box17503_7_gram684_checked : box17503_7_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram683_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram684_run (by decide +kernel)

private def box17503_7_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram683_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a0818431))).map Grid.toRows)
private def box17503_7_gram685_run0 : Option (Grid 11) := box17503_7_gram685_run0Rows.map Grid.ofRows
private theorem box17503_7_gram685_run0_eq : (box17503_7_gram683_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a0818431)) = box17503_7_gram685_run0 := by decide +kernel

private def box17503_7_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram685_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a1438142a0))).map Grid.toRows)
private def box17503_7_gram685_run8 : Option (Grid 11) := box17503_7_gram685_run8Rows.map Grid.ofRows
private theorem box17503_7_gram685_run8_eq : (box17503_7_gram685_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a1438142a0)) = box17503_7_gram685_run8 := by decide +kernel

private def box17503_7_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram685_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram685_run16 : Option (Grid 11) := box17503_7_gram685_run16Rows.map Grid.ofRows
private theorem box17503_7_gram685_run16_eq : (box17503_7_gram685_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram685_run16 := by decide +kernel

private theorem box17503_7_gram685_run : box17503_7_gram683_right.bind (run row17503Orientation.signs 17 0x321032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a0818431) = box17503_7_gram685_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a0818431 box17503_7_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a882a5a285a384824342a1438142a0 box17503_7_gram685_run8_eq (box17503_7_gram685_run16_eq))

def box17503_7_gram685 : Tree 11 := .close 17 0x321032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a0818431
private theorem box17503_7_gram685_checked : box17503_7_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram683_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram685_run (by decide +kernel)

def box17503_7_gram683 : Tree 11 := .split 10 0x619464a995a8954354a19381a94153a891a851a8 1 8 (185376935159826) box17503_7_gram684 box17503_7_gram685
private theorem box17503_7_gram683_checked : box17503_7_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram683_run box17503_7_gram683_left_eq box17503_7_gram683_right_eq box17503_7_gram684_checked box17503_7_gram685_checked

def box17503_7_gram681 : Tree 11 := .split 8 0xa041403171a474a14381748387a184a1 8 10 (-134299832650934) box17503_7_gram682 box17503_7_gram683
private theorem box17503_7_gram681_checked : box17503_7_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram681_run box17503_7_gram681_left_eq box17503_7_gram681_right_eq box17503_7_gram682_checked box17503_7_gram683_checked

private def box17503_7_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram680_right.bind (run row17503Orientation.signs 8 0x83212130321021a932a8a28582312130321032a882a5a94121a0a310a21091a891a4a081))).map Grid.toRows)
private def box17503_7_gram686_run0 : Option (Grid 11) := box17503_7_gram686_run0Rows.map Grid.ofRows
private theorem box17503_7_gram686_run0_eq : (box17503_7_gram680_right.bind (run row17503Orientation.signs 8 0x83212130321021a932a8a28582312130321032a882a5a94121a0a310a21091a891a4a081)) = box17503_7_gram686_run0 := by decide +kernel

private def box17503_7_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram686_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a8a28582312130321032a8))).map Grid.toRows)
private def box17503_7_gram686_run8 : Option (Grid 11) := box17503_7_gram686_run8Rows.map Grid.ofRows
private theorem box17503_7_gram686_run8_eq : (box17503_7_gram686_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a8a28582312130321032a8)) = box17503_7_gram686_run8 := by decide +kernel

private def box17503_7_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram686_run8.bind (run row17503Orientation.signs 2 0x83212130))).map Grid.toRows)
private def box17503_7_gram686_run16 : Option (Grid 11) := box17503_7_gram686_run16Rows.map Grid.ofRows
private theorem box17503_7_gram686_run16_eq : (box17503_7_gram686_run8.bind (run row17503Orientation.signs 2 0x83212130)) = box17503_7_gram686_run16 := by decide +kernel

private theorem box17503_7_gram686_run : box17503_7_gram680_right.bind (run row17503Orientation.signs 18 0x83212130321021a932a8a28582312130321032a882a5a94121a0a310a21091a891a4a081) = box17503_7_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x83212130321021a932a8a28582312130321032a882a5a94121a0a310a21091a891a4a081 box17503_7_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x83212130321021a932a8a28582312130321032a8 box17503_7_gram686_run8_eq (box17503_7_gram686_run16_eq))

def box17503_7_gram686 : Tree 11 := .close 18 0x83212130321021a932a8a28582312130321032a882a5a94121a0a310a21091a891a4a081
private theorem box17503_7_gram686_checked : box17503_7_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram680_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram686_run (by decide +kernel)

def box17503_7_gram680 : Tree 11 := .split 3 0x438184a18431 1 10 (108957103927980) box17503_7_gram681 box17503_7_gram686
private theorem box17503_7_gram680_checked : box17503_7_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram660_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram680_run box17503_7_gram680_left_eq box17503_7_gram680_right_eq box17503_7_gram681_checked box17503_7_gram686_checked

def box17503_7_gram660 : Tree 11 := .split 2 0x82a5a285 1 8 (173097215861337) box17503_7_gram661 box17503_7_gram680
theorem box17503_7_gram660_checked : box17503_7_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram659_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram660_run box17503_7_gram660_left_eq box17503_7_gram660_right_eq box17503_7_gram661_checked box17503_7_gram680_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
