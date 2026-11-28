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
private theorem box17503_15_gram143_run : box17503_15_gram129_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram129_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram129_right

private def box17503_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram129_right 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram143_left : Option (Grid 11) := box17503_15_gram143_leftRows.map Grid.ofRows
private theorem box17503_15_gram143_left_eq : splitChild? row17503Orientation.signs box17503_15_gram129_right 0 0 8 10 (-127423732327198) false = box17503_15_gram143_left := by decide +kernel

private def box17503_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram129_right 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram143_right : Option (Grid 11) := box17503_15_gram143_rightRows.map Grid.ofRows
private theorem box17503_15_gram143_right_eq : splitChild? row17503Orientation.signs box17503_15_gram129_right 0 0 8 10 (-127423732327198) true = box17503_15_gram143_right := by decide +kernel

private def box17503_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram143_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram144_run0 : Option (Grid 11) := box17503_15_gram144_run0Rows.map Grid.ofRows
private theorem box17503_15_gram144_run0_eq : (box17503_15_gram143_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram144_run0 := by decide +kernel

private theorem box17503_15_gram144_run : box17503_15_gram143_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram144_run0 :=
  box17503_15_gram144_run0_eq

private def box17503_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram144_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram144_left : Option (Grid 11) := box17503_15_gram144_leftRows.map Grid.ofRows
private theorem box17503_15_gram144_left_eq : splitChild? row17503Orientation.signs box17503_15_gram144_run0 0 0 1 8 (177226635255925) false = box17503_15_gram144_left := by decide +kernel

private def box17503_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram144_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram144_right : Option (Grid 11) := box17503_15_gram144_rightRows.map Grid.ofRows
private theorem box17503_15_gram144_right_eq : splitChild? row17503Orientation.signs box17503_15_gram144_run0 0 0 1 8 (177226635255925) true = box17503_15_gram144_right := by decide +kernel

private def box17503_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram144_left.bind (run row17503Orientation.signs 4 0xa041403143818031))).map Grid.toRows)
private def box17503_15_gram145_run0 : Option (Grid 11) := box17503_15_gram145_run0Rows.map Grid.ofRows
private theorem box17503_15_gram145_run0_eq : (box17503_15_gram144_left.bind (run row17503Orientation.signs 4 0xa041403143818031)) = box17503_15_gram145_run0 := by decide +kernel

private theorem box17503_15_gram145_run : box17503_15_gram144_left.bind (run row17503Orientation.signs 4 0xa041403143818031) = box17503_15_gram145_run0 :=
  box17503_15_gram145_run0_eq

private def box17503_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram145_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram145_left : Option (Grid 11) := box17503_15_gram145_leftRows.map Grid.ofRows
private theorem box17503_15_gram145_left_eq : splitChild? row17503Orientation.signs box17503_15_gram145_run0 0 0 1 10 (41473249224938) false = box17503_15_gram145_left := by decide +kernel

private def box17503_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram145_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram145_right : Option (Grid 11) := box17503_15_gram145_rightRows.map Grid.ofRows
private theorem box17503_15_gram145_right_eq : splitChild? row17503Orientation.signs box17503_15_gram145_run0 0 0 1 10 (41473249224938) true = box17503_15_gram145_right := by decide +kernel

private def box17503_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram145_left.bind (run row17503Orientation.signs 8 0xa251518775a1518775a151a85187518387a175a853a887a3a381))).map Grid.toRows)
private def box17503_15_gram146_run0 : Option (Grid 11) := box17503_15_gram146_run0Rows.map Grid.ofRows
private theorem box17503_15_gram146_run0_eq : (box17503_15_gram145_left.bind (run row17503Orientation.signs 8 0xa251518775a1518775a151a85187518387a175a853a887a3a381)) = box17503_15_gram146_run0 := by decide +kernel

private def box17503_15_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram146_run0.bind (run row17503Orientation.signs 5 0xa251518775a1518775a1))).map Grid.toRows)
private def box17503_15_gram146_run8 : Option (Grid 11) := box17503_15_gram146_run8Rows.map Grid.ofRows
private theorem box17503_15_gram146_run8_eq : (box17503_15_gram146_run0.bind (run row17503Orientation.signs 5 0xa251518775a1518775a1)) = box17503_15_gram146_run8 := by decide +kernel

private theorem box17503_15_gram146_run : box17503_15_gram145_left.bind (run row17503Orientation.signs 13 0xa251518775a1518775a151a85187518387a175a853a887a3a381) = box17503_15_gram146_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa251518775a1518775a151a85187518387a175a853a887a3a381 box17503_15_gram146_run0_eq (box17503_15_gram146_run8_eq)

private def box17503_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram146_run8 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram146_left : Option (Grid 11) := box17503_15_gram146_leftRows.map Grid.ofRows
private theorem box17503_15_gram146_left_eq : splitChild? row17503Orientation.signs box17503_15_gram146_run8 0 0 8 10 (-139702372770378) false = box17503_15_gram146_left := by decide +kernel

private def box17503_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram146_run8 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram146_right : Option (Grid 11) := box17503_15_gram146_rightRows.map Grid.ofRows
private theorem box17503_15_gram146_right_eq : splitChild? row17503Orientation.signs box17503_15_gram146_run8 0 0 8 10 (-139702372770378) true = box17503_15_gram146_right := by decide +kernel

private def box17503_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram146_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1725182a021a051a8a984918484a1a081))).map Grid.toRows)
private def box17503_15_gram147_run0 : Option (Grid 11) := box17503_15_gram147_run0Rows.map Grid.ofRows
private theorem box17503_15_gram147_run0_eq : (box17503_15_gram146_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1725182a021a051a8a984918484a1a081)) = box17503_15_gram147_run0 := by decide +kernel

private def box17503_15_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram147_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1))).map Grid.toRows)
private def box17503_15_gram147_run8 : Option (Grid 11) := box17503_15_gram147_run8Rows.map Grid.ofRows
private theorem box17503_15_gram147_run8_eq : (box17503_15_gram147_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1)) = box17503_15_gram147_run8 := by decide +kernel

private def box17503_15_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram147_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1))).map Grid.toRows)
private def box17503_15_gram147_run16 : Option (Grid 11) := box17503_15_gram147_run16Rows.map Grid.ofRows
private theorem box17503_15_gram147_run16_eq : (box17503_15_gram147_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1)) = box17503_15_gram147_run16 := by decide +kernel

private def box17503_15_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram147_run16.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_15_gram147_run24 : Option (Grid 11) := box17503_15_gram147_run24Rows.map Grid.ofRows
private theorem box17503_15_gram147_run24_eq : (box17503_15_gram147_run16.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_15_gram147_run24 := by decide +kernel

private theorem box17503_15_gram147_run : box17503_15_gram146_left.bind (run row17503Orientation.signs 29 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1725182a021a051a8a984918484a1a081) = box17503_15_gram147_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1725182a021a051a8a984918484a1a081 box17503_15_gram147_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1 box17503_15_gram147_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1 box17503_15_gram147_run16_eq (box17503_15_gram147_run24_eq)))

def box17503_15_gram147 : Tree 11 := .close 29 0x9276976297a192a172a1a251a941a92121a09276a28591a272a1a25182a021a051879276a28597a175a1725182a021a051a8a984918484a1a081
private theorem box17503_15_gram147_checked : box17503_15_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram146_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram147_run (by decide +kernel)

private def box17503_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram146_right.bind (run row17503Orientation.signs 8 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a05187a087a9849184708387a184a1a081))).map Grid.toRows)
private def box17503_15_gram148_run0 : Option (Grid 11) := box17503_15_gram148_run0Rows.map Grid.ofRows
private theorem box17503_15_gram148_run0_eq : (box17503_15_gram146_right.bind (run row17503Orientation.signs 8 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a05187a087a9849184708387a184a1a081)) = box17503_15_gram148_run0 := by decide +kernel

private def box17503_15_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram148_run0.bind (run row17503Orientation.signs 8 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a0))).map Grid.toRows)
private def box17503_15_gram148_run8 : Option (Grid 11) := box17503_15_gram148_run8Rows.map Grid.ofRows
private theorem box17503_15_gram148_run8_eq : (box17503_15_gram148_run0.bind (run row17503Orientation.signs 8 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a0)) = box17503_15_gram148_run8 := by decide +kernel

private def box17503_15_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram148_run8.bind (run row17503Orientation.signs 8 0x927697a4976274a192a172a17451a251a92121a09276))).map Grid.toRows)
private def box17503_15_gram148_run16 : Option (Grid 11) := box17503_15_gram148_run16Rows.map Grid.ofRows
private theorem box17503_15_gram148_run16_eq : (box17503_15_gram148_run8.bind (run row17503Orientation.signs 8 0x927697a4976274a192a172a17451a251a92121a09276)) = box17503_15_gram148_run16 := by decide +kernel

private def box17503_15_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram148_run16.bind (run row17503Orientation.signs 3 0x927697a49762))).map Grid.toRows)
private def box17503_15_gram148_run24 : Option (Grid 11) := box17503_15_gram148_run24Rows.map Grid.ofRows
private theorem box17503_15_gram148_run24_eq : (box17503_15_gram148_run16.bind (run row17503Orientation.signs 3 0x927697a49762)) = box17503_15_gram148_run24 := by decide +kernel

private theorem box17503_15_gram148_run : box17503_15_gram146_right.bind (run row17503Orientation.signs 27 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a05187a087a9849184708387a184a1a081) = box17503_15_gram148_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a05187a087a9849184708387a184a1a081 box17503_15_gram148_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a0 box17503_15_gram148_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a4976274a192a172a17451a251a92121a09276 box17503_15_gram148_run16_eq (box17503_15_gram148_run24_eq)))

def box17503_15_gram148 : Tree 11 := .close 27 0x927697a4976274a192a172a17451a251a92121a09276a28597a175a154a172a1a25182a021a05187a087a9849184708387a184a1a081
private theorem box17503_15_gram148_checked : box17503_15_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram146_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram148_run (by decide +kernel)

def box17503_15_gram146 : Tree 11 := .split 13 0xa251518775a1518775a151a85187518387a175a853a887a3a381 8 10 (-139702372770378) box17503_15_gram147 box17503_15_gram148
private theorem box17503_15_gram146_checked : box17503_15_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram145_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram146_run box17503_15_gram146_left_eq box17503_15_gram146_right_eq box17503_15_gram147_checked box17503_15_gram148_checked

private theorem box17503_15_gram149_run : box17503_15_gram145_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram145_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram145_right

private def box17503_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram145_right 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram149_left : Option (Grid 11) := box17503_15_gram149_leftRows.map Grid.ofRows
private theorem box17503_15_gram149_left_eq : splitChild? row17503Orientation.signs box17503_15_gram145_right 0 0 8 10 (-139702372770378) false = box17503_15_gram149_left := by decide +kernel

private def box17503_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram145_right 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram149_right : Option (Grid 11) := box17503_15_gram149_rightRows.map Grid.ofRows
private theorem box17503_15_gram149_right_eq : splitChild? row17503Orientation.signs box17503_15_gram145_right 0 0 8 10 (-139702372770378) true = box17503_15_gram149_right := by decide +kernel

private def box17503_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram149_left.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a8518397a153a882a5a984918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram150_run0 : Option (Grid 11) := box17503_15_gram150_run0Rows.map Grid.ofRows
private theorem box17503_15_gram150_run0_eq : (box17503_15_gram149_left.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a8518397a153a882a5a984918484a1a381a081)) = box17503_15_gram150_run0 := by decide +kernel

private def box17503_15_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_run0.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a85183))).map Grid.toRows)
private def box17503_15_gram150_run8 : Option (Grid 11) := box17503_15_gram150_run8Rows.map Grid.ofRows
private theorem box17503_15_gram150_run8_eq : (box17503_15_gram150_run0.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a85183)) = box17503_15_gram150_run8 := by decide +kernel

private def box17503_15_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_run8.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram150_run16 : Option (Grid 11) := box17503_15_gram150_run16Rows.map Grid.ofRows
private theorem box17503_15_gram150_run16_eq : (box17503_15_gram150_run8.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0)) = box17503_15_gram150_run16 := by decide +kernel

private def box17503_15_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_run16.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0))).map Grid.toRows)
private def box17503_15_gram150_run24 : Option (Grid 11) := box17503_15_gram150_run24Rows.map Grid.ofRows
private theorem box17503_15_gram150_run24_eq : (box17503_15_gram150_run16.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0)) = box17503_15_gram150_run24 := by decide +kernel

private def box17503_15_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_run24.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251))).map Grid.toRows)
private def box17503_15_gram150_run32 : Option (Grid 11) := box17503_15_gram150_run32Rows.map Grid.ofRows
private theorem box17503_15_gram150_run32_eq : (box17503_15_gram150_run24.bind (run row17503Orientation.signs 8 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251)) = box17503_15_gram150_run32 := by decide +kernel

private def box17503_15_gram150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_run32.bind (run row17503Orientation.signs 5 0x21a99276a28591a297a1))).map Grid.toRows)
private def box17503_15_gram150_run40 : Option (Grid 11) := box17503_15_gram150_run40Rows.map Grid.ofRows
private theorem box17503_15_gram150_run40_eq : (box17503_15_gram150_run32.bind (run row17503Orientation.signs 5 0x21a99276a28591a297a1)) = box17503_15_gram150_run40 := by decide +kernel

private theorem box17503_15_gram150_run : box17503_15_gram149_left.bind (run row17503Orientation.signs 45 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a8518397a153a882a5a984918484a1a381a081) = box17503_15_gram150_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a8518397a153a882a5a984918484a1a381a081 box17503_15_gram150_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a85183 box17503_15_gram150_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0 box17503_15_gram150_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0 box17503_15_gram150_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251 box17503_15_gram150_run32_eq (box17503_15_gram150_run40_eq)))))

private def box17503_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram150_run40 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram150_left : Option (Grid 11) := box17503_15_gram150_leftRows.map Grid.ofRows
private theorem box17503_15_gram150_left_eq : splitChild? row17503Orientation.signs box17503_15_gram150_run40 0 0 1 8 (165292165390749) false = box17503_15_gram150_left := by decide +kernel

private def box17503_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram150_run40 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram150_right : Option (Grid 11) := box17503_15_gram150_rightRows.map Grid.ofRows
private theorem box17503_15_gram150_right_eq : splitChild? row17503Orientation.signs box17503_15_gram150_run40 0 0 1 8 (165292165390749) true = box17503_15_gram150_right := by decide +kernel

private def box17503_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_left.bind (run row17503Orientation.signs 8 0x809490a2a08284a192a140a1a0819081a9418231803121a03210))).map Grid.toRows)
private def box17503_15_gram151_run0 : Option (Grid 11) := box17503_15_gram151_run0Rows.map Grid.ofRows
private theorem box17503_15_gram151_run0_eq : (box17503_15_gram150_left.bind (run row17503Orientation.signs 8 0x809490a2a08284a192a140a1a0819081a9418231803121a03210)) = box17503_15_gram151_run0 := by decide +kernel

private def box17503_15_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram151_run0.bind (run row17503Orientation.signs 5 0x809490a2a08284a192a1))).map Grid.toRows)
private def box17503_15_gram151_run8 : Option (Grid 11) := box17503_15_gram151_run8Rows.map Grid.ofRows
private theorem box17503_15_gram151_run8_eq : (box17503_15_gram151_run0.bind (run row17503Orientation.signs 5 0x809490a2a08284a192a1)) = box17503_15_gram151_run8 := by decide +kernel

private theorem box17503_15_gram151_run : box17503_15_gram150_left.bind (run row17503Orientation.signs 13 0x809490a2a08284a192a140a1a0819081a9418231803121a03210) = box17503_15_gram151_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2a08284a192a140a1a0819081a9418231803121a03210 box17503_15_gram151_run0_eq (box17503_15_gram151_run8_eq)

def box17503_15_gram151 : Tree 11 := .close 13 0x809490a2a08284a192a140a1a0819081a9418231803121a03210
private theorem box17503_15_gram151_checked : box17503_15_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram150_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram151_run (by decide +kernel)

private def box17503_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram150_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a941823121a03210))).map Grid.toRows)
private def box17503_15_gram152_run0 : Option (Grid 11) := box17503_15_gram152_run0Rows.map Grid.ofRows
private theorem box17503_15_gram152_run0_eq : (box17503_15_gram150_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a941823121a03210)) = box17503_15_gram152_run0 := by decide +kernel

private theorem box17503_15_gram152_run : box17503_15_gram150_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a941823121a03210) = box17503_15_gram152_run0 :=
  box17503_15_gram152_run0_eq

def box17503_15_gram152 : Tree 11 := .close 8 0x21a77296a28592a1a941823121a03210
private theorem box17503_15_gram152_checked : box17503_15_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram152_run (by decide +kernel)

def box17503_15_gram150 : Tree 11 := .split 45 0x21a99276a28591a297a190a1a94182a0a285908391a29381a251725182a021a09276a285725182a021a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25151a8518397a153a882a5a984918484a1a381a081 1 8 (165292165390749) box17503_15_gram151 box17503_15_gram152
private theorem box17503_15_gram150_checked : box17503_15_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram150_run box17503_15_gram150_left_eq box17503_15_gram150_right_eq box17503_15_gram151_checked box17503_15_gram152_checked

private def box17503_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram149_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a8518387a153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram153_run0 : Option (Grid 11) := box17503_15_gram153_run0Rows.map Grid.ofRows
private theorem box17503_15_gram153_run0_eq : (box17503_15_gram149_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a8518387a153a8a984918487a384a1a381a081)) = box17503_15_gram153_run0 := by decide +kernel

private def box17503_15_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram153_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a85183))).map Grid.toRows)
private def box17503_15_gram153_run8 : Option (Grid 11) := box17503_15_gram153_run8Rows.map Grid.ofRows
private theorem box17503_15_gram153_run8_eq : (box17503_15_gram153_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a85183)) = box17503_15_gram153_run8 := by decide +kernel

private def box17503_15_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram153_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a1))).map Grid.toRows)
private def box17503_15_gram153_run16 : Option (Grid 11) := box17503_15_gram153_run16Rows.map Grid.ofRows
private theorem box17503_15_gram153_run16_eq : (box17503_15_gram153_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a1)) = box17503_15_gram153_run16 := by decide +kernel

private def box17503_15_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram153_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a0))).map Grid.toRows)
private def box17503_15_gram153_run24 : Option (Grid 11) := box17503_15_gram153_run24Rows.map Grid.ofRows
private theorem box17503_15_gram153_run24_eq : (box17503_15_gram153_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a0)) = box17503_15_gram153_run24 := by decide +kernel

private def box17503_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram153_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1))).map Grid.toRows)
private def box17503_15_gram153_run32 : Option (Grid 11) := box17503_15_gram153_run32Rows.map Grid.ofRows
private theorem box17503_15_gram153_run32_eq : (box17503_15_gram153_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1)) = box17503_15_gram153_run32 := by decide +kernel

private def box17503_15_gram153_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram153_run32.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram153_run40 : Option (Grid 11) := box17503_15_gram153_run40Rows.map Grid.ofRows
private theorem box17503_15_gram153_run40_eq : (box17503_15_gram153_run32.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram153_run40 := by decide +kernel

private theorem box17503_15_gram153_run : box17503_15_gram149_right.bind (run row17503Orientation.signs 41 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a8518387a153a8a984918487a384a1a381a081) = box17503_15_gram153_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a8518387a153a8a984918487a384a1a381a081 box17503_15_gram153_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a85183 box17503_15_gram153_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a1 box17503_15_gram153_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a0 box17503_15_gram153_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285976297a192a172a1 box17503_15_gram153_run32_eq (box17503_15_gram153_run40_eq)))))

def box17503_15_gram153 : Tree 11 := .close 41 0x21a7219772969276a285976297a192a172a1a94182a021a09276a28591a2725182a021a09276a285725182a021a0a28575a182a0518797a175a19781a25151a8518387a153a8a984918487a384a1a381a081
private theorem box17503_15_gram153_checked : box17503_15_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram153_run (by decide +kernel)

def box17503_15_gram149 : Tree 11 := .split 0 0x0 8 10 (-139702372770378) box17503_15_gram150 box17503_15_gram153
private theorem box17503_15_gram149_checked : box17503_15_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram145_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram149_run box17503_15_gram149_left_eq box17503_15_gram149_right_eq box17503_15_gram150_checked box17503_15_gram153_checked

def box17503_15_gram145 : Tree 11 := .split 4 0xa041403143818031 1 10 (41473249224938) box17503_15_gram146 box17503_15_gram149
private theorem box17503_15_gram145_checked : box17503_15_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram144_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram145_run box17503_15_gram145_left_eq box17503_15_gram145_right_eq box17503_15_gram146_checked box17503_15_gram149_checked

private def box17503_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram144_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_15_gram154_run0 : Option (Grid 11) := box17503_15_gram154_run0Rows.map Grid.ofRows
private theorem box17503_15_gram154_run0_eq : (box17503_15_gram144_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_15_gram154_run0 := by decide +kernel

private theorem box17503_15_gram154_run : box17503_15_gram144_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_15_gram154_run0 :=
  box17503_15_gram154_run0_eq

private def box17503_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram154_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram154_left : Option (Grid 11) := box17503_15_gram154_leftRows.map Grid.ofRows
private theorem box17503_15_gram154_left_eq : splitChild? row17503Orientation.signs box17503_15_gram154_run0 0 0 1 10 (41473249224938) false = box17503_15_gram154_left := by decide +kernel

private def box17503_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram154_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram154_right : Option (Grid 11) := box17503_15_gram154_rightRows.map Grid.ofRows
private theorem box17503_15_gram154_right_eq : splitChild? row17503Orientation.signs box17503_15_gram154_run0 0 0 1 10 (41473249224938) true = box17503_15_gram154_right := by decide +kernel

private def box17503_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram154_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1))).map Grid.toRows)
private def box17503_15_gram155_run0 : Option (Grid 11) := box17503_15_gram155_run0Rows.map Grid.ofRows
private theorem box17503_15_gram155_run0_eq : (box17503_15_gram154_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1)) = box17503_15_gram155_run0 := by decide +kernel

private theorem box17503_15_gram155_run : box17503_15_gram154_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1) = box17503_15_gram155_run0 :=
  box17503_15_gram155_run0_eq

private def box17503_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram155_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram155_left : Option (Grid 11) := box17503_15_gram155_leftRows.map Grid.ofRows
private theorem box17503_15_gram155_left_eq : splitChild? row17503Orientation.signs box17503_15_gram155_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram155_left := by decide +kernel

private def box17503_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram155_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram155_right : Option (Grid 11) := box17503_15_gram155_rightRows.map Grid.ofRows
private theorem box17503_15_gram155_right_eq : splitChild? row17503Orientation.signs box17503_15_gram155_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram155_right := by decide +kernel

private def box17503_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram155_left.bind (run row17503Orientation.signs 5 0x512050a8a285a081a980))).map Grid.toRows)
private def box17503_15_gram156_run0 : Option (Grid 11) := box17503_15_gram156_run0Rows.map Grid.ofRows
private theorem box17503_15_gram156_run0_eq : (box17503_15_gram155_left.bind (run row17503Orientation.signs 5 0x512050a8a285a081a980)) = box17503_15_gram156_run0 := by decide +kernel

private theorem box17503_15_gram156_run : box17503_15_gram155_left.bind (run row17503Orientation.signs 5 0x512050a8a285a081a980) = box17503_15_gram156_run0 :=
  box17503_15_gram156_run0_eq

private def box17503_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram156_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram156_left : Option (Grid 11) := box17503_15_gram156_leftRows.map Grid.ofRows
private theorem box17503_15_gram156_left_eq : splitChild? row17503Orientation.signs box17503_15_gram156_run0 0 0 1 8 (189161105121101) false = box17503_15_gram156_left := by decide +kernel

private def box17503_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram156_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram156_right : Option (Grid 11) := box17503_15_gram156_rightRows.map Grid.ofRows
private theorem box17503_15_gram156_right_eq : splitChild? row17503Orientation.signs box17503_15_gram156_run0 0 0 1 8 (189161105121101) true = box17503_15_gram156_right := by decide +kernel

private def box17503_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram156_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram157_run0 : Option (Grid 11) := box17503_15_gram157_run0Rows.map Grid.ofRows
private theorem box17503_15_gram157_run0_eq : (box17503_15_gram156_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_15_gram157_run0 := by decide +kernel

private def box17503_15_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram157_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_15_gram157_run8 : Option (Grid 11) := box17503_15_gram157_run8Rows.map Grid.ofRows
private theorem box17503_15_gram157_run8_eq : (box17503_15_gram157_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0)) = box17503_15_gram157_run8 := by decide +kernel

private theorem box17503_15_gram157_run : box17503_15_gram156_left.bind (run row17503Orientation.signs 15 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_15_gram157_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031 box17503_15_gram157_run0_eq (box17503_15_gram157_run8_eq)

def box17503_15_gram157 : Tree 11 := .close 15 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_15_gram157_checked : box17503_15_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram156_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram157_run (by decide +kernel)

private def box17503_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram156_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a984a0818431))).map Grid.toRows)
private def box17503_15_gram158_run0 : Option (Grid 11) := box17503_15_gram158_run0Rows.map Grid.ofRows
private theorem box17503_15_gram158_run0_eq : (box17503_15_gram156_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a984a0818431)) = box17503_15_gram158_run0 := by decide +kernel

private def box17503_15_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram158_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_15_gram158_run8 : Option (Grid 11) := box17503_15_gram158_run8Rows.map Grid.ofRows
private theorem box17503_15_gram158_run8_eq : (box17503_15_gram158_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_15_gram158_run8 := by decide +kernel

private theorem box17503_15_gram158_run : box17503_15_gram156_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a051a8a984a0818431) = box17503_15_gram158_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a051a8a984a0818431 box17503_15_gram158_run0_eq (box17503_15_gram158_run8_eq)

def box17503_15_gram158 : Tree 11 := .close 10 0x927697a192a172a1a25121a051a8a984a0818431
private theorem box17503_15_gram158_checked : box17503_15_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram156_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram158_run (by decide +kernel)

def box17503_15_gram156 : Tree 11 := .split 5 0x512050a8a285a081a980 1 8 (189161105121101) box17503_15_gram157 box17503_15_gram158
private theorem box17503_15_gram156_checked : box17503_15_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram155_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram156_run box17503_15_gram156_left_eq box17503_15_gram156_right_eq box17503_15_gram157_checked box17503_15_gram158_checked

private def box17503_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram155_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_15_gram159_run0 : Option (Grid 11) := box17503_15_gram159_run0Rows.map Grid.ofRows
private theorem box17503_15_gram159_run0_eq : (box17503_15_gram155_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_15_gram159_run0 := by decide +kernel

private theorem box17503_15_gram159_run : box17503_15_gram155_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_15_gram159_run0 :=
  box17503_15_gram159_run0_eq

private def box17503_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram159_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram159_left : Option (Grid 11) := box17503_15_gram159_leftRows.map Grid.ofRows
private theorem box17503_15_gram159_left_eq : splitChild? row17503Orientation.signs box17503_15_gram159_run0 0 0 1 8 (189161105121101) false = box17503_15_gram159_left := by decide +kernel

private def box17503_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram159_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram159_right : Option (Grid 11) := box17503_15_gram159_rightRows.map Grid.ofRows
private theorem box17503_15_gram159_right_eq : splitChild? row17503Orientation.signs box17503_15_gram159_run0 0 0 1 8 (189161105121101) true = box17503_15_gram159_right := by decide +kernel

private def box17503_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram159_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a14081a2514031a98051a884a14381a0818031))).map Grid.toRows)
private def box17503_15_gram160_run0 : Option (Grid 11) := box17503_15_gram160_run0Rows.map Grid.ofRows
private theorem box17503_15_gram160_run0_eq : (box17503_15_gram159_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a14081a2514031a98051a884a14381a0818031)) = box17503_15_gram160_run0 := by decide +kernel

private def box17503_15_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram160_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a14081))).map Grid.toRows)
private def box17503_15_gram160_run8 : Option (Grid 11) := box17503_15_gram160_run8Rows.map Grid.ofRows
private theorem box17503_15_gram160_run8_eq : (box17503_15_gram160_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a14081)) = box17503_15_gram160_run8 := by decide +kernel

private def box17503_15_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram160_run8.bind (run row17503Orientation.signs 3 0x729697a192a1))).map Grid.toRows)
private def box17503_15_gram160_run16 : Option (Grid 11) := box17503_15_gram160_run16Rows.map Grid.ofRows
private theorem box17503_15_gram160_run16_eq : (box17503_15_gram160_run8.bind (run row17503Orientation.signs 3 0x729697a192a1)) = box17503_15_gram160_run16 := by decide +kernel

private theorem box17503_15_gram160_run : box17503_15_gram159_left.bind (run row17503Orientation.signs 19 0x729697a192a1a251725121a0a980908475a190a14081a2514031a98051a884a14381a0818031) = box17503_15_gram160_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x729697a192a1a251725121a0a980908475a190a14081a2514031a98051a884a14381a0818031 box17503_15_gram160_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x729697a192a1a251725121a0a980908475a190a14081 box17503_15_gram160_run8_eq (box17503_15_gram160_run16_eq))

def box17503_15_gram160 : Tree 11 := .close 19 0x729697a192a1a251725121a0a980908475a190a14081a2514031a98051a884a14381a0818031
private theorem box17503_15_gram160_checked : box17503_15_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram160_run (by decide +kernel)

private def box17503_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram159_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a89184908484a190a140a1a9814381a08184318031))).map Grid.toRows)
private def box17503_15_gram161_run0 : Option (Grid 11) := box17503_15_gram161_run0Rows.map Grid.ofRows
private theorem box17503_15_gram161_run0_eq : (box17503_15_gram159_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a89184908484a190a140a1a9814381a08184318031)) = box17503_15_gram161_run0 := by decide +kernel

private def box17503_15_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram161_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a891849084))).map Grid.toRows)
private def box17503_15_gram161_run8 : Option (Grid 11) := box17503_15_gram161_run8Rows.map Grid.ofRows
private theorem box17503_15_gram161_run8_eq : (box17503_15_gram161_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a891849084)) = box17503_15_gram161_run8 := by decide +kernel

private def box17503_15_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram161_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1))).map Grid.toRows)
private def box17503_15_gram161_run16 : Option (Grid 11) := box17503_15_gram161_run16Rows.map Grid.ofRows
private theorem box17503_15_gram161_run16_eq : (box17503_15_gram161_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1)) = box17503_15_gram161_run16 := by decide +kernel

private def box17503_15_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram161_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980))).map Grid.toRows)
private def box17503_15_gram161_run24 : Option (Grid 11) := box17503_15_gram161_run24Rows.map Grid.ofRows
private theorem box17503_15_gram161_run24_eq : (box17503_15_gram161_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a290a980)) = box17503_15_gram161_run24 := by decide +kernel

private def box17503_15_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram161_run24.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_15_gram161_run32 : Option (Grid 11) := box17503_15_gram161_run32Rows.map Grid.ofRows
private theorem box17503_15_gram161_run32_eq : (box17503_15_gram161_run24.bind (run row17503Orientation.signs 1 0x9762)) = box17503_15_gram161_run32 := by decide +kernel

private theorem box17503_15_gram161_run : box17503_15_gram159_right.bind (run row17503Orientation.signs 33 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a89184908484a190a140a1a9814381a08184318031) = box17503_15_gram161_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a89184908484a190a140a1a9814381a08184318031 box17503_15_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a891849084 box17503_15_gram161_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1 box17503_15_gram161_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a172a1a251a92121a0a290a980 box17503_15_gram161_run24_eq (box17503_15_gram161_run32_eq))))

def box17503_15_gram161 : Tree 11 := .close 33 0x976297a192a172a1a251a92121a0a290a980512021a950a89276908497a172a190a1a251a041403121a0a98051a89184908484a190a140a1a9814381a08184318031
private theorem box17503_15_gram161_checked : box17503_15_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram159_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram161_run (by decide +kernel)

def box17503_15_gram159 : Tree 11 := .split 2 0x512050a8 1 8 (189161105121101) box17503_15_gram160 box17503_15_gram161
private theorem box17503_15_gram159_checked : box17503_15_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram155_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram159_run box17503_15_gram159_left_eq box17503_15_gram159_right_eq box17503_15_gram160_checked box17503_15_gram161_checked

def box17503_15_gram155 : Tree 11 := .split 7 0xa041403143819041918484a140a1 8 10 (-139702372770378) box17503_15_gram156 box17503_15_gram159
private theorem box17503_15_gram155_checked : box17503_15_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram154_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram155_run box17503_15_gram155_left_eq box17503_15_gram155_right_eq box17503_15_gram156_checked box17503_15_gram159_checked

private def box17503_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram154_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081))).map Grid.toRows)
private def box17503_15_gram162_run0 : Option (Grid 11) := box17503_15_gram162_run0Rows.map Grid.ofRows
private theorem box17503_15_gram162_run0_eq : (box17503_15_gram154_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081)) = box17503_15_gram162_run0 := by decide +kernel

private theorem box17503_15_gram162_run : box17503_15_gram154_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081) = box17503_15_gram162_run0 :=
  box17503_15_gram162_run0_eq

private def box17503_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram162_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram162_left : Option (Grid 11) := box17503_15_gram162_leftRows.map Grid.ofRows
private theorem box17503_15_gram162_left_eq : splitChild? row17503Orientation.signs box17503_15_gram162_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram162_left := by decide +kernel

private def box17503_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram162_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram162_right : Option (Grid 11) := box17503_15_gram162_rightRows.map Grid.ofRows
private theorem box17503_15_gram162_right_eq : splitChild? row17503Orientation.signs box17503_15_gram162_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram162_right := by decide +kernel

private def box17503_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram162_left.bind (run row17503Orientation.signs 5 0x512050a8a285a081a980))).map Grid.toRows)
private def box17503_15_gram163_run0 : Option (Grid 11) := box17503_15_gram163_run0Rows.map Grid.ofRows
private theorem box17503_15_gram163_run0_eq : (box17503_15_gram162_left.bind (run row17503Orientation.signs 5 0x512050a8a285a081a980)) = box17503_15_gram163_run0 := by decide +kernel

private theorem box17503_15_gram163_run : box17503_15_gram162_left.bind (run row17503Orientation.signs 5 0x512050a8a285a081a980) = box17503_15_gram163_run0 :=
  box17503_15_gram163_run0_eq

private def box17503_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram163_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram163_left : Option (Grid 11) := box17503_15_gram163_leftRows.map Grid.ofRows
private theorem box17503_15_gram163_left_eq : splitChild? row17503Orientation.signs box17503_15_gram163_run0 0 0 1 8 (189161105121101) false = box17503_15_gram163_left := by decide +kernel

private def box17503_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram163_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram163_right : Option (Grid 11) := box17503_15_gram163_rightRows.map Grid.ofRows
private theorem box17503_15_gram163_right_eq : splitChild? row17503Orientation.signs box17503_15_gram163_run0 0 0 1 8 (189161105121101) true = box17503_15_gram163_right := by decide +kernel

private def box17503_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram163_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram164_run0 : Option (Grid 11) := box17503_15_gram164_run0Rows.map Grid.ofRows
private theorem box17503_15_gram164_run0_eq : (box17503_15_gram163_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89184908484a190a140a1a0818031)) = box17503_15_gram164_run0 := by decide +kernel

private def box17503_15_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram164_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a980))).map Grid.toRows)
private def box17503_15_gram164_run8 : Option (Grid 11) := box17503_15_gram164_run8Rows.map Grid.ofRows
private theorem box17503_15_gram164_run8_eq : (box17503_15_gram164_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a980)) = box17503_15_gram164_run8 := by decide +kernel

private def box17503_15_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram164_run8.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_15_gram164_run16 : Option (Grid 11) := box17503_15_gram164_run16Rows.map Grid.ofRows
private theorem box17503_15_gram164_run16_eq : (box17503_15_gram164_run8.bind (run row17503Orientation.signs 1 0x5120)) = box17503_15_gram164_run16 := by decide +kernel

private theorem box17503_15_gram164_run : box17503_15_gram163_left.bind (run row17503Orientation.signs 17 0x512021a950a8927697a172a1a25121a0a98051a89184908484a190a140a1a0818031) = box17503_15_gram164_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x512021a950a8927697a172a1a25121a0a98051a89184908484a190a140a1a0818031 box17503_15_gram164_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a8927697a172a1a25121a0a980 box17503_15_gram164_run8_eq (box17503_15_gram164_run16_eq))

def box17503_15_gram164 : Tree 11 := .close 17 0x512021a950a8927697a172a1a25121a0a98051a89184908484a190a140a1a0818031
private theorem box17503_15_gram164_checked : box17503_15_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram163_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram164_run (by decide +kernel)

private def box17503_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram163_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_15_gram165_run0 : Option (Grid 11) := box17503_15_gram165_run0Rows.map Grid.ofRows
private theorem box17503_15_gram165_run0_eq : (box17503_15_gram163_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_15_gram165_run0 := by decide +kernel

private def box17503_15_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram165_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_15_gram165_run8 : Option (Grid 11) := box17503_15_gram165_run8Rows.map Grid.ofRows
private theorem box17503_15_gram165_run8_eq : (box17503_15_gram165_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_15_gram165_run8 := by decide +kernel

private theorem box17503_15_gram165_run : box17503_15_gram163_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_15_gram165_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_15_gram165_run0_eq (box17503_15_gram165_run8_eq)

def box17503_15_gram165 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_15_gram165_checked : box17503_15_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram163_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram165_run (by decide +kernel)

def box17503_15_gram163 : Tree 11 := .split 5 0x512050a8a285a081a980 1 8 (189161105121101) box17503_15_gram164 box17503_15_gram165
private theorem box17503_15_gram163_checked : box17503_15_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram162_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram163_run box17503_15_gram163_left_eq box17503_15_gram163_right_eq box17503_15_gram164_checked box17503_15_gram165_checked

private def box17503_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram162_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_15_gram166_run0 : Option (Grid 11) := box17503_15_gram166_run0Rows.map Grid.ofRows
private theorem box17503_15_gram166_run0_eq : (box17503_15_gram162_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_15_gram166_run0 := by decide +kernel

private theorem box17503_15_gram166_run : box17503_15_gram162_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_15_gram166_run0 :=
  box17503_15_gram166_run0_eq

private def box17503_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram166_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram166_left : Option (Grid 11) := box17503_15_gram166_leftRows.map Grid.ofRows
private theorem box17503_15_gram166_left_eq : splitChild? row17503Orientation.signs box17503_15_gram166_run0 0 0 1 8 (189161105121101) false = box17503_15_gram166_left := by decide +kernel

private def box17503_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram166_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram166_right : Option (Grid 11) := box17503_15_gram166_rightRows.map Grid.ofRows
private theorem box17503_15_gram166_right_eq : splitChild? row17503Orientation.signs box17503_15_gram166_run0 0 0 1 8 (189161105121101) true = box17503_15_gram166_right := by decide +kernel

private def box17503_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram166_left.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a89184908484a190a1a9814381a0818031))).map Grid.toRows)
private def box17503_15_gram167_run0 : Option (Grid 11) := box17503_15_gram167_run0Rows.map Grid.ofRows
private theorem box17503_15_gram167_run0_eq : (box17503_15_gram166_left.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a89184908484a190a1a9814381a0818031)) = box17503_15_gram167_run0 := by decide +kernel

private def box17503_15_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram167_run0.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a8))).map Grid.toRows)
private def box17503_15_gram167_run8 : Option (Grid 11) := box17503_15_gram167_run8Rows.map Grid.ofRows
private theorem box17503_15_gram167_run8_eq : (box17503_15_gram167_run0.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a8)) = box17503_15_gram167_run8 := by decide +kernel

private def box17503_15_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram167_run8.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a1))).map Grid.toRows)
private def box17503_15_gram167_run16 : Option (Grid 11) := box17503_15_gram167_run16Rows.map Grid.ofRows
private theorem box17503_15_gram167_run16_eq : (box17503_15_gram167_run8.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a1)) = box17503_15_gram167_run16 := by decide +kernel

private def box17503_15_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram167_run16.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a251))).map Grid.toRows)
private def box17503_15_gram167_run24 : Option (Grid 11) := box17503_15_gram167_run24Rows.map Grid.ofRows
private theorem box17503_15_gram167_run24_eq : (box17503_15_gram167_run16.bind (run row17503Orientation.signs 8 0x429842a77296927697a174a192a142a17451a251)) = box17503_15_gram167_run24 := by decide +kernel

private def box17503_15_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram167_run24.bind (run row17503Orientation.signs 2 0x429842a7))).map Grid.toRows)
private def box17503_15_gram167_run32 : Option (Grid 11) := box17503_15_gram167_run32Rows.map Grid.ofRows
private theorem box17503_15_gram167_run32_eq : (box17503_15_gram167_run24.bind (run row17503Orientation.signs 2 0x429842a7)) = box17503_15_gram167_run32 := by decide +kernel

private theorem box17503_15_gram167_run : box17503_15_gram166_left.bind (run row17503Orientation.signs 34 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a89184908484a190a1a9814381a0818031) = box17503_15_gram167_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a89184908484a190a1a9814381a0818031 box17503_15_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a8 box17503_15_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a1 box17503_15_gram167_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x429842a77296927697a174a192a142a17451a251 box17503_15_gram167_run24_eq (box17503_15_gram167_run32_eq))))

def box17503_15_gram167 : Tree 11 := .close 34 0x429842a77296927697a174a192a142a17451a2517251425182a021a0a98082a5908475a154a190a1a2514031a980215051a850a89184908484a190a1a9814381a0818031
private theorem box17503_15_gram167_checked : box17503_15_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram167_run (by decide +kernel)

private def box17503_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram166_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a081408184318031))).map Grid.toRows)
private def box17503_15_gram168_run0 : Option (Grid 11) := box17503_15_gram168_run0Rows.map Grid.ofRows
private theorem box17503_15_gram168_run0_eq : (box17503_15_gram166_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a081408184318031)) = box17503_15_gram168_run0 := by decide +kernel

private def box17503_15_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram168_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8))).map Grid.toRows)
private def box17503_15_gram168_run8 : Option (Grid 11) := box17503_15_gram168_run8Rows.map Grid.ofRows
private theorem box17503_15_gram168_run8_eq : (box17503_15_gram168_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8)) = box17503_15_gram168_run8 := by decide +kernel

private def box17503_15_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram168_run8.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0))).map Grid.toRows)
private def box17503_15_gram168_run16 : Option (Grid 11) := box17503_15_gram168_run16Rows.map Grid.ofRows
private theorem box17503_15_gram168_run16_eq : (box17503_15_gram168_run8.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0)) = box17503_15_gram168_run16 := by decide +kernel

private theorem box17503_15_gram168_run : box17503_15_gram166_right.bind (run row17503Orientation.signs 24 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a081408184318031) = box17503_15_gram168_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a081408184318031 box17503_15_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8 box17503_15_gram168_run8_eq (box17503_15_gram168_run16_eq))

def box17503_15_gram168 : Tree 11 := .close 24 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a081408184318031
private theorem box17503_15_gram168_checked : box17503_15_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram166_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram168_run (by decide +kernel)

def box17503_15_gram166 : Tree 11 := .split 2 0x512050a8 1 8 (189161105121101) box17503_15_gram167 box17503_15_gram168
private theorem box17503_15_gram166_checked : box17503_15_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram166_run box17503_15_gram166_left_eq box17503_15_gram166_right_eq box17503_15_gram167_checked box17503_15_gram168_checked

def box17503_15_gram162 : Tree 11 := .split 8 0xa041403143819041918484a140a1a081 8 10 (-139702372770378) box17503_15_gram163 box17503_15_gram166
private theorem box17503_15_gram162_checked : box17503_15_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram154_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram162_run box17503_15_gram162_left_eq box17503_15_gram162_right_eq box17503_15_gram163_checked box17503_15_gram166_checked

def box17503_15_gram154 : Tree 11 := .split 3 0xa08184318031 1 10 (41473249224938) box17503_15_gram155 box17503_15_gram162
private theorem box17503_15_gram154_checked : box17503_15_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram144_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram154_run box17503_15_gram154_left_eq box17503_15_gram154_right_eq box17503_15_gram155_checked box17503_15_gram162_checked

def box17503_15_gram144 : Tree 11 := .split 1 0xa285 1 8 (177226635255925) box17503_15_gram145 box17503_15_gram154
private theorem box17503_15_gram144_checked : box17503_15_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram144_run box17503_15_gram144_left_eq box17503_15_gram144_right_eq box17503_15_gram145_checked box17503_15_gram154_checked

private theorem box17503_15_gram169_run : box17503_15_gram143_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram143_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram143_right

private def box17503_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram143_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram169_left : Option (Grid 11) := box17503_15_gram169_leftRows.map Grid.ofRows
private theorem box17503_15_gram169_left_eq : splitChild? row17503Orientation.signs box17503_15_gram143_right 0 0 1 8 (177226635255925) false = box17503_15_gram169_left := by decide +kernel

private def box17503_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram143_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram169_right : Option (Grid 11) := box17503_15_gram169_rightRows.map Grid.ofRows
private theorem box17503_15_gram169_right_eq : splitChild? row17503Orientation.signs box17503_15_gram143_right 0 0 1 8 (177226635255925) true = box17503_15_gram169_right := by decide +kernel

private def box17503_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram169_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a8518390434381a08153a89184a08384a1a3818031))).map Grid.toRows)
private def box17503_15_gram170_run0 : Option (Grid 11) := box17503_15_gram170_run0Rows.map Grid.ofRows
private theorem box17503_15_gram170_run0_eq : (box17503_15_gram169_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a8518390434381a08153a89184a08384a1a3818031)) = box17503_15_gram170_run0 := by decide +kernel

private def box17503_15_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram170_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a851839043))).map Grid.toRows)
private def box17503_15_gram170_run8 : Option (Grid 11) := box17503_15_gram170_run8Rows.map Grid.ofRows
private theorem box17503_15_gram170_run8_eq : (box17503_15_gram170_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a851839043)) = box17503_15_gram170_run8 := by decide +kernel

private def box17503_15_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram170_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a0877083))).map Grid.toRows)
private def box17503_15_gram170_run16 : Option (Grid 11) := box17503_15_gram170_run16Rows.map Grid.ofRows
private theorem box17503_15_gram170_run16_eq : (box17503_15_gram170_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a0877083)) = box17503_15_gram170_run16 := by decide +kernel

private def box17503_15_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram170_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a0))).map Grid.toRows)
private def box17503_15_gram170_run24 : Option (Grid 11) := box17503_15_gram170_run24Rows.map Grid.ofRows
private theorem box17503_15_gram170_run24_eq : (box17503_15_gram170_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a0)) = box17503_15_gram170_run24 := by decide +kernel

private def box17503_15_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram170_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0))).map Grid.toRows)
private def box17503_15_gram170_run32 : Option (Grid 11) := box17503_15_gram170_run32Rows.map Grid.ofRows
private theorem box17503_15_gram170_run32_eq : (box17503_15_gram170_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0)) = box17503_15_gram170_run32 := by decide +kernel

private def box17503_15_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram170_run32.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a980))).map Grid.toRows)
private def box17503_15_gram170_run40 : Option (Grid 11) := box17503_15_gram170_run40Rows.map Grid.ofRows
private theorem box17503_15_gram170_run40_eq : (box17503_15_gram170_run32.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a980)) = box17503_15_gram170_run40 := by decide +kernel

private def box17503_15_gram170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram170_run40.bind (run row17503Orientation.signs 7 0x976297a192a172a1a941a92121a0))).map Grid.toRows)
private def box17503_15_gram170_run48 : Option (Grid 11) := box17503_15_gram170_run48Rows.map Grid.ofRows
private theorem box17503_15_gram170_run48_eq : (box17503_15_gram170_run40.bind (run row17503Orientation.signs 7 0x976297a192a172a1a941a92121a0)) = box17503_15_gram170_run48 := by decide +kernel

private theorem box17503_15_gram170_run : box17503_15_gram169_left.bind (run row17503Orientation.signs 55 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a8518390434381a08153a89184a08384a1a3818031) = box17503_15_gram170_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a8518390434381a08153a89184a08384a1a3818031 box17503_15_gram170_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a851839043 box17503_15_gram170_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a0877083 box17503_15_gram170_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a0 box17503_15_gram170_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0 box17503_15_gram170_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a980 box17503_15_gram170_run40_eq (box17503_15_gram170_run48_eq))))))

def box17503_15_gram170 : Tree 11 := .close 55 0x976297a192a172a1a941a92121a09276a28591a29781725182a021a0a9809276a28591a29052a251725182a021a0518750879276a28550a2a251725182a021a075a19781a251a9805187a087708387a187a575a19041403151a8518390434381a08153a89184a08384a1a3818031
private theorem box17503_15_gram170_checked : box17503_15_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram169_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram170_run (by decide +kernel)

private def box17503_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram169_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_15_gram171_run0 : Option (Grid 11) := box17503_15_gram171_run0Rows.map Grid.ofRows
private theorem box17503_15_gram171_run0_eq : (box17503_15_gram169_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_15_gram171_run0 := by decide +kernel

private theorem box17503_15_gram171_run : box17503_15_gram169_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_15_gram171_run0 :=
  box17503_15_gram171_run0_eq

private def box17503_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram171_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram171_left : Option (Grid 11) := box17503_15_gram171_leftRows.map Grid.ofRows
private theorem box17503_15_gram171_left_eq : splitChild? row17503Orientation.signs box17503_15_gram171_run0 0 0 1 10 (41473249224938) false = box17503_15_gram171_left := by decide +kernel

private def box17503_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram171_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram171_right : Option (Grid 11) := box17503_15_gram171_rightRows.map Grid.ofRows
private theorem box17503_15_gram171_right_eq : splitChild? row17503Orientation.signs box17503_15_gram171_run0 0 0 1 10 (41473249224938) true = box17503_15_gram171_right := by decide +kernel

private def box17503_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram171_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_15_gram172_run0 : Option (Grid 11) := box17503_15_gram172_run0Rows.map Grid.ofRows
private theorem box17503_15_gram172_run0_eq : (box17503_15_gram171_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_15_gram172_run0 := by decide +kernel

private theorem box17503_15_gram172_run : box17503_15_gram171_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_15_gram172_run0 :=
  box17503_15_gram172_run0_eq

private def box17503_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram172_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram172_left : Option (Grid 11) := box17503_15_gram172_leftRows.map Grid.ofRows
private theorem box17503_15_gram172_left_eq : splitChild? row17503Orientation.signs box17503_15_gram172_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram172_left := by decide +kernel

private def box17503_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram172_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram172_right : Option (Grid 11) := box17503_15_gram172_rightRows.map Grid.ofRows
private theorem box17503_15_gram172_right_eq : splitChild? row17503Orientation.signs box17503_15_gram172_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram172_right := by decide +kernel

private def box17503_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram172_left.bind (run row17503Orientation.signs 8 0xa251518787a1875375a151a8518353a884a1a381))).map Grid.toRows)
private def box17503_15_gram173_run0 : Option (Grid 11) := box17503_15_gram173_run0Rows.map Grid.ofRows
private theorem box17503_15_gram173_run0_eq : (box17503_15_gram172_left.bind (run row17503Orientation.signs 8 0xa251518787a1875375a151a8518353a884a1a381)) = box17503_15_gram173_run0 := by decide +kernel

private def box17503_15_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram173_run0.bind (run row17503Orientation.signs 2 0xa2515187))).map Grid.toRows)
private def box17503_15_gram173_run8 : Option (Grid 11) := box17503_15_gram173_run8Rows.map Grid.ofRows
private theorem box17503_15_gram173_run8_eq : (box17503_15_gram173_run0.bind (run row17503Orientation.signs 2 0xa2515187)) = box17503_15_gram173_run8 := by decide +kernel

private theorem box17503_15_gram173_run : box17503_15_gram172_left.bind (run row17503Orientation.signs 10 0xa251518787a1875375a151a8518353a884a1a381) = box17503_15_gram173_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa251518787a1875375a151a8518353a884a1a381 box17503_15_gram173_run0_eq (box17503_15_gram173_run8_eq)

private def box17503_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram173_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram173_left : Option (Grid 11) := box17503_15_gram173_leftRows.map Grid.ofRows
private theorem box17503_15_gram173_left_eq : splitChild? row17503Orientation.signs box17503_15_gram173_run8 0 0 1 8 (189161105121101) false = box17503_15_gram173_left := by decide +kernel

private def box17503_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram173_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram173_right : Option (Grid 11) := box17503_15_gram173_rightRows.map Grid.ofRows
private theorem box17503_15_gram173_right_eq : splitChild? row17503Orientation.signs box17503_15_gram173_run8 0 0 1 8 (189161105121101) true = box17503_15_gram173_right := by decide +kernel

private def box17503_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram173_left.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a99276938454a197814381a251725121a051a8a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram174_run0 : Option (Grid 11) := box17503_15_gram174_run0Rows.map Grid.ofRows
private theorem box17503_15_gram174_run0_eq : (box17503_15_gram173_left.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a99276938454a197814381a251725121a051a8a984918487a184a1a0818031)) = box17503_15_gram174_run0 := by decide +kernel

private def box17503_15_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram174_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a99276938454a197814381a2517251))).map Grid.toRows)
private def box17503_15_gram174_run8 : Option (Grid 11) := box17503_15_gram174_run8Rows.map Grid.ofRows
private theorem box17503_15_gram174_run8_eq : (box17503_15_gram174_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a99276938454a197814381a2517251)) = box17503_15_gram174_run8 := by decide +kernel

private def box17503_15_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram174_run8.bind (run row17503Orientation.signs 6 0x934242a1a251425121a03210))).map Grid.toRows)
private def box17503_15_gram174_run16 : Option (Grid 11) := box17503_15_gram174_run16Rows.map Grid.ofRows
private theorem box17503_15_gram174_run16_eq : (box17503_15_gram174_run8.bind (run row17503Orientation.signs 6 0x934242a1a251425121a03210)) = box17503_15_gram174_run16 := by decide +kernel

private theorem box17503_15_gram174_run : box17503_15_gram173_left.bind (run row17503Orientation.signs 22 0x934242a1a251425121a0321021a99276938454a197814381a251725121a051a8a984918487a184a1a0818031) = box17503_15_gram174_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x934242a1a251425121a0321021a99276938454a197814381a251725121a051a8a984918487a184a1a0818031 box17503_15_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a1a251425121a0321021a99276938454a197814381a2517251 box17503_15_gram174_run8_eq (box17503_15_gram174_run16_eq))

def box17503_15_gram174 : Tree 11 := .close 22 0x934242a1a251425121a0321021a99276938454a197814381a251725121a051a8a984918487a184a1a0818031
private theorem box17503_15_gram174_checked : box17503_15_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram174_run (by decide +kernel)

private def box17503_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram173_right.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187a984918484a14381a081408184318031))).map Grid.toRows)
private def box17503_15_gram175_run0 : Option (Grid 11) := box17503_15_gram175_run0Rows.map Grid.ofRows
private theorem box17503_15_gram175_run0_eq : (box17503_15_gram173_right.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187a984918484a14381a081408184318031)) = box17503_15_gram175_run0 := by decide +kernel

private def box17503_15_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram175_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187))).map Grid.toRows)
private def box17503_15_gram175_run8 : Option (Grid 11) := box17503_15_gram175_run8Rows.map Grid.ofRows
private theorem box17503_15_gram175_run8_eq : (box17503_15_gram175_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187)) = box17503_15_gram175_run8 := by decide +kernel

private def box17503_15_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram175_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a950a8518792769084904397a175a1))).map Grid.toRows)
private def box17503_15_gram175_run16 : Option (Grid 11) := box17503_15_gram175_run16Rows.map Grid.ofRows
private theorem box17503_15_gram175_run16_eq : (box17503_15_gram175_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a980512021a950a8518792769084904397a175a1)) = box17503_15_gram175_run16 := by decide +kernel

private def box17503_15_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram175_run16.bind (run row17503Orientation.signs 5 0xa291a25121a0a9805120))).map Grid.toRows)
private def box17503_15_gram175_run24 : Option (Grid 11) := box17503_15_gram175_run24Rows.map Grid.ofRows
private theorem box17503_15_gram175_run24_eq : (box17503_15_gram175_run16.bind (run row17503Orientation.signs 5 0xa291a25121a0a9805120)) = box17503_15_gram175_run24 := by decide +kernel

private theorem box17503_15_gram175_run : box17503_15_gram173_right.bind (run row17503Orientation.signs 29 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187a984918484a14381a081408184318031) = box17503_15_gram175_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187a984918484a14381a081408184318031 box17503_15_gram175_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187 box17503_15_gram175_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a25121a0a980512021a950a8518792769084904397a175a1 box17503_15_gram175_run16_eq (box17503_15_gram175_run24_eq)))

def box17503_15_gram175 : Tree 11 := .close 29 0xa291a25121a0a980512021a950a8518792769084904397a175a1a2517251a0419041403121a051a85187a984918484a14381a081408184318031
private theorem box17503_15_gram175_checked : box17503_15_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram175_run (by decide +kernel)

def box17503_15_gram173 : Tree 11 := .split 10 0xa251518787a1875375a151a8518353a884a1a381 1 8 (189161105121101) box17503_15_gram174 box17503_15_gram175
private theorem box17503_15_gram173_checked : box17503_15_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram172_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram173_run box17503_15_gram173_left_eq box17503_15_gram173_right_eq box17503_15_gram174_checked box17503_15_gram175_checked

private def box17503_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram172_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a0875183708387a153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram176_run0 : Option (Grid 11) := box17503_15_gram176_run0Rows.map Grid.ofRows
private theorem box17503_15_gram176_run0_eq : (box17503_15_gram172_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a0875183708387a153a8a984918487a384a1a381a081)) = box17503_15_gram176_run0 := by decide +kernel

private def box17503_15_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram176_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a08751837083))).map Grid.toRows)
private def box17503_15_gram176_run8 : Option (Grid 11) := box17503_15_gram176_run8Rows.map Grid.ofRows
private theorem box17503_15_gram176_run8_eq : (box17503_15_gram176_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a08751837083)) = box17503_15_gram176_run8 := by decide +kernel

private def box17503_15_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram176_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a05187))).map Grid.toRows)
private def box17503_15_gram176_run16 : Option (Grid 11) := box17503_15_gram176_run16Rows.map Grid.ofRows
private theorem box17503_15_gram176_run16_eq : (box17503_15_gram176_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a05187)) = box17503_15_gram176_run16 := by decide +kernel

private def box17503_15_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram176_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276))).map Grid.toRows)
private def box17503_15_gram176_run24 : Option (Grid 11) := box17503_15_gram176_run24Rows.map Grid.ofRows
private theorem box17503_15_gram176_run24_eq : (box17503_15_gram176_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276)) = box17503_15_gram176_run24 := by decide +kernel

private def box17503_15_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram176_run24.bind (run row17503Orientation.signs 6 0x927697a4976292a172a1a941))).map Grid.toRows)
private def box17503_15_gram176_run32 : Option (Grid 11) := box17503_15_gram176_run32Rows.map Grid.ofRows
private theorem box17503_15_gram176_run32_eq : (box17503_15_gram176_run24.bind (run row17503Orientation.signs 6 0x927697a4976292a172a1a941)) = box17503_15_gram176_run32 := by decide +kernel

private theorem box17503_15_gram176_run : box17503_15_gram172_right.bind (run row17503Orientation.signs 38 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a0875183708387a153a8a984918487a384a1a381a081) = box17503_15_gram176_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a0875183708387a153a8a984918487a384a1a381a081 box17503_15_gram176_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a08751837083 box17503_15_gram176_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a05187 box17503_15_gram176_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276 box17503_15_gram176_run24_eq (box17503_15_gram176_run32_eq))))

def box17503_15_gram176 : Tree 11 := .close 38 0x927697a4976292a172a1a941a92121a0927691a2a251725121a09276a251725121a074a17451a25121a0518775a154a19781a25151a8a0875183708387a153a8a984918487a384a1a381a081
private theorem box17503_15_gram176_checked : box17503_15_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram176_run (by decide +kernel)

def box17503_15_gram172 : Tree 11 := .split 3 0xa04140314381 8 10 (-115145091884018) box17503_15_gram173 box17503_15_gram176
private theorem box17503_15_gram172_checked : box17503_15_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram171_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram172_run box17503_15_gram172_left_eq box17503_15_gram172_right_eq box17503_15_gram173_checked box17503_15_gram176_checked

private theorem box17503_15_gram177_run : box17503_15_gram171_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram171_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram171_right

private def box17503_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram171_right 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram177_left : Option (Grid 11) := box17503_15_gram177_leftRows.map Grid.ofRows
private theorem box17503_15_gram177_left_eq : splitChild? row17503Orientation.signs box17503_15_gram171_right 0 0 8 10 (-115145091884018) false = box17503_15_gram177_left := by decide +kernel

private def box17503_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram171_right 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram177_right : Option (Grid 11) := box17503_15_gram177_rightRows.map Grid.ofRows
private theorem box17503_15_gram177_right_eq : splitChild? row17503Orientation.signs box17503_15_gram171_right 0 0 8 10 (-115145091884018) true = box17503_15_gram177_right := by decide +kernel

private def box17503_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram177_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381))).map Grid.toRows)
private def box17503_15_gram178_run0 : Option (Grid 11) := box17503_15_gram178_run0Rows.map Grid.ofRows
private theorem box17503_15_gram178_run0_eq : (box17503_15_gram177_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381)) = box17503_15_gram178_run0 := by decide +kernel

private theorem box17503_15_gram178_run : box17503_15_gram177_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381) = box17503_15_gram178_run0 :=
  box17503_15_gram178_run0_eq

private def box17503_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram178_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram178_left : Option (Grid 11) := box17503_15_gram178_leftRows.map Grid.ofRows
private theorem box17503_15_gram178_left_eq : splitChild? row17503Orientation.signs box17503_15_gram178_run0 0 0 1 8 (189161105121101) false = box17503_15_gram178_left := by decide +kernel

private def box17503_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram178_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram178_right : Option (Grid 11) := box17503_15_gram178_rightRows.map Grid.ofRows
private theorem box17503_15_gram178_right_eq : splitChild? row17503Orientation.signs box17503_15_gram178_run0 0 0 1 8 (189161105121101) true = box17503_15_gram178_right := by decide +kernel

private def box17503_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram178_left.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251904151a89184518384a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram179_run0 : Option (Grid 11) := box17503_15_gram179_run0Rows.map Grid.ofRows
private theorem box17503_15_gram179_run0_eq : (box17503_15_gram178_left.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251904151a89184518384a140a1a0818031)) = box17503_15_gram179_run0 := by decide +kernel

private def box17503_15_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram179_run0.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251))).map Grid.toRows)
private def box17503_15_gram179_run8 : Option (Grid 11) := box17503_15_gram179_run8Rows.map Grid.ofRows
private theorem box17503_15_gram179_run8_eq : (box17503_15_gram179_run0.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251)) = box17503_15_gram179_run8 := by decide +kernel

private def box17503_15_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram179_run8.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28597a192a142a1a2517251425182a0))).map Grid.toRows)
private def box17503_15_gram179_run16 : Option (Grid 11) := box17503_15_gram179_run16Rows.map Grid.ofRows
private theorem box17503_15_gram179_run16_eq : (box17503_15_gram179_run8.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28597a192a142a1a2517251425182a0)) = box17503_15_gram179_run16 := by decide +kernel

private def box17503_15_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram179_run16.bind (run row17503Orientation.signs 5 0x924121a021a942989276))).map Grid.toRows)
private def box17503_15_gram179_run24 : Option (Grid 11) := box17503_15_gram179_run24Rows.map Grid.ofRows
private theorem box17503_15_gram179_run24_eq : (box17503_15_gram179_run16.bind (run row17503Orientation.signs 5 0x924121a021a942989276)) = box17503_15_gram179_run24 := by decide +kernel

private theorem box17503_15_gram179_run : box17503_15_gram178_left.bind (run row17503Orientation.signs 29 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251904151a89184518384a140a1a0818031) = box17503_15_gram179_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251904151a89184518384a140a1a0818031 box17503_15_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251 box17503_15_gram179_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x924121a021a942989276a28597a192a142a1a2517251425182a0 box17503_15_gram179_run16_eq (box17503_15_gram179_run24_eq)))

def box17503_15_gram179 : Tree 11 := .close 29 0x924121a021a942989276a28597a192a142a1a2517251425182a021a0a98082a5904375a154a14381a251904151a89184518384a140a1a0818031
private theorem box17503_15_gram179_checked : box17503_15_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram179_run (by decide +kernel)

private def box17503_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram178_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a08184318031))).map Grid.toRows)
private def box17503_15_gram180_run0 : Option (Grid 11) := box17503_15_gram180_run0Rows.map Grid.ofRows
private theorem box17503_15_gram180_run0_eq : (box17503_15_gram178_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a08184318031)) = box17503_15_gram180_run0 := by decide +kernel

private def box17503_15_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram180_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041))).map Grid.toRows)
private def box17503_15_gram180_run8 : Option (Grid 11) := box17503_15_gram180_run8Rows.map Grid.ofRows
private theorem box17503_15_gram180_run8_eq : (box17503_15_gram180_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041)) = box17503_15_gram180_run8 := by decide +kernel

private def box17503_15_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram180_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a9809084))).map Grid.toRows)
private def box17503_15_gram180_run16 : Option (Grid 11) := box17503_15_gram180_run16Rows.map Grid.ofRows
private theorem box17503_15_gram180_run16_eq : (box17503_15_gram180_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a9809084)) = box17503_15_gram180_run16 := by decide +kernel

private def box17503_15_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram180_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_15_gram180_run24 : Option (Grid 11) := box17503_15_gram180_run24Rows.map Grid.ofRows
private theorem box17503_15_gram180_run24_eq : (box17503_15_gram180_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_15_gram180_run24 := by decide +kernel

private theorem box17503_15_gram180_run : box17503_15_gram178_right.bind (run row17503Orientation.signs 25 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a08184318031) = box17503_15_gram180_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a08184318031 box17503_15_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041 box17503_15_gram180_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a1a251725121a0a9809084 box17503_15_gram180_run16_eq (box17503_15_gram180_run24_eq)))

def box17503_15_gram180 : Tree 11 := .close 25 0x512021a9927697a1a251725121a0a980908475a1a251a0414031215051a843819041512050a8918484a140a1a08184318031
private theorem box17503_15_gram180_checked : box17503_15_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram180_run (by decide +kernel)

def box17503_15_gram178 : Tree 11 := .split 5 0xa0414031438153a8a381 1 8 (189161105121101) box17503_15_gram179 box17503_15_gram180
private theorem box17503_15_gram178_checked : box17503_15_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram177_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram178_run box17503_15_gram178_left_eq box17503_15_gram178_right_eq box17503_15_gram179_checked box17503_15_gram180_checked

private def box17503_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram177_right.bind (run row17503Orientation.signs 8 0xa087708387a1875375a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram181_run0 : Option (Grid 11) := box17503_15_gram181_run0Rows.map Grid.ofRows
private theorem box17503_15_gram181_run0_eq : (box17503_15_gram177_right.bind (run row17503Orientation.signs 8 0xa087708387a1875375a1a25151a8518353a8a381)) = box17503_15_gram181_run0 := by decide +kernel

private def box17503_15_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram181_run0.bind (run row17503Orientation.signs 2 0xa0877083))).map Grid.toRows)
private def box17503_15_gram181_run8 : Option (Grid 11) := box17503_15_gram181_run8Rows.map Grid.ofRows
private theorem box17503_15_gram181_run8_eq : (box17503_15_gram181_run0.bind (run row17503Orientation.signs 2 0xa0877083)) = box17503_15_gram181_run8 := by decide +kernel

private theorem box17503_15_gram181_run : box17503_15_gram177_right.bind (run row17503Orientation.signs 10 0xa087708387a1875375a1a25151a8518353a8a381) = box17503_15_gram181_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa087708387a1875375a1a25151a8518353a8a381 box17503_15_gram181_run0_eq (box17503_15_gram181_run8_eq)

private def box17503_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram181_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram181_left : Option (Grid 11) := box17503_15_gram181_leftRows.map Grid.ofRows
private theorem box17503_15_gram181_left_eq : splitChild? row17503Orientation.signs box17503_15_gram181_run8 0 0 1 8 (189161105121101) false = box17503_15_gram181_left := by decide +kernel

private def box17503_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram181_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram181_right : Option (Grid 11) := box17503_15_gram181_rightRows.map Grid.ofRows
private theorem box17503_15_gram181_right_eq : splitChild? row17503Orientation.signs box17503_15_gram181_run8 0 0 1 8 (189161105121101) true = box17503_15_gram181_right := by decide +kernel

private def box17503_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram181_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a850a85187a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram182_run0 : Option (Grid 11) := box17503_15_gram182_run0Rows.map Grid.ofRows
private theorem box17503_15_gram182_run0_eq : (box17503_15_gram181_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a850a85187a984918487a184a1a0818031)) = box17503_15_gram182_run0 := by decide +kernel

private def box17503_15_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram182_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a8))).map Grid.toRows)
private def box17503_15_gram182_run8 : Option (Grid 11) := box17503_15_gram182_run8Rows.map Grid.ofRows
private theorem box17503_15_gram182_run8_eq : (box17503_15_gram182_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a8)) = box17503_15_gram182_run8 := by decide +kernel

private def box17503_15_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram182_run8.bind (run row17503Orientation.signs 7 0xa192a94242a1a251425121a04298))).map Grid.toRows)
private def box17503_15_gram182_run16 : Option (Grid 11) := box17503_15_gram182_run16Rows.map Grid.ofRows
private theorem box17503_15_gram182_run16_eq : (box17503_15_gram182_run8.bind (run row17503Orientation.signs 7 0xa192a94242a1a251425121a04298)) = box17503_15_gram182_run16 := by decide +kernel

private theorem box17503_15_gram182_run : box17503_15_gram181_left.bind (run row17503Orientation.signs 23 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a850a85187a984918487a184a1a0818031) = box17503_15_gram182_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a850a85187a984918487a184a1a0818031 box17503_15_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a8 box17503_15_gram182_run8_eq (box17503_15_gram182_run16_eq))

def box17503_15_gram182 : Tree 11 := .close 23 0xa192a94242a1a251425121a04298927654a19781a251725182a0215051a850a85187a984918487a184a1a0818031
private theorem box17503_15_gram182_checked : box17503_15_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram181_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram182_run (by decide +kernel)

private def box17503_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram181_right.bind (run row17503Orientation.signs 8 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941904121a051a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram183_run0 : Option (Grid 11) := box17503_15_gram183_run0Rows.map Grid.ofRows
private theorem box17503_15_gram183_run0_eq : (box17503_15_gram181_right.bind (run row17503Orientation.signs 8 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941904121a051a8918484a140a1a0818031)) = box17503_15_gram183_run0 := by decide +kernel

private def box17503_15_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram183_run0.bind (run row17503Orientation.signs 8 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941))).map Grid.toRows)
private def box17503_15_gram183_run8 : Option (Grid 11) := box17503_15_gram183_run8Rows.map Grid.ofRows
private theorem box17503_15_gram183_run8_eq : (box17503_15_gram183_run0.bind (run row17503Orientation.signs 8 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941)) = box17503_15_gram183_run8 := by decide +kernel

private def box17503_15_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram183_run8.bind (run row17503Orientation.signs 8 0x312021a99276329497a142a1a2517251425121a0a980927693849084))).map Grid.toRows)
private def box17503_15_gram183_run16 : Option (Grid 11) := box17503_15_gram183_run16Rows.map Grid.ofRows
private theorem box17503_15_gram183_run16_eq : (box17503_15_gram183_run8.bind (run row17503Orientation.signs 8 0x312021a99276329497a142a1a2517251425121a0a980927693849084)) = box17503_15_gram183_run16 := by decide +kernel

private def box17503_15_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram183_run16.bind (run row17503Orientation.signs 6 0x312021a99276329497a142a1))).map Grid.toRows)
private def box17503_15_gram183_run24 : Option (Grid 11) := box17503_15_gram183_run24Rows.map Grid.ofRows
private theorem box17503_15_gram183_run24_eq : (box17503_15_gram183_run16.bind (run row17503Orientation.signs 6 0x312021a99276329497a142a1)) = box17503_15_gram183_run24 := by decide +kernel

private theorem box17503_15_gram183_run : box17503_15_gram181_right.bind (run row17503Orientation.signs 30 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941904121a051a8918484a140a1a0818031) = box17503_15_gram183_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941904121a051a8918484a140a1a0818031 box17503_15_gram183_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941 box17503_15_gram183_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a99276329497a142a1a2517251425121a0a980927693849084 box17503_15_gram183_run16_eq (box17503_15_gram183_run24_eq)))

def box17503_15_gram183 : Tree 11 := .close 30 0x312021a99276329497a142a1a2517251425121a0a980927693849084904397a154a197814381a2517251a941904121a051a8918484a140a1a0818031
private theorem box17503_15_gram183_checked : box17503_15_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram181_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram183_run (by decide +kernel)

def box17503_15_gram181 : Tree 11 := .split 10 0xa087708387a1875375a1a25151a8518353a8a381 1 8 (189161105121101) box17503_15_gram182 box17503_15_gram183
private theorem box17503_15_gram181_checked : box17503_15_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram177_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram181_run box17503_15_gram181_left_eq box17503_15_gram181_right_eq box17503_15_gram182_checked box17503_15_gram183_checked

def box17503_15_gram177 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram178 box17503_15_gram181
private theorem box17503_15_gram177_checked : box17503_15_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram171_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram177_run box17503_15_gram177_left_eq box17503_15_gram177_right_eq box17503_15_gram178_checked box17503_15_gram181_checked

def box17503_15_gram171 : Tree 11 := .split 2 0x84318031 1 10 (41473249224938) box17503_15_gram172 box17503_15_gram177
private theorem box17503_15_gram171_checked : box17503_15_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram169_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram171_run box17503_15_gram171_left_eq box17503_15_gram171_right_eq box17503_15_gram172_checked box17503_15_gram177_checked

def box17503_15_gram169 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram170 box17503_15_gram171
private theorem box17503_15_gram169_checked : box17503_15_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram169_run box17503_15_gram169_left_eq box17503_15_gram169_right_eq box17503_15_gram170_checked box17503_15_gram171_checked

def box17503_15_gram143 : Tree 11 := .split 0 0x0 8 10 (-127423732327198) box17503_15_gram144 box17503_15_gram169
theorem box17503_15_gram143_checked : box17503_15_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram143_run box17503_15_gram143_left_eq box17503_15_gram143_right_eq box17503_15_gram144_checked box17503_15_gram169_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
