module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram61_run : box17503_5_gram25_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram25_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram25_right

private def box17503_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram25_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
private def box17503_5_gram61_left : Option (Grid 11) := box17503_5_gram61_leftRows.map Grid.ofRows
private theorem box17503_5_gram61_left_eq : splitChild? row17503Orientation.signs box17503_5_gram25_right 0 0 1 8 (147342032273129) false = box17503_5_gram61_left := by decide +kernel

private def box17503_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram25_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
private def box17503_5_gram61_right : Option (Grid 11) := box17503_5_gram61_rightRows.map Grid.ofRows
private theorem box17503_5_gram61_right_eq : splitChild? row17503Orientation.signs box17503_5_gram25_right 0 0 1 8 (147342032273129) true = box17503_5_gram61_right := by decide +kernel

private theorem box17503_5_gram62_run : box17503_5_gram61_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram61_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram61_left

private def box17503_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram61_left 0 0 1 10 (18046266511059) false).map Grid.toRows)
private def box17503_5_gram62_left : Option (Grid 11) := box17503_5_gram62_leftRows.map Grid.ofRows
private theorem box17503_5_gram62_left_eq : splitChild? row17503Orientation.signs box17503_5_gram61_left 0 0 1 10 (18046266511059) false = box17503_5_gram62_left := by decide +kernel

private def box17503_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram61_left 0 0 1 10 (18046266511059) true).map Grid.toRows)
private def box17503_5_gram62_right : Option (Grid 11) := box17503_5_gram62_rightRows.map Grid.ofRows
private theorem box17503_5_gram62_right_eq : splitChild? row17503Orientation.signs box17503_5_gram61_left 0 0 1 10 (18046266511059) true = box17503_5_gram62_right := by decide +kernel

private def box17503_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram62_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a381a371))).map Grid.toRows)
private def box17503_5_gram63_run0 : Option (Grid 11) := box17503_5_gram63_run0Rows.map Grid.ofRows
private theorem box17503_5_gram63_run0_eq : (box17503_5_gram62_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a381a371)) = box17503_5_gram63_run0 := by decide +kernel

private theorem box17503_5_gram63_run : box17503_5_gram62_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a381a371) = box17503_5_gram63_run0 :=
  box17503_5_gram63_run0_eq

def box17503_5_gram63 : Tree 11 := .close 6 0x87a1873171a887a3a381a371
private theorem box17503_5_gram63_checked : box17503_5_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram63_run (by decide +kernel)

private def box17503_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram62_right.bind (run row17503Orientation.signs 3 0x87a3a381a371))).map Grid.toRows)
private def box17503_5_gram64_run0 : Option (Grid 11) := box17503_5_gram64_run0Rows.map Grid.ofRows
private theorem box17503_5_gram64_run0_eq : (box17503_5_gram62_right.bind (run row17503Orientation.signs 3 0x87a3a381a371)) = box17503_5_gram64_run0 := by decide +kernel

private theorem box17503_5_gram64_run : box17503_5_gram62_right.bind (run row17503Orientation.signs 3 0x87a3a381a371) = box17503_5_gram64_run0 :=
  box17503_5_gram64_run0_eq

private def box17503_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram64_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram64_left : Option (Grid 11) := box17503_5_gram64_leftRows.map Grid.ofRows
private theorem box17503_5_gram64_left_eq : splitChild? row17503Orientation.signs box17503_5_gram64_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram64_left := by decide +kernel

private def box17503_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram64_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram64_right : Option (Grid 11) := box17503_5_gram64_rightRows.map Grid.ofRows
private theorem box17503_5_gram64_right_eq : splitChild? row17503Orientation.signs box17503_5_gram64_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram64_right := by decide +kernel

private def box17503_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram64_left.bind (run row17503Orientation.signs 8 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031703175a8a087a28571837083817387a1))).map Grid.toRows)
private def box17503_5_gram65_run0 : Option (Grid 11) := box17503_5_gram65_run0Rows.map Grid.ofRows
private theorem box17503_5_gram65_run0_eq : (box17503_5_gram64_left.bind (run row17503Orientation.signs 8 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031703175a8a087a28571837083817387a1)) = box17503_5_gram65_run0 := by decide +kernel

private def box17503_5_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram65_run0.bind (run row17503Orientation.signs 8 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031))).map Grid.toRows)
private def box17503_5_gram65_run8 : Option (Grid 11) := box17503_5_gram65_run8Rows.map Grid.ofRows
private theorem box17503_5_gram65_run8_eq : (box17503_5_gram65_run0.bind (run row17503Orientation.signs 8 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031)) = box17503_5_gram65_run8 := by decide +kernel

private def box17503_5_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram65_run8.bind (run row17503Orientation.signs 8 0x521021a9518750879276a2857285a97450a2))).map Grid.toRows)
private def box17503_5_gram65_run16 : Option (Grid 11) := box17503_5_gram65_run16Rows.map Grid.ofRows
private theorem box17503_5_gram65_run16_eq : (box17503_5_gram65_run8.bind (run row17503Orientation.signs 8 0x521021a9518750879276a2857285a97450a2)) = box17503_5_gram65_run16 := by decide +kernel

private def box17503_5_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram65_run16.bind (run row17503Orientation.signs 1 0x5210))).map Grid.toRows)
private def box17503_5_gram65_run24 : Option (Grid 11) := box17503_5_gram65_run24Rows.map Grid.ofRows
private theorem box17503_5_gram65_run24_eq : (box17503_5_gram65_run16.bind (run row17503Orientation.signs 1 0x5210)) = box17503_5_gram65_run24 := by decide +kernel

private theorem box17503_5_gram65_run : box17503_5_gram64_left.bind (run row17503Orientation.signs 25 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031703175a8a087a28571837083817387a1) = box17503_5_gram65_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031703175a8a087a28571837083817387a1 box17503_5_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031 box17503_5_gram65_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x521021a9518750879276a2857285a97450a2 box17503_5_gram65_run16_eq (box17503_5_gram65_run24_eq)))

def box17503_5_gram65 : Tree 11 := .close 25 0x521021a9518750879276a2857285a97450a274a197817481a081a871827187318031703175a8a087a28571837083817387a1
private theorem box17503_5_gram65_checked : box17503_5_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram65_run (by decide +kernel)

private def box17503_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram64_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_5_gram66_run0 : Option (Grid 11) := box17503_5_gram66_run0Rows.map Grid.ofRows
private theorem box17503_5_gram66_run0_eq : (box17503_5_gram64_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_5_gram66_run0 := by decide +kernel

private theorem box17503_5_gram66_run : box17503_5_gram64_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_5_gram66_run0 :=
  box17503_5_gram66_run0_eq

def box17503_5_gram66 : Tree 11 := .close 2 0x817387a1
private theorem box17503_5_gram66_checked : box17503_5_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram66_run (by decide +kernel)

def box17503_5_gram64 : Tree 11 := .split 3 0x87a3a381a371 8 10 (-120189499548354) box17503_5_gram65 box17503_5_gram66
private theorem box17503_5_gram64_checked : box17503_5_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram62_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram64_run box17503_5_gram64_left_eq box17503_5_gram64_right_eq box17503_5_gram65_checked box17503_5_gram66_checked

def box17503_5_gram62 : Tree 11 := .split 0 0x0 1 10 (18046266511059) box17503_5_gram63 box17503_5_gram64
private theorem box17503_5_gram62_checked : box17503_5_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram62_run box17503_5_gram62_left_eq box17503_5_gram62_right_eq box17503_5_gram63_checked box17503_5_gram64_checked

private def box17503_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram61_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram67_run0 : Option (Grid 11) := box17503_5_gram67_run0Rows.map Grid.ofRows
private theorem box17503_5_gram67_run0_eq : (box17503_5_gram61_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram67_run0 := by decide +kernel

private theorem box17503_5_gram67_run : box17503_5_gram61_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram67_run0 :=
  box17503_5_gram67_run0_eq

private def box17503_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram67_run0 0 0 1 10 (18046266511059) false).map Grid.toRows)
private def box17503_5_gram67_left : Option (Grid 11) := box17503_5_gram67_leftRows.map Grid.ofRows
private theorem box17503_5_gram67_left_eq : splitChild? row17503Orientation.signs box17503_5_gram67_run0 0 0 1 10 (18046266511059) false = box17503_5_gram67_left := by decide +kernel

private def box17503_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram67_run0 0 0 1 10 (18046266511059) true).map Grid.toRows)
private def box17503_5_gram67_right : Option (Grid 11) := box17503_5_gram67_rightRows.map Grid.ofRows
private theorem box17503_5_gram67_right_eq : splitChild? row17503Orientation.signs box17503_5_gram67_run0 0 0 1 10 (18046266511059) true = box17503_5_gram67_right := by decide +kernel

private def box17503_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram67_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_5_gram68_run0 : Option (Grid 11) := box17503_5_gram68_run0Rows.map Grid.ofRows
private theorem box17503_5_gram68_run0_eq : (box17503_5_gram67_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram68_run0 := by decide +kernel

private theorem box17503_5_gram68_run : box17503_5_gram67_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram68_run0 :=
  box17503_5_gram68_run0_eq

private def box17503_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram68_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram68_left : Option (Grid 11) := box17503_5_gram68_leftRows.map Grid.ofRows
private theorem box17503_5_gram68_left_eq : splitChild? row17503Orientation.signs box17503_5_gram68_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram68_left := by decide +kernel

private def box17503_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram68_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram68_right : Option (Grid 11) := box17503_5_gram68_rightRows.map Grid.ofRows
private theorem box17503_5_gram68_right_eq : splitChild? row17503Orientation.signs box17503_5_gram68_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram68_right := by decide +kernel

private def box17503_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram68_left.bind (run row17503Orientation.signs 4 0x75a8a28587a3a381))).map Grid.toRows)
private def box17503_5_gram69_run0 : Option (Grid 11) := box17503_5_gram69_run0Rows.map Grid.ofRows
private theorem box17503_5_gram69_run0_eq : (box17503_5_gram68_left.bind (run row17503Orientation.signs 4 0x75a8a28587a3a381)) = box17503_5_gram69_run0 := by decide +kernel

private theorem box17503_5_gram69_run : box17503_5_gram68_left.bind (run row17503Orientation.signs 4 0x75a8a28587a3a381) = box17503_5_gram69_run0 :=
  box17503_5_gram69_run0_eq

private def box17503_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram69_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram69_left : Option (Grid 11) := box17503_5_gram69_leftRows.map Grid.ofRows
private theorem box17503_5_gram69_left_eq : splitChild? row17503Orientation.signs box17503_5_gram69_run0 0 0 1 8 (172069478299726) false = box17503_5_gram69_left := by decide +kernel

private def box17503_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram69_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram69_right : Option (Grid 11) := box17503_5_gram69_rightRows.map Grid.ofRows
private theorem box17503_5_gram69_right_eq : splitChild? row17503Orientation.signs box17503_5_gram69_run0 0 0 1 8 (172069478299726) true = box17503_5_gram69_right := by decide +kernel

private def box17503_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram69_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28571835183708387a182a1a0818031))).map Grid.toRows)
private def box17503_5_gram70_run0 : Option (Grid 11) := box17503_5_gram70_run0Rows.map Grid.ofRows
private theorem box17503_5_gram70_run0_eq : (box17503_5_gram69_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28571835183708387a182a1a0818031)) = box17503_5_gram70_run0 := by decide +kernel

private def box17503_5_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram70_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087))).map Grid.toRows)
private def box17503_5_gram70_run8 : Option (Grid 11) := box17503_5_gram70_run8Rows.map Grid.ofRows
private theorem box17503_5_gram70_run8_eq : (box17503_5_gram70_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087)) = box17503_5_gram70_run8 := by decide +kernel

private def box17503_5_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram70_run8.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_5_gram70_run16 : Option (Grid 11) := box17503_5_gram70_run16Rows.map Grid.ofRows
private theorem box17503_5_gram70_run16_eq : (box17503_5_gram70_run8.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_5_gram70_run16 := by decide +kernel

private theorem box17503_5_gram70_run : box17503_5_gram69_left.bind (run row17503Orientation.signs 18 0x9276976292a172a19781a25121a0a9805187a087a28571835183708387a182a1a0818031) = box17503_5_gram70_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276976292a172a19781a25121a0a9805187a087a28571835183708387a182a1a0818031 box17503_5_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276976292a172a19781a25121a0a9805187a087 box17503_5_gram70_run8_eq (box17503_5_gram70_run16_eq))

def box17503_5_gram70 : Tree 11 := .close 18 0x9276976292a172a19781a25121a0a9805187a087a28571835183708387a182a1a0818031
private theorem box17503_5_gram70_checked : box17503_5_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram70_run (by decide +kernel)

private def box17503_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram69_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1438175a8a984918487a384a1a3818431))).map Grid.toRows)
private def box17503_5_gram71_run0 : Option (Grid 11) := box17503_5_gram71_run0Rows.map Grid.ofRows
private theorem box17503_5_gram71_run0_eq : (box17503_5_gram69_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1438175a8a984918487a384a1a3818431)) = box17503_5_gram71_run0 := by decide +kernel

private def box17503_5_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram71_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1))).map Grid.toRows)
private def box17503_5_gram71_run8 : Option (Grid 11) := box17503_5_gram71_run8Rows.map Grid.ofRows
private theorem box17503_5_gram71_run8_eq : (box17503_5_gram71_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1)) = box17503_5_gram71_run8 := by decide +kernel

private def box17503_5_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram71_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a051879276a07375a172a1))).map Grid.toRows)
private def box17503_5_gram71_run16 : Option (Grid 11) := box17503_5_gram71_run16Rows.map Grid.ofRows
private theorem box17503_5_gram71_run16_eq : (box17503_5_gram71_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a051879276a07375a172a1)) = box17503_5_gram71_run16 := by decide +kernel

private def box17503_5_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram71_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_5_gram71_run24 : Option (Grid 11) := box17503_5_gram71_run24Rows.map Grid.ofRows
private theorem box17503_5_gram71_run24_eq : (box17503_5_gram71_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_5_gram71_run24 := by decide +kernel

private theorem box17503_5_gram71_run : box17503_5_gram69_right.bind (run row17503Orientation.signs 29 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1438175a8a984918487a384a1a3818431) = box17503_5_gram71_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1438175a8a984918487a384a1a3818431 box17503_5_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1 box17503_5_gram71_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a251a921972121a051879276a07375a172a1 box17503_5_gram71_run16_eq (box17503_5_gram71_run24_eq)))

def box17503_5_gram71 : Tree 11 := .close 29 0x976297a192a172a1a251a921972121a051879276a07375a172a19781a251a041403151a85187708387a1438175a8a984918487a384a1a3818431
private theorem box17503_5_gram71_checked : box17503_5_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram71_run (by decide +kernel)

def box17503_5_gram69 : Tree 11 := .split 4 0x75a8a28587a3a381 1 8 (172069478299726) box17503_5_gram70 box17503_5_gram71
private theorem box17503_5_gram69_checked : box17503_5_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram69_run box17503_5_gram69_left_eq box17503_5_gram69_right_eq box17503_5_gram70_checked box17503_5_gram71_checked

private def box17503_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram68_right.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a87187318431803175a871a881a787a3a381))).map Grid.toRows)
private def box17503_5_gram72_run0 : Option (Grid 11) := box17503_5_gram72_run0Rows.map Grid.ofRows
private theorem box17503_5_gram72_run0_eq : (box17503_5_gram68_right.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a87187318431803175a871a881a787a3a381)) = box17503_5_gram72_run0 := by decide +kernel

private def box17503_5_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram72_run0.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a871))).map Grid.toRows)
private def box17503_5_gram72_run8 : Option (Grid 11) := box17503_5_gram72_run8Rows.map Grid.ofRows
private theorem box17503_5_gram72_run8_eq : (box17503_5_gram72_run0.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a871)) = box17503_5_gram72_run8 := by decide +kernel

private def box17503_5_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram72_run8.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a187))).map Grid.toRows)
private def box17503_5_gram72_run16 : Option (Grid 11) := box17503_5_gram72_run16Rows.map Grid.ofRows
private theorem box17503_5_gram72_run16_eq : (box17503_5_gram72_run8.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a187)) = box17503_5_gram72_run16 := by decide +kernel

private def box17503_5_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram72_run16.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a1))).map Grid.toRows)
private def box17503_5_gram72_run24 : Option (Grid 11) := box17503_5_gram72_run24Rows.map Grid.ofRows
private theorem box17503_5_gram72_run24_eq : (box17503_5_gram72_run16.bind (run row17503Orientation.signs 8 0xa951a921952121a051879276a07375a172a1)) = box17503_5_gram72_run24 := by decide +kernel

private def box17503_5_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram72_run24.bind (run row17503Orientation.signs 1 0xa951))).map Grid.toRows)
private def box17503_5_gram72_run32 : Option (Grid 11) := box17503_5_gram72_run32Rows.map Grid.ofRows
private theorem box17503_5_gram72_run32_eq : (box17503_5_gram72_run24.bind (run row17503Orientation.signs 1 0xa951)) = box17503_5_gram72_run32 := by decide +kernel

private theorem box17503_5_gram72_run : box17503_5_gram68_right.bind (run row17503Orientation.signs 33 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a87187318431803175a871a881a787a3a381) = box17503_5_gram72_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a87187318431803175a871a881a787a3a381 box17503_5_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a871 box17503_5_gram72_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a187 box17503_5_gram72_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa951a921952121a051879276a07375a172a1 box17503_5_gram72_run24_eq (box17503_5_gram72_run32_eq))))

def box17503_5_gram72 : Tree 11 := .close 33 0xa951a921952121a051879276a07375a172a19781a371a251215051a850a881a7a1875187a08750879184708387a184a1a87187318431803175a871a881a787a3a381
private theorem box17503_5_gram72_checked : box17503_5_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram72_run (by decide +kernel)

def box17503_5_gram68 : Tree 11 := .split 1 0xa371 8 10 (-120189499548354) box17503_5_gram69 box17503_5_gram72
private theorem box17503_5_gram68_checked : box17503_5_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram68_run box17503_5_gram68_left_eq box17503_5_gram68_right_eq box17503_5_gram69_checked box17503_5_gram72_checked

private def box17503_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram67_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_5_gram73_run0 : Option (Grid 11) := box17503_5_gram73_run0Rows.map Grid.ofRows
private theorem box17503_5_gram73_run0_eq : (box17503_5_gram67_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_5_gram73_run0 := by decide +kernel

private theorem box17503_5_gram73_run : box17503_5_gram67_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_5_gram73_run0 :=
  box17503_5_gram73_run0_eq

private def box17503_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram73_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram73_left : Option (Grid 11) := box17503_5_gram73_leftRows.map Grid.ofRows
private theorem box17503_5_gram73_left_eq : splitChild? row17503Orientation.signs box17503_5_gram73_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram73_left := by decide +kernel

private def box17503_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram73_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram73_right : Option (Grid 11) := box17503_5_gram73_rightRows.map Grid.ofRows
private theorem box17503_5_gram73_right_eq : splitChild? row17503Orientation.signs box17503_5_gram73_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram73_right := by decide +kernel

private def box17503_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram73_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_5_gram74_run0 : Option (Grid 11) := box17503_5_gram74_run0Rows.map Grid.ofRows
private theorem box17503_5_gram74_run0_eq : (box17503_5_gram73_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_5_gram74_run0 := by decide +kernel

private theorem box17503_5_gram74_run : box17503_5_gram73_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_5_gram74_run0 :=
  box17503_5_gram74_run0_eq

private def box17503_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram74_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram74_left : Option (Grid 11) := box17503_5_gram74_leftRows.map Grid.ofRows
private theorem box17503_5_gram74_left_eq : splitChild? row17503Orientation.signs box17503_5_gram74_run0 0 0 1 8 (172069478299726) false = box17503_5_gram74_left := by decide +kernel

private def box17503_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram74_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram74_right : Option (Grid 11) := box17503_5_gram74_rightRows.map Grid.ofRows
private theorem box17503_5_gram74_right_eq : splitChild? row17503Orientation.signs box17503_5_gram74_run0 0 0 1 8 (172069478299726) true = box17503_5_gram74_right := by decide +kernel

private def box17503_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram74_left.bind (run row17503Orientation.signs 8 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_5_gram75_run0 : Option (Grid 11) := box17503_5_gram75_run0Rows.map Grid.ofRows
private theorem box17503_5_gram75_run0_eq : (box17503_5_gram74_left.bind (run row17503Orientation.signs 8 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031)) = box17503_5_gram75_run0 := by decide +kernel

private def box17503_5_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram75_run0.bind (run row17503Orientation.signs 8 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1))).map Grid.toRows)
private def box17503_5_gram75_run8 : Option (Grid 11) := box17503_5_gram75_run8Rows.map Grid.ofRows
private theorem box17503_5_gram75_run8_eq : (box17503_5_gram75_run0.bind (run row17503Orientation.signs 8 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1)) = box17503_5_gram75_run8 := by decide +kernel

private def box17503_5_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram75_run8.bind (run row17503Orientation.signs 8 0xa192a942a251425121a0a98042985187927675a154a182a1))).map Grid.toRows)
private def box17503_5_gram75_run16 : Option (Grid 11) := box17503_5_gram75_run16Rows.map Grid.ofRows
private theorem box17503_5_gram75_run16_eq : (box17503_5_gram75_run8.bind (run row17503Orientation.signs 8 0xa192a942a251425121a0a98042985187927675a154a182a1)) = box17503_5_gram75_run16 := by decide +kernel

private def box17503_5_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram75_run16.bind (run row17503Orientation.signs 4 0xa192a942a2514251))).map Grid.toRows)
private def box17503_5_gram75_run24 : Option (Grid 11) := box17503_5_gram75_run24Rows.map Grid.ofRows
private theorem box17503_5_gram75_run24_eq : (box17503_5_gram75_run16.bind (run row17503Orientation.signs 4 0xa192a942a2514251)) = box17503_5_gram75_run24 := by decide +kernel

private theorem box17503_5_gram75_run : box17503_5_gram74_left.bind (run row17503Orientation.signs 28 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031) = box17503_5_gram75_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031 box17503_5_gram75_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1 box17503_5_gram75_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa192a942a251425121a0a98042985187927675a154a182a1 box17503_5_gram75_run16_eq (box17503_5_gram75_run24_eq)))

def box17503_5_gram75 : Tree 11 := .close 28 0xa192a942a251425121a0a98042985187927675a154a182a172a19781a25151a85187a087708387a1a08175a8918487a3a08384a1a3818031
private theorem box17503_5_gram75_checked : box17503_5_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram75_run (by decide +kernel)

private def box17503_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram74_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031))).map Grid.toRows)
private def box17503_5_gram76_run0 : Option (Grid 11) := box17503_5_gram76_run0Rows.map Grid.ofRows
private theorem box17503_5_gram76_run0_eq : (box17503_5_gram74_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031)) = box17503_5_gram76_run0 := by decide +kernel

private theorem box17503_5_gram76_run : box17503_5_gram74_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031) = box17503_5_gram76_run0 :=
  box17503_5_gram76_run0_eq

private def box17503_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram76_run0 0 0 1 10 (30814170640721) false).map Grid.toRows)
private def box17503_5_gram76_left : Option (Grid 11) := box17503_5_gram76_leftRows.map Grid.ofRows
private theorem box17503_5_gram76_left_eq : splitChild? row17503Orientation.signs box17503_5_gram76_run0 0 0 1 10 (30814170640721) false = box17503_5_gram76_left := by decide +kernel

private def box17503_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram76_run0 0 0 1 10 (30814170640721) true).map Grid.toRows)
private def box17503_5_gram76_right : Option (Grid 11) := box17503_5_gram76_rightRows.map Grid.ofRows
private theorem box17503_5_gram76_right_eq : splitChild? row17503Orientation.signs box17503_5_gram76_run0 0 0 1 10 (30814170640721) true = box17503_5_gram76_right := by decide +kernel

private def box17503_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram76_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a14381512051a850a8a984918487a384a1a381a041))).map Grid.toRows)
private def box17503_5_gram77_run0 : Option (Grid 11) := box17503_5_gram77_run0Rows.map Grid.ofRows
private theorem box17503_5_gram77_run0_eq : (box17503_5_gram76_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a14381512051a850a8a984918487a384a1a381a041)) = box17503_5_gram77_run0 := by decide +kernel

private def box17503_5_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram77_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a143815120))).map Grid.toRows)
private def box17503_5_gram77_run8 : Option (Grid 11) := box17503_5_gram77_run8Rows.map Grid.ofRows
private theorem box17503_5_gram77_run8_eq : (box17503_5_gram77_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a143815120)) = box17503_5_gram77_run8 := by decide +kernel

private def box17503_5_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram77_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041))).map Grid.toRows)
private def box17503_5_gram77_run16 : Option (Grid 11) := box17503_5_gram77_run16Rows.map Grid.ofRows
private theorem box17503_5_gram77_run16_eq : (box17503_5_gram77_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041)) = box17503_5_gram77_run16 := by decide +kernel

private def box17503_5_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram77_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a051875087))).map Grid.toRows)
private def box17503_5_gram77_run24 : Option (Grid 11) := box17503_5_gram77_run24Rows.map Grid.ofRows
private theorem box17503_5_gram77_run24_eq : (box17503_5_gram77_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a051875087)) = box17503_5_gram77_run24 := by decide +kernel

private def box17503_5_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram77_run24.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a974))).map Grid.toRows)
private def box17503_5_gram77_run32 : Option (Grid 11) := box17503_5_gram77_run32Rows.map Grid.ofRows
private theorem box17503_5_gram77_run32_eq : (box17503_5_gram77_run24.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a974)) = box17503_5_gram77_run32 := by decide +kernel

private theorem box17503_5_gram77_run : box17503_5_gram76_left.bind (run row17503Orientation.signs 40 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a14381512051a850a8a984918487a384a1a381a041) = box17503_5_gram77_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a14381512051a850a8a984918487a384a1a381a041 box17503_5_gram77_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a143815120 box17503_5_gram77_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041 box17503_5_gram77_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a051875087 box17503_5_gram77_run24_eq (box17503_5_gram77_run32_eq))))

def box17503_5_gram77 : Tree 11 := .close 40 0xa291a251a94121a0512021a99276a97491a274a17451a251725121a0518750879276a07375a154a172a19781a251a041403151a85187708387a175a14381512051a850a8a984918487a384a1a381a041
private theorem box17503_5_gram77_checked : box17503_5_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram76_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram77_run (by decide +kernel)

private def box17503_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram76_right.bind (run row17503Orientation.signs 2 0xa041a081))).map Grid.toRows)
private def box17503_5_gram78_run0 : Option (Grid 11) := box17503_5_gram78_run0Rows.map Grid.ofRows
private theorem box17503_5_gram78_run0_eq : (box17503_5_gram76_right.bind (run row17503Orientation.signs 2 0xa041a081)) = box17503_5_gram78_run0 := by decide +kernel

private theorem box17503_5_gram78_run : box17503_5_gram76_right.bind (run row17503Orientation.signs 2 0xa041a081) = box17503_5_gram78_run0 :=
  box17503_5_gram78_run0_eq

private def box17503_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram78_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram78_left : Option (Grid 11) := box17503_5_gram78_leftRows.map Grid.ofRows
private theorem box17503_5_gram78_left_eq : splitChild? row17503Orientation.signs box17503_5_gram78_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram78_left := by decide +kernel

private def box17503_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram78_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram78_right : Option (Grid 11) := box17503_5_gram78_rightRows.map Grid.ofRows
private theorem box17503_5_gram78_right_eq : splitChild? row17503Orientation.signs box17503_5_gram78_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram78_right := by decide +kernel

private def box17503_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram78_left.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a893814381a941512050a882a5918484a1a081))).map Grid.toRows)
private def box17503_5_gram79_run0 : Option (Grid 11) := box17503_5_gram79_run0Rows.map Grid.ofRows
private theorem box17503_5_gram79_run0_eq : (box17503_5_gram78_left.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a893814381a941512050a882a5918484a1a081)) = box17503_5_gram79_run0 := by decide +kernel

private def box17503_5_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram79_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a89381))).map Grid.toRows)
private def box17503_5_gram79_run8 : Option (Grid 11) := box17503_5_gram79_run8Rows.map Grid.ofRows
private theorem box17503_5_gram79_run8_eq : (box17503_5_gram79_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a89381)) = box17503_5_gram79_run8 := by decide +kernel

private def box17503_5_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram79_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a0))).map Grid.toRows)
private def box17503_5_gram79_run16 : Option (Grid 11) := box17503_5_gram79_run16Rows.map Grid.ofRows
private theorem box17503_5_gram79_run16_eq : (box17503_5_gram79_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a0)) = box17503_5_gram79_run16 := by decide +kernel

private def box17503_5_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram79_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a9))).map Grid.toRows)
private def box17503_5_gram79_run24 : Option (Grid 11) := box17503_5_gram79_run24Rows.map Grid.ofRows
private theorem box17503_5_gram79_run24_eq : (box17503_5_gram79_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121a05120321021a9)) = box17503_5_gram79_run24 := by decide +kernel

private def box17503_5_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram79_run24.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_5_gram79_run32 : Option (Grid 11) := box17503_5_gram79_run32Rows.map Grid.ofRows
private theorem box17503_5_gram79_run32_eq : (box17503_5_gram79_run24.bind (run row17503Orientation.signs 1 0x9432)) = box17503_5_gram79_run32 := by decide +kernel

private theorem box17503_5_gram79_run : box17503_5_gram78_left.bind (run row17503Orientation.signs 33 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a893814381a941512050a882a5918484a1a081) = box17503_5_gram79_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a893814381a941512050a882a5918484a1a081 box17503_5_gram79_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a89381 box17503_5_gram79_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a0 box17503_5_gram79_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x943292a142a1a251425121a05120321021a9 box17503_5_gram79_run24_eq (box17503_5_gram79_run32_eq))))

def box17503_5_gram79 : Tree 11 := .close 33 0x943292a142a1a251425121a05120321021a942989276a28597a474a17451725182a021a075a154a1a251a041403151a893814381a941512050a882a5918484a1a081
private theorem box17503_5_gram79_checked : box17503_5_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram78_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram79_run (by decide +kernel)

private def box17503_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram78_right.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a14381512051a850a8918487a384a1a381))).map Grid.toRows)
private def box17503_5_gram80_run0 : Option (Grid 11) := box17503_5_gram80_run0Rows.map Grid.ofRows
private theorem box17503_5_gram80_run0_eq : (box17503_5_gram78_right.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a14381512051a850a8918487a384a1a381)) = box17503_5_gram80_run0 := by decide +kernel

private def box17503_5_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram80_run0.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a1))).map Grid.toRows)
private def box17503_5_gram80_run8 : Option (Grid 11) := box17503_5_gram80_run8Rows.map Grid.ofRows
private theorem box17503_5_gram80_run8_eq : (box17503_5_gram80_run0.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a1)) = box17503_5_gram80_run8 := by decide +kernel

private def box17503_5_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram80_run8.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481))).map Grid.toRows)
private def box17503_5_gram80_run16 : Option (Grid 11) := box17503_5_gram80_run16Rows.map Grid.ofRows
private theorem box17503_5_gram80_run16_eq : (box17503_5_gram80_run8.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481)) = box17503_5_gram80_run16 := by decide +kernel

private def box17503_5_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram80_run16.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0))).map Grid.toRows)
private def box17503_5_gram80_run24 : Option (Grid 11) := box17503_5_gram80_run24Rows.map Grid.ofRows
private theorem box17503_5_gram80_run24_eq : (box17503_5_gram80_run16.bind (run row17503Orientation.signs 8 0x21a99276a974976297a192a1a251725121a0)) = box17503_5_gram80_run24 := by decide +kernel

private def box17503_5_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram80_run24.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_5_gram80_run32 : Option (Grid 11) := box17503_5_gram80_run32Rows.map Grid.ofRows
private theorem box17503_5_gram80_run32_eq : (box17503_5_gram80_run24.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_5_gram80_run32 := by decide +kernel

private theorem box17503_5_gram80_run : box17503_5_gram78_right.bind (run row17503Orientation.signs 33 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a14381512051a850a8918487a384a1a381) = box17503_5_gram80_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a14381512051a850a8918487a384a1a381 box17503_5_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a1 box17503_5_gram80_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481 box17503_5_gram80_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a99276a974976297a192a1a251725121a0 box17503_5_gram80_run24_eq (box17503_5_gram80_run32_eq))))

def box17503_5_gram80 : Tree 11 := .close 33 0x21a99276a974976297a192a1a251725121a051879276a97475a174a172a197817481a251a041403151a85187a08787a175a14381512051a850a8918487a384a1a381
private theorem box17503_5_gram80_checked : box17503_5_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram78_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram80_run (by decide +kernel)

def box17503_5_gram78 : Tree 11 := .split 2 0xa041a081 8 10 (-132957403678016) box17503_5_gram79 box17503_5_gram80
private theorem box17503_5_gram78_checked : box17503_5_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram78_run box17503_5_gram78_left_eq box17503_5_gram78_right_eq box17503_5_gram79_checked box17503_5_gram80_checked

def box17503_5_gram76 : Tree 11 := .split 5 0x40314381a08184318031 1 10 (30814170640721) box17503_5_gram77 box17503_5_gram78
private theorem box17503_5_gram76_checked : box17503_5_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram76_run box17503_5_gram76_left_eq box17503_5_gram76_right_eq box17503_5_gram77_checked box17503_5_gram78_checked

def box17503_5_gram74 : Tree 11 := .split 1 0x82a5 1 8 (172069478299726) box17503_5_gram75 box17503_5_gram76
private theorem box17503_5_gram74_checked : box17503_5_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram74_run box17503_5_gram74_left_eq box17503_5_gram74_right_eq box17503_5_gram75_checked box17503_5_gram76_checked

private def box17503_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram73_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_5_gram81_run0 : Option (Grid 11) := box17503_5_gram81_run0Rows.map Grid.ofRows
private theorem box17503_5_gram81_run0_eq : (box17503_5_gram73_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_5_gram81_run0 := by decide +kernel

private theorem box17503_5_gram81_run : box17503_5_gram73_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_5_gram81_run0 :=
  box17503_5_gram81_run0_eq

private def box17503_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram81_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram81_left : Option (Grid 11) := box17503_5_gram81_leftRows.map Grid.ofRows
private theorem box17503_5_gram81_left_eq : splitChild? row17503Orientation.signs box17503_5_gram81_run0 0 0 1 8 (172069478299726) false = box17503_5_gram81_left := by decide +kernel

private def box17503_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram81_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram81_right : Option (Grid 11) := box17503_5_gram81_rightRows.map Grid.ofRows
private theorem box17503_5_gram81_right_eq : splitChild? row17503Orientation.signs box17503_5_gram81_run0 0 0 1 8 (172069478299726) true = box17503_5_gram81_right := by decide +kernel

private def box17503_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram81_left.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a870a887a391835183a083a381a0818031))).map Grid.toRows)
private def box17503_5_gram82_run0 : Option (Grid 11) := box17503_5_gram82_run0Rows.map Grid.ofRows
private theorem box17503_5_gram82_run0_eq : (box17503_5_gram81_left.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a870a887a391835183a083a381a0818031)) = box17503_5_gram82_run0 := by decide +kernel

private def box17503_5_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram82_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a8))).map Grid.toRows)
private def box17503_5_gram82_run8 : Option (Grid 11) := box17503_5_gram82_run8Rows.map Grid.ofRows
private theorem box17503_5_gram82_run8_eq : (box17503_5_gram82_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a8)) = box17503_5_gram82_run8 := by decide +kernel

private def box17503_5_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram82_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a1))).map Grid.toRows)
private def box17503_5_gram82_run16 : Option (Grid 11) := box17503_5_gram82_run16Rows.map Grid.ofRows
private theorem box17503_5_gram82_run16_eq : (box17503_5_gram82_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a1)) = box17503_5_gram82_run16 := by decide +kernel

private def box17503_5_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram82_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980))).map Grid.toRows)
private def box17503_5_gram82_run24 : Option (Grid 11) := box17503_5_gram82_run24Rows.map Grid.ofRows
private theorem box17503_5_gram82_run24_eq : (box17503_5_gram82_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a19781a251a92121a0a980)) = box17503_5_gram82_run24 := by decide +kernel

private def box17503_5_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram82_run24.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_5_gram82_run32 : Option (Grid 11) := box17503_5_gram82_run32Rows.map Grid.ofRows
private theorem box17503_5_gram82_run32_eq : (box17503_5_gram82_run24.bind (run row17503Orientation.signs 1 0x9762)) = box17503_5_gram82_run32 := by decide +kernel

private theorem box17503_5_gram82_run : box17503_5_gram81_left.bind (run row17503Orientation.signs 33 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a870a887a391835183a083a381a0818031) = box17503_5_gram82_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a870a887a391835183a083a381a0818031 box17503_5_gram82_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a8 box17503_5_gram82_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a1 box17503_5_gram82_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a172a19781a251a92121a0a980 box17503_5_gram82_run24_eq (box17503_5_gram82_run32_eq))))

def box17503_5_gram82 : Tree 11 := .close 33 0x976297a192a172a19781a251a92121a0a980a1875187a0879276a285728587a175a182a19781a081a2519041873171a851a870a887a391835183a083a381a0818031
private theorem box17503_5_gram82_checked : box17503_5_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram81_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram82_run (by decide +kernel)

private def box17503_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram81_right.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031))).map Grid.toRows)
private def box17503_5_gram83_run0 : Option (Grid 11) := box17503_5_gram83_run0Rows.map Grid.ofRows
private theorem box17503_5_gram83_run0_eq : (box17503_5_gram81_right.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031)) = box17503_5_gram83_run0 := by decide +kernel

private def box17503_5_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram83_run0.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081))).map Grid.toRows)
private def box17503_5_gram83_run8 : Option (Grid 11) := box17503_5_gram83_run8Rows.map Grid.ofRows
private theorem box17503_5_gram83_run8_eq : (box17503_5_gram83_run0.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081)) = box17503_5_gram83_run8 := by decide +kernel

private def box17503_5_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram83_run8.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a1))).map Grid.toRows)
private def box17503_5_gram83_run16 : Option (Grid 11) := box17503_5_gram83_run16Rows.map Grid.ofRows
private theorem box17503_5_gram83_run16_eq : (box17503_5_gram83_run8.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a1)) = box17503_5_gram83_run16 := by decide +kernel

private def box17503_5_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram83_run16.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a9809276))).map Grid.toRows)
private def box17503_5_gram83_run24 : Option (Grid 11) := box17503_5_gram83_run24Rows.map Grid.ofRows
private theorem box17503_5_gram83_run24_eq : (box17503_5_gram83_run16.bind (run row17503Orientation.signs 8 0x51979587976292a1a251725121a0a9809276)) = box17503_5_gram83_run24 := by decide +kernel

private def box17503_5_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram83_run24.bind (run row17503Orientation.signs 1 0x5197))).map Grid.toRows)
private def box17503_5_gram83_run32 : Option (Grid 11) := box17503_5_gram83_run32Rows.map Grid.ofRows
private theorem box17503_5_gram83_run32_eq : (box17503_5_gram83_run24.bind (run row17503Orientation.signs 1 0x5197)) = box17503_5_gram83_run32 := by decide +kernel

private theorem box17503_5_gram83_run : box17503_5_gram81_right.bind (run row17503Orientation.signs 33 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031) = box17503_5_gram83_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031 box17503_5_gram83_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081 box17503_5_gram83_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a1 box17503_5_gram83_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x51979587976292a1a251725121a0a9809276 box17503_5_gram83_run24_eq (box17503_5_gram83_run32_eq))))

def box17503_5_gram83 : Tree 11 := .close 33 0x51979587976292a1a251725121a0a980927675a172a1a251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031
private theorem box17503_5_gram83_checked : box17503_5_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram81_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram83_run (by decide +kernel)

def box17503_5_gram81 : Tree 11 := .split 2 0x53a8a381 1 8 (172069478299726) box17503_5_gram82 box17503_5_gram83
private theorem box17503_5_gram81_checked : box17503_5_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram81_run box17503_5_gram81_left_eq box17503_5_gram81_right_eq box17503_5_gram82_checked box17503_5_gram83_checked

def box17503_5_gram73 : Tree 11 := .split 1 0x84a1 8 10 (-120189499548354) box17503_5_gram74 box17503_5_gram81
private theorem box17503_5_gram73_checked : box17503_5_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram73_run box17503_5_gram73_left_eq box17503_5_gram73_right_eq box17503_5_gram74_checked box17503_5_gram81_checked

def box17503_5_gram67 : Tree 11 := .split 1 0x8431 1 10 (18046266511059) box17503_5_gram68 box17503_5_gram73
private theorem box17503_5_gram67_checked : box17503_5_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram67_run box17503_5_gram67_left_eq box17503_5_gram67_right_eq box17503_5_gram68_checked box17503_5_gram73_checked

def box17503_5_gram61 : Tree 11 := .split 0 0x0 1 8 (147342032273129) box17503_5_gram62 box17503_5_gram67
theorem box17503_5_gram61_checked : box17503_5_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram61_run box17503_5_gram61_left_eq box17503_5_gram61_right_eq box17503_5_gram62_checked box17503_5_gram67_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
