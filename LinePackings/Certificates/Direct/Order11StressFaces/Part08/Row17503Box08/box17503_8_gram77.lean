module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram77_run : box17503_8_gram33_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram33_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram33_right

private def box17503_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram33_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
private def box17503_8_gram77_left : Option (Grid 11) := box17503_8_gram77_leftRows.map Grid.ofRows
private theorem box17503_8_gram77_left_eq : splitChild? row17503Orientation.signs box17503_8_gram33_right 0 0 1 8 (149137040706825) false = box17503_8_gram77_left := by decide +kernel

private def box17503_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram33_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
private def box17503_8_gram77_right : Option (Grid 11) := box17503_8_gram77_rightRows.map Grid.ofRows
private theorem box17503_8_gram77_right_eq : splitChild? row17503Orientation.signs box17503_8_gram33_right 0 0 1 8 (149137040706825) true = box17503_8_gram77_right := by decide +kernel

private def box17503_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram77_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_8_gram78_run0 : Option (Grid 11) := box17503_8_gram78_run0Rows.map Grid.ofRows
private theorem box17503_8_gram78_run0_eq : (box17503_8_gram77_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_8_gram78_run0 := by decide +kernel

private theorem box17503_8_gram78_run : box17503_8_gram77_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_8_gram78_run0 :=
  box17503_8_gram78_run0_eq

private def box17503_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram78_run0 0 0 1 10 (21366643384856) false).map Grid.toRows)
private def box17503_8_gram78_left : Option (Grid 11) := box17503_8_gram78_leftRows.map Grid.ofRows
private theorem box17503_8_gram78_left_eq : splitChild? row17503Orientation.signs box17503_8_gram78_run0 0 0 1 10 (21366643384856) false = box17503_8_gram78_left := by decide +kernel

private def box17503_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram78_run0 0 0 1 10 (21366643384856) true).map Grid.toRows)
private def box17503_8_gram78_right : Option (Grid 11) := box17503_8_gram78_rightRows.map Grid.ofRows
private theorem box17503_8_gram78_right_eq : splitChild? row17503Orientation.signs box17503_8_gram78_run0 0 0 1 10 (21366643384856) true = box17503_8_gram78_right := by decide +kernel

private def box17503_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram78_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a371))).map Grid.toRows)
private def box17503_8_gram79_run0 : Option (Grid 11) := box17503_8_gram79_run0Rows.map Grid.ofRows
private theorem box17503_8_gram79_run0_eq : (box17503_8_gram78_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a371)) = box17503_8_gram79_run0 := by decide +kernel

private theorem box17503_8_gram79_run : box17503_8_gram78_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a371) = box17503_8_gram79_run0 :=
  box17503_8_gram79_run0_eq

def box17503_8_gram79 : Tree 11 := .close 5 0x817387a187a3a381a371
private theorem box17503_8_gram79_checked : box17503_8_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram79_run (by decide +kernel)

private def box17503_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram78_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram80_run0 : Option (Grid 11) := box17503_8_gram80_run0Rows.map Grid.ofRows
private theorem box17503_8_gram80_run0_eq : (box17503_8_gram78_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram80_run0 := by decide +kernel

private theorem box17503_8_gram80_run : box17503_8_gram78_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram80_run0 :=
  box17503_8_gram80_run0_eq

private def box17503_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram80_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram80_left : Option (Grid 11) := box17503_8_gram80_leftRows.map Grid.ofRows
private theorem box17503_8_gram80_left_eq : splitChild? row17503Orientation.signs box17503_8_gram80_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram80_left := by decide +kernel

private def box17503_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram80_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram80_right : Option (Grid 11) := box17503_8_gram80_rightRows.map Grid.ofRows
private theorem box17503_8_gram80_right_eq : splitChild? row17503Orientation.signs box17503_8_gram80_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram80_right := by decide +kernel

private def box17503_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram80_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381a3419041a28582a14381a28584a1a081))).map Grid.toRows)
private def box17503_8_gram81_run0 : Option (Grid 11) := box17503_8_gram81_run0Rows.map Grid.ofRows
private theorem box17503_8_gram81_run0_eq : (box17503_8_gram80_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381a3419041a28582a14381a28584a1a081)) = box17503_8_gram81_run0 := by decide +kernel

private def box17503_8_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram81_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381))).map Grid.toRows)
private def box17503_8_gram81_run8 : Option (Grid 11) := box17503_8_gram81_run8Rows.map Grid.ofRows
private theorem box17503_8_gram81_run8_eq : (box17503_8_gram81_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381)) = box17503_8_gram81_run8 := by decide +kernel

private def box17503_8_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram81_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173))).map Grid.toRows)
private def box17503_8_gram81_run16 : Option (Grid 11) := box17503_8_gram81_run16Rows.map Grid.ofRows
private theorem box17503_8_gram81_run16_eq : (box17503_8_gram81_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173)) = box17503_8_gram81_run16 := by decide +kernel

private def box17503_8_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram81_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781))).map Grid.toRows)
private def box17503_8_gram81_run24 : Option (Grid 11) := box17503_8_gram81_run24Rows.map Grid.ofRows
private theorem box17503_8_gram81_run24_eq : (box17503_8_gram81_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781)) = box17503_8_gram81_run24 := by decide +kernel

private theorem box17503_8_gram81_run : box17503_8_gram80_left.bind (run row17503Orientation.signs 29 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381a3419041a28582a14381a28584a1a081) = box17503_8_gram81_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381a3419041a28582a14381a28584a1a081 box17503_8_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381 box17503_8_gram81_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976292a172a1978121a0a980a0879276a285918470838173 box17503_8_gram81_run16_eq (box17503_8_gram81_run24_eq)))

def box17503_8_gram81 : Tree 11 := .close 29 0x9276976292a172a1978121a0a980a0879276a28591847083817387a182a172a1a28587a3a07382a1a381a3419041a28582a14381a28584a1a081
private theorem box17503_8_gram81_checked : box17503_8_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram81_run (by decide +kernel)

private def box17503_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram80_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_8_gram82_run0 : Option (Grid 11) := box17503_8_gram82_run0Rows.map Grid.ofRows
private theorem box17503_8_gram82_run0_eq : (box17503_8_gram80_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_8_gram82_run0 := by decide +kernel

private theorem box17503_8_gram82_run : box17503_8_gram80_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_8_gram82_run0 :=
  box17503_8_gram82_run0_eq

def box17503_8_gram82 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_8_gram82_checked : box17503_8_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram82_run (by decide +kernel)

def box17503_8_gram80 : Tree 11 := .split 1 0xa041 8 10 (-122349429750259) box17503_8_gram81 box17503_8_gram82
private theorem box17503_8_gram80_checked : box17503_8_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram80_run box17503_8_gram80_left_eq box17503_8_gram80_right_eq box17503_8_gram81_checked box17503_8_gram82_checked

def box17503_8_gram78 : Tree 11 := .split 3 0x408184a18031 1 10 (21366643384856) box17503_8_gram79 box17503_8_gram80
private theorem box17503_8_gram78_checked : box17503_8_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram78_run box17503_8_gram78_left_eq box17503_8_gram78_right_eq box17503_8_gram79_checked box17503_8_gram80_checked

private theorem box17503_8_gram83_run : box17503_8_gram77_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram77_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram77_right

private def box17503_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram77_right 0 0 1 10 (21366643384856) false).map Grid.toRows)
private def box17503_8_gram83_left : Option (Grid 11) := box17503_8_gram83_leftRows.map Grid.ofRows
private theorem box17503_8_gram83_left_eq : splitChild? row17503Orientation.signs box17503_8_gram77_right 0 0 1 10 (21366643384856) false = box17503_8_gram83_left := by decide +kernel

private def box17503_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram77_right 0 0 1 10 (21366643384856) true).map Grid.toRows)
private def box17503_8_gram83_right : Option (Grid 11) := box17503_8_gram83_rightRows.map Grid.ofRows
private theorem box17503_8_gram83_right_eq : splitChild? row17503Orientation.signs box17503_8_gram77_right 0 0 1 10 (21366643384856) true = box17503_8_gram83_right := by decide +kernel

private theorem box17503_8_gram84_run : box17503_8_gram83_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram83_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram83_left

private def box17503_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram83_left 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram84_left : Option (Grid 11) := box17503_8_gram84_leftRows.map Grid.ofRows
private theorem box17503_8_gram84_left_eq : splitChild? row17503Orientation.signs box17503_8_gram83_left 0 0 8 10 (-122349429750259) false = box17503_8_gram84_left := by decide +kernel

private def box17503_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram83_left 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram84_right : Option (Grid 11) := box17503_8_gram84_rightRows.map Grid.ofRows
private theorem box17503_8_gram84_right_eq : splitChild? row17503Orientation.signs box17503_8_gram83_left 0 0 8 10 (-122349429750259) true = box17503_8_gram84_right := by decide +kernel

private def box17503_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram84_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram85_run0 : Option (Grid 11) := box17503_8_gram85_run0Rows.map Grid.ofRows
private theorem box17503_8_gram85_run0_eq : (box17503_8_gram84_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram85_run0 := by decide +kernel

private theorem box17503_8_gram85_run : box17503_8_gram84_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_8_gram85_run0 :=
  box17503_8_gram85_run0_eq

private def box17503_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram85_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram85_left : Option (Grid 11) := box17503_8_gram85_leftRows.map Grid.ofRows
private theorem box17503_8_gram85_left_eq : splitChild? row17503Orientation.signs box17503_8_gram85_run0 0 0 1 8 (173611780115567) false = box17503_8_gram85_left := by decide +kernel

private def box17503_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram85_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram85_right : Option (Grid 11) := box17503_8_gram85_rightRows.map Grid.ofRows
private theorem box17503_8_gram85_right_eq : splitChild? row17503Orientation.signs box17503_8_gram85_run0 0 0 1 8 (173611780115567) true = box17503_8_gram85_right := by decide +kernel

private def box17503_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram85_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285918487a384a182a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram86_run0 : Option (Grid 11) := box17503_8_gram86_run0Rows.map Grid.ofRows
private theorem box17503_8_gram86_run0_eq : (box17503_8_gram85_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285918487a384a182a1a3819381a0818031)) = box17503_8_gram86_run0 := by decide +kernel

private def box17503_8_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram86_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285))).map Grid.toRows)
private def box17503_8_gram86_run8 : Option (Grid 11) := box17503_8_gram86_run8Rows.map Grid.ofRows
private theorem box17503_8_gram86_run8_eq : (box17503_8_gram86_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285)) = box17503_8_gram86_run8 := by decide +kernel

private def box17503_8_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram86_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187))).map Grid.toRows)
private def box17503_8_gram86_run16 : Option (Grid 11) := box17503_8_gram86_run16Rows.map Grid.ofRows
private theorem box17503_8_gram86_run16_eq : (box17503_8_gram86_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187)) = box17503_8_gram86_run16 := by decide +kernel

private def box17503_8_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram86_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_8_gram86_run24 : Option (Grid 11) := box17503_8_gram86_run24Rows.map Grid.ofRows
private theorem box17503_8_gram86_run24_eq : (box17503_8_gram86_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_8_gram86_run24 := by decide +kernel

private theorem box17503_8_gram86_run : box17503_8_gram85_left.bind (run row17503Orientation.signs 25 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285918487a384a182a1a3819381a0818031) = box17503_8_gram86_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285918487a384a182a1a3819381a0818031 box17503_8_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285 box17503_8_gram86_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a172a19781a25121a0a9805187 box17503_8_gram86_run16_eq (box17503_8_gram86_run24_eq)))

def box17503_8_gram86 : Tree 11 := .close 25 0x9276976292a172a19781a25121a0a9805187a087a2859083708387a182a175a8a285918487a384a182a1a3819381a0818031
private theorem box17503_8_gram86_checked : box17503_8_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram86_run (by decide +kernel)

private def box17503_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram85_right.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8a984918487a384a1a381438184318031))).map Grid.toRows)
private def box17503_8_gram87_run0 : Option (Grid 11) := box17503_8_gram87_run0Rows.map Grid.ofRows
private theorem box17503_8_gram87_run0_eq : (box17503_8_gram85_right.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8a984918487a384a1a381438184318031)) = box17503_8_gram87_run0 := by decide +kernel

private def box17503_8_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram87_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8))).map Grid.toRows)
private def box17503_8_gram87_run8 : Option (Grid 11) := box17503_8_gram87_run8Rows.map Grid.ofRows
private theorem box17503_8_gram87_run8_eq : (box17503_8_gram87_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8)) = box17503_8_gram87_run8 := by decide +kernel

private def box17503_8_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram87_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041))).map Grid.toRows)
private def box17503_8_gram87_run16 : Option (Grid 11) := box17503_8_gram87_run16Rows.map Grid.ofRows
private theorem box17503_8_gram87_run16_eq : (box17503_8_gram87_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041)) = box17503_8_gram87_run16 := by decide +kernel

private def box17503_8_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram87_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a2517251))).map Grid.toRows)
private def box17503_8_gram87_run24 : Option (Grid 11) := box17503_8_gram87_run24Rows.map Grid.ofRows
private theorem box17503_8_gram87_run24_eq : (box17503_8_gram87_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a2519041a921502121a021a95087927640a1a2517251)) = box17503_8_gram87_run24 := by decide +kernel

private def box17503_8_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram87_run24.bind (run row17503Orientation.signs 6 0x905295a192a1a2519041a921))).map Grid.toRows)
private def box17503_8_gram87_run32 : Option (Grid 11) := box17503_8_gram87_run32Rows.map Grid.ofRows
private theorem box17503_8_gram87_run32_eq : (box17503_8_gram87_run24.bind (run row17503Orientation.signs 6 0x905295a192a1a2519041a921)) = box17503_8_gram87_run32 := by decide +kernel

private theorem box17503_8_gram87_run : box17503_8_gram85_right.bind (run row17503Orientation.signs 38 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8a984918487a384a1a381438184318031) = box17503_8_gram87_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8a984918487a384a1a381438184318031 box17503_8_gram87_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8 box17503_8_gram87_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041 box17503_8_gram87_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905295a192a1a2519041a921502121a021a95087927640a1a2517251 box17503_8_gram87_run24_eq (box17503_8_gram87_run32_eq))))

def box17503_8_gram87 : Tree 11 := .close 38 0x905295a192a1a2519041a921502121a021a95087927640a1a251725121a05187a07397a175a19781a251a041403151a851875183708387a175a853a8a984918487a384a1a381438184318031
private theorem box17503_8_gram87_checked : box17503_8_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram85_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram87_run (by decide +kernel)

def box17503_8_gram85 : Tree 11 := .split 1 0xa285 1 8 (173611780115567) box17503_8_gram86 box17503_8_gram87
private theorem box17503_8_gram85_checked : box17503_8_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram85_run box17503_8_gram85_left_eq box17503_8_gram85_right_eq box17503_8_gram86_checked box17503_8_gram87_checked

private def box17503_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram84_right.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083a07387a184a1843153a881a787a3a381))).map Grid.toRows)
private def box17503_8_gram88_run0 : Option (Grid 11) := box17503_8_gram88_run0Rows.map Grid.ofRows
private theorem box17503_8_gram88_run0_eq : (box17503_8_gram84_right.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083a07387a184a1843153a881a787a3a381)) = box17503_8_gram88_run0 := by decide +kernel

private def box17503_8_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram88_run0.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083))).map Grid.toRows)
private def box17503_8_gram88_run8 : Option (Grid 11) := box17503_8_gram88_run8Rows.map Grid.ofRows
private theorem box17503_8_gram88_run8_eq : (box17503_8_gram88_run0.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083)) = box17503_8_gram88_run8 := by decide +kernel

private def box17503_8_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram88_run8.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a8))).map Grid.toRows)
private def box17503_8_gram88_run16 : Option (Grid 11) := box17503_8_gram88_run16Rows.map Grid.ofRows
private theorem box17503_8_gram88_run16_eq : (box17503_8_gram88_run8.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a8)) = box17503_8_gram88_run16 := by decide +kernel

private def box17503_8_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram88_run16.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a1))).map Grid.toRows)
private def box17503_8_gram88_run24 : Option (Grid 11) := box17503_8_gram88_run24Rows.map Grid.ofRows
private theorem box17503_8_gram88_run24_eq : (box17503_8_gram88_run16.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a1)) = box17503_8_gram88_run24 := by decide +kernel

private def box17503_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram88_run24.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a9805187))).map Grid.toRows)
private def box17503_8_gram88_run32 : Option (Grid 11) := box17503_8_gram88_run32Rows.map Grid.ofRows
private theorem box17503_8_gram88_run32_eq : (box17503_8_gram88_run24.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a9805187)) = box17503_8_gram88_run32 := by decide +kernel

private def box17503_8_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram88_run32.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a1))).map Grid.toRows)
private def box17503_8_gram88_run40 : Option (Grid 11) := box17503_8_gram88_run40Rows.map Grid.ofRows
private theorem box17503_8_gram88_run40_eq : (box17503_8_gram88_run32.bind (run row17503Orientation.signs 8 0xa92121a0a980927690766072976292a1)) = box17503_8_gram88_run40 := by decide +kernel

private theorem box17503_8_gram88_run : box17503_8_gram84_right.bind (run row17503Orientation.signs 48 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083a07387a184a1843153a881a787a3a381) = box17503_8_gram88_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083a07387a184a1843153a881a787a3a381 box17503_8_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083 box17503_8_gram88_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a8 box17503_8_gram88_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a1 box17503_8_gram88_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a9805187 box17503_8_gram88_run32_eq (box17503_8_gram88_run40_eq)))))

def box17503_8_gram88 : Tree 11 := .close 48 0xa92121a0a980927690766072976292a172a19781a2519041403121a0a980518792769184a073904375a184a172a140a197814381a371a25190418431803171a851a881a7a3875187a087918475837083a07387a184a1843153a881a787a3a381
private theorem box17503_8_gram88_checked : box17503_8_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram88_run (by decide +kernel)

def box17503_8_gram84 : Tree 11 := .split 0 0x0 8 10 (-122349429750259) box17503_8_gram85 box17503_8_gram88
private theorem box17503_8_gram84_checked : box17503_8_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram83_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram84_run box17503_8_gram84_left_eq box17503_8_gram84_right_eq box17503_8_gram85_checked box17503_8_gram88_checked

private theorem box17503_8_gram89_run : box17503_8_gram83_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram83_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram83_right

private def box17503_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram83_right 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram89_left : Option (Grid 11) := box17503_8_gram89_leftRows.map Grid.ofRows
private theorem box17503_8_gram89_left_eq : splitChild? row17503Orientation.signs box17503_8_gram83_right 0 0 8 10 (-122349429750259) false = box17503_8_gram89_left := by decide +kernel

private def box17503_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram83_right 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram89_right : Option (Grid 11) := box17503_8_gram89_rightRows.map Grid.ofRows
private theorem box17503_8_gram89_right_eq : splitChild? row17503Orientation.signs box17503_8_gram83_right 0 0 8 10 (-122349429750259) true = box17503_8_gram89_right := by decide +kernel

private def box17503_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram89_left.bind (run row17503Orientation.signs 2 0x53a884a1))).map Grid.toRows)
private def box17503_8_gram90_run0 : Option (Grid 11) := box17503_8_gram90_run0Rows.map Grid.ofRows
private theorem box17503_8_gram90_run0_eq : (box17503_8_gram89_left.bind (run row17503Orientation.signs 2 0x53a884a1)) = box17503_8_gram90_run0 := by decide +kernel

private theorem box17503_8_gram90_run : box17503_8_gram89_left.bind (run row17503Orientation.signs 2 0x53a884a1) = box17503_8_gram90_run0 :=
  box17503_8_gram90_run0_eq

private def box17503_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram90_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram90_left : Option (Grid 11) := box17503_8_gram90_leftRows.map Grid.ofRows
private theorem box17503_8_gram90_left_eq : splitChild? row17503Orientation.signs box17503_8_gram90_run0 0 0 1 8 (173611780115567) false = box17503_8_gram90_left := by decide +kernel

private def box17503_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram90_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram90_right : Option (Grid 11) := box17503_8_gram90_rightRows.map Grid.ofRows
private theorem box17503_8_gram90_right_eq : splitChild? row17503Orientation.signs box17503_8_gram90_run0 0 0 1 8 (173611780115567) true = box17503_8_gram90_right := by decide +kernel

private def box17503_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram90_left.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031))).map Grid.toRows)
private def box17503_8_gram91_run0 : Option (Grid 11) := box17503_8_gram91_run0Rows.map Grid.ofRows
private theorem box17503_8_gram91_run0_eq : (box17503_8_gram90_left.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031)) = box17503_8_gram91_run0 := by decide +kernel

private def box17503_8_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram91_run0.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a04190414031))).map Grid.toRows)
private def box17503_8_gram91_run8 : Option (Grid 11) := box17503_8_gram91_run8Rows.map Grid.ofRows
private theorem box17503_8_gram91_run8_eq : (box17503_8_gram91_run0.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a04190414031)) = box17503_8_gram91_run8 := by decide +kernel

private def box17503_8_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram91_run8.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187))).map Grid.toRows)
private def box17503_8_gram91_run16 : Option (Grid 11) := box17503_8_gram91_run16Rows.map Grid.ofRows
private theorem box17503_8_gram91_run16_eq : (box17503_8_gram91_run8.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187)) = box17503_8_gram91_run16 := by decide +kernel

private def box17503_8_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram91_run16.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a05187))).map Grid.toRows)
private def box17503_8_gram91_run24 : Option (Grid 11) := box17503_8_gram91_run24Rows.map Grid.ofRows
private theorem box17503_8_gram91_run24_eq : (box17503_8_gram91_run16.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a05187)) = box17503_8_gram91_run24 := by decide +kernel

private def box17503_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram91_run24.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a9805187))).map Grid.toRows)
private def box17503_8_gram91_run32 : Option (Grid 11) := box17503_8_gram91_run32Rows.map Grid.ofRows
private theorem box17503_8_gram91_run32_eq : (box17503_8_gram91_run24.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a9805187)) = box17503_8_gram91_run32 := by decide +kernel

private def box17503_8_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram91_run32.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a1))).map Grid.toRows)
private def box17503_8_gram91_run40 : Option (Grid 11) := box17503_8_gram91_run40Rows.map Grid.ofRows
private theorem box17503_8_gram91_run40_eq : (box17503_8_gram91_run32.bind (run row17503Orientation.signs 8 0x21a721977296a28597a491a4976292a1)) = box17503_8_gram91_run40 := by decide +kernel

private theorem box17503_8_gram91_run : box17503_8_gram90_left.bind (run row17503Orientation.signs 48 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031) = box17503_8_gram91_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031 box17503_8_gram91_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a04190414031 box17503_8_gram91_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187 box17503_8_gram91_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a05187 box17503_8_gram91_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a9805187 box17503_8_gram91_run32_eq (box17503_8_gram91_run40_eq)))))

def box17503_8_gram91 : Tree 11 := .close 48 0x21a721977296a28597a491a4976292a17451a2517251a92182a021a0a98051879276905275a154a172a1a25121a051875087927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031
private theorem box17503_8_gram91_checked : box17503_8_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram91_run (by decide +kernel)

private def box17503_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram90_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_8_gram92_run0 : Option (Grid 11) := box17503_8_gram92_run0Rows.map Grid.ofRows
private theorem box17503_8_gram92_run0_eq : (box17503_8_gram90_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_8_gram92_run0 := by decide +kernel

private theorem box17503_8_gram92_run : box17503_8_gram90_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_8_gram92_run0 :=
  box17503_8_gram92_run0_eq

private def box17503_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram92_run0 0 0 1 10 (33989491680531) false).map Grid.toRows)
private def box17503_8_gram92_left : Option (Grid 11) := box17503_8_gram92_leftRows.map Grid.ofRows
private theorem box17503_8_gram92_left_eq : splitChild? row17503Orientation.signs box17503_8_gram92_run0 0 0 1 10 (33989491680531) false = box17503_8_gram92_left := by decide +kernel

private def box17503_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram92_run0 0 0 1 10 (33989491680531) true).map Grid.toRows)
private def box17503_8_gram92_right : Option (Grid 11) := box17503_8_gram92_rightRows.map Grid.ofRows
private theorem box17503_8_gram92_right_eq : splitChild? row17503Orientation.signs box17503_8_gram92_run0 0 0 1 10 (33989491680531) true = box17503_8_gram92_right := by decide +kernel

private def box17503_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram92_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1))).map Grid.toRows)
private def box17503_8_gram93_run0 : Option (Grid 11) := box17503_8_gram93_run0Rows.map Grid.ofRows
private theorem box17503_8_gram93_run0_eq : (box17503_8_gram92_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1)) = box17503_8_gram93_run0 := by decide +kernel

private theorem box17503_8_gram93_run : box17503_8_gram92_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1) = box17503_8_gram93_run0 :=
  box17503_8_gram93_run0_eq

private def box17503_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram93_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram93_left : Option (Grid 11) := box17503_8_gram93_leftRows.map Grid.ofRows
private theorem box17503_8_gram93_left_eq : splitChild? row17503Orientation.signs box17503_8_gram93_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram93_left := by decide +kernel

private def box17503_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram93_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram93_right : Option (Grid 11) := box17503_8_gram93_rightRows.map Grid.ofRows
private theorem box17503_8_gram93_right_eq : splitChild? row17503Orientation.signs box17503_8_gram93_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram93_right := by decide +kernel

private def box17503_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram93_left.bind (run row17503Orientation.signs 8 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a19041512050a882a5a9849384918484a140a1a081))).map Grid.toRows)
private def box17503_8_gram94_run0 : Option (Grid 11) := box17503_8_gram94_run0Rows.map Grid.ofRows
private theorem box17503_8_gram94_run0_eq : (box17503_8_gram93_left.bind (run row17503Orientation.signs 8 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a19041512050a882a5a9849384918484a140a1a081)) = box17503_8_gram94_run0 := by decide +kernel

private def box17503_8_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram94_run0.bind (run row17503Orientation.signs 8 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a190415120))).map Grid.toRows)
private def box17503_8_gram94_run8 : Option (Grid 11) := box17503_8_gram94_run8Rows.map Grid.ofRows
private theorem box17503_8_gram94_run8_eq : (box17503_8_gram94_run0.bind (run row17503Orientation.signs 8 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a190415120)) = box17503_8_gram94_run8 := by decide +kernel

private def box17503_8_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram94_run8.bind (run row17503Orientation.signs 8 0x9084409390a29052a942934292a1a251425121a0512021a94298))).map Grid.toRows)
private def box17503_8_gram94_run16 : Option (Grid 11) := box17503_8_gram94_run16Rows.map Grid.ofRows
private theorem box17503_8_gram94_run16_eq : (box17503_8_gram94_run8.bind (run row17503Orientation.signs 8 0x9084409390a29052a942934292a1a251425121a0512021a94298)) = box17503_8_gram94_run16 := by decide +kernel

private def box17503_8_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram94_run16.bind (run row17503Orientation.signs 5 0x9084409390a29052a942))).map Grid.toRows)
private def box17503_8_gram94_run24 : Option (Grid 11) := box17503_8_gram94_run24Rows.map Grid.ofRows
private theorem box17503_8_gram94_run24_eq : (box17503_8_gram94_run16.bind (run row17503Orientation.signs 5 0x9084409390a29052a942)) = box17503_8_gram94_run24 := by decide +kernel

private theorem box17503_8_gram94_run : box17503_8_gram93_left.bind (run row17503Orientation.signs 29 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a19041512050a882a5a9849384918484a140a1a081) = box17503_8_gram94_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a19041512050a882a5a9849384918484a140a1a081 box17503_8_gram94_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a190415120 box17503_8_gram94_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9084409390a29052a942934292a1a251425121a0512021a94298 box17503_8_gram94_run16_eq (box17503_8_gram94_run24_eq)))

def box17503_8_gram94 : Tree 11 := .close 29 0x9084409390a29052a942934292a1a251425121a0512021a94298927654a172a1a25151a897a19041512050a882a5a9849384918484a140a1a081
private theorem box17503_8_gram94_checked : box17503_8_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram94_run (by decide +kernel)

private def box17503_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram93_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381))).map Grid.toRows)
private def box17503_8_gram95_run0 : Option (Grid 11) := box17503_8_gram95_run0Rows.map Grid.ofRows
private theorem box17503_8_gram95_run0_eq : (box17503_8_gram93_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381)) = box17503_8_gram95_run0 := by decide +kernel

private def box17503_8_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram95_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1))).map Grid.toRows)
private def box17503_8_gram95_run8 : Option (Grid 11) := box17503_8_gram95_run8Rows.map Grid.ofRows
private theorem box17503_8_gram95_run8_eq : (box17503_8_gram95_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1)) = box17503_8_gram95_run8 := by decide +kernel

private def box17503_8_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram95_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976297a174a192a172a197817451))).map Grid.toRows)
private def box17503_8_gram95_run16 : Option (Grid 11) := box17503_8_gram95_run16Rows.map Grid.ofRows
private theorem box17503_8_gram95_run16_eq : (box17503_8_gram95_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976297a174a192a172a197817451)) = box17503_8_gram95_run16 := by decide +kernel

private def box17503_8_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram95_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_8_gram95_run24 : Option (Grid 11) := box17503_8_gram95_run24Rows.map Grid.ofRows
private theorem box17503_8_gram95_run24_eq : (box17503_8_gram95_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_8_gram95_run24 := by decide +kernel

private theorem box17503_8_gram95_run : box17503_8_gram93_right.bind (run row17503Orientation.signs 27 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381) = box17503_8_gram95_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381 box17503_8_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1 box17503_8_gram95_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a974976297a174a192a172a197817451 box17503_8_gram95_run16_eq (box17503_8_gram95_run24_eq)))

def box17503_8_gram95 : Tree 11 := .close 27 0xa21021a99276a974976297a174a192a172a197817451a25121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381
private theorem box17503_8_gram95_checked : box17503_8_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram95_run (by decide +kernel)

def box17503_8_gram93 : Tree 11 := .split 8 0x75a1512050a8a0414031438151a884a1 8 10 (-134972278045934) box17503_8_gram94 box17503_8_gram95
private theorem box17503_8_gram93_checked : box17503_8_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram92_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram93_run box17503_8_gram93_left_eq box17503_8_gram93_right_eq box17503_8_gram94_checked box17503_8_gram95_checked

private def box17503_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram92_right.bind (run row17503Orientation.signs 4 0xa04140314381a081))).map Grid.toRows)
private def box17503_8_gram96_run0 : Option (Grid 11) := box17503_8_gram96_run0Rows.map Grid.ofRows
private theorem box17503_8_gram96_run0_eq : (box17503_8_gram92_right.bind (run row17503Orientation.signs 4 0xa04140314381a081)) = box17503_8_gram96_run0 := by decide +kernel

private theorem box17503_8_gram96_run : box17503_8_gram92_right.bind (run row17503Orientation.signs 4 0xa04140314381a081) = box17503_8_gram96_run0 :=
  box17503_8_gram96_run0_eq

private def box17503_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram96_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram96_left : Option (Grid 11) := box17503_8_gram96_leftRows.map Grid.ofRows
private theorem box17503_8_gram96_left_eq : splitChild? row17503Orientation.signs box17503_8_gram96_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram96_left := by decide +kernel

private def box17503_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram96_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram96_right : Option (Grid 11) := box17503_8_gram96_rightRows.map Grid.ofRows
private theorem box17503_8_gram96_right_eq : splitChild? row17503Orientation.signs box17503_8_gram96_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram96_right := by decide +kernel

private def box17503_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram96_left.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a843819041512050a8918484a140a1a081))).map Grid.toRows)
private def box17503_8_gram97_run0 : Option (Grid 11) := box17503_8_gram97_run0Rows.map Grid.ofRows
private theorem box17503_8_gram97_run0_eq : (box17503_8_gram96_left.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a843819041512050a8918484a140a1a081)) = box17503_8_gram97_run0 := by decide +kernel

private def box17503_8_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram97_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a8))).map Grid.toRows)
private def box17503_8_gram97_run8 : Option (Grid 11) := box17503_8_gram97_run8Rows.map Grid.ofRows
private theorem box17503_8_gram97_run8_eq : (box17503_8_gram97_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a8)) = box17503_8_gram97_run8 := by decide +kernel

private def box17503_8_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram97_run8.bind (run row17503Orientation.signs 7 0x8051512021a9927697a1a2517251))).map Grid.toRows)
private def box17503_8_gram97_run16 : Option (Grid 11) := box17503_8_gram97_run16Rows.map Grid.ofRows
private theorem box17503_8_gram97_run16_eq : (box17503_8_gram97_run8.bind (run row17503Orientation.signs 7 0x8051512021a9927697a1a2517251)) = box17503_8_gram97_run16 := by decide +kernel

private theorem box17503_8_gram97_run : box17503_8_gram96_left.bind (run row17503Orientation.signs 23 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a843819041512050a8918484a140a1a081) = box17503_8_gram97_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a843819041512050a8918484a140a1a081 box17503_8_gram97_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a8 box17503_8_gram97_run8_eq (box17503_8_gram97_run16_eq))

def box17503_8_gram97 : Tree 11 := .close 23 0x8051512021a9927697a1a251725121a0a98050a875a1a251a041403151a843819041512050a8918484a140a1a081
private theorem box17503_8_gram97_checked : box17503_8_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram97_run (by decide +kernel)

private def box17503_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram96_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251a041403151a84381512050a8a98484a1))).map Grid.toRows)
private def box17503_8_gram98_run0 : Option (Grid 11) := box17503_8_gram98_run0Rows.map Grid.ofRows
private theorem box17503_8_gram98_run0_eq : (box17503_8_gram96_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251a041403151a84381512050a8a98484a1)) = box17503_8_gram98_run0 := by decide +kernel

private def box17503_8_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram98_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251))).map Grid.toRows)
private def box17503_8_gram98_run8 : Option (Grid 11) := box17503_8_gram98_run8Rows.map Grid.ofRows
private theorem box17503_8_gram98_run8_eq : (box17503_8_gram98_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251)) = box17503_8_gram98_run8 := by decide +kernel

private def box17503_8_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram98_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a1))).map Grid.toRows)
private def box17503_8_gram98_run16 : Option (Grid 11) := box17503_8_gram98_run16Rows.map Grid.ofRows
private theorem box17503_8_gram98_run16_eq : (box17503_8_gram98_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a1)) = box17503_8_gram98_run16 := by decide +kernel

private def box17503_8_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram98_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a0))).map Grid.toRows)
private def box17503_8_gram98_run24 : Option (Grid 11) := box17503_8_gram98_run24Rows.map Grid.ofRows
private theorem box17503_8_gram98_run24_eq : (box17503_8_gram98_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a0)) = box17503_8_gram98_run24 := by decide +kernel

private def box17503_8_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram98_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0))).map Grid.toRows)
private def box17503_8_gram98_run32 : Option (Grid 11) := box17503_8_gram98_run32Rows.map Grid.ofRows
private theorem box17503_8_gram98_run32_eq : (box17503_8_gram98_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0)) = box17503_8_gram98_run32 := by decide +kernel

private theorem box17503_8_gram98_run : box17503_8_gram96_right.bind (run row17503Orientation.signs 40 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251a041403151a84381512050a8a98484a1) = box17503_8_gram98_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251a041403151a84381512050a8a98484a1 box17503_8_gram98_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251 box17503_8_gram98_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a1 box17503_8_gram98_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a0 box17503_8_gram98_run24_eq (box17503_8_gram98_run32_eq))))

def box17503_8_gram98 : Tree 11 := .close 40 0x976297a192a1a2517251a941a92121a09276a28591a2976292a1a251725182a021a09276a251725121a0518797a487a174a17451a25121a087a575a154a1a251a041403151a84381512050a8a98484a1
private theorem box17503_8_gram98_checked : box17503_8_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram98_run (by decide +kernel)

def box17503_8_gram96 : Tree 11 := .split 4 0xa04140314381a081 8 10 (-134972278045934) box17503_8_gram97 box17503_8_gram98
private theorem box17503_8_gram96_checked : box17503_8_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram92_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram96_run box17503_8_gram96_left_eq box17503_8_gram96_right_eq box17503_8_gram97_checked box17503_8_gram98_checked

def box17503_8_gram92 : Tree 11 := .split 3 0xa08184318031 1 10 (33989491680531) box17503_8_gram93 box17503_8_gram96
private theorem box17503_8_gram92_checked : box17503_8_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram92_run box17503_8_gram92_left_eq box17503_8_gram92_right_eq box17503_8_gram93_checked box17503_8_gram96_checked

def box17503_8_gram90 : Tree 11 := .split 2 0x53a884a1 1 8 (173611780115567) box17503_8_gram91 box17503_8_gram92
private theorem box17503_8_gram90_checked : box17503_8_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram90_run box17503_8_gram90_left_eq box17503_8_gram90_right_eq box17503_8_gram91_checked box17503_8_gram92_checked

private def box17503_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram89_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_8_gram99_run0 : Option (Grid 11) := box17503_8_gram99_run0Rows.map Grid.ofRows
private theorem box17503_8_gram99_run0_eq : (box17503_8_gram89_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_8_gram99_run0 := by decide +kernel

private theorem box17503_8_gram99_run : box17503_8_gram89_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_8_gram99_run0 :=
  box17503_8_gram99_run0_eq

private def box17503_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram99_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram99_left : Option (Grid 11) := box17503_8_gram99_leftRows.map Grid.ofRows
private theorem box17503_8_gram99_left_eq : splitChild? row17503Orientation.signs box17503_8_gram99_run0 0 0 1 8 (173611780115567) false = box17503_8_gram99_left := by decide +kernel

private def box17503_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram99_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram99_right : Option (Grid 11) := box17503_8_gram99_rightRows.map Grid.ofRows
private theorem box17503_8_gram99_right_eq : splitChild? row17503Orientation.signs box17503_8_gram99_run0 0 0 1 8 (173611780115567) true = box17503_8_gram99_right := by decide +kernel

private def box17503_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram99_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a887a391835183a083a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram100_run0 : Option (Grid 11) := box17503_8_gram100_run0Rows.map Grid.ofRows
private theorem box17503_8_gram100_run0_eq : (box17503_8_gram99_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a887a391835183a083a3819381a0818031)) = box17503_8_gram100_run0 := by decide +kernel

private def box17503_8_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram100_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a8))).map Grid.toRows)
private def box17503_8_gram100_run8 : Option (Grid 11) := box17503_8_gram100_run8Rows.map Grid.ofRows
private theorem box17503_8_gram100_run8_eq : (box17503_8_gram100_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a8)) = box17503_8_gram100_run8 := by decide +kernel

private def box17503_8_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram100_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a251))).map Grid.toRows)
private def box17503_8_gram100_run16 : Option (Grid 11) := box17503_8_gram100_run16Rows.map Grid.ofRows
private theorem box17503_8_gram100_run16_eq : (box17503_8_gram100_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a251)) = box17503_8_gram100_run16 := by decide +kernel

private def box17503_8_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram100_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a9805187))).map Grid.toRows)
private def box17503_8_gram100_run24 : Option (Grid 11) := box17503_8_gram100_run24Rows.map Grid.ofRows
private theorem box17503_8_gram100_run24_eq : (box17503_8_gram100_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a9805187)) = box17503_8_gram100_run24 := by decide +kernel

private def box17503_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram100_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_8_gram100_run32 : Option (Grid 11) := box17503_8_gram100_run32Rows.map Grid.ofRows
private theorem box17503_8_gram100_run32_eq : (box17503_8_gram100_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_8_gram100_run32 := by decide +kernel

private theorem box17503_8_gram100_run : box17503_8_gram99_left.bind (run row17503Orientation.signs 33 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a887a391835183a083a3819381a0818031) = box17503_8_gram100_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a887a391835183a083a3819381a0818031 box17503_8_gram100_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a8 box17503_8_gram100_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a251 box17503_8_gram100_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a2514251a92121a0a9805187 box17503_8_gram100_run24_eq (box17503_8_gram100_run32_eq))))

def box17503_8_gram100 : Tree 11 := .close 33 0xa94292a142a1a2514251a92121a0a980518742969276728575a154a182a19781a2515187a08787a175a1a08175a871a870a887a391835183a083a3819381a0818031
private theorem box17503_8_gram100_checked : box17503_8_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram100_run (by decide +kernel)

private def box17503_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram99_right.bind (run row17503Orientation.signs 8 0x75a15183a041403175a853a887a3a381438184318031))).map Grid.toRows)
private def box17503_8_gram101_run0 : Option (Grid 11) := box17503_8_gram101_run0Rows.map Grid.ofRows
private theorem box17503_8_gram101_run0_eq : (box17503_8_gram99_right.bind (run row17503Orientation.signs 8 0x75a15183a041403175a853a887a3a381438184318031)) = box17503_8_gram101_run0 := by decide +kernel

private def box17503_8_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram101_run0.bind (run row17503Orientation.signs 3 0x75a15183a041))).map Grid.toRows)
private def box17503_8_gram101_run8 : Option (Grid 11) := box17503_8_gram101_run8Rows.map Grid.ofRows
private theorem box17503_8_gram101_run8_eq : (box17503_8_gram101_run0.bind (run row17503Orientation.signs 3 0x75a15183a041)) = box17503_8_gram101_run8 := by decide +kernel

private theorem box17503_8_gram101_run : box17503_8_gram99_right.bind (run row17503Orientation.signs 11 0x75a15183a041403175a853a887a3a381438184318031) = box17503_8_gram101_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x75a15183a041403175a853a887a3a381438184318031 box17503_8_gram101_run0_eq (box17503_8_gram101_run8_eq)

private def box17503_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram101_run8 0 0 1 10 (33989491680531) false).map Grid.toRows)
private def box17503_8_gram101_left : Option (Grid 11) := box17503_8_gram101_leftRows.map Grid.ofRows
private theorem box17503_8_gram101_left_eq : splitChild? row17503Orientation.signs box17503_8_gram101_run8 0 0 1 10 (33989491680531) false = box17503_8_gram101_left := by decide +kernel

private def box17503_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram101_run8 0 0 1 10 (33989491680531) true).map Grid.toRows)
private def box17503_8_gram101_right : Option (Grid 11) := box17503_8_gram101_rightRows.map Grid.ofRows
private theorem box17503_8_gram101_right_eq : splitChild? row17503Orientation.signs box17503_8_gram101_run8 0 0 1 10 (33989491680531) true = box17503_8_gram101_right := by decide +kernel

private def box17503_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram101_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481a2515187a0879184708387a175a184a1))).map Grid.toRows)
private def box17503_8_gram102_run0 : Option (Grid 11) := box17503_8_gram102_run0Rows.map Grid.ofRows
private theorem box17503_8_gram102_run0_eq : (box17503_8_gram101_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481a2515187a0879184708387a175a184a1)) = box17503_8_gram102_run0 := by decide +kernel

private def box17503_8_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram102_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481))).map Grid.toRows)
private def box17503_8_gram102_run8 : Option (Grid 11) := box17503_8_gram102_run8Rows.map Grid.ofRows
private theorem box17503_8_gram102_run8_eq : (box17503_8_gram102_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481)) = box17503_8_gram102_run8 := by decide +kernel

private def box17503_8_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram102_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a1a25121a0))).map Grid.toRows)
private def box17503_8_gram102_run16 : Option (Grid 11) := box17503_8_gram102_run16Rows.map Grid.ofRows
private theorem box17503_8_gram102_run16_eq : (box17503_8_gram102_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a172a1a25121a0)) = box17503_8_gram102_run16 := by decide +kernel

private def box17503_8_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram102_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_8_gram102_run24 : Option (Grid 11) := box17503_8_gram102_run24Rows.map Grid.ofRows
private theorem box17503_8_gram102_run24_eq : (box17503_8_gram102_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_8_gram102_run24 := by decide +kernel

private theorem box17503_8_gram102_run : box17503_8_gram101_left.bind (run row17503Orientation.signs 25 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481a2515187a0879184708387a175a184a1) = box17503_8_gram102_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481a2515187a0879184708387a175a184a1 box17503_8_gram102_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481 box17503_8_gram102_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a974976292a172a1a25121a0 box17503_8_gram102_run16_eq (box17503_8_gram102_run24_eq)))

def box17503_8_gram102 : Tree 11 := .close 25 0xa21021a99276a974976292a172a1a25121a051879276a97475a174a172a197817481a2515187a0879184708387a175a184a1
private theorem box17503_8_gram102_checked : box17503_8_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram102_run (by decide +kernel)

private def box17503_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram101_right.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a187a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram103_run0 : Option (Grid 11) := box17503_8_gram103_run0Rows.map Grid.ofRows
private theorem box17503_8_gram103_run0_eq : (box17503_8_gram101_right.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a187a384a1a381a081)) = box17503_8_gram103_run0 := by decide +kernel

private def box17503_8_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram103_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a8))).map Grid.toRows)
private def box17503_8_gram103_run8 : Option (Grid 11) := box17503_8_gram103_run8Rows.map Grid.ofRows
private theorem box17503_8_gram103_run8_eq : (box17503_8_gram103_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a8)) = box17503_8_gram103_run8 := by decide +kernel

private def box17503_8_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram103_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a2517251))).map Grid.toRows)
private def box17503_8_gram103_run16 : Option (Grid 11) := box17503_8_gram103_run16Rows.map Grid.ofRows
private theorem box17503_8_gram103_run16_eq : (box17503_8_gram103_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a2517251)) = box17503_8_gram103_run16 := by decide +kernel

private def box17503_8_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram103_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251))).map Grid.toRows)
private def box17503_8_gram103_run24 : Option (Grid 11) := box17503_8_gram103_run24Rows.map Grid.ofRows
private theorem box17503_8_gram103_run24_eq : (box17503_8_gram103_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251)) = box17503_8_gram103_run24 := by decide +kernel

private def box17503_8_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram103_run24.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_8_gram103_run32 : Option (Grid 11) := box17503_8_gram103_run32Rows.map Grid.ofRows
private theorem box17503_8_gram103_run32_eq : (box17503_8_gram103_run24.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_8_gram103_run32 := by decide +kernel

private theorem box17503_8_gram103_run : box17503_8_gram101_right.bind (run row17503Orientation.signs 33 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a187a384a1a381a081) = box17503_8_gram103_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a187a384a1a381a081 box17503_8_gram103_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a8 box17503_8_gram103_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a2517251 box17503_8_gram103_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x91a491a2a251a941a92121a0927691a2a251 box17503_8_gram103_run24_eq (box17503_8_gram103_run32_eq))))

def box17503_8_gram103 : Tree 11 := .close 33 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a187a384a1a381a081
private theorem box17503_8_gram103_checked : box17503_8_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram103_run (by decide +kernel)

def box17503_8_gram101 : Tree 11 := .split 11 0x75a15183a041403175a853a887a3a381438184318031 1 10 (33989491680531) box17503_8_gram102 box17503_8_gram103
private theorem box17503_8_gram101_checked : box17503_8_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram101_run box17503_8_gram101_left_eq box17503_8_gram101_right_eq box17503_8_gram102_checked box17503_8_gram103_checked

def box17503_8_gram99 : Tree 11 := .split 2 0x53a8a381 1 8 (173611780115567) box17503_8_gram100 box17503_8_gram101
private theorem box17503_8_gram99_checked : box17503_8_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram99_run box17503_8_gram99_left_eq box17503_8_gram99_right_eq box17503_8_gram100_checked box17503_8_gram101_checked

def box17503_8_gram89 : Tree 11 := .split 0 0x0 8 10 (-122349429750259) box17503_8_gram90 box17503_8_gram99
private theorem box17503_8_gram89_checked : box17503_8_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram89_run box17503_8_gram89_left_eq box17503_8_gram89_right_eq box17503_8_gram90_checked box17503_8_gram99_checked

def box17503_8_gram83 : Tree 11 := .split 0 0x0 1 10 (21366643384856) box17503_8_gram84 box17503_8_gram89
private theorem box17503_8_gram83_checked : box17503_8_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram83_run box17503_8_gram83_left_eq box17503_8_gram83_right_eq box17503_8_gram84_checked box17503_8_gram89_checked

def box17503_8_gram77 : Tree 11 := .split 0 0x0 1 8 (149137040706825) box17503_8_gram78 box17503_8_gram83
theorem box17503_8_gram77_checked : box17503_8_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram77_run box17503_8_gram77_left_eq box17503_8_gram77_right_eq box17503_8_gram78_checked box17503_8_gram83_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
