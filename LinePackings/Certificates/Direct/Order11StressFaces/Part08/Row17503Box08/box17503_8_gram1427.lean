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
private def box17503_8_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1383_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram1427_run0 : Option (Grid 11) := box17503_8_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1427_run0_eq : (box17503_8_gram1383_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram1427_run0 := by decide +kernel

private theorem box17503_8_gram1427_run : box17503_8_gram1383_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram1427_run0 :=
  box17503_8_gram1427_run0_eq

private def box17503_8_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1427_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram1427_left : Option (Grid 11) := box17503_8_gram1427_leftRows.map Grid.ofRows
private theorem box17503_8_gram1427_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1427_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram1427_left := by decide +kernel

private def box17503_8_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1427_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram1427_right : Option (Grid 11) := box17503_8_gram1427_rightRows.map Grid.ofRows
private theorem box17503_8_gram1427_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1427_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram1427_right := by decide +kernel

private def box17503_8_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1427_left.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941a31053a891a891a4a18387a1a981a081))).map Grid.toRows)
private def box17503_8_gram1428_run0 : Option (Grid 11) := box17503_8_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1428_run0_eq : (box17503_8_gram1427_left.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941a31053a891a891a4a18387a1a981a081)) = box17503_8_gram1428_run0 := by decide +kernel

private def box17503_8_gram1428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1428_run0.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941))).map Grid.toRows)
private def box17503_8_gram1428_run8 : Option (Grid 11) := box17503_8_gram1428_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1428_run8_eq : (box17503_8_gram1428_run0.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941)) = box17503_8_gram1428_run8 := by decide +kernel

private def box17503_8_gram1428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1428_run8.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a8))).map Grid.toRows)
private def box17503_8_gram1428_run16 : Option (Grid 11) := box17503_8_gram1428_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1428_run16_eq : (box17503_8_gram1428_run8.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a8)) = box17503_8_gram1428_run16 := by decide +kernel

private def box17503_8_gram1428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1428_run16.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a1))).map Grid.toRows)
private def box17503_8_gram1428_run24 : Option (Grid 11) := box17503_8_gram1428_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1428_run24_eq : (box17503_8_gram1428_run16.bind (run row17503Orientation.signs 8 0x95a853a8a941a03186a7a69791a451a4a18384a1)) = box17503_8_gram1428_run24 := by decide +kernel

private def box17503_8_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1428_run24.bind (run row17503Orientation.signs 2 0x95a853a8))).map Grid.toRows)
private def box17503_8_gram1428_run32 : Option (Grid 11) := box17503_8_gram1428_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1428_run32_eq : (box17503_8_gram1428_run24.bind (run row17503Orientation.signs 2 0x95a853a8)) = box17503_8_gram1428_run32 := by decide +kernel

private theorem box17503_8_gram1428_run : box17503_8_gram1427_left.bind (run row17503Orientation.signs 34 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941a31053a891a891a4a18387a1a981a081) = box17503_8_gram1428_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941a31053a891a891a4a18387a1a981a081 box17503_8_gram1428_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941 box17503_8_gram1428_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a8 box17503_8_gram1428_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x95a853a8a941a03186a7a69791a451a4a18384a1 box17503_8_gram1428_run24_eq (box17503_8_gram1428_run32_eq))))

private def box17503_8_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1428_run32 0 0 1 8 (171347110695864) false).map Grid.toRows)
private def box17503_8_gram1428_left : Option (Grid 11) := box17503_8_gram1428_leftRows.map Grid.ofRows
private theorem box17503_8_gram1428_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1428_run32 0 0 1 8 (171347110695864) false = box17503_8_gram1428_left := by decide +kernel

private def box17503_8_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1428_run32 0 0 1 8 (171347110695864) true).map Grid.toRows)
private def box17503_8_gram1428_right : Option (Grid 11) := box17503_8_gram1428_rightRows.map Grid.ofRows
private theorem box17503_8_gram1428_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1428_run32 0 0 1 8 (171347110695864) true = box17503_8_gram1428_right := by decide +kernel

private def box17503_8_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1428_left.bind (run row17503Orientation.signs 8 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a18491a39143919381a081803150316480))).map Grid.toRows)
private def box17503_8_gram1429_run0 : Option (Grid 11) := box17503_8_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1429_run0_eq : (box17503_8_gram1428_left.bind (run row17503Orientation.signs 8 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a18491a39143919381a081803150316480)) = box17503_8_gram1429_run0 := by decide +kernel

private def box17503_8_gram1429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1429_run0.bind (run row17503Orientation.signs 8 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a1))).map Grid.toRows)
private def box17503_8_gram1429_run8 : Option (Grid 11) := box17503_8_gram1429_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1429_run8_eq : (box17503_8_gram1429_run0.bind (run row17503Orientation.signs 8 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a1)) = box17503_8_gram1429_run8 := by decide +kernel

private def box17503_8_gram1429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1429_run8.bind (run row17503Orientation.signs 8 0x931091a4906260529271a9419031215097a850a865985198))).map Grid.toRows)
private def box17503_8_gram1429_run16 : Option (Grid 11) := box17503_8_gram1429_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1429_run16_eq : (box17503_8_gram1429_run8.bind (run row17503Orientation.signs 8 0x931091a4906260529271a9419031215097a850a865985198)) = box17503_8_gram1429_run16 := by decide +kernel

private def box17503_8_gram1429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1429_run16.bind (run row17503Orientation.signs 4 0x931091a490626052))).map Grid.toRows)
private def box17503_8_gram1429_run24 : Option (Grid 11) := box17503_8_gram1429_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1429_run24_eq : (box17503_8_gram1429_run16.bind (run row17503Orientation.signs 4 0x931091a490626052)) = box17503_8_gram1429_run24 := by decide +kernel

private theorem box17503_8_gram1429_run : box17503_8_gram1428_left.bind (run row17503Orientation.signs 28 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a18491a39143919381a081803150316480) = box17503_8_gram1429_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a18491a39143919381a081803150316480 box17503_8_gram1429_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a1 box17503_8_gram1429_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x931091a4906260529271a9419031215097a850a865985198 box17503_8_gram1429_run16_eq (box17503_8_gram1429_run24_eq)))

def box17503_8_gram1429 : Tree 11 := .close 28 0x931091a4906260529271a9419031215097a850a86598519886a751a4608454a3a183718387a184a18491a39143919381a081803150316480
private theorem box17503_8_gram1429_checked : box17503_8_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1428_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1429_run (by decide +kernel)

private def box17503_8_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1428_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_8_gram1430_run0 : Option (Grid 11) := box17503_8_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1430_run0_eq : (box17503_8_gram1428_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_8_gram1430_run0 := by decide +kernel

private theorem box17503_8_gram1430_run : box17503_8_gram1428_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_8_gram1430_run0 :=
  box17503_8_gram1430_run0_eq

def box17503_8_gram1430 : Tree 11 := .close 1 0xa081
private theorem box17503_8_gram1430_checked : box17503_8_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1428_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1430_run (by decide +kernel)

def box17503_8_gram1428 : Tree 11 := .split 34 0x95a853a8a941a03186a7a69791a451a4a18384a140a1a391a941a031803181a997a893a891a4a941519891a495a3a1839381a941a31053a891a891a4a18387a1a981a081 1 8 (171347110695864) box17503_8_gram1429 box17503_8_gram1430
private theorem box17503_8_gram1428_checked : box17503_8_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1427_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1428_run box17503_8_gram1428_left_eq box17503_8_gram1428_right_eq box17503_8_gram1429_checked box17503_8_gram1430_checked

private def box17503_8_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1427_right.bind (run row17503Orientation.signs 3 0x91a4a94191a8))).map Grid.toRows)
private def box17503_8_gram1431_run0 : Option (Grid 11) := box17503_8_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1431_run0_eq : (box17503_8_gram1427_right.bind (run row17503Orientation.signs 3 0x91a4a94191a8)) = box17503_8_gram1431_run0 := by decide +kernel

private theorem box17503_8_gram1431_run : box17503_8_gram1427_right.bind (run row17503Orientation.signs 3 0x91a4a94191a8) = box17503_8_gram1431_run0 :=
  box17503_8_gram1431_run0_eq

private def box17503_8_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1431_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1431_left : Option (Grid 11) := box17503_8_gram1431_leftRows.map Grid.ofRows
private theorem box17503_8_gram1431_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1431_run0 0 0 1 8 (173611780115567) false = box17503_8_gram1431_left := by decide +kernel

private def box17503_8_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1431_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1431_right : Option (Grid 11) := box17503_8_gram1431_rightRows.map Grid.ofRows
private theorem box17503_8_gram1431_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1431_run0 0 0 1 8 (173611780115567) true = box17503_8_gram1431_right := by decide +kernel

private def box17503_8_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1431_left.bind (run row17503Orientation.signs 8 0x718351a487a3a3715198718387a1a0818031))).map Grid.toRows)
private def box17503_8_gram1432_run0 : Option (Grid 11) := box17503_8_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1432_run0_eq : (box17503_8_gram1431_left.bind (run row17503Orientation.signs 8 0x718351a487a3a3715198718387a1a0818031)) = box17503_8_gram1432_run0 := by decide +kernel

private def box17503_8_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1432_run0.bind (run row17503Orientation.signs 1 0x7183))).map Grid.toRows)
private def box17503_8_gram1432_run8 : Option (Grid 11) := box17503_8_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1432_run8_eq : (box17503_8_gram1432_run0.bind (run row17503Orientation.signs 1 0x7183)) = box17503_8_gram1432_run8 := by decide +kernel

private theorem box17503_8_gram1432_run : box17503_8_gram1431_left.bind (run row17503Orientation.signs 9 0x718351a487a3a3715198718387a1a0818031) = box17503_8_gram1432_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x718351a487a3a3715198718387a1a0818031 box17503_8_gram1432_run0_eq (box17503_8_gram1432_run8_eq)

private def box17503_8_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1432_run8 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1432_left : Option (Grid 11) := box17503_8_gram1432_leftRows.map Grid.ofRows
private theorem box17503_8_gram1432_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1432_run8 0 0 1 10 (185463671228634) false = box17503_8_gram1432_left := by decide +kernel

private def box17503_8_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1432_run8 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1432_right : Option (Grid 11) := box17503_8_gram1432_rightRows.map Grid.ofRows
private theorem box17503_8_gram1432_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1432_run8 0 0 1 10 (185463671228634) true = box17503_8_gram1432_right := by decide +kernel

private def box17503_8_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1432_left.bind (run row17503Orientation.signs 8 0x9543438184a591a454a150a193a853a851a484a154a1a371a941a031))).map Grid.toRows)
private def box17503_8_gram1433_run0 : Option (Grid 11) := box17503_8_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1433_run0_eq : (box17503_8_gram1432_left.bind (run row17503Orientation.signs 8 0x9543438184a591a454a150a193a853a851a484a154a1a371a941a031)) = box17503_8_gram1433_run0 := by decide +kernel

private def box17503_8_gram1433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1433_run0.bind (run row17503Orientation.signs 6 0x9543438184a591a454a150a1))).map Grid.toRows)
private def box17503_8_gram1433_run8 : Option (Grid 11) := box17503_8_gram1433_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1433_run8_eq : (box17503_8_gram1433_run0.bind (run row17503Orientation.signs 6 0x9543438184a591a454a150a1)) = box17503_8_gram1433_run8 := by decide +kernel

private theorem box17503_8_gram1433_run : box17503_8_gram1432_left.bind (run row17503Orientation.signs 14 0x9543438184a591a454a150a193a853a851a484a154a1a371a941a031) = box17503_8_gram1433_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9543438184a591a454a150a193a853a851a484a154a1a371a941a031 box17503_8_gram1433_run0_eq (box17503_8_gram1433_run8_eq)

private def box17503_8_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1433_run8 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1433_left : Option (Grid 11) := box17503_8_gram1433_leftRows.map Grid.ofRows
private theorem box17503_8_gram1433_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1433_run8 0 0 8 10 (-59235188271883) false = box17503_8_gram1433_left := by decide +kernel

private def box17503_8_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1433_run8 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1433_right : Option (Grid 11) := box17503_8_gram1433_rightRows.map Grid.ofRows
private theorem box17503_8_gram1433_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1433_run8 0 0 8 10 (-59235188271883) true = box17503_8_gram1433_right := by decide +kernel

private def box17503_8_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1433_left.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a31091a851a850a891a4718387a1a981a081))).map Grid.toRows)
private def box17503_8_gram1434_run0 : Option (Grid 11) := box17503_8_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run0_eq : (box17503_8_gram1433_left.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a31091a851a850a891a4718387a1a981a081)) = box17503_8_gram1434_run0 := by decide +kernel

private def box17503_8_gram1434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a310))).map Grid.toRows)
private def box17503_8_gram1434_run8 : Option (Grid 11) := box17503_8_gram1434_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run8_eq : (box17503_8_gram1434_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a310)) = box17503_8_gram1434_run8 := by decide +kernel

private def box17503_8_gram1434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a8))).map Grid.toRows)
private def box17503_8_gram1434_run16 : Option (Grid 11) := box17503_8_gram1434_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run16_eq : (box17503_8_gram1434_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a8)) = box17503_8_gram1434_run16 := by decide +kernel

private def box17503_8_gram1434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a1))).map Grid.toRows)
private def box17503_8_gram1434_run24 : Option (Grid 11) := box17503_8_gram1434_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run24_eq : (box17503_8_gram1434_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a1)) = box17503_8_gram1434_run24 := by decide +kernel

private def box17503_8_gram1434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run24.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a94121303210))).map Grid.toRows)
private def box17503_8_gram1434_run32 : Option (Grid 11) := box17503_8_gram1434_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run32_eq : (box17503_8_gram1434_run24.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a94121303210)) = box17503_8_gram1434_run32 := by decide +kernel

private def box17503_8_gram1434_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run32.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a285))).map Grid.toRows)
private def box17503_8_gram1434_run40 : Option (Grid 11) := box17503_8_gram1434_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run40_eq : (box17503_8_gram1434_run32.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a285)) = box17503_8_gram1434_run40 := by decide +kernel

private def box17503_8_gram1434_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run40.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a321))).map Grid.toRows)
private def box17503_8_gram1434_run48 : Option (Grid 11) := box17503_8_gram1434_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run48_eq : (box17503_8_gram1434_run40.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a482a3a293a251a941a321)) = box17503_8_gram1434_run48 := by decide +kernel

private def box17503_8_gram1434_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1434_run48.bind (run row17503Orientation.signs 4 0x321032a993a82198))).map Grid.toRows)
private def box17503_8_gram1434_run56 : Option (Grid 11) := box17503_8_gram1434_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1434_run56_eq : (box17503_8_gram1434_run48.bind (run row17503Orientation.signs 4 0x321032a993a82198)) = box17503_8_gram1434_run56 := by decide +kernel

private theorem box17503_8_gram1434_run : box17503_8_gram1433_left.bind (run row17503Orientation.signs 60 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a31091a851a850a891a4718387a1a981a081) = box17503_8_gram1434_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a31091a851a850a891a4718387a1a981a081 box17503_8_gram1434_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a310 box17503_8_gram1434_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a8 box17503_8_gram1434_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a1 box17503_8_gram1434_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a94121303210 box17503_8_gram1434_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a285 box17503_8_gram1434_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a993a8219882a5a28591a482a3a293a251a941a321 box17503_8_gram1434_run48_eq (box17503_8_gram1434_run56_eq)))))))

def box17503_8_gram1434 : Tree 11 := .close 60 0x321032a993a8219882a5a28591a482a3a293a251a941a32191802130321093a832a882a58295a2859052a3719271a2517251a9412130321097a895a88295329591a451a4718354a192717251a9419231903197a895a875a893a853a891a451a487a3a9412150a31091a851a850a891a4718387a1a981a081
private theorem box17503_8_gram1434_checked : box17503_8_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1433_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1434_run (by decide +kernel)

private def box17503_8_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1433_right.bind (run row17503Orientation.signs 7 0x93a884a551a4954354a1a25151a8))).map Grid.toRows)
private def box17503_8_gram1435_run0 : Option (Grid 11) := box17503_8_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1435_run0_eq : (box17503_8_gram1433_right.bind (run row17503Orientation.signs 7 0x93a884a551a4954354a1a25151a8)) = box17503_8_gram1435_run0 := by decide +kernel

private theorem box17503_8_gram1435_run : box17503_8_gram1433_right.bind (run row17503Orientation.signs 7 0x93a884a551a4954354a1a25151a8) = box17503_8_gram1435_run0 :=
  box17503_8_gram1435_run0_eq

private def box17503_8_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1435_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1435_left : Option (Grid 11) := box17503_8_gram1435_leftRows.map Grid.ofRows
private theorem box17503_8_gram1435_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1435_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1435_left := by decide +kernel

private def box17503_8_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1435_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1435_right : Option (Grid 11) := box17503_8_gram1435_rightRows.map Grid.ofRows
private theorem box17503_8_gram1435_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1435_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1435_right := by decide +kernel

private def box17503_8_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1435_left.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a492a37183a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1436_run0 : Option (Grid 11) := box17503_8_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1436_run0_eq : (box17503_8_gram1435_left.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a492a37183a94384a1a3814381a0818031)) = box17503_8_gram1436_run0 := by decide +kernel

private def box17503_8_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1436_run0.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a4))).map Grid.toRows)
private def box17503_8_gram1436_run8 : Option (Grid 11) := box17503_8_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1436_run8_eq : (box17503_8_gram1436_run0.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a4)) = box17503_8_gram1436_run8 := by decide +kernel

private def box17503_8_gram1436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1436_run8.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a02150))).map Grid.toRows)
private def box17503_8_gram1436_run16 : Option (Grid 11) := box17503_8_gram1436_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1436_run16_eq : (box17503_8_gram1436_run8.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a02150)) = box17503_8_gram1436_run16 := by decide +kernel

private def box17503_8_gram1436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1436_run16.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052))).map Grid.toRows)
private def box17503_8_gram1436_run24 : Option (Grid 11) := box17503_8_gram1436_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1436_run24_eq : (box17503_8_gram1436_run16.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052)) = box17503_8_gram1436_run24 := by decide +kernel

private def box17503_8_gram1436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1436_run24.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a2809180213061203210))).map Grid.toRows)
private def box17503_8_gram1436_run32 : Option (Grid 11) := box17503_8_gram1436_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1436_run32_eq : (box17503_8_gram1436_run24.bind (run row17503Orientation.signs 8 0xa932a391a291927172617251a921a2809180213061203210)) = box17503_8_gram1436_run32 := by decide +kernel

private def box17503_8_gram1436_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1436_run32.bind (run row17503Orientation.signs 4 0xa932a391a2919271))).map Grid.toRows)
private def box17503_8_gram1436_run40 : Option (Grid 11) := box17503_8_gram1436_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1436_run40_eq : (box17503_8_gram1436_run32.bind (run row17503Orientation.signs 4 0xa932a391a2919271)) = box17503_8_gram1436_run40 := by decide +kernel

private theorem box17503_8_gram1436_run : box17503_8_gram1435_left.bind (run row17503Orientation.signs 44 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a492a37183a94384a1a3814381a0818031) = box17503_8_gram1436_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a492a37183a94384a1a3814381a0818031 box17503_8_gram1436_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a4 box17503_8_gram1436_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a02150 box17503_8_gram1436_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052 box17503_8_gram1436_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a391a291927172617251a921a2809180213061203210 box17503_8_gram1436_run32_eq (box17503_8_gram1436_run40_eq)))))

def box17503_8_gram1436 : Tree 11 := .close 44 0xa932a391a291927172617251a921a280918021306120321032a8a098829591a46194a293a9439052605243819271a2517251903182a0215064a997a895a875a893a851a850a891a492a37183a94384a1a3814381a0818031
private theorem box17503_8_gram1436_checked : box17503_8_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1435_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1436_run (by decide +kernel)

private def box17503_8_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1435_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a484a354a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1437_run0 : Option (Grid 11) := box17503_8_gram1437_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1437_run0_eq : (box17503_8_gram1435_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a484a354a3a94384a1a3814381a0818031)) = box17503_8_gram1437_run0 := by decide +kernel

private def box17503_8_gram1437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1437_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a4))).map Grid.toRows)
private def box17503_8_gram1437_run8 : Option (Grid 11) := box17503_8_gram1437_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1437_run8_eq : (box17503_8_gram1437_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a4)) = box17503_8_gram1437_run8 := by decide +kernel

private def box17503_8_gram1437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1437_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a821a591a451a492a3a293a94354a1))).map Grid.toRows)
private def box17503_8_gram1437_run16 : Option (Grid 11) := box17503_8_gram1437_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1437_run16_eq : (box17503_8_gram1437_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a821a591a451a492a3a293a94354a1)) = box17503_8_gram1437_run16 := by decide +kernel

private def box17503_8_gram1437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1437_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_8_gram1437_run24 : Option (Grid 11) := box17503_8_gram1437_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1437_run24_eq : (box17503_8_gram1437_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_8_gram1437_run24 := by decide +kernel

private theorem box17503_8_gram1437_run : box17503_8_gram1435_right.bind (run row17503Orientation.signs 27 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a484a354a3a94384a1a3814381a0818031) = box17503_8_gram1437_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a484a354a3a94384a1a3814381a0818031 box17503_8_gram1437_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a4 box17503_8_gram1437_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a821a591a451a492a3a293a94354a1 box17503_8_gram1437_run16_eq (box17503_8_gram1437_run24_eq)))

def box17503_8_gram1437 : Tree 11 := .close 27 0x321032a921a993a821a591a451a492a3a293a94354a14381a251215093a891a851a850a851a484a354a3a94384a1a3814381a0818031
private theorem box17503_8_gram1437_checked : box17503_8_gram1437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1435_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1437_run (by decide +kernel)

def box17503_8_gram1435 : Tree 11 := .split 7 0x93a884a551a4954354a1a25151a8 1 8 (161374410411196) box17503_8_gram1436 box17503_8_gram1437
private theorem box17503_8_gram1435_checked : box17503_8_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1433_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1435_run box17503_8_gram1435_left_eq box17503_8_gram1435_right_eq box17503_8_gram1436_checked box17503_8_gram1437_checked

def box17503_8_gram1433 : Tree 11 := .split 14 0x9543438184a591a454a150a193a853a851a484a154a1a371a941a031 8 10 (-59235188271883) box17503_8_gram1434 box17503_8_gram1435
private theorem box17503_8_gram1433_checked : box17503_8_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1432_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1433_run box17503_8_gram1433_left_eq box17503_8_gram1433_right_eq box17503_8_gram1434_checked box17503_8_gram1435_checked

private def box17503_8_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1432_right.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a387a184a154a140a1a081a371a941a031))).map Grid.toRows)
private def box17503_8_gram1438_run0 : Option (Grid 11) := box17503_8_gram1438_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run0_eq : (box17503_8_gram1432_right.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a387a184a154a140a1a081a371a941a031)) = box17503_8_gram1438_run0 := by decide +kernel

private def box17503_8_gram1438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run0.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a3))).map Grid.toRows)
private def box17503_8_gram1438_run8 : Option (Grid 11) := box17503_8_gram1438_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run8_eq : (box17503_8_gram1438_run0.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a3)) = box17503_8_gram1438_run8 := by decide +kernel

private def box17503_8_gram1438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run8.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a310))).map Grid.toRows)
private def box17503_8_gram1438_run16 : Option (Grid 11) := box17503_8_gram1438_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run16_eq : (box17503_8_gram1438_run8.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a310)) = box17503_8_gram1438_run16 := by decide +kernel

private def box17503_8_gram1438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run16.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a3))).map Grid.toRows)
private def box17503_8_gram1438_run24 : Option (Grid 11) := box17503_8_gram1438_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run24_eq : (box17503_8_gram1438_run16.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a3)) = box17503_8_gram1438_run24 := by decide +kernel

private def box17503_8_gram1438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run24.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a85198))).map Grid.toRows)
private def box17503_8_gram1438_run32 : Option (Grid 11) := box17503_8_gram1438_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run32_eq : (box17503_8_gram1438_run24.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a85198)) = box17503_8_gram1438_run32 := by decide +kernel

private def box17503_8_gram1438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run32.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a2517251425190316480))).map Grid.toRows)
private def box17503_8_gram1438_run40 : Option (Grid 11) := box17503_8_gram1438_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run40_eq : (box17503_8_gram1438_run32.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943905243819271a2517251425190316480)) = box17503_8_gram1438_run40 := by decide +kernel

private def box17503_8_gram1438_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run40.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943))).map Grid.toRows)
private def box17503_8_gram1438_run48 : Option (Grid 11) := box17503_8_gram1438_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run48_eq : (box17503_8_gram1438_run40.bind (run row17503Orientation.signs 8 0x5432438184903240429684a354a392a3a943)) = box17503_8_gram1438_run48 := by decide +kernel

private def box17503_8_gram1438_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1438_run48.bind (run row17503Orientation.signs 1 0x5432))).map Grid.toRows)
private def box17503_8_gram1438_run56 : Option (Grid 11) := box17503_8_gram1438_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1438_run56_eq : (box17503_8_gram1438_run48.bind (run row17503Orientation.signs 1 0x5432)) = box17503_8_gram1438_run56 := by decide +kernel

private theorem box17503_8_gram1438_run : box17503_8_gram1432_right.bind (run row17503Orientation.signs 57 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a387a184a154a140a1a081a371a941a031) = box17503_8_gram1438_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a387a184a154a140a1a081a371a941a031 box17503_8_gram1438_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a3 box17503_8_gram1438_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a310 box17503_8_gram1438_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a3 box17503_8_gram1438_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a85198 box17503_8_gram1438_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x5432438184903240429684a354a392a3a943905243819271a2517251425190316480 box17503_8_gram1438_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x5432438184903240429684a354a392a3a943 box17503_8_gram1438_run48_eq (box17503_8_gram1438_run56_eq)))))))

def box17503_8_gram1438 : Tree 11 := .close 57 0x5432438184903240429684a354a392a3a943905243819271a25172514251903164802150321097a895a875a893a853a8519886a791a451a4608487a395a384a354a37183a94360529381438121508410a31053a891a850a886a791a451a450a487a387a184a154a140a1a081a371a941a031
private theorem box17503_8_gram1438_checked : box17503_8_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1432_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1438_run (by decide +kernel)

def box17503_8_gram1432 : Tree 11 := .split 9 0x718351a487a3a3715198718387a1a0818031 1 10 (185463671228634) box17503_8_gram1433 box17503_8_gram1438
private theorem box17503_8_gram1432_checked : box17503_8_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1431_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1432_run box17503_8_gram1432_left_eq box17503_8_gram1432_right_eq box17503_8_gram1433_checked box17503_8_gram1438_checked

private def box17503_8_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1431_right.bind (run row17503Orientation.signs 8 0xa58151a454a354a143919381a31053a891a851a8a381a081))).map Grid.toRows)
private def box17503_8_gram1439_run0 : Option (Grid 11) := box17503_8_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1439_run0_eq : (box17503_8_gram1431_right.bind (run row17503Orientation.signs 8 0xa58151a454a354a143919381a31053a891a851a8a381a081)) = box17503_8_gram1439_run0 := by decide +kernel

private def box17503_8_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1439_run0.bind (run row17503Orientation.signs 4 0xa58151a454a354a1))).map Grid.toRows)
private def box17503_8_gram1439_run8 : Option (Grid 11) := box17503_8_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1439_run8_eq : (box17503_8_gram1439_run0.bind (run row17503Orientation.signs 4 0xa58151a454a354a1)) = box17503_8_gram1439_run8 := by decide +kernel

private theorem box17503_8_gram1439_run : box17503_8_gram1431_right.bind (run row17503Orientation.signs 12 0xa58151a454a354a143919381a31053a891a851a8a381a081) = box17503_8_gram1439_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa58151a454a354a143919381a31053a891a851a8a381a081 box17503_8_gram1439_run0_eq (box17503_8_gram1439_run8_eq)

def box17503_8_gram1439 : Tree 11 := .close 12 0xa58151a454a354a143919381a31053a891a851a8a381a081
private theorem box17503_8_gram1439_checked : box17503_8_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1431_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1439_run (by decide +kernel)

def box17503_8_gram1431 : Tree 11 := .split 3 0x91a4a94191a8 1 8 (173611780115567) box17503_8_gram1432 box17503_8_gram1439
private theorem box17503_8_gram1431_checked : box17503_8_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1427_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1431_run box17503_8_gram1431_left_eq box17503_8_gram1431_right_eq box17503_8_gram1432_checked box17503_8_gram1439_checked

def box17503_8_gram1427 : Tree 11 := .split 1 0xa371 8 10 (-71858036567558) box17503_8_gram1428 box17503_8_gram1431
theorem box17503_8_gram1427_checked : box17503_8_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1383_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1427_run box17503_8_gram1427_left_eq box17503_8_gram1427_right_eq box17503_8_gram1428_checked box17503_8_gram1431_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
