module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram963_right.bind (run row17503Orientation.signs 4 0x91a4a94191a8a371))).map Grid.toRows)
private def box17503_3_gram999_run0 : Option (Grid 11) := box17503_3_gram999_run0Rows.map Grid.ofRows
private theorem box17503_3_gram999_run0_eq : (box17503_3_gram963_right.bind (run row17503Orientation.signs 4 0x91a4a94191a8a371)) = box17503_3_gram999_run0 := by decide +kernel

private theorem box17503_3_gram999_run : box17503_3_gram963_right.bind (run row17503Orientation.signs 4 0x91a4a94191a8a371) = box17503_3_gram999_run0 :=
  box17503_3_gram999_run0_eq

private def box17503_3_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram999_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram999_left : Option (Grid 11) := box17503_3_gram999_leftRows.map Grid.ofRows
private theorem box17503_3_gram999_left_eq : splitChild? row17503Orientation.signs box17503_3_gram999_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram999_left := by decide +kernel

private def box17503_3_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram999_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram999_right : Option (Grid 11) := box17503_3_gram999_rightRows.map Grid.ofRows
private theorem box17503_3_gram999_right_eq : splitChild? row17503Orientation.signs box17503_3_gram999_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram999_right := by decide +kernel

private def box17503_3_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram999_left.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a891a49381a941a31091a891a4a981a081))).map Grid.toRows)
private def box17503_3_gram1000_run0 : Option (Grid 11) := box17503_3_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1000_run0_eq : (box17503_3_gram999_left.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a891a49381a941a31091a891a4a981a081)) = box17503_3_gram1000_run0 := by decide +kernel

private def box17503_3_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1000_run0.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a8))).map Grid.toRows)
private def box17503_3_gram1000_run8 : Option (Grid 11) := box17503_3_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1000_run8_eq : (box17503_3_gram1000_run0.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a8)) = box17503_3_gram1000_run8 := by decide +kernel

private def box17503_3_gram1000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1000_run8.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a941))).map Grid.toRows)
private def box17503_3_gram1000_run16 : Option (Grid 11) := box17503_3_gram1000_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1000_run16_eq : (box17503_3_gram1000_run8.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a941)) = box17503_3_gram1000_run16 := by decide +kernel

private def box17503_3_gram1000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1000_run16.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293))).map Grid.toRows)
private def box17503_3_gram1000_run24 : Option (Grid 11) := box17503_3_gram1000_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1000_run24_eq : (box17503_3_gram1000_run16.bind (run row17503Orientation.signs 8 0xa291a251a9419231213032a8a198519882a591a451a454a3a293)) = box17503_3_gram1000_run24 := by decide +kernel

private def box17503_3_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1000_run24.bind (run row17503Orientation.signs 5 0xa291a251a94192312130))).map Grid.toRows)
private def box17503_3_gram1000_run32 : Option (Grid 11) := box17503_3_gram1000_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1000_run32_eq : (box17503_3_gram1000_run24.bind (run row17503Orientation.signs 5 0xa291a251a94192312130)) = box17503_3_gram1000_run32 := by decide +kernel

private theorem box17503_3_gram1000_run : box17503_3_gram999_left.bind (run row17503Orientation.signs 37 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a891a49381a941a31091a891a4a981a081) = box17503_3_gram1000_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a891a49381a941a31091a891a4a981a081 box17503_3_gram1000_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a8 box17503_3_gram1000_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a941 box17503_3_gram1000_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a251a9419231213032a8a198519882a591a451a454a3a293 box17503_3_gram1000_run24_eq (box17503_3_gram1000_run32_eq))))

def box17503_3_gram1000 : Tree 11 := .close 37 0xa291a251a9419231213032a8a198519882a591a451a454a3a293a39143919381a94181a991a4a194a94191a8a98595a891a495a3a94193a853a891a49381a941a31091a891a4a981a081
private theorem box17503_3_gram1000_checked : box17503_3_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram999_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1000_run (by decide +kernel)

private def box17503_3_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram999_right.bind (run row17503Orientation.signs 7 0x91a451a4a94191a4a94153a891a8))).map Grid.toRows)
private def box17503_3_gram1001_run0 : Option (Grid 11) := box17503_3_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1001_run0_eq : (box17503_3_gram999_right.bind (run row17503Orientation.signs 7 0x91a451a4a94191a4a94153a891a8)) = box17503_3_gram1001_run0 := by decide +kernel

private theorem box17503_3_gram1001_run : box17503_3_gram999_right.bind (run row17503Orientation.signs 7 0x91a451a4a94191a4a94153a891a8) = box17503_3_gram1001_run0 :=
  box17503_3_gram1001_run0_eq

private def box17503_3_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1001_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram1001_left : Option (Grid 11) := box17503_3_gram1001_leftRows.map Grid.ofRows
private theorem box17503_3_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1001_run0 0 0 1 8 (171043600849265) false = box17503_3_gram1001_left := by decide +kernel

private def box17503_3_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1001_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram1001_right : Option (Grid 11) := box17503_3_gram1001_rightRows.map Grid.ofRows
private theorem box17503_3_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1001_run0 0 0 1 8 (171043600849265) true = box17503_3_gram1001_right := by decide +kernel

private def box17503_3_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1001_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a1519893818031))).map Grid.toRows)
private def box17503_3_gram1002_run0 : Option (Grid 11) := box17503_3_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1002_run0_eq : (box17503_3_gram1001_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a1519893818031)) = box17503_3_gram1002_run0 := by decide +kernel

private def box17503_3_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1002_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_3_gram1002_run8 : Option (Grid 11) := box17503_3_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1002_run8_eq : (box17503_3_gram1002_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_3_gram1002_run8 := by decide +kernel

private theorem box17503_3_gram1002_run : box17503_3_gram1001_left.bind (run row17503Orientation.signs 9 0x51a454a151a454a151a454a1519893818031) = box17503_3_gram1002_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a151a454a1519893818031 box17503_3_gram1002_run0_eq (box17503_3_gram1002_run8_eq)

private def box17503_3_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1002_run8 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1002_left : Option (Grid 11) := box17503_3_gram1002_leftRows.map Grid.ofRows
private theorem box17503_3_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1002_run8 0 0 1 10 (183073406781041) false = box17503_3_gram1002_left := by decide +kernel

private def box17503_3_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1002_run8 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1002_right : Option (Grid 11) := box17503_3_gram1002_rightRows.map Grid.ofRows
private theorem box17503_3_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1002_run8 0 0 1 10 (183073406781041) true = box17503_3_gram1002_right := by decide +kernel

private def box17503_3_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1002_left.bind (run row17503Orientation.signs 8 0x51a454a1a94151a891a451a484a154a140a1a941a031))).map Grid.toRows)
private def box17503_3_gram1003_run0 : Option (Grid 11) := box17503_3_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1003_run0_eq : (box17503_3_gram1002_left.bind (run row17503Orientation.signs 8 0x51a454a1a94151a891a451a484a154a140a1a941a031)) = box17503_3_gram1003_run0 := by decide +kernel

private def box17503_3_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1003_run0.bind (run row17503Orientation.signs 3 0x51a454a1a941))).map Grid.toRows)
private def box17503_3_gram1003_run8 : Option (Grid 11) := box17503_3_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1003_run8_eq : (box17503_3_gram1003_run0.bind (run row17503Orientation.signs 3 0x51a454a1a941)) = box17503_3_gram1003_run8 := by decide +kernel

private theorem box17503_3_gram1003_run : box17503_3_gram1002_left.bind (run row17503Orientation.signs 11 0x51a454a1a94151a891a451a484a154a140a1a941a031) = box17503_3_gram1003_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a454a1a94151a891a451a484a154a140a1a941a031 box17503_3_gram1003_run0_eq (box17503_3_gram1003_run8_eq)

private def box17503_3_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1003_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram1003_left : Option (Grid 11) := box17503_3_gram1003_leftRows.map Grid.ofRows
private theorem box17503_3_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1003_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram1003_left := by decide +kernel

private def box17503_3_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1003_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram1003_right : Option (Grid 11) := box17503_3_gram1003_rightRows.map Grid.ofRows
private theorem box17503_3_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1003_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram1003_right := by decide +kernel

private def box17503_3_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1003_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a381a081))).map Grid.toRows)
private def box17503_3_gram1004_run0 : Option (Grid 11) := box17503_3_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1004_run0_eq : (box17503_3_gram1003_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a381a081)) = box17503_3_gram1004_run0 := by decide +kernel

private def box17503_3_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1004_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a193814381))).map Grid.toRows)
private def box17503_3_gram1004_run8 : Option (Grid 11) := box17503_3_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1004_run8_eq : (box17503_3_gram1004_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a193814381)) = box17503_3_gram1004_run8 := by decide +kernel

private def box17503_3_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1004_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150321095a893a891a451a4a941))).map Grid.toRows)
private def box17503_3_gram1004_run16 : Option (Grid 11) := box17503_3_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1004_run16_eq : (box17503_3_gram1004_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150321095a893a891a451a4a941)) = box17503_3_gram1004_run16 := by decide +kernel

private def box17503_3_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1004_run16.bind (run row17503Orientation.signs 6 0x931093a891a49052a9419231))).map Grid.toRows)
private def box17503_3_gram1004_run24 : Option (Grid 11) := box17503_3_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1004_run24_eq : (box17503_3_gram1004_run16.bind (run row17503Orientation.signs 6 0x931093a891a49052a9419231)) = box17503_3_gram1004_run24 := by decide +kernel

private theorem box17503_3_gram1004_run : box17503_3_gram1003_left.bind (run row17503Orientation.signs 30 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a381a081) = box17503_3_gram1004_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a381a081 box17503_3_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a193814381 box17503_3_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a49052a941923190312150321095a893a891a451a4a941 box17503_3_gram1004_run16_eq (box17503_3_gram1004_run24_eq)))

def box17503_3_gram1004 : Tree 11 := .close 30 0x931093a891a49052a941923190312150321095a893a891a451a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a381a081
private theorem box17503_3_gram1004_checked : box17503_3_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1003_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1004_run (by decide +kernel)

private def box17503_3_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1003_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4a94354a1438193a853a851a884a5a381))).map Grid.toRows)
private def box17503_3_gram1005_run0 : Option (Grid 11) := box17503_3_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1005_run0_eq : (box17503_3_gram1003_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4a94354a1438193a853a851a884a5a381)) = box17503_3_gram1005_run0 := by decide +kernel

private def box17503_3_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1005_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4))).map Grid.toRows)
private def box17503_3_gram1005_run8 : Option (Grid 11) := box17503_3_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1005_run8_eq : (box17503_3_gram1005_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4)) = box17503_3_gram1005_run8 := by decide +kernel

private def box17503_3_gram1005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1005_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a8))).map Grid.toRows)
private def box17503_3_gram1005_run16 : Option (Grid 11) := box17503_3_gram1005_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1005_run16_eq : (box17503_3_gram1005_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a8)) = box17503_3_gram1005_run16 := by decide +kernel

private def box17503_3_gram1005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1005_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231))).map Grid.toRows)
private def box17503_3_gram1005_run24 : Option (Grid 11) := box17503_3_gram1005_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1005_run24_eq : (box17503_3_gram1005_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231)) = box17503_3_gram1005_run24 := by decide +kernel

private def box17503_3_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1005_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a941))).map Grid.toRows)
private def box17503_3_gram1005_run32 : Option (Grid 11) := box17503_3_gram1005_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1005_run32_eq : (box17503_3_gram1005_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a94190319180913095a893a850989052a391a941)) = box17503_3_gram1005_run32 := by decide +kernel

private def box17503_3_gram1005_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1005_run32.bind (run row17503Orientation.signs 6 0x931093a891a49052a9419031))).map Grid.toRows)
private def box17503_3_gram1005_run40 : Option (Grid 11) := box17503_3_gram1005_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1005_run40_eq : (box17503_3_gram1005_run32.bind (run row17503Orientation.signs 6 0x931093a891a49052a9419031)) = box17503_3_gram1005_run40 := by decide +kernel

private theorem box17503_3_gram1005_run : box17503_3_gram1003_right.bind (run row17503Orientation.signs 46 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4a94354a1438193a853a851a884a5a381) = box17503_3_gram1005_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4a94354a1438193a853a851a884a5a381 box17503_3_gram1005_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4 box17503_3_gram1005_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a8 box17503_3_gram1005_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231 box17503_3_gram1005_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a49052a94190319180913095a893a850989052a391a941 box17503_3_gram1005_run32_eq (box17503_3_gram1005_run40_eq)))))

def box17503_3_gram1005 : Tree 11 := .close 46 0x931093a891a49052a94190319180913095a893a850989052a391a9419231903195a8509891a49052a9419231903195a893a891a4a941a98591a495a891a8a985a9439543504354a193a851a4a94354a1438193a853a851a884a5a381
private theorem box17503_3_gram1005_checked : box17503_3_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1003_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1005_run (by decide +kernel)

def box17503_3_gram1003 : Tree 11 := .split 11 0x51a454a1a94151a891a451a484a154a140a1a941a031 8 10 (-54435532648124) box17503_3_gram1004 box17503_3_gram1005
private theorem box17503_3_gram1003_checked : box17503_3_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1002_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1003_run box17503_3_gram1003_left_eq box17503_3_gram1003_right_eq box17503_3_gram1004_checked box17503_3_gram1005_checked

private def box17503_3_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1002_right.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_3_gram1006_run0 : Option (Grid 11) := box17503_3_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run0_eq : (box17503_3_gram1002_right.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031)) = box17503_3_gram1006_run0 := by decide +kernel

private def box17503_3_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run0.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a37183))).map Grid.toRows)
private def box17503_3_gram1006_run8 : Option (Grid 11) := box17503_3_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run8_eq : (box17503_3_gram1006_run0.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a37183)) = box17503_3_gram1006_run8 := by decide +kernel

private def box17503_3_gram1006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run8.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381))).map Grid.toRows)
private def box17503_3_gram1006_run16 : Option (Grid 11) := box17503_3_gram1006_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run16_eq : (box17503_3_gram1006_run8.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381)) = box17503_3_gram1006_run16 := by decide +kernel

private def box17503_3_gram1006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run16.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a8))).map Grid.toRows)
private def box17503_3_gram1006_run24 : Option (Grid 11) := box17503_3_gram1006_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run24_eq : (box17503_3_gram1006_run16.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a8)) = box17503_3_gram1006_run24 := by decide +kernel

private def box17503_3_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run24.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a3))).map Grid.toRows)
private def box17503_3_gram1006_run32 : Option (Grid 11) := box17503_3_gram1006_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run32_eq : (box17503_3_gram1006_run24.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a3)) = box17503_3_gram1006_run32 := by decide +kernel

private def box17503_3_gram1006_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run32.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a943))).map Grid.toRows)
private def box17503_3_gram1006_run40 : Option (Grid 11) := box17503_3_gram1006_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run40_eq : (box17503_3_gram1006_run32.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a943)) = box17503_3_gram1006_run40 := by decide +kernel

private def box17503_3_gram1006_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run40.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a9439052))).map Grid.toRows)
private def box17503_3_gram1006_run48 : Option (Grid 11) := box17503_3_gram1006_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run48_eq : (box17503_3_gram1006_run40.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a9439052)) = box17503_3_gram1006_run48 := by decide +kernel

private def box17503_3_gram1006_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run48.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a94184909180))).map Grid.toRows)
private def box17503_3_gram1006_run56 : Option (Grid 11) := box17503_3_gram1006_run56Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run56_eq : (box17503_3_gram1006_run48.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a293a943a3914381a94184909180)) = box17503_3_gram1006_run56 := by decide +kernel

private def box17503_3_gram1006_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1006_run56.bind (run row17503Orientation.signs 4 0x312032a521a551a4))).map Grid.toRows)
private def box17503_3_gram1006_run64 : Option (Grid 11) := box17503_3_gram1006_run64Rows.map Grid.ofRows
private theorem box17503_3_gram1006_run64_eq : (box17503_3_gram1006_run56.bind (run row17503Orientation.signs 4 0x312032a521a551a4)) = box17503_3_gram1006_run64 := by decide +kernel

private theorem box17503_3_gram1006_run : box17503_3_gram1002_right.bind (run row17503Orientation.signs 68 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031) = box17503_3_gram1006_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031 box17503_3_gram1006_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a37183 box17503_3_gram1006_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381 box17503_3_gram1006_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a8 box17503_3_gram1006_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a3 box17503_3_gram1006_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a943 box17503_3_gram1006_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a9439052 box17503_3_gram1006_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a521a551a454a3a293a943a3914381a94184909180 box17503_3_gram1006_run56_eq (box17503_3_gram1006_run64_eq))))))))

def box17503_3_gram1006 : Tree 11 := .close 68 0x312032a521a551a454a3a293a943a3914381a941849091809130321093a853a891a484a3a943905243819031215095a893a884a392a3a9434381a371a251321093a891a451a495a384a37183a94354a14381a371215093a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031
private theorem box17503_3_gram1006_checked : box17503_3_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1002_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1006_run (by decide +kernel)

def box17503_3_gram1002 : Tree 11 := .split 9 0x51a454a151a454a151a454a1519893818031 1 10 (183073406781041) box17503_3_gram1003 box17503_3_gram1006
private theorem box17503_3_gram1002_checked : box17503_3_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1001_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1002_run box17503_3_gram1002_left_eq box17503_3_gram1002_right_eq box17503_3_gram1003_checked box17503_3_gram1006_checked

private def box17503_3_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1001_right.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a31091a851a891a484a1a981a08184318031))).map Grid.toRows)
private def box17503_3_gram1007_run0 : Option (Grid 11) := box17503_3_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run0_eq : (box17503_3_gram1001_right.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a31091a851a891a484a1a981a08184318031)) = box17503_3_gram1007_run0 := by decide +kernel

private def box17503_3_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run0.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a310))).map Grid.toRows)
private def box17503_3_gram1007_run8 : Option (Grid 11) := box17503_3_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run8_eq : (box17503_3_gram1007_run0.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a310)) = box17503_3_gram1007_run8 := by decide +kernel

private def box17503_3_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run8.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a4))).map Grid.toRows)
private def box17503_3_gram1007_run16 : Option (Grid 11) := box17503_3_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run16_eq : (box17503_3_gram1007_run8.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a4)) = box17503_3_gram1007_run16 := by decide +kernel

private def box17503_3_gram1007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run16.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a3))).map Grid.toRows)
private def box17503_3_gram1007_run24 : Option (Grid 11) := box17503_3_gram1007_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run24_eq : (box17503_3_gram1007_run16.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a3)) = box17503_3_gram1007_run24 := by decide +kernel

private def box17503_3_gram1007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run24.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a9412150))).map Grid.toRows)
private def box17503_3_gram1007_run32 : Option (Grid 11) := box17503_3_gram1007_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run32_eq : (box17503_3_gram1007_run24.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a9412150)) = box17503_3_gram1007_run32 := by decide +kernel

private def box17503_3_gram1007_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run32.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a4))).map Grid.toRows)
private def box17503_3_gram1007_run40 : Option (Grid 11) := box17503_3_gram1007_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run40_eq : (box17503_3_gram1007_run32.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a4)) = box17503_3_gram1007_run40 := by decide +kernel

private def box17503_3_gram1007_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run40.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a94192319031))).map Grid.toRows)
private def box17503_3_gram1007_run48 : Option (Grid 11) := box17503_3_gram1007_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run48_eq : (box17503_3_gram1007_run40.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a94192319031)) = box17503_3_gram1007_run48 := by decide +kernel

private def box17503_3_gram1007_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run48.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a8))).map Grid.toRows)
private def box17503_3_gram1007_run56 : Option (Grid 11) := box17503_3_gram1007_run56Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run56_eq : (box17503_3_gram1007_run48.bind (run row17503Orientation.signs 8 0x903232919231903193213290923091302130321032a8)) = box17503_3_gram1007_run56 := by decide +kernel

private def box17503_3_gram1007_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1007_run56.bind (run row17503Orientation.signs 3 0x903232919231))).map Grid.toRows)
private def box17503_3_gram1007_run64 : Option (Grid 11) := box17503_3_gram1007_run64Rows.map Grid.ofRows
private theorem box17503_3_gram1007_run64_eq : (box17503_3_gram1007_run56.bind (run row17503Orientation.signs 3 0x903232919231)) = box17503_3_gram1007_run64 := by decide +kernel

private theorem box17503_3_gram1007_run : box17503_3_gram1001_right.bind (run row17503Orientation.signs 67 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a31091a851a891a484a1a981a08184318031) = box17503_3_gram1007_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a31091a851a891a484a1a981a08184318031 box17503_3_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a310 box17503_3_gram1007_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a4 box17503_3_gram1007_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a3 box17503_3_gram1007_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a9412150 box17503_3_gram1007_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a4 box17503_3_gram1007_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a94192319031 box17503_3_gram1007_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x903232919231903193213290923091302130321032a8 box17503_3_gram1007_run56_eq (box17503_3_gram1007_run64_eq))))))))

def box17503_3_gram1007 : Tree 11 := .close 67 0x903232919231903193213290923091302130321032a882a5a2939052a2518251a941923190312130321095a893a832a8a198829591a451a492a3a29354a1a2518251a941215095a893a850a8a198519891a451a454a34351a941503153a891a85198a98591a451a495a354a354a193814381a941a31091a851a891a484a1a981a08184318031
private theorem box17503_3_gram1007_checked : box17503_3_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1001_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1007_run (by decide +kernel)

def box17503_3_gram1001 : Tree 11 := .split 7 0x91a451a4a94191a4a94153a891a8 1 8 (171043600849265) box17503_3_gram1002 box17503_3_gram1007
private theorem box17503_3_gram1001_checked : box17503_3_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram999_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1001_run box17503_3_gram1001_left_eq box17503_3_gram1001_right_eq box17503_3_gram1002_checked box17503_3_gram1007_checked

def box17503_3_gram999 : Tree 11 := .split 4 0x91a4a94191a8a371 8 10 (-67299320061416) box17503_3_gram1000 box17503_3_gram1001
theorem box17503_3_gram999_checked : box17503_3_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram963_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram999_run box17503_3_gram999_left_eq box17503_3_gram999_right_eq box17503_3_gram1000_checked box17503_3_gram1001_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
