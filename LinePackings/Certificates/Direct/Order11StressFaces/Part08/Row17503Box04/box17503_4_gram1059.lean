module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1023_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a4a94191a8))).map Grid.toRows)
private def box17503_4_gram1059_run0 : Option (Grid 11) := box17503_4_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1059_run0_eq : (box17503_4_gram1023_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a4a94191a8)) = box17503_4_gram1059_run0 := by decide +kernel

private theorem box17503_4_gram1059_run : box17503_4_gram1023_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a4a94191a8) = box17503_4_gram1059_run0 :=
  box17503_4_gram1059_run0_eq

private def box17503_4_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1059_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram1059_left : Option (Grid 11) := box17503_4_gram1059_leftRows.map Grid.ofRows
private theorem box17503_4_gram1059_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1059_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram1059_left := by decide +kernel

private def box17503_4_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1059_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram1059_right : Option (Grid 11) := box17503_4_gram1059_rightRows.map Grid.ofRows
private theorem box17503_4_gram1059_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1059_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram1059_right := by decide +kernel

private def box17503_4_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1059_left.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a853a891a4a941a31091a891a4a981a081))).map Grid.toRows)
private def box17503_4_gram1060_run0 : Option (Grid 11) := box17503_4_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1060_run0_eq : (box17503_4_gram1059_left.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a853a891a4a941a31091a891a4a981a081)) = box17503_4_gram1060_run0 := by decide +kernel

private def box17503_4_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1060_run0.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a8))).map Grid.toRows)
private def box17503_4_gram1060_run8 : Option (Grid 11) := box17503_4_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1060_run8_eq : (box17503_4_gram1060_run0.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a8)) = box17503_4_gram1060_run8 := by decide +kernel

private def box17503_4_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1060_run8.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4))).map Grid.toRows)
private def box17503_4_gram1060_run16 : Option (Grid 11) := box17503_4_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1060_run16_eq : (box17503_4_gram1060_run8.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4)) = box17503_4_gram1060_run16 := by decide +kernel

private def box17503_4_gram1060_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1060_run16.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a198))).map Grid.toRows)
private def box17503_4_gram1060_run24 : Option (Grid 11) := box17503_4_gram1060_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1060_run24_eq : (box17503_4_gram1060_run16.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a198)) = box17503_4_gram1060_run24 := by decide +kernel

private def box17503_4_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1060_run24.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a391))).map Grid.toRows)
private def box17503_4_gram1060_run32 : Option (Grid 11) := box17503_4_gram1060_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1060_run32_eq : (box17503_4_gram1060_run24.bind (run row17503Orientation.signs 8 0x9052923190315031213095a893a853a85198329591a451a454a3a391)) = box17503_4_gram1060_run32 := by decide +kernel

private def box17503_4_gram1060_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1060_run32.bind (run row17503Orientation.signs 6 0x9052923190315031213095a8))).map Grid.toRows)
private def box17503_4_gram1060_run40 : Option (Grid 11) := box17503_4_gram1060_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1060_run40_eq : (box17503_4_gram1060_run32.bind (run row17503Orientation.signs 6 0x9052923190315031213095a8)) = box17503_4_gram1060_run40 := by decide +kernel

private theorem box17503_4_gram1060_run : box17503_4_gram1059_left.bind (run row17503Orientation.signs 46 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a853a891a4a941a31091a891a4a981a081) = box17503_4_gram1060_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a853a891a4a941a31091a891a4a981a081 box17503_4_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a8 box17503_4_gram1060_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4 box17503_4_gram1060_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a198 box17503_4_gram1060_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9052923190315031213095a893a853a85198329591a451a454a3a391 box17503_4_gram1060_run32_eq (box17503_4_gram1060_run40_eq)))))

def box17503_4_gram1060 : Tree 11 := .close 46 0x9052923190315031213095a893a853a85198329591a451a454a3a39143919381a941923181a995a853a8a19891a4a194a391a94193a891a8a98591a4a94195a891a8a98591a495a3a94193a853a891a4a941a31091a891a4a981a081
private theorem box17503_4_gram1060_checked : box17503_4_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1059_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1060_run (by decide +kernel)

private def box17503_4_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1059_right.bind (run row17503Orientation.signs 4 0x91a451a4a94191a8))).map Grid.toRows)
private def box17503_4_gram1061_run0 : Option (Grid 11) := box17503_4_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1061_run0_eq : (box17503_4_gram1059_right.bind (run row17503Orientation.signs 4 0x91a451a4a94191a8)) = box17503_4_gram1061_run0 := by decide +kernel

private theorem box17503_4_gram1061_run : box17503_4_gram1059_right.bind (run row17503Orientation.signs 4 0x91a451a4a94191a8) = box17503_4_gram1061_run0 :=
  box17503_4_gram1061_run0_eq

private def box17503_4_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1061_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1061_left : Option (Grid 11) := box17503_4_gram1061_leftRows.map Grid.ofRows
private theorem box17503_4_gram1061_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1061_run0 0 0 1 8 (171556306646228) false = box17503_4_gram1061_left := by decide +kernel

private def box17503_4_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1061_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1061_right : Option (Grid 11) := box17503_4_gram1061_rightRows.map Grid.ofRows
private theorem box17503_4_gram1061_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1061_run0 0 0 1 8 (171556306646228) true = box17503_4_gram1061_right := by decide +kernel

private def box17503_4_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1061_left.bind (run row17503Orientation.signs 6 0x51a454a151989381a0818031))).map Grid.toRows)
private def box17503_4_gram1062_run0 : Option (Grid 11) := box17503_4_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1062_run0_eq : (box17503_4_gram1061_left.bind (run row17503Orientation.signs 6 0x51a454a151989381a0818031)) = box17503_4_gram1062_run0 := by decide +kernel

private theorem box17503_4_gram1062_run : box17503_4_gram1061_left.bind (run row17503Orientation.signs 6 0x51a454a151989381a0818031) = box17503_4_gram1062_run0 :=
  box17503_4_gram1062_run0_eq

private def box17503_4_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1062_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1062_left : Option (Grid 11) := box17503_4_gram1062_leftRows.map Grid.ofRows
private theorem box17503_4_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1062_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1062_left := by decide +kernel

private def box17503_4_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1062_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1062_right : Option (Grid 11) := box17503_4_gram1062_rightRows.map Grid.ofRows
private theorem box17503_4_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1062_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1062_right := by decide +kernel

private def box17503_4_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1062_left.bind (run row17503Orientation.signs 8 0x84a554a151a851a484a154a140a1a031))).map Grid.toRows)
private def box17503_4_gram1063_run0 : Option (Grid 11) := box17503_4_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1063_run0_eq : (box17503_4_gram1062_left.bind (run row17503Orientation.signs 8 0x84a554a151a851a484a154a140a1a031)) = box17503_4_gram1063_run0 := by decide +kernel

private theorem box17503_4_gram1063_run : box17503_4_gram1062_left.bind (run row17503Orientation.signs 8 0x84a554a151a851a484a154a140a1a031) = box17503_4_gram1063_run0 :=
  box17503_4_gram1063_run0_eq

private def box17503_4_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1063_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1063_left : Option (Grid 11) := box17503_4_gram1063_leftRows.map Grid.ofRows
private theorem box17503_4_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1063_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram1063_left := by decide +kernel

private def box17503_4_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1063_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1063_right : Option (Grid 11) := box17503_4_gram1063_rightRows.map Grid.ofRows
private theorem box17503_4_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1063_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram1063_right := by decide +kernel

private def box17503_4_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1063_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a981a381a081))).map Grid.toRows)
private def box17503_4_gram1064_run0 : Option (Grid 11) := box17503_4_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1064_run0_eq : (box17503_4_gram1063_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a981a381a081)) = box17503_4_gram1064_run0 := by decide +kernel

private def box17503_4_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1064_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a8))).map Grid.toRows)
private def box17503_4_gram1064_run8 : Option (Grid 11) := box17503_4_gram1064_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1064_run8_eq : (box17503_4_gram1064_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a8)) = box17503_4_gram1064_run8 := by decide +kernel

private def box17503_4_gram1064_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1064_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031321095a893a891a4a9412150))).map Grid.toRows)
private def box17503_4_gram1064_run16 : Option (Grid 11) := box17503_4_gram1064_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1064_run16_eq : (box17503_4_gram1064_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031321095a893a891a4a9412150)) = box17503_4_gram1064_run16 := by decide +kernel

private def box17503_4_gram1064_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1064_run16.bind (run row17503Orientation.signs 5 0x931093a891a49052a941))).map Grid.toRows)
private def box17503_4_gram1064_run24 : Option (Grid 11) := box17503_4_gram1064_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1064_run24_eq : (box17503_4_gram1064_run16.bind (run row17503Orientation.signs 5 0x931093a891a49052a941)) = box17503_4_gram1064_run24 := by decide +kernel

private theorem box17503_4_gram1064_run : box17503_4_gram1063_left.bind (run row17503Orientation.signs 29 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a981a381a081) = box17503_4_gram1064_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a981a381a081 box17503_4_gram1064_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a8 box17503_4_gram1064_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a891a49052a94192319031321095a893a891a4a9412150 box17503_4_gram1064_run16_eq (box17503_4_gram1064_run24_eq)))

def box17503_4_gram1064 : Tree 11 := .close 29 0x931093a891a49052a94192319031321095a893a891a4a941215091a8a98591a4954354a19381438153a891a851a850a884a150a1a981a381a081
private theorem box17503_4_gram1064_checked : box17503_4_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1063_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1064_run (by decide +kernel)

private def box17503_4_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1063_right.bind (run row17503Orientation.signs 8 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943504354a1438193a853a851a884a5a381))).map Grid.toRows)
private def box17503_4_gram1065_run0 : Option (Grid 11) := box17503_4_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1065_run0_eq : (box17503_4_gram1063_right.bind (run row17503Orientation.signs 8 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943504354a1438193a853a851a884a5a381)) = box17503_4_gram1065_run0 := by decide +kernel

private def box17503_4_gram1065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1065_run0.bind (run row17503Orientation.signs 8 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943))).map Grid.toRows)
private def box17503_4_gram1065_run8 : Option (Grid 11) := box17503_4_gram1065_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1065_run8_eq : (box17503_4_gram1065_run0.bind (run row17503Orientation.signs 8 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943)) = box17503_4_gram1065_run8 := by decide +kernel

private def box17503_4_gram1065_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1065_run8.bind (run row17503Orientation.signs 8 0x95a893a891a4a94191a484a5a98595a8a943))).map Grid.toRows)
private def box17503_4_gram1065_run16 : Option (Grid 11) := box17503_4_gram1065_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1065_run16_eq : (box17503_4_gram1065_run8.bind (run row17503Orientation.signs 8 0x95a893a891a4a94191a484a5a98595a8a943)) = box17503_4_gram1065_run16 := by decide +kernel

private def box17503_4_gram1065_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1065_run16.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_4_gram1065_run24 : Option (Grid 11) := box17503_4_gram1065_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1065_run24_eq : (box17503_4_gram1065_run16.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_4_gram1065_run24 := by decide +kernel

private theorem box17503_4_gram1065_run : box17503_4_gram1063_right.bind (run row17503Orientation.signs 25 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943504354a1438193a853a851a884a5a381) = box17503_4_gram1065_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943504354a1438193a853a851a884a5a381 box17503_4_gram1065_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943 box17503_4_gram1065_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x95a893a891a4a94191a484a5a98595a8a943 box17503_4_gram1065_run16_eq (box17503_4_gram1065_run24_eq)))

private def box17503_4_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1065_run24 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1065_left : Option (Grid 11) := box17503_4_gram1065_leftRows.map Grid.ofRows
private theorem box17503_4_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1065_run24 0 0 1 8 (159150930339178) false = box17503_4_gram1065_left := by decide +kernel

private def box17503_4_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1065_run24 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1065_right : Option (Grid 11) := box17503_4_gram1065_rightRows.map Grid.ofRows
private theorem box17503_4_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1065_run24 0 0 1 8 (159150930339178) true = box17503_4_gram1065_right := by decide +kernel

private def box17503_4_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1065_left.bind (run row17503Orientation.signs 8 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a9439052a3814381a0819081923190318031))).map Grid.toRows)
private def box17503_4_gram1066_run0 : Option (Grid 11) := box17503_4_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1066_run0_eq : (box17503_4_gram1065_left.bind (run row17503Orientation.signs 8 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a9439052a3814381a0819081923190318031)) = box17503_4_gram1066_run0 := by decide +kernel

private def box17503_4_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1066_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a943))).map Grid.toRows)
private def box17503_4_gram1066_run8 : Option (Grid 11) := box17503_4_gram1066_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1066_run8_eq : (box17503_4_gram1066_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a943)) = box17503_4_gram1066_run8 := by decide +kernel

private def box17503_4_gram1066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1066_run8.bind (run row17503Orientation.signs 7 0x321032a993a821988295a2859285))).map Grid.toRows)
private def box17503_4_gram1066_run16 : Option (Grid 11) := box17503_4_gram1066_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1066_run16_eq : (box17503_4_gram1066_run8.bind (run row17503Orientation.signs 7 0x321032a993a821988295a2859285)) = box17503_4_gram1066_run16 := by decide +kernel

private theorem box17503_4_gram1066_run : box17503_4_gram1065_left.bind (run row17503Orientation.signs 23 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a9439052a3814381a0819081923190318031) = box17503_4_gram1066_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a9439052a3814381a0819081923190318031 box17503_4_gram1066_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a943 box17503_4_gram1066_run8_eq (box17503_4_gram1066_run16_eq))

def box17503_4_gram1066 : Tree 11 := .close 23 0x321032a993a821988295a2859285a94182a09180215095a850a891a4a9439052a3814381a0819081923190318031
private theorem box17503_4_gram1066_checked : box17503_4_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1065_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1066_run (by decide +kernel)

private def box17503_4_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1065_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a893a891a851a850a891a4a943a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram1067_run0 : Option (Grid 11) := box17503_4_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1067_run0_eq : (box17503_4_gram1065_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a893a891a851a850a891a4a943a3814381a0818031)) = box17503_4_gram1067_run0 := by decide +kernel

private def box17503_4_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1067_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a893a891a8))).map Grid.toRows)
private def box17503_4_gram1067_run8 : Option (Grid 11) := box17503_4_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1067_run8_eq : (box17503_4_gram1067_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a893a891a8)) = box17503_4_gram1067_run8 := by decide +kernel

private theorem box17503_4_gram1067_run : box17503_4_gram1065_right.bind (run row17503Orientation.signs 16 0x905292a1a2519031215095a893a891a851a850a891a4a943a3814381a0818031) = box17503_4_gram1067_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a2519031215095a893a891a851a850a891a4a943a3814381a0818031 box17503_4_gram1067_run0_eq (box17503_4_gram1067_run8_eq)

def box17503_4_gram1067 : Tree 11 := .close 16 0x905292a1a2519031215095a893a891a851a850a891a4a943a3814381a0818031
private theorem box17503_4_gram1067_checked : box17503_4_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1065_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1067_run (by decide +kernel)

def box17503_4_gram1065 : Tree 11 := .split 25 0x95a893a891a4a94191a484a5a98595a8a943954354a1a25193a891a850a851a4a943504354a1438193a853a851a884a5a381 1 8 (159150930339178) box17503_4_gram1066 box17503_4_gram1067
private theorem box17503_4_gram1065_checked : box17503_4_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1065_run box17503_4_gram1065_left_eq box17503_4_gram1065_right_eq box17503_4_gram1066_checked box17503_4_gram1067_checked

def box17503_4_gram1063 : Tree 11 := .split 8 0x84a554a151a851a484a154a140a1a031 8 10 (-55391853107821) box17503_4_gram1064 box17503_4_gram1065
private theorem box17503_4_gram1063_checked : box17503_4_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1062_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1063_run box17503_4_gram1063_left_eq box17503_4_gram1063_right_eq box17503_4_gram1064_checked box17503_4_gram1065_checked

private def box17503_4_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1062_right.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_4_gram1068_run0 : Option (Grid 11) := box17503_4_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run0_eq : (box17503_4_gram1062_right.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031)) = box17503_4_gram1068_run0 := by decide +kernel

private def box17503_4_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run0.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a37183))).map Grid.toRows)
private def box17503_4_gram1068_run8 : Option (Grid 11) := box17503_4_gram1068_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run8_eq : (box17503_4_gram1068_run0.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a37183)) = box17503_4_gram1068_run8 := by decide +kernel

private def box17503_4_gram1068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run8.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381))).map Grid.toRows)
private def box17503_4_gram1068_run16 : Option (Grid 11) := box17503_4_gram1068_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run16_eq : (box17503_4_gram1068_run8.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381)) = box17503_4_gram1068_run16 := by decide +kernel

private def box17503_4_gram1068_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run16.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a8))).map Grid.toRows)
private def box17503_4_gram1068_run24 : Option (Grid 11) := box17503_4_gram1068_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run24_eq : (box17503_4_gram1068_run16.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a8)) = box17503_4_gram1068_run24 := by decide +kernel

private def box17503_4_gram1068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run24.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a3))).map Grid.toRows)
private def box17503_4_gram1068_run32 : Option (Grid 11) := box17503_4_gram1068_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run32_eq : (box17503_4_gram1068_run24.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a3)) = box17503_4_gram1068_run32 := by decide +kernel

private def box17503_4_gram1068_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run32.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a251))).map Grid.toRows)
private def box17503_4_gram1068_run40 : Option (Grid 11) := box17503_4_gram1068_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run40_eq : (box17503_4_gram1068_run32.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a251)) = box17503_4_gram1068_run40 := by decide +kernel

private def box17503_4_gram1068_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run40.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a8))).map Grid.toRows)
private def box17503_4_gram1068_run48 : Option (Grid 11) := box17503_4_gram1068_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run48_eq : (box17503_4_gram1068_run40.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a8)) = box17503_4_gram1068_run48 := by decide +kernel

private def box17503_4_gram1068_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run48.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293))).map Grid.toRows)
private def box17503_4_gram1068_run56 : Option (Grid 11) := box17503_4_gram1068_run56Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run56_eq : (box17503_4_gram1068_run48.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293)) = box17503_4_gram1068_run56 := by decide +kernel

private def box17503_4_gram1068_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run56.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a08490))).map Grid.toRows)
private def box17503_4_gram1068_run64 : Option (Grid 11) := box17503_4_gram1068_run64Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run64_eq : (box17503_4_gram1068_run56.bind (run row17503Orientation.signs 8 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a08490)) = box17503_4_gram1068_run64 := by decide +kernel

private def box17503_4_gram1068_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1068_run64.bind (run row17503Orientation.signs 6 0x312032a882a521a5a28551a4))).map Grid.toRows)
private def box17503_4_gram1068_run72 : Option (Grid 11) := box17503_4_gram1068_run72Rows.map Grid.ofRows
private theorem box17503_4_gram1068_run72_eq : (box17503_4_gram1068_run64.bind (run row17503Orientation.signs 6 0x312032a882a521a5a28551a4)) = box17503_4_gram1068_run72 := by decide +kernel

private theorem box17503_4_gram1068_run : box17503_4_gram1062_right.bind (run row17503Orientation.signs 78 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031) = box17503_4_gram1068_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031 box17503_4_gram1068_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a37183 box17503_4_gram1068_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381 box17503_4_gram1068_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a8 box17503_4_gram1068_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a3 box17503_4_gram1068_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a251 box17503_4_gram1068_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a8 box17503_4_gram1068_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293 box17503_4_gram1068_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a08490 box17503_4_gram1068_run64_eq (box17503_4_gram1068_run72_eq)))))))))

def box17503_4_gram1068 : Tree 11 := .close 78 0x312032a882a521a5a28551a454a3a293a943a3914381a94182a084909180913093a853a8a28591a484a3a293a94390524381a371903182a0321095a884a392a3a2937183a9434381a371a2512150321093a891a451a487a395a384a37183a94354a14381a371215093a853a850a851a487a384a3718354a150a14381a371a94191a851a891a451a487a3718387a184a154a140a1a381a081a941a031
private theorem box17503_4_gram1068_checked : box17503_4_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1062_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1068_run (by decide +kernel)

def box17503_4_gram1062 : Tree 11 := .split 6 0x51a454a151989381a0818031 1 10 (183551131428281) box17503_4_gram1063 box17503_4_gram1068
private theorem box17503_4_gram1062_checked : box17503_4_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1061_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1062_run box17503_4_gram1062_left_eq box17503_4_gram1062_right_eq box17503_4_gram1063_checked box17503_4_gram1068_checked

private def box17503_4_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1061_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a891a4518384a1a981a381a08184318031))).map Grid.toRows)
private def box17503_4_gram1069_run0 : Option (Grid 11) := box17503_4_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run0_eq : (box17503_4_gram1061_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a891a4518384a1a981a381a08184318031)) = box17503_4_gram1069_run0 := by decide +kernel

private def box17503_4_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a8))).map Grid.toRows)
private def box17503_4_gram1069_run8 : Option (Grid 11) := box17503_4_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run8_eq : (box17503_4_gram1069_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a8)) = box17503_4_gram1069_run8 := by decide +kernel

private def box17503_4_gram1069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a3))).map Grid.toRows)
private def box17503_4_gram1069_run16 : Option (Grid 11) := box17503_4_gram1069_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run16_eq : (box17503_4_gram1069_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a3)) = box17503_4_gram1069_run16 := by decide +kernel

private def box17503_4_gram1069_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351))).map Grid.toRows)
private def box17503_4_gram1069_run24 : Option (Grid 11) := box17503_4_gram1069_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run24_eq : (box17503_4_gram1069_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351)) = box17503_4_gram1069_run24 := by decide +kernel

private def box17503_4_gram1069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a9412150))).map Grid.toRows)
private def box17503_4_gram1069_run32 : Option (Grid 11) := box17503_4_gram1069_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run32_eq : (box17503_4_gram1069_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a9412150)) = box17503_4_gram1069_run32 := by decide +kernel

private def box17503_4_gram1069_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a4))).map Grid.toRows)
private def box17503_4_gram1069_run40 : Option (Grid 11) := box17503_4_gram1069_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run40_eq : (box17503_4_gram1069_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a4)) = box17503_4_gram1069_run40 := by decide +kernel

private def box17503_4_gram1069_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a941))).map Grid.toRows)
private def box17503_4_gram1069_run48 : Option (Grid 11) := box17503_4_gram1069_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run48_eq : (box17503_4_gram1069_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8219882a5a285a29392518251a941)) = box17503_4_gram1069_run48 := by decide +kernel

private def box17503_4_gram1069_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1069_run48.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_4_gram1069_run56 : Option (Grid 11) := box17503_4_gram1069_run56Rows.map Grid.ofRows
private theorem box17503_4_gram1069_run56_eq : (box17503_4_gram1069_run48.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_4_gram1069_run56 := by decide +kernel

private theorem box17503_4_gram1069_run : box17503_4_gram1061_right.bind (run row17503Orientation.signs 59 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a891a4518384a1a981a381a08184318031) = box17503_4_gram1069_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a891a4518384a1a981a381a08184318031 box17503_4_gram1069_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a8 box17503_4_gram1069_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a3 box17503_4_gram1069_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351 box17503_4_gram1069_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a9412150 box17503_4_gram1069_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a4 box17503_4_gram1069_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8219882a5a285a29392518251a941 box17503_4_gram1069_run48_eq (box17503_4_gram1069_run56_eq)))))))

def box17503_4_gram1069 : Tree 11 := .close 59 0x321032a921a993a8219882a5a285a29392518251a94192312130321095a893a832a8829591a451a492a3a29354a1a2518251a941215095a893a850a8a19891a451a454a34351a941503153a8a198519891a451a495a354a354a193814381a941a31053a891a891a4518384a1a981a381a08184318031
private theorem box17503_4_gram1069_checked : box17503_4_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1061_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1069_run (by decide +kernel)

def box17503_4_gram1061 : Tree 11 := .split 4 0x91a451a4a94191a8 1 8 (171556306646228) box17503_4_gram1062 box17503_4_gram1069
private theorem box17503_4_gram1061_checked : box17503_4_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1059_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1061_run box17503_4_gram1061_left_eq box17503_4_gram1061_right_eq box17503_4_gram1062_checked box17503_4_gram1069_checked

def box17503_4_gram1059 : Tree 11 := .split 7 0x91a4a94191a4a94191a4a94191a8 8 10 (-68207780939867) box17503_4_gram1060 box17503_4_gram1061
theorem box17503_4_gram1059_checked : box17503_4_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1023_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1059_run box17503_4_gram1059_left_eq box17503_4_gram1059_right_eq box17503_4_gram1060_checked box17503_4_gram1061_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
