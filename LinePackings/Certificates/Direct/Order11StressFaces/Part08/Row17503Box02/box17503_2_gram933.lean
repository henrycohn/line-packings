module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram901_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram933_run0 : Option (Grid 11) := box17503_2_gram933_run0Rows.map Grid.ofRows
private theorem box17503_2_gram933_run0_eq : (box17503_2_gram901_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram933_run0 := by decide +kernel

private theorem box17503_2_gram933_run : box17503_2_gram901_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram933_run0 :=
  box17503_2_gram933_run0_eq

private def box17503_2_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram933_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram933_left : Option (Grid 11) := box17503_2_gram933_leftRows.map Grid.ofRows
private theorem box17503_2_gram933_left_eq : splitChild? row17503Orientation.signs box17503_2_gram933_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram933_left := by decide +kernel

private def box17503_2_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram933_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram933_right : Option (Grid 11) := box17503_2_gram933_rightRows.map Grid.ofRows
private theorem box17503_2_gram933_right_eq : splitChild? row17503Orientation.signs box17503_2_gram933_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram933_right := by decide +kernel

private def box17503_2_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram933_left.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a891a4a94191a4a94153a891a4a94191a8))).map Grid.toRows)
private def box17503_2_gram934_run0 : Option (Grid 11) := box17503_2_gram934_run0Rows.map Grid.ofRows
private theorem box17503_2_gram934_run0_eq : (box17503_2_gram933_left.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a891a4a94191a4a94153a891a4a94191a8)) = box17503_2_gram934_run0 := by decide +kernel

private def box17503_2_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram934_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a8))).map Grid.toRows)
private def box17503_2_gram934_run8 : Option (Grid 11) := box17503_2_gram934_run8Rows.map Grid.ofRows
private theorem box17503_2_gram934_run8_eq : (box17503_2_gram934_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a8)) = box17503_2_gram934_run8 := by decide +kernel

private def box17503_2_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram934_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3))).map Grid.toRows)
private def box17503_2_gram934_run16 : Option (Grid 11) := box17503_2_gram934_run16Rows.map Grid.ofRows
private theorem box17503_2_gram934_run16_eq : (box17503_2_gram934_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3)) = box17503_2_gram934_run16 := by decide +kernel

private def box17503_2_gram934_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram934_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a941))).map Grid.toRows)
private def box17503_2_gram934_run24 : Option (Grid 11) := box17503_2_gram934_run24Rows.map Grid.ofRows
private theorem box17503_2_gram934_run24_eq : (box17503_2_gram934_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a454a3a293a39143919381a941)) = box17503_2_gram934_run24 := by decide +kernel

private def box17503_2_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram934_run24.bind (run row17503Orientation.signs 3 0x321032a882a5))).map Grid.toRows)
private def box17503_2_gram934_run32 : Option (Grid 11) := box17503_2_gram934_run32Rows.map Grid.ofRows
private theorem box17503_2_gram934_run32_eq : (box17503_2_gram934_run24.bind (run row17503Orientation.signs 3 0x321032a882a5)) = box17503_2_gram934_run32 := by decide +kernel

private theorem box17503_2_gram934_run : box17503_2_gram933_left.bind (run row17503Orientation.signs 35 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a891a4a94191a4a94153a891a4a94191a8) = box17503_2_gram934_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a891a4a94191a4a94153a891a4a94191a8 box17503_2_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a8 box17503_2_gram934_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3 box17503_2_gram934_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a882a521a551a454a3a293a39143919381a941 box17503_2_gram934_run24_eq (box17503_2_gram934_run32_eq))))

def box17503_2_gram934 : Tree 11 := .close 35 0x321032a882a521a551a454a3a293a39143919381a94181a991a4a194a94191a8a98595a895a3a94193a891a8a98591a495a3a94193a891a4a94191a4a94153a891a4a94191a8
private theorem box17503_2_gram934_checked : box17503_2_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram934_run (by decide +kernel)

private def box17503_2_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram933_right.bind (run row17503Orientation.signs 5 0x91a4a94191a453a891a8))).map Grid.toRows)
private def box17503_2_gram935_run0 : Option (Grid 11) := box17503_2_gram935_run0Rows.map Grid.ofRows
private theorem box17503_2_gram935_run0_eq : (box17503_2_gram933_right.bind (run row17503Orientation.signs 5 0x91a4a94191a453a891a8)) = box17503_2_gram935_run0 := by decide +kernel

private theorem box17503_2_gram935_run : box17503_2_gram933_right.bind (run row17503Orientation.signs 5 0x91a4a94191a453a891a8) = box17503_2_gram935_run0 :=
  box17503_2_gram935_run0_eq

private def box17503_2_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram935_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram935_left : Option (Grid 11) := box17503_2_gram935_leftRows.map Grid.ofRows
private theorem box17503_2_gram935_left_eq : splitChild? row17503Orientation.signs box17503_2_gram935_run0 0 0 1 8 (170531361739392) false = box17503_2_gram935_left := by decide +kernel

private def box17503_2_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram935_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram935_right : Option (Grid 11) := box17503_2_gram935_rightRows.map Grid.ofRows
private theorem box17503_2_gram935_right_eq : splitChild? row17503Orientation.signs box17503_2_gram935_run0 0 0 1 8 (170531361739392) true = box17503_2_gram935_right := by decide +kernel

private def box17503_2_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram935_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_2_gram936_run0 : Option (Grid 11) := box17503_2_gram936_run0Rows.map Grid.ofRows
private theorem box17503_2_gram936_run0_eq : (box17503_2_gram935_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_2_gram936_run0 := by decide +kernel

private theorem box17503_2_gram936_run : box17503_2_gram935_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_2_gram936_run0 :=
  box17503_2_gram936_run0_eq

private def box17503_2_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram936_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram936_left : Option (Grid 11) := box17503_2_gram936_leftRows.map Grid.ofRows
private theorem box17503_2_gram936_left_eq : splitChild? row17503Orientation.signs box17503_2_gram936_run0 0 0 1 10 (182595846254938) false = box17503_2_gram936_left := by decide +kernel

private def box17503_2_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram936_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram936_right : Option (Grid 11) := box17503_2_gram936_rightRows.map Grid.ofRows
private theorem box17503_2_gram936_right_eq : splitChild? row17503Orientation.signs box17503_2_gram936_run0 0 0 1 10 (182595846254938) true = box17503_2_gram936_right := by decide +kernel

private def box17503_2_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram936_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a1a94151a454a1938151a851a484a140a1))).map Grid.toRows)
private def box17503_2_gram937_run0 : Option (Grid 11) := box17503_2_gram937_run0Rows.map Grid.ofRows
private theorem box17503_2_gram937_run0_eq : (box17503_2_gram936_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a1a94151a454a1938151a851a484a140a1)) = box17503_2_gram937_run0 := by decide +kernel

private def box17503_2_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram937_run0.bind (run row17503Orientation.signs 4 0xa94191a451a454a1))).map Grid.toRows)
private def box17503_2_gram937_run8 : Option (Grid 11) := box17503_2_gram937_run8Rows.map Grid.ofRows
private theorem box17503_2_gram937_run8_eq : (box17503_2_gram937_run0.bind (run row17503Orientation.signs 4 0xa94191a451a454a1)) = box17503_2_gram937_run8 := by decide +kernel

private theorem box17503_2_gram937_run : box17503_2_gram936_left.bind (run row17503Orientation.signs 12 0xa94191a451a454a1a94151a454a1938151a851a484a140a1) = box17503_2_gram937_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa94191a451a454a1a94151a454a1938151a851a484a140a1 box17503_2_gram937_run0_eq (box17503_2_gram937_run8_eq)

private def box17503_2_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram937_run8 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram937_left : Option (Grid 11) := box17503_2_gram937_leftRows.map Grid.ofRows
private theorem box17503_2_gram937_left_eq : splitChild? row17503Orientation.signs box17503_2_gram937_run8 0 0 8 10 (-53481017520957) false = box17503_2_gram937_left := by decide +kernel

private def box17503_2_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram937_run8 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram937_right : Option (Grid 11) := box17503_2_gram937_rightRows.map Grid.ofRows
private theorem box17503_2_gram937_right_eq : splitChild? row17503Orientation.signs box17503_2_gram937_run8 0 0 8 10 (-53481017520957) true = box17503_2_gram937_right := by decide +kernel

private def box17503_2_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram937_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a49543504354a193814381a94153a891a851a884a1))).map Grid.toRows)
private def box17503_2_gram938_run0 : Option (Grid 11) := box17503_2_gram938_run0Rows.map Grid.ofRows
private theorem box17503_2_gram938_run0_eq : (box17503_2_gram937_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a49543504354a193814381a94153a891a851a884a1)) = box17503_2_gram938_run0 := by decide +kernel

private def box17503_2_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram938_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a495435043))).map Grid.toRows)
private def box17503_2_gram938_run8 : Option (Grid 11) := box17503_2_gram938_run8Rows.map Grid.ofRows
private theorem box17503_2_gram938_run8_eq : (box17503_2_gram938_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a495435043)) = box17503_2_gram938_run8 := by decide +kernel

private def box17503_2_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram938_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a891a8a985))).map Grid.toRows)
private def box17503_2_gram938_run16 : Option (Grid 11) := box17503_2_gram938_run16Rows.map Grid.ofRows
private theorem box17503_2_gram938_run16_eq : (box17503_2_gram938_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a891a8a985)) = box17503_2_gram938_run16 := by decide +kernel

private def box17503_2_gram938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram938_run16.bind (run row17503Orientation.signs 3 0x931093a891a4))).map Grid.toRows)
private def box17503_2_gram938_run24 : Option (Grid 11) := box17503_2_gram938_run24Rows.map Grid.ofRows
private theorem box17503_2_gram938_run24_eq : (box17503_2_gram938_run16.bind (run row17503Orientation.signs 3 0x931093a891a4)) = box17503_2_gram938_run24 := by decide +kernel

private theorem box17503_2_gram938_run : box17503_2_gram937_left.bind (run row17503Orientation.signs 27 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a49543504354a193814381a94153a891a851a884a1) = box17503_2_gram938_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a49543504354a193814381a94153a891a851a884a1 box17503_2_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a495435043 box17503_2_gram938_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a891a49052a9419231903195a893a891a8a985 box17503_2_gram938_run16_eq (box17503_2_gram938_run24_eq)))

def box17503_2_gram938 : Tree 11 := .close 27 0x931093a891a49052a9419231903195a893a891a8a98591a4a94195a850a8a98591a49543504354a193814381a94153a891a851a884a1
private theorem box17503_2_gram938_checked : box17503_2_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram937_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram938_run (by decide +kernel)

private def box17503_2_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram937_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943954354a1438193a853a851a884a5a381))).map Grid.toRows)
private def box17503_2_gram939_run0 : Option (Grid 11) := box17503_2_gram939_run0Rows.map Grid.ofRows
private theorem box17503_2_gram939_run0_eq : (box17503_2_gram937_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943954354a1438193a853a851a884a5a381)) = box17503_2_gram939_run0 := by decide +kernel

private def box17503_2_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram939_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943))).map Grid.toRows)
private def box17503_2_gram939_run8 : Option (Grid 11) := box17503_2_gram939_run8Rows.map Grid.ofRows
private theorem box17503_2_gram939_run8_eq : (box17503_2_gram939_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943)) = box17503_2_gram939_run8 := by decide +kernel

private def box17503_2_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram939_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4))).map Grid.toRows)
private def box17503_2_gram939_run16 : Option (Grid 11) := box17503_2_gram939_run16Rows.map Grid.ofRows
private theorem box17503_2_gram939_run16_eq : (box17503_2_gram939_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4)) = box17503_2_gram939_run16 := by decide +kernel

private def box17503_2_gram939_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram939_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8))).map Grid.toRows)
private def box17503_2_gram939_run24 : Option (Grid 11) := box17503_2_gram939_run24Rows.map Grid.ofRows
private theorem box17503_2_gram939_run24_eq : (box17503_2_gram939_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8)) = box17503_2_gram939_run24 := by decide +kernel

private def box17503_2_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram939_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a985))).map Grid.toRows)
private def box17503_2_gram939_run32 : Option (Grid 11) := box17503_2_gram939_run32Rows.map Grid.ofRows
private theorem box17503_2_gram939_run32_eq : (box17503_2_gram939_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a985)) = box17503_2_gram939_run32 := by decide +kernel

private def box17503_2_gram939_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram939_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391))).map Grid.toRows)
private def box17503_2_gram939_run40 : Option (Grid 11) := box17503_2_gram939_run40Rows.map Grid.ofRows
private theorem box17503_2_gram939_run40_eq : (box17503_2_gram939_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031913095a893a8509891a49052a391)) = box17503_2_gram939_run40 := by decide +kernel

private def box17503_2_gram939_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram939_run40.bind (run row17503Orientation.signs 6 0x931093a891a49052a9419231))).map Grid.toRows)
private def box17503_2_gram939_run48 : Option (Grid 11) := box17503_2_gram939_run48Rows.map Grid.ofRows
private theorem box17503_2_gram939_run48_eq : (box17503_2_gram939_run40.bind (run row17503Orientation.signs 6 0x931093a891a49052a9419231)) = box17503_2_gram939_run48 := by decide +kernel

private theorem box17503_2_gram939_run : box17503_2_gram937_right.bind (run row17503Orientation.signs 54 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943954354a1438193a853a851a884a5a381) = box17503_2_gram939_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943954354a1438193a853a851a884a5a381 box17503_2_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943 box17503_2_gram939_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4 box17503_2_gram939_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8 box17503_2_gram939_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a985 box17503_2_gram939_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a49052a94192319031913095a893a8509891a49052a391 box17503_2_gram939_run40_eq (box17503_2_gram939_run48_eq))))))

def box17503_2_gram939 : Tree 11 := .close 54 0x931093a891a49052a94192319031913095a893a8509891a49052a391a9419231903195a893a891a85098a98591a49052a9419231903195a893a891a8a98591a49543a94193a891a8a98591a4a9439543504354a193a8a98551a4a943954354a1438193a853a851a884a5a381
private theorem box17503_2_gram939_checked : box17503_2_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram937_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram939_run (by decide +kernel)

def box17503_2_gram937 : Tree 11 := .split 12 0xa94191a451a454a1a94151a454a1938151a851a484a140a1 8 10 (-53481017520957) box17503_2_gram938 box17503_2_gram939
private theorem box17503_2_gram937_checked : box17503_2_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram936_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram937_run box17503_2_gram937_left_eq box17503_2_gram937_right_eq box17503_2_gram938_checked box17503_2_gram939_checked

private def box17503_2_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram936_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a451a4718387a184a140a1a081a941a031))).map Grid.toRows)
private def box17503_2_gram940_run0 : Option (Grid 11) := box17503_2_gram940_run0Rows.map Grid.ofRows
private theorem box17503_2_gram940_run0_eq : (box17503_2_gram936_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a451a4718387a184a140a1a081a941a031)) = box17503_2_gram940_run0 := by decide +kernel

private def box17503_2_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a4))).map Grid.toRows)
private def box17503_2_gram940_run8 : Option (Grid 11) := box17503_2_gram940_run8Rows.map Grid.ofRows
private theorem box17503_2_gram940_run8_eq : (box17503_2_gram940_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a4)) = box17503_2_gram940_run8 := by decide +kernel

private def box17503_2_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3))).map Grid.toRows)
private def box17503_2_gram940_run16 : Option (Grid 11) := box17503_2_gram940_run16Rows.map Grid.ofRows
private theorem box17503_2_gram940_run16_eq : (box17503_2_gram940_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3)) = box17503_2_gram940_run16 := by decide +kernel

private def box17503_2_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943))).map Grid.toRows)
private def box17503_2_gram940_run24 : Option (Grid 11) := box17503_2_gram940_run24Rows.map Grid.ofRows
private theorem box17503_2_gram940_run24_eq : (box17503_2_gram940_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943)) = box17503_2_gram940_run24 := by decide +kernel

private def box17503_2_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a371))).map Grid.toRows)
private def box17503_2_gram940_run32 : Option (Grid 11) := box17503_2_gram940_run32Rows.map Grid.ofRows
private theorem box17503_2_gram940_run32_eq : (box17503_2_gram940_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a371)) = box17503_2_gram940_run32 := by decide +kernel

private def box17503_2_gram940_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a941923190312150))).map Grid.toRows)
private def box17503_2_gram940_run40 : Option (Grid 11) := box17503_2_gram940_run40Rows.map Grid.ofRows
private theorem box17503_2_gram940_run40_eq : (box17503_2_gram940_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a941923190312150)) = box17503_2_gram940_run40 := by decide +kernel

private def box17503_2_gram940_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a941849091803210))).map Grid.toRows)
private def box17503_2_gram940_run48 : Option (Grid 11) := box17503_2_gram940_run48Rows.map Grid.ofRows
private theorem box17503_2_gram940_run48_eq : (box17503_2_gram940_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a25454a3a293a943a3914381a941849091803210)) = box17503_2_gram940_run48 := by decide +kernel

private def box17503_2_gram940_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram940_run48.bind (run row17503Orientation.signs 7 0x321032a882a521a551a4a25454a3))).map Grid.toRows)
private def box17503_2_gram940_run56 : Option (Grid 11) := box17503_2_gram940_run56Rows.map Grid.ofRows
private theorem box17503_2_gram940_run56_eq : (box17503_2_gram940_run48.bind (run row17503Orientation.signs 7 0x321032a882a521a551a4a25454a3)) = box17503_2_gram940_run56 := by decide +kernel

private theorem box17503_2_gram940_run : box17503_2_gram936_right.bind (run row17503Orientation.signs 63 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a451a4718387a184a140a1a081a941a031) = box17503_2_gram940_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a451a4718387a184a140a1a081a941a031 box17503_2_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a4 box17503_2_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3 box17503_2_gram940_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943 box17503_2_gram940_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a371 box17503_2_gram940_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a941923190312150 box17503_2_gram940_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a882a521a551a4a25454a3a293a943a3914381a941849091803210 box17503_2_gram940_run48_eq (box17503_2_gram940_run56_eq)))))))

def box17503_2_gram940 : Tree 11 := .close 63 0x321032a882a521a551a4a25454a3a293a943a3914381a94184909180321093a8905284914251a94192319031215095a893a891a451a4a94354a14381a37191a850a8a98551a495a384a37183a943504354a1438193a853a851a487a384a3a94354a193814381a37191a851a891a451a4718387a184a140a1a081a941a031
private theorem box17503_2_gram940_checked : box17503_2_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram936_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram940_run (by decide +kernel)

def box17503_2_gram936 : Tree 11 := .split 2 0xa0818031 1 10 (182595846254938) box17503_2_gram937 box17503_2_gram940
private theorem box17503_2_gram936_checked : box17503_2_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram936_run box17503_2_gram936_left_eq box17503_2_gram936_right_eq box17503_2_gram937_checked box17503_2_gram940_checked

private def box17503_2_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram935_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a39381a941a31091a891a4a981a0818031))).map Grid.toRows)
private def box17503_2_gram941_run0 : Option (Grid 11) := box17503_2_gram941_run0Rows.map Grid.ofRows
private theorem box17503_2_gram941_run0_eq : (box17503_2_gram935_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a39381a941a31091a891a4a981a0818031)) = box17503_2_gram941_run0 := by decide +kernel

private def box17503_2_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram941_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a3))).map Grid.toRows)
private def box17503_2_gram941_run8 : Option (Grid 11) := box17503_2_gram941_run8Rows.map Grid.ofRows
private theorem box17503_2_gram941_run8_eq : (box17503_2_gram941_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a3)) = box17503_2_gram941_run8 := by decide +kernel

private def box17503_2_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram941_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8))).map Grid.toRows)
private def box17503_2_gram941_run16 : Option (Grid 11) := box17503_2_gram941_run16Rows.map Grid.ofRows
private theorem box17503_2_gram941_run16_eq : (box17503_2_gram941_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8)) = box17503_2_gram941_run16 := by decide +kernel

private def box17503_2_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram941_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150))).map Grid.toRows)
private def box17503_2_gram941_run24 : Option (Grid 11) := box17503_2_gram941_run24Rows.map Grid.ofRows
private theorem box17503_2_gram941_run24_eq : (box17503_2_gram941_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a941923190312150)) = box17503_2_gram941_run24 := by decide +kernel

private theorem box17503_2_gram941_run : box17503_2_gram935_right.bind (run row17503Orientation.signs 32 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a39381a941a31091a891a4a981a0818031) = box17503_2_gram941_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a39381a941a31091a891a4a981a0818031 box17503_2_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a3 box17503_2_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8 box17503_2_gram941_run16_eq (box17503_2_gram941_run24_eq)))

def box17503_2_gram941 : Tree 11 := .close 32 0x931093a891a49052a94192319031215095a893a8a198519891a4a94191a850a8a98591a4503195a853a8519851a495a39381a941a31091a891a4a981a0818031
private theorem box17503_2_gram941_checked : box17503_2_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram935_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram941_run (by decide +kernel)

def box17503_2_gram935 : Tree 11 := .split 5 0x91a4a94191a453a891a8 1 8 (170531361739392) box17503_2_gram936 box17503_2_gram941
private theorem box17503_2_gram935_checked : box17503_2_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram933_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram935_run box17503_2_gram935_left_eq box17503_2_gram935_right_eq box17503_2_gram936_checked box17503_2_gram941_checked

def box17503_2_gram933 : Tree 11 := .split 1 0xa371 8 10 (-66392500394355) box17503_2_gram934 box17503_2_gram935
theorem box17503_2_gram933_checked : box17503_2_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram933_run box17503_2_gram933_left_eq box17503_2_gram933_right_eq box17503_2_gram934_checked box17503_2_gram935_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
