module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1843_right.bind (run row17503Orientation.signs 6 0x93819183938191a491838031))).map Grid.toRows)
private def box17503_10_gram1863_run0 : Option (Grid 11) := box17503_10_gram1863_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1863_run0_eq : (box17503_10_gram1843_right.bind (run row17503Orientation.signs 6 0x93819183938191a491838031)) = box17503_10_gram1863_run0 := by decide +kernel

private theorem box17503_10_gram1863_run : box17503_10_gram1843_right.bind (run row17503Orientation.signs 6 0x93819183938191a491838031) = box17503_10_gram1863_run0 :=
  box17503_10_gram1863_run0_eq

private def box17503_10_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1863_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1863_left : Option (Grid 11) := box17503_10_gram1863_leftRows.map Grid.ofRows
private theorem box17503_10_gram1863_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1863_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1863_left := by decide +kernel

private def box17503_10_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1863_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1863_right : Option (Grid 11) := box17503_10_gram1863_rightRows.map Grid.ofRows
private theorem box17503_10_gram1863_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1863_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1863_right := by decide +kernel

private def box17503_10_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1863_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a451a454a1a94195a851a891a49183a941))).map Grid.toRows)
private def box17503_10_gram1864_run0 : Option (Grid 11) := box17503_10_gram1864_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1864_run0_eq : (box17503_10_gram1863_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a451a454a1a94195a851a891a49183a941)) = box17503_10_gram1864_run0 := by decide +kernel

private def box17503_10_gram1864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1864_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a891a4))).map Grid.toRows)
private def box17503_10_gram1864_run8 : Option (Grid 11) := box17503_10_gram1864_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1864_run8_eq : (box17503_10_gram1864_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a891a4)) = box17503_10_gram1864_run8 := by decide +kernel

private theorem box17503_10_gram1864_run : box17503_10_gram1863_left.bind (run row17503Orientation.signs 13 0x93a8a941918393a891a451a454a1a94195a851a891a49183a941) = box17503_10_gram1864_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a941918393a891a451a454a1a94195a851a891a49183a941 box17503_10_gram1864_run0_eq (box17503_10_gram1864_run8_eq)

private def box17503_10_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1864_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1864_left : Option (Grid 11) := box17503_10_gram1864_leftRows.map Grid.ofRows
private theorem box17503_10_gram1864_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1864_run8 0 0 1 10 (161370278254329) false = box17503_10_gram1864_left := by decide +kernel

private def box17503_10_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1864_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1864_right : Option (Grid 11) := box17503_10_gram1864_rightRows.map Grid.ofRows
private theorem box17503_10_gram1864_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1864_run8 0 0 1 10 (161370278254329) true = box17503_10_gram1864_right := by decide +kernel

private def box17503_10_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1864_left.bind (run row17503Orientation.signs 8 0x503193a851a454a1a94191a451a4918354a193a853a851a884a1a371a941))).map Grid.toRows)
private def box17503_10_gram1865_run0 : Option (Grid 11) := box17503_10_gram1865_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1865_run0_eq : (box17503_10_gram1864_left.bind (run row17503Orientation.signs 8 0x503193a851a454a1a94191a451a4918354a193a853a851a884a1a371a941)) = box17503_10_gram1865_run0 := by decide +kernel

private def box17503_10_gram1865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1865_run0.bind (run row17503Orientation.signs 7 0x503193a851a454a1a94191a451a4))).map Grid.toRows)
private def box17503_10_gram1865_run8 : Option (Grid 11) := box17503_10_gram1865_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1865_run8_eq : (box17503_10_gram1865_run0.bind (run row17503Orientation.signs 7 0x503193a851a454a1a94191a451a4)) = box17503_10_gram1865_run8 := by decide +kernel

private theorem box17503_10_gram1865_run : box17503_10_gram1864_left.bind (run row17503Orientation.signs 15 0x503193a851a454a1a94191a451a4918354a193a853a851a884a1a371a941) = box17503_10_gram1865_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x503193a851a454a1a94191a451a4918354a193a853a851a884a1a371a941 box17503_10_gram1865_run0_eq (box17503_10_gram1865_run8_eq)

private def box17503_10_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1865_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1865_left : Option (Grid 11) := box17503_10_gram1865_leftRows.map Grid.ofRows
private theorem box17503_10_gram1865_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1865_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1865_left := by decide +kernel

private def box17503_10_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1865_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1865_right : Option (Grid 11) := box17503_10_gram1865_rightRows.map Grid.ofRows
private theorem box17503_10_gram1865_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1865_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1865_right := by decide +kernel

private def box17503_10_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1865_left.bind (run row17503Orientation.signs 8 0x50819183438193a884a1a38190318031))).map Grid.toRows)
private def box17503_10_gram1866_run0 : Option (Grid 11) := box17503_10_gram1866_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1866_run0_eq : (box17503_10_gram1865_left.bind (run row17503Orientation.signs 8 0x50819183438193a884a1a38190318031)) = box17503_10_gram1866_run0 := by decide +kernel

private theorem box17503_10_gram1866_run : box17503_10_gram1865_left.bind (run row17503Orientation.signs 8 0x50819183438193a884a1a38190318031) = box17503_10_gram1866_run0 :=
  box17503_10_gram1866_run0_eq

private def box17503_10_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1866_run0 0 0 8 10 (-17329054546780) false).map Grid.toRows)
private def box17503_10_gram1866_left : Option (Grid 11) := box17503_10_gram1866_leftRows.map Grid.ofRows
private theorem box17503_10_gram1866_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1866_run0 0 0 8 10 (-17329054546780) false = box17503_10_gram1866_left := by decide +kernel

private def box17503_10_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1866_run0 0 0 8 10 (-17329054546780) true).map Grid.toRows)
private def box17503_10_gram1866_right : Option (Grid 11) := box17503_10_gram1866_rightRows.map Grid.ofRows
private theorem box17503_10_gram1866_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1866_run0 0 0 8 10 (-17329054546780) true = box17503_10_gram1866_right := by decide +kernel

private def box17503_10_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1866_left.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a891a851a850a8a285a94340a1a381a081))).map Grid.toRows)
private def box17503_10_gram1867_run0 : Option (Grid 11) := box17503_10_gram1867_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1867_run0_eq : (box17503_10_gram1866_left.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a891a851a850a8a285a94340a1a381a081)) = box17503_10_gram1867_run0 := by decide +kernel

private def box17503_10_gram1867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1867_run0.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a8))).map Grid.toRows)
private def box17503_10_gram1867_run8 : Option (Grid 11) := box17503_10_gram1867_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1867_run8_eq : (box17503_10_gram1867_run0.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a8)) = box17503_10_gram1867_run8 := by decide +kernel

private def box17503_10_gram1867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1867_run8.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a2519541))).map Grid.toRows)
private def box17503_10_gram1867_run16 : Option (Grid 11) := box17503_10_gram1867_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1867_run16_eq : (box17503_10_gram1867_run8.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a2519541)) = box17503_10_gram1867_run16 := by decide +kernel

private def box17503_10_gram1867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1867_run16.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a980))).map Grid.toRows)
private def box17503_10_gram1867_run24 : Option (Grid 11) := box17503_10_gram1867_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1867_run24_eq : (box17503_10_gram1867_run16.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a980)) = box17503_10_gram1867_run24 := by decide +kernel

private def box17503_10_gram1867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1867_run24.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a4))).map Grid.toRows)
private def box17503_10_gram1867_run32 : Option (Grid 11) := box17503_10_gram1867_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1867_run32_eq : (box17503_10_gram1867_run24.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918093a890a8409891a4)) = box17503_10_gram1867_run32 := by decide +kernel

private def box17503_10_gram1867_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1867_run32.bind (run row17503Orientation.signs 5 0x80944093905240a14381))).map Grid.toRows)
private def box17503_10_gram1867_run40 : Option (Grid 11) := box17503_10_gram1867_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1867_run40_eq : (box17503_10_gram1867_run32.bind (run row17503Orientation.signs 5 0x80944093905240a14381)) = box17503_10_gram1867_run40 := by decide +kernel

private theorem box17503_10_gram1867_run : box17503_10_gram1866_left.bind (run row17503Orientation.signs 45 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a891a851a850a8a285a94340a1a381a081) = box17503_10_gram1867_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a891a851a850a8a285a94340a1a381a081 box17503_10_gram1867_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a8 box17503_10_gram1867_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a2519541 box17503_10_gram1867_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a980 box17503_10_gram1867_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905240a143819541a0418490918093a890a8409891a4 box17503_10_gram1867_run32_eq (box17503_10_gram1867_run40_eq)))))

def box17503_10_gram1867 : Tree 11 := .close 45 0x80944093905240a143819541a0418490918093a890a8409891a49052a9419541a98095a891a49052a98092859052954182a0928554a1a251954182a051a4918354a1a251215095a893a891a851a850a8a285a94340a1a381a081
private theorem box17503_10_gram1867_checked : box17503_10_gram1867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1866_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1867_run (by decide +kernel)

private def box17503_10_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1866_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a94195a893a891a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_10_gram1868_run0 : Option (Grid 11) := box17503_10_gram1868_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1868_run0_eq : (box17503_10_gram1866_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a94195a893a891a851a850a8a943a381a081)) = box17503_10_gram1868_run0 := by decide +kernel

private def box17503_10_gram1868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1868_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a941))).map Grid.toRows)
private def box17503_10_gram1868_run8 : Option (Grid 11) := box17503_10_gram1868_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1868_run8_eq : (box17503_10_gram1868_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a941)) = box17503_10_gram1868_run8 := by decide +kernel

private def box17503_10_gram1868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1868_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941))).map Grid.toRows)
private def box17503_10_gram1868_run16 : Option (Grid 11) := box17503_10_gram1868_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1868_run16_eq : (box17503_10_gram1868_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941)) = box17503_10_gram1868_run16 := by decide +kernel

private def box17503_10_gram1868_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1868_run16.bind (run row17503Orientation.signs 7 0x931093a890a891a49052a9419541))).map Grid.toRows)
private def box17503_10_gram1868_run24 : Option (Grid 11) := box17503_10_gram1868_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1868_run24_eq : (box17503_10_gram1868_run16.bind (run row17503Orientation.signs 7 0x931093a890a891a49052a9419541)) = box17503_10_gram1868_run24 := by decide +kernel

private theorem box17503_10_gram1868_run : box17503_10_gram1866_right.bind (run row17503Orientation.signs 31 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a94195a893a891a851a850a8a943a381a081) = box17503_10_gram1868_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a94195a893a891a851a850a8a943a381a081 box17503_10_gram1868_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a941 box17503_10_gram1868_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941 box17503_10_gram1868_run16_eq (box17503_10_gram1868_run24_eq)))

def box17503_10_gram1868 : Tree 11 := .close 31 0x931093a890a891a49052a9419541a980918091a890a8928590525081a941954182a091a851a4918354a1a251a94195a893a891a851a850a8a943a381a081
private theorem box17503_10_gram1868_checked : box17503_10_gram1868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1866_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1868_run (by decide +kernel)

def box17503_10_gram1866 : Tree 11 := .split 8 0x50819183438193a884a1a38190318031 8 10 (-17329054546780) box17503_10_gram1867 box17503_10_gram1868
private theorem box17503_10_gram1866_checked : box17503_10_gram1866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1865_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1866_run box17503_10_gram1866_left_eq box17503_10_gram1866_right_eq box17503_10_gram1867_checked box17503_10_gram1868_checked

private def box17503_10_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1865_right.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_10_gram1869_run0 : Option (Grid 11) := box17503_10_gram1869_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1869_run0_eq : (box17503_10_gram1865_right.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a94384a140a1a3814381a081508190318031)) = box17503_10_gram1869_run0 := by decide +kernel

private def box17503_10_gram1869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1869_run0.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a943))).map Grid.toRows)
private def box17503_10_gram1869_run8 : Option (Grid 11) := box17503_10_gram1869_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1869_run8_eq : (box17503_10_gram1869_run0.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a943)) = box17503_10_gram1869_run8 := by decide +kernel

private def box17503_10_gram1869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1869_run8.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251))).map Grid.toRows)
private def box17503_10_gram1869_run16 : Option (Grid 11) := box17503_10_gram1869_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1869_run16_eq : (box17503_10_gram1869_run8.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251)) = box17503_10_gram1869_run16 := by decide +kernel

private def box17503_10_gram1869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1869_run16.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180))).map Grid.toRows)
private def box17503_10_gram1869_run24 : Option (Grid 11) := box17503_10_gram1869_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1869_run24_eq : (box17503_10_gram1869_run16.bind (run row17503Orientation.signs 8 0x908440939052438192519541504184909180)) = box17503_10_gram1869_run24 := by decide +kernel

private def box17503_10_gram1869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1869_run24.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_10_gram1869_run32 : Option (Grid 11) := box17503_10_gram1869_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1869_run32_eq : (box17503_10_gram1869_run24.bind (run row17503Orientation.signs 1 0x9084)) = box17503_10_gram1869_run32 := by decide +kernel

private theorem box17503_10_gram1869_run : box17503_10_gram1865_right.bind (run row17503Orientation.signs 33 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a94384a140a1a3814381a081508190318031) = box17503_10_gram1869_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a94384a140a1a3814381a081508190318031 box17503_10_gram1869_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a943 box17503_10_gram1869_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251 box17503_10_gram1869_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x908440939052438192519541504184909180 box17503_10_gram1869_run24_eq (box17503_10_gram1869_run32_eq))))

def box17503_10_gram1869 : Tree 11 := .close 33 0x908440939052438192519541504184909180913093a890a84098905254a192a1a251a94195415031215051a891a49183a94384a140a1a3814381a081508190318031
private theorem box17503_10_gram1869_checked : box17503_10_gram1869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1865_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1869_run (by decide +kernel)

def box17503_10_gram1865 : Tree 11 := .split 15 0x503193a851a454a1a94191a451a4918354a193a853a851a884a1a371a941 1 8 (186794272551659) box17503_10_gram1866 box17503_10_gram1869
private theorem box17503_10_gram1865_checked : box17503_10_gram1865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1864_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1865_run box17503_10_gram1865_left_eq box17503_10_gram1865_right_eq box17503_10_gram1866_checked box17503_10_gram1869_checked

private def box17503_10_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1864_right.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a853a851a891a451a4918354a1a371a941))).map Grid.toRows)
private def box17503_10_gram1870_run0 : Option (Grid 11) := box17503_10_gram1870_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run0_eq : (box17503_10_gram1864_right.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a853a851a891a451a4918354a1a371a941)) = box17503_10_gram1870_run0 := by decide +kernel

private def box17503_10_gram1870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a8))).map Grid.toRows)
private def box17503_10_gram1870_run8 : Option (Grid 11) := box17503_10_gram1870_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run8_eq : (box17503_10_gram1870_run0.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a8)) = box17503_10_gram1870_run8 := by decide +kernel

private def box17503_10_gram1870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a8))).map Grid.toRows)
private def box17503_10_gram1870_run16 : Option (Grid 11) := box17503_10_gram1870_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run16_eq : (box17503_10_gram1870_run8.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a8)) = box17503_10_gram1870_run16 := by decide +kernel

private def box17503_10_gram1870_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a49183))).map Grid.toRows)
private def box17503_10_gram1870_run24 : Option (Grid 11) := box17503_10_gram1870_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run24_eq : (box17503_10_gram1870_run16.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a49183)) = box17503_10_gram1870_run24 := by decide +kernel

private def box17503_10_gram1870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a251))).map Grid.toRows)
private def box17503_10_gram1870_run32 : Option (Grid 11) := box17503_10_gram1870_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run32_eq : (box17503_10_gram1870_run24.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a251)) = box17503_10_gram1870_run32 := by decide +kernel

private def box17503_10_gram1870_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run32.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1))).map Grid.toRows)
private def box17503_10_gram1870_run40 : Option (Grid 11) := box17503_10_gram1870_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run40_eq : (box17503_10_gram1870_run32.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1)) = box17503_10_gram1870_run40 := by decide +kernel

private def box17503_10_gram1870_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run40.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041))).map Grid.toRows)
private def box17503_10_gram1870_run48 : Option (Grid 11) := box17503_10_gram1870_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run48_eq : (box17503_10_gram1870_run40.bind (run row17503Orientation.signs 8 0x409880944093905250a14381a05140519541a041)) = box17503_10_gram1870_run48 := by decide +kernel

private def box17503_10_gram1870_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1870_run48.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_10_gram1870_run56 : Option (Grid 11) := box17503_10_gram1870_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1870_run56_eq : (box17503_10_gram1870_run48.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_10_gram1870_run56 := by decide +kernel

private theorem box17503_10_gram1870_run : box17503_10_gram1864_right.bind (run row17503Orientation.signs 58 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a853a851a891a451a4918354a1a371a941) = box17503_10_gram1870_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a853a851a891a451a4918354a1a371a941 box17503_10_gram1870_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a8 box17503_10_gram1870_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a8 box17503_10_gram1870_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a49183 box17503_10_gram1870_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a251 box17503_10_gram1870_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1 box17503_10_gram1870_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x409880944093905250a14381a05140519541a041 box17503_10_gram1870_run48_eq (box17503_10_gram1870_run56_eq)))))))

def box17503_10_gram1870 : Tree 11 := .close 58 0x409880944093905250a14381a05140519541a041503184909130409884a59285905254a1954182a5928551a4918354a15081a25140519541215093a882a591a451a4918354a15081a251a94190315031215093a891a451a4918354a15081a941503193a853a851a891a451a4918354a1a371a941
private theorem box17503_10_gram1870_checked : box17503_10_gram1870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1864_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1870_run (by decide +kernel)

def box17503_10_gram1864 : Tree 11 := .split 13 0x93a8a941918393a891a451a454a1a94195a851a891a49183a941 1 10 (161370278254329) box17503_10_gram1865 box17503_10_gram1870
private theorem box17503_10_gram1864_checked : box17503_10_gram1864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1863_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1864_run box17503_10_gram1864_left_eq box17503_10_gram1864_right_eq box17503_10_gram1865_checked box17503_10_gram1870_checked

private def box17503_10_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1863_right.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4a154918354a195a853a851a8a9419031))).map Grid.toRows)
private def box17503_10_gram1871_run0 : Option (Grid 11) := box17503_10_gram1871_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run0_eq : (box17503_10_gram1863_right.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4a154918354a195a853a851a8a9419031)) = box17503_10_gram1871_run0 := by decide +kernel

private def box17503_10_gram1871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run0.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4))).map Grid.toRows)
private def box17503_10_gram1871_run8 : Option (Grid 11) := box17503_10_gram1871_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run8_eq : (box17503_10_gram1871_run0.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4)) = box17503_10_gram1871_run8 := by decide +kernel

private def box17503_10_gram1871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run8.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a1))).map Grid.toRows)
private def box17503_10_gram1871_run16 : Option (Grid 11) := box17503_10_gram1871_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run16_eq : (box17503_10_gram1871_run8.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a1)) = box17503_10_gram1871_run16 := by decide +kernel

private def box17503_10_gram1871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run16.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a8))).map Grid.toRows)
private def box17503_10_gram1871_run24 : Option (Grid 11) := box17503_10_gram1871_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run24_eq : (box17503_10_gram1871_run16.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a8)) = box17503_10_gram1871_run24 := by decide +kernel

private def box17503_10_gram1871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run24.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a1549183))).map Grid.toRows)
private def box17503_10_gram1871_run32 : Option (Grid 11) := box17503_10_gram1871_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run32_eq : (box17503_10_gram1871_run24.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a1549183)) = box17503_10_gram1871_run32 := by decide +kernel

private def box17503_10_gram1871_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run32.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4))).map Grid.toRows)
private def box17503_10_gram1871_run40 : Option (Grid 11) := box17503_10_gram1871_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run40_eq : (box17503_10_gram1871_run32.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4)) = box17503_10_gram1871_run40 := by decide +kernel

private def box17503_10_gram1871_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run40.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4))).map Grid.toRows)
private def box17503_10_gram1871_run48 : Option (Grid 11) := box17503_10_gram1871_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run48_eq : (box17503_10_gram1871_run40.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4)) = box17503_10_gram1871_run48 := by decide +kernel

private def box17503_10_gram1871_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run48.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a4))).map Grid.toRows)
private def box17503_10_gram1871_run56 : Option (Grid 11) := box17503_10_gram1871_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run56_eq : (box17503_10_gram1871_run48.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a1a371a94151a882a591a4)) = box17503_10_gram1871_run56 := by decide +kernel

private def box17503_10_gram1871_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_run56.bind (run row17503Orientation.signs 3 0x93a851a884a5))).map Grid.toRows)
private def box17503_10_gram1871_run64 : Option (Grid 11) := box17503_10_gram1871_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1871_run64_eq : (box17503_10_gram1871_run56.bind (run row17503Orientation.signs 3 0x93a851a884a5)) = box17503_10_gram1871_run64 := by decide +kernel

private theorem box17503_10_gram1871_run : box17503_10_gram1863_right.bind (run row17503Orientation.signs 67 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4a154918354a195a853a851a8a9419031) = box17503_10_gram1871_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4a154918354a195a853a851a8a9419031 box17503_10_gram1871_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4 box17503_10_gram1871_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a1 box17503_10_gram1871_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a8 box17503_10_gram1871_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a1549183 box17503_10_gram1871_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4 box17503_10_gram1871_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4 box17503_10_gram1871_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x93a851a884a551a4a15454a1a371a94151a882a591a4 box17503_10_gram1871_run56_eq (box17503_10_gram1871_run64_eq))))))))

private def box17503_10_gram1871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1871_run64 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1871_left : Option (Grid 11) := box17503_10_gram1871_leftRows.map Grid.ofRows
private theorem box17503_10_gram1871_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1871_run64 0 0 1 8 (186794272551659) false = box17503_10_gram1871_left := by decide +kernel

private def box17503_10_gram1871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1871_run64 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1871_right : Option (Grid 11) := box17503_10_gram1871_rightRows.map Grid.ofRows
private theorem box17503_10_gram1871_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1871_run64 0 0 1 8 (186794272551659) true = box17503_10_gram1871_right := by decide +kernel

private def box17503_10_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_left.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a1549183a94354a1a38143818031))).map Grid.toRows)
private def box17503_10_gram1872_run0 : Option (Grid 11) := box17503_10_gram1872_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run0_eq : (box17503_10_gram1871_left.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a1549183a94354a1a38143818031)) = box17503_10_gram1872_run0 := by decide +kernel

private def box17503_10_gram1872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run0.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8))).map Grid.toRows)
private def box17503_10_gram1872_run8 : Option (Grid 11) := box17503_10_gram1872_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run8_eq : (box17503_10_gram1872_run0.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8)) = box17503_10_gram1872_run8 := by decide +kernel

private def box17503_10_gram1872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run8.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4))).map Grid.toRows)
private def box17503_10_gram1872_run16 : Option (Grid 11) := box17503_10_gram1872_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run16_eq : (box17503_10_gram1872_run8.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4)) = box17503_10_gram1872_run16 := by decide +kernel

private def box17503_10_gram1872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run16.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154))).map Grid.toRows)
private def box17503_10_gram1872_run24 : Option (Grid 11) := box17503_10_gram1872_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run24_eq : (box17503_10_gram1872_run16.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154)) = box17503_10_gram1872_run24 := by decide +kernel

private def box17503_10_gram1872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run24.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381))).map Grid.toRows)
private def box17503_10_gram1872_run32 : Option (Grid 11) := box17503_10_gram1872_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run32_eq : (box17503_10_gram1872_run24.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381)) = box17503_10_gram1872_run32 := by decide +kernel

private def box17503_10_gram1872_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run32.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a8))).map Grid.toRows)
private def box17503_10_gram1872_run40 : Option (Grid 11) := box17503_10_gram1872_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run40_eq : (box17503_10_gram1872_run32.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a8)) = box17503_10_gram1872_run40 := by decide +kernel

private def box17503_10_gram1872_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run40.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a1549183))).map Grid.toRows)
private def box17503_10_gram1872_run48 : Option (Grid 11) := box17503_10_gram1872_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run48_eq : (box17503_10_gram1872_run40.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a1549183)) = box17503_10_gram1872_run48 := by decide +kernel

private def box17503_10_gram1872_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run48.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a94195412150))).map Grid.toRows)
private def box17503_10_gram1872_run56 : Option (Grid 11) := box17503_10_gram1872_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run56_eq : (box17503_10_gram1872_run48.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a94195412150)) = box17503_10_gram1872_run56 := by decide +kernel

private def box17503_10_gram1872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run56.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4))).map Grid.toRows)
private def box17503_10_gram1872_run64 : Option (Grid 11) := box17503_10_gram1872_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run64_eq : (box17503_10_gram1872_run56.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4)) = box17503_10_gram1872_run64 := by decide +kernel

private def box17503_10_gram1872_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run64.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081))).map Grid.toRows)
private def box17503_10_gram1872_run72 : Option (Grid 11) := box17503_10_gram1872_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run72_eq : (box17503_10_gram1872_run64.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081)) = box17503_10_gram1872_run72 := by decide +kernel

private def box17503_10_gram1872_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run72.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8))).map Grid.toRows)
private def box17503_10_gram1872_run80 : Option (Grid 11) := box17503_10_gram1872_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run80_eq : (box17503_10_gram1872_run72.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8)) = box17503_10_gram1872_run80 := by decide +kernel

private def box17503_10_gram1872_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run80.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a1549052))).map Grid.toRows)
private def box17503_10_gram1872_run88 : Option (Grid 11) := box17503_10_gram1872_run88Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run88_eq : (box17503_10_gram1872_run80.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a1549052)) = box17503_10_gram1872_run88 := by decide +kernel

private def box17503_10_gram1872_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run88.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a8))).map Grid.toRows)
private def box17503_10_gram1872_run96 : Option (Grid 11) := box17503_10_gram1872_run96Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run96_eq : (box17503_10_gram1872_run88.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a8)) = box17503_10_gram1872_run96 := by decide +kernel

private def box17503_10_gram1872_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run96.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a081))).map Grid.toRows)
private def box17503_10_gram1872_run104 : Option (Grid 11) := box17503_10_gram1872_run104Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run104_eq : (box17503_10_gram1872_run96.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a081)) = box17503_10_gram1872_run104 := by decide +kernel

private def box17503_10_gram1872_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run104.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8))).map Grid.toRows)
private def box17503_10_gram1872_run112 : Option (Grid 11) := box17503_10_gram1872_run112Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run112_eq : (box17503_10_gram1872_run104.bind (run row17503Orientation.signs 8 0x905250a192519541a0419180215095a851a890a8)) = box17503_10_gram1872_run112 := by decide +kernel

private def box17503_10_gram1872_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1872_run112.bind (run row17503Orientation.signs 2 0x905250a1))).map Grid.toRows)
private def box17503_10_gram1872_run120 : Option (Grid 11) := box17503_10_gram1872_run120Rows.map Grid.ofRows
private theorem box17503_10_gram1872_run120_eq : (box17503_10_gram1872_run112.bind (run row17503Orientation.signs 2 0x905250a1)) = box17503_10_gram1872_run120 := by decide +kernel

private theorem box17503_10_gram1872_run : box17503_10_gram1871_left.bind (run row17503Orientation.signs 122 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a1549183a94354a1a38143818031) = box17503_10_gram1872_run120 :=
  run_from_eq row17503Orientation.signs 8 114 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a1549183a94354a1a38143818031 box17503_10_gram1872_run0_eq (run_from_eq row17503Orientation.signs 8 106 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8 box17503_10_gram1872_run8_eq (run_from_eq row17503Orientation.signs 8 98 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4 box17503_10_gram1872_run16_eq (run_from_eq row17503Orientation.signs 8 90 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154 box17503_10_gram1872_run24_eq (run_from_eq row17503Orientation.signs 8 82 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381 box17503_10_gram1872_run32_eq (run_from_eq row17503Orientation.signs 8 74 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a8 box17503_10_gram1872_run40_eq (run_from_eq row17503Orientation.signs 8 66 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a1549183 box17503_10_gram1872_run48_eq (run_from_eq row17503Orientation.signs 8 58 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a94195412150 box17503_10_gram1872_run56_eq (run_from_eq row17503Orientation.signs 8 50 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4 box17503_10_gram1872_run64_eq (run_from_eq row17503Orientation.signs 8 42 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081 box17503_10_gram1872_run72_eq (run_from_eq row17503Orientation.signs 8 34 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8 box17503_10_gram1872_run80_eq (run_from_eq row17503Orientation.signs 8 26 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a1549052 box17503_10_gram1872_run88_eq (run_from_eq row17503Orientation.signs 8 18 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a8 box17503_10_gram1872_run96_eq (run_from_eq row17503Orientation.signs 8 10 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a081 box17503_10_gram1872_run104_eq (run_from_eq row17503Orientation.signs 8 2 0x905250a192519541a0419180215095a851a890a8 box17503_10_gram1872_run112_eq (box17503_10_gram1872_run120_eq)))))))))))))))

def box17503_10_gram1872 : Tree 11 := .close 122 0x905250a192519541a0419180215095a851a890a8409891a4a1545092905284a154a1a08150819251a9419541a9809180215095a851a890a850a8a09891a451a4a154905254a1a0815081a9419541a98091a851a8928551a4a1549183905254a1a0815081a941954193a891a851a882a5928551a4a154918354a1a381a251a9419541215093a891a851a850a882a551a4a154918354a1a381a0815081a251a941215093a891a851a850a851a4a154918354a1a381a0815081a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a851a4a1549183a94354a1a38143818031
private theorem box17503_10_gram1872_checked : box17503_10_gram1872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1871_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1872_run (by decide +kernel)

private def box17503_10_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1871_right.bind (run row17503Orientation.signs 8 0x9043905240a1438184519251a05195415031215093a851a8a3859285a1859183a9439543a3815381438150815031))).map Grid.toRows)
private def box17503_10_gram1873_run0 : Option (Grid 11) := box17503_10_gram1873_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1873_run0_eq : (box17503_10_gram1871_right.bind (run row17503Orientation.signs 8 0x9043905240a1438184519251a05195415031215093a851a8a3859285a1859183a9439543a3815381438150815031)) = box17503_10_gram1873_run0 := by decide +kernel

private def box17503_10_gram1873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1873_run0.bind (run row17503Orientation.signs 8 0x9043905240a1438184519251a05195415031215093a851a8a3859285a185))).map Grid.toRows)
private def box17503_10_gram1873_run8 : Option (Grid 11) := box17503_10_gram1873_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1873_run8_eq : (box17503_10_gram1873_run0.bind (run row17503Orientation.signs 8 0x9043905240a1438184519251a05195415031215093a851a8a3859285a185)) = box17503_10_gram1873_run8 := by decide +kernel

private def box17503_10_gram1873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1873_run8.bind (run row17503Orientation.signs 7 0x9043905240a1438184519251a051))).map Grid.toRows)
private def box17503_10_gram1873_run16 : Option (Grid 11) := box17503_10_gram1873_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1873_run16_eq : (box17503_10_gram1873_run8.bind (run row17503Orientation.signs 7 0x9043905240a1438184519251a051)) = box17503_10_gram1873_run16 := by decide +kernel

private theorem box17503_10_gram1873_run : box17503_10_gram1871_right.bind (run row17503Orientation.signs 23 0x9043905240a1438184519251a05195415031215093a851a8a3859285a1859183a9439543a3815381438150815031) = box17503_10_gram1873_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9043905240a1438184519251a05195415031215093a851a8a3859285a1859183a9439543a3815381438150815031 box17503_10_gram1873_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9043905240a1438184519251a05195415031215093a851a8a3859285a185 box17503_10_gram1873_run8_eq (box17503_10_gram1873_run16_eq))

def box17503_10_gram1873 : Tree 11 := .close 23 0x9043905240a1438184519251a05195415031215093a851a8a3859285a1859183a9439543a3815381438150815031
private theorem box17503_10_gram1873_checked : box17503_10_gram1873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1871_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1873_run (by decide +kernel)

def box17503_10_gram1871 : Tree 11 := .split 67 0x93a851a884a551a4a15454a1a371a94151a882a591a451a4a154918354a1a94193a851a851a4a154918354a1a94193a851a891a451a4a15454a1a94151a891a451a4a154918354a1a371a25151a851a4a15454a193a851a851a4a15454a151a851a4a15454a151a851a4a15454a1a94151a891a451a4a154918354a195a853a851a8a9419031 1 8 (186794272551659) box17503_10_gram1872 box17503_10_gram1873
private theorem box17503_10_gram1871_checked : box17503_10_gram1871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1863_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1871_run box17503_10_gram1871_left_eq box17503_10_gram1871_right_eq box17503_10_gram1872_checked box17503_10_gram1873_checked

def box17503_10_gram1863 : Tree 11 := .split 6 0x93819183938191a491838031 8 10 (-11066392646451) box17503_10_gram1864 box17503_10_gram1871
theorem box17503_10_gram1863_checked : box17503_10_gram1863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1843_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1863_run box17503_10_gram1863_left_eq box17503_10_gram1863_right_eq box17503_10_gram1864_checked box17503_10_gram1871_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
