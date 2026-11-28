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
private def box17503_15_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2321_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381904191a451a49183a371))).map Grid.toRows)
private def box17503_15_gram2349_run0 : Option (Grid 11) := box17503_15_gram2349_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2349_run0_eq : (box17503_15_gram2321_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381904191a451a49183a371)) = box17503_15_gram2349_run0 := by decide +kernel

private def box17503_15_gram2349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2349_run0.bind (run row17503Orientation.signs 4 0x9183938191839381))).map Grid.toRows)
private def box17503_15_gram2349_run8 : Option (Grid 11) := box17503_15_gram2349_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2349_run8_eq : (box17503_15_gram2349_run0.bind (run row17503Orientation.signs 4 0x9183938191839381)) = box17503_15_gram2349_run8 := by decide +kernel

private theorem box17503_15_gram2349_run : box17503_15_gram2321_right.bind (run row17503Orientation.signs 12 0x9183938191839381918393814381904191a451a49183a371) = box17503_15_gram2349_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9183938191839381918393814381904191a451a49183a371 box17503_15_gram2349_run0_eq (box17503_15_gram2349_run8_eq)

private def box17503_15_gram2349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2349_run8 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2349_left : Option (Grid 11) := box17503_15_gram2349_leftRows.map Grid.ofRows
private theorem box17503_15_gram2349_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2349_run8 0 0 8 10 (-16915968338578) false = box17503_15_gram2349_left := by decide +kernel

private def box17503_15_gram2349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2349_run8 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2349_right : Option (Grid 11) := box17503_15_gram2349_rightRows.map Grid.ofRows
private theorem box17503_15_gram2349_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2349_run8 0 0 8 10 (-16915968338578) true = box17503_15_gram2349_right := by decide +kernel

private def box17503_15_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2349_left.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_15_gram2350_run0 : Option (Grid 11) := box17503_15_gram2350_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2350_run0_eq : (box17503_15_gram2349_left.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_15_gram2350_run0 := by decide +kernel

private theorem box17503_15_gram2350_run : box17503_15_gram2349_left.bind (run row17503Orientation.signs 1 0x95a8) = box17503_15_gram2350_run0 :=
  box17503_15_gram2350_run0_eq

private def box17503_15_gram2350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2350_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2350_left : Option (Grid 11) := box17503_15_gram2350_leftRows.map Grid.ofRows
private theorem box17503_15_gram2350_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2350_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2350_left := by decide +kernel

private def box17503_15_gram2350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2350_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2350_right : Option (Grid 11) := box17503_15_gram2350_rightRows.map Grid.ofRows
private theorem box17503_15_gram2350_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2350_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2350_right := by decide +kernel

private def box17503_15_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2350_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2351_run0 : Option (Grid 11) := box17503_15_gram2351_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2351_run0_eq : (box17503_15_gram2350_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2351_run0 := by decide +kernel

private theorem box17503_15_gram2351_run : box17503_15_gram2350_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2351_run0 :=
  box17503_15_gram2351_run0_eq

private def box17503_15_gram2351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2351_run0 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2351_left : Option (Grid 11) := box17503_15_gram2351_leftRows.map Grid.ofRows
private theorem box17503_15_gram2351_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2351_run0 0 0 1 10 (145841692991968) false = box17503_15_gram2351_left := by decide +kernel

private def box17503_15_gram2351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2351_run0 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2351_right : Option (Grid 11) := box17503_15_gram2351_rightRows.map Grid.ofRows
private theorem box17503_15_gram2351_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2351_run0 0 0 1 10 (145841692991968) true = box17503_15_gram2351_right := by decide +kernel

private def box17503_15_gram2352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2351_left.bind (run row17503Orientation.signs 8 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a854a1438153a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_15_gram2352_run0 : Option (Grid 11) := box17503_15_gram2352_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2352_run0_eq : (box17503_15_gram2351_left.bind (run row17503Orientation.signs 8 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a854a1438153a851a8918484a1a381a941)) = box17503_15_gram2352_run0 := by decide +kernel

private def box17503_15_gram2352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2352_run0.bind (run row17503Orientation.signs 8 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a8))).map Grid.toRows)
private def box17503_15_gram2352_run8 : Option (Grid 11) := box17503_15_gram2352_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2352_run8_eq : (box17503_15_gram2352_run0.bind (run row17503Orientation.signs 8 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a8)) = box17503_15_gram2352_run8 := by decide +kernel

private def box17503_15_gram2352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2352_run8.bind (run row17503Orientation.signs 8 0x9183612093a8a9412130325491834251213093a83254))).map Grid.toRows)
private def box17503_15_gram2352_run16 : Option (Grid 11) := box17503_15_gram2352_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2352_run16_eq : (box17503_15_gram2352_run8.bind (run row17503Orientation.signs 8 0x9183612093a8a9412130325491834251213093a83254)) = box17503_15_gram2352_run16 := by decide +kernel

private def box17503_15_gram2352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2352_run16.bind (run row17503Orientation.signs 3 0x9183612093a8))).map Grid.toRows)
private def box17503_15_gram2352_run24 : Option (Grid 11) := box17503_15_gram2352_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2352_run24_eq : (box17503_15_gram2352_run16.bind (run row17503Orientation.signs 3 0x9183612093a8)) = box17503_15_gram2352_run24 := by decide +kernel

private theorem box17503_15_gram2352_run : box17503_15_gram2351_left.bind (run row17503Orientation.signs 27 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a854a1438153a851a8918484a1a381a941) = box17503_15_gram2352_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a854a1438153a851a8918484a1a381a941 box17503_15_gram2352_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a8 box17503_15_gram2352_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9183612093a8a9412130325491834251213093a83254 box17503_15_gram2352_run16_eq (box17503_15_gram2352_run24_eq)))

private def box17503_15_gram2352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2352_run24 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2352_left : Option (Grid 11) := box17503_15_gram2352_leftRows.map Grid.ofRows
private theorem box17503_15_gram2352_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2352_run24 0 0 8 10 (-23055288560168) false = box17503_15_gram2352_left := by decide +kernel

private def box17503_15_gram2352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2352_run24 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2352_right : Option (Grid 11) := box17503_15_gram2352_rightRows.map Grid.ofRows
private theorem box17503_15_gram2352_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2352_run24 0 0 8 10 (-23055288560168) true = box17503_15_gram2352_right := by decide +kernel

private def box17503_15_gram2353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2352_left.bind (run row17503Orientation.signs 4 0x54a153a851a884a1))).map Grid.toRows)
private def box17503_15_gram2353_run0 : Option (Grid 11) := box17503_15_gram2353_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2353_run0_eq : (box17503_15_gram2352_left.bind (run row17503Orientation.signs 4 0x54a153a851a884a1)) = box17503_15_gram2353_run0 := by decide +kernel

private theorem box17503_15_gram2353_run : box17503_15_gram2352_left.bind (run row17503Orientation.signs 4 0x54a153a851a884a1) = box17503_15_gram2353_run0 :=
  box17503_15_gram2353_run0_eq

private def box17503_15_gram2353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2353_run0 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram2353_left : Option (Grid 11) := box17503_15_gram2353_leftRows.map Grid.ofRows
private theorem box17503_15_gram2353_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2353_run0 0 0 1 8 (183193870188513) false = box17503_15_gram2353_left := by decide +kernel

private def box17503_15_gram2353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2353_run0 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram2353_right : Option (Grid 11) := box17503_15_gram2353_rightRows.map Grid.ofRows
private theorem box17503_15_gram2353_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2353_run0 0 0 1 8 (183193870188513) true = box17503_15_gram2353_right := by decide +kernel

private def box17503_15_gram2354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2353_left.bind (run row17503Orientation.signs 8 0x905292519231215095a891a890a850a8a9439543a3814381a081))).map Grid.toRows)
private def box17503_15_gram2354_run0 : Option (Grid 11) := box17503_15_gram2354_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2354_run0_eq : (box17503_15_gram2353_left.bind (run row17503Orientation.signs 8 0x905292519231215095a891a890a850a8a9439543a3814381a081)) = box17503_15_gram2354_run0 := by decide +kernel

private def box17503_15_gram2354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2354_run0.bind (run row17503Orientation.signs 5 0x905292519231215095a8))).map Grid.toRows)
private def box17503_15_gram2354_run8 : Option (Grid 11) := box17503_15_gram2354_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2354_run8_eq : (box17503_15_gram2354_run0.bind (run row17503Orientation.signs 5 0x905292519231215095a8)) = box17503_15_gram2354_run8 := by decide +kernel

private theorem box17503_15_gram2354_run : box17503_15_gram2353_left.bind (run row17503Orientation.signs 13 0x905292519231215095a891a890a850a8a9439543a3814381a081) = box17503_15_gram2354_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292519231215095a891a890a850a8a9439543a3814381a081 box17503_15_gram2354_run0_eq (box17503_15_gram2354_run8_eq)

def box17503_15_gram2354 : Tree 11 := .close 13 0x905292519231215095a891a890a850a8a9439543a3814381a081
private theorem box17503_15_gram2354_checked : box17503_15_gram2354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2353_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2354_run (by decide +kernel)

private def box17503_15_gram2355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2353_right.bind (run row17503Orientation.signs 8 0x9052923195a891a890a850a8a9439543a3814381a081))).map Grid.toRows)
private def box17503_15_gram2355_run0 : Option (Grid 11) := box17503_15_gram2355_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2355_run0_eq : (box17503_15_gram2353_right.bind (run row17503Orientation.signs 8 0x9052923195a891a890a850a8a9439543a3814381a081)) = box17503_15_gram2355_run0 := by decide +kernel

private def box17503_15_gram2355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2355_run0.bind (run row17503Orientation.signs 3 0x9052923195a8))).map Grid.toRows)
private def box17503_15_gram2355_run8 : Option (Grid 11) := box17503_15_gram2355_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2355_run8_eq : (box17503_15_gram2355_run0.bind (run row17503Orientation.signs 3 0x9052923195a8)) = box17503_15_gram2355_run8 := by decide +kernel

private theorem box17503_15_gram2355_run : box17503_15_gram2353_right.bind (run row17503Orientation.signs 11 0x9052923195a891a890a850a8a9439543a3814381a081) = box17503_15_gram2355_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9052923195a891a890a850a8a9439543a3814381a081 box17503_15_gram2355_run0_eq (box17503_15_gram2355_run8_eq)

def box17503_15_gram2355 : Tree 11 := .close 11 0x9052923195a891a890a850a8a9439543a3814381a081
private theorem box17503_15_gram2355_checked : box17503_15_gram2355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2353_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2355_run (by decide +kernel)

def box17503_15_gram2353 : Tree 11 := .split 4 0x54a153a851a884a1 1 8 (183193870188513) box17503_15_gram2354 box17503_15_gram2355
private theorem box17503_15_gram2353_checked : box17503_15_gram2353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2352_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2353_run box17503_15_gram2353_left_eq box17503_15_gram2353_right_eq box17503_15_gram2354_checked box17503_15_gram2355_checked

private def box17503_15_gram2356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2352_right.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a8439882a5918487a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2356_run0 : Option (Grid 11) := box17503_15_gram2356_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2356_run0_eq : (box17503_15_gram2352_right.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a8439882a5918487a384a140a1a381a081a941)) = box17503_15_gram2356_run0 := by decide +kernel

private def box17503_15_gram2356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2356_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a84398))).map Grid.toRows)
private def box17503_15_gram2356_run8 : Option (Grid 11) := box17503_15_gram2356_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2356_run8_eq : (box17503_15_gram2356_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a84398)) = box17503_15_gram2356_run8 := by decide +kernel

private def box17503_15_gram2356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2356_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251))).map Grid.toRows)
private def box17503_15_gram2356_run16 : Option (Grid 11) := box17503_15_gram2356_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2356_run16_eq : (box17503_15_gram2356_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251)) = box17503_15_gram2356_run16 := by decide +kernel

private def box17503_15_gram2356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2356_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a94195412130))).map Grid.toRows)
private def box17503_15_gram2356_run24 : Option (Grid 11) := box17503_15_gram2356_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2356_run24_eq : (box17503_15_gram2356_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a0418490918090a84098906292514051a94195412130)) = box17503_15_gram2356_run24 := by decide +kernel

private def box17503_15_gram2356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2356_run24.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a04184909180))).map Grid.toRows)
private def box17503_15_gram2356_run32 : Option (Grid 11) := box17503_15_gram2356_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2356_run32_eq : (box17503_15_gram2356_run24.bind (run row17503Orientation.signs 8 0x8094905250a140a19541a04184909180)) = box17503_15_gram2356_run32 := by decide +kernel

private theorem box17503_15_gram2356_run : box17503_15_gram2352_right.bind (run row17503Orientation.signs 40 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a8439882a5918487a384a140a1a381a081a941) = box17503_15_gram2356_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a8439882a5918487a384a140a1a381a081a941 box17503_15_gram2356_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a84398 box17503_15_gram2356_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251 box17503_15_gram2356_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905250a140a19541a0418490918090a84098906292514051a94195412130 box17503_15_gram2356_run24_eq (box17503_15_gram2356_run32_eq))))

def box17503_15_gram2356 : Tree 11 := .close 40 0x8094905250a140a19541a0418490918090a84098906292514051a9419541213090a8928532546054918354a165714251954195a875a893a853a851a850a8439882a5918487a384a140a1a381a081a941
private theorem box17503_15_gram2356_checked : box17503_15_gram2356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2352_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2356_run (by decide +kernel)

def box17503_15_gram2352 : Tree 11 := .split 27 0x9183612093a8a9412130325491834251213093a83254a2514251a941213032549183425193a854a1438153a851a8918484a1a381a941 8 10 (-23055288560168) box17503_15_gram2353 box17503_15_gram2356
private theorem box17503_15_gram2352_checked : box17503_15_gram2352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2351_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2352_run box17503_15_gram2352_left_eq box17503_15_gram2352_right_eq box17503_15_gram2353_checked box17503_15_gram2356_checked

private def box17503_15_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2351_right.bind (run row17503Orientation.signs 8 0x5081a2519541213051a432549183425193a8a94354a1438193a853a851a851a487a184a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2357_run0 : Option (Grid 11) := box17503_15_gram2357_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2357_run0_eq : (box17503_15_gram2351_right.bind (run row17503Orientation.signs 8 0x5081a2519541213051a432549183425193a8a94354a1438193a853a851a851a487a184a1a381a081a941)) = box17503_15_gram2357_run0 := by decide +kernel

private def box17503_15_gram2357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2357_run0.bind (run row17503Orientation.signs 8 0x5081a2519541213051a432549183425193a8a94354a1438193a8))).map Grid.toRows)
private def box17503_15_gram2357_run8 : Option (Grid 11) := box17503_15_gram2357_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2357_run8_eq : (box17503_15_gram2357_run0.bind (run row17503Orientation.signs 8 0x5081a2519541213051a432549183425193a8a94354a1438193a8)) = box17503_15_gram2357_run8 := by decide +kernel

private def box17503_15_gram2357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2357_run8.bind (run row17503Orientation.signs 5 0x5081a2519541213051a4))).map Grid.toRows)
private def box17503_15_gram2357_run16 : Option (Grid 11) := box17503_15_gram2357_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2357_run16_eq : (box17503_15_gram2357_run8.bind (run row17503Orientation.signs 5 0x5081a2519541213051a4)) = box17503_15_gram2357_run16 := by decide +kernel

private theorem box17503_15_gram2357_run : box17503_15_gram2351_right.bind (run row17503Orientation.signs 21 0x5081a2519541213051a432549183425193a8a94354a1438193a853a851a851a487a184a1a381a081a941) = box17503_15_gram2357_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5081a2519541213051a432549183425193a8a94354a1438193a853a851a851a487a184a1a381a081a941 box17503_15_gram2357_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5081a2519541213051a432549183425193a8a94354a1438193a8 box17503_15_gram2357_run8_eq (box17503_15_gram2357_run16_eq))

private def box17503_15_gram2357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2357_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2357_left : Option (Grid 11) := box17503_15_gram2357_leftRows.map Grid.ofRows
private theorem box17503_15_gram2357_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2357_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2357_left := by decide +kernel

private def box17503_15_gram2357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2357_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2357_right : Option (Grid 11) := box17503_15_gram2357_rightRows.map Grid.ofRows
private theorem box17503_15_gram2357_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2357_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2357_right := by decide +kernel

private def box17503_15_gram2358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2357_left.bind (run row17503Orientation.signs 8 0xa8418490905295a890a89285a943954354a1438153a850a882a584a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2358_run0 : Option (Grid 11) := box17503_15_gram2358_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2358_run0_eq : (box17503_15_gram2357_left.bind (run row17503Orientation.signs 8 0xa8418490905295a890a89285a943954354a1438153a850a882a584a140a1a381a081)) = box17503_15_gram2358_run0 := by decide +kernel

private def box17503_15_gram2358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2358_run0.bind (run row17503Orientation.signs 8 0xa8418490905295a890a89285a943954354a1))).map Grid.toRows)
private def box17503_15_gram2358_run8 : Option (Grid 11) := box17503_15_gram2358_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2358_run8_eq : (box17503_15_gram2358_run0.bind (run row17503Orientation.signs 8 0xa8418490905295a890a89285a943954354a1)) = box17503_15_gram2358_run8 := by decide +kernel

private def box17503_15_gram2358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2358_run8.bind (run row17503Orientation.signs 1 0xa841))).map Grid.toRows)
private def box17503_15_gram2358_run16 : Option (Grid 11) := box17503_15_gram2358_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2358_run16_eq : (box17503_15_gram2358_run8.bind (run row17503Orientation.signs 1 0xa841)) = box17503_15_gram2358_run16 := by decide +kernel

private theorem box17503_15_gram2358_run : box17503_15_gram2357_left.bind (run row17503Orientation.signs 17 0xa8418490905295a890a89285a943954354a1438153a850a882a584a140a1a381a081) = box17503_15_gram2358_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa8418490905295a890a89285a943954354a1438153a850a882a584a140a1a381a081 box17503_15_gram2358_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa8418490905295a890a89285a943954354a1 box17503_15_gram2358_run8_eq (box17503_15_gram2358_run16_eq))

def box17503_15_gram2358 : Tree 11 := .close 17 0xa8418490905295a890a89285a943954354a1438153a850a882a584a140a1a381a081
private theorem box17503_15_gram2358_checked : box17503_15_gram2358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2357_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2358_run (by decide +kernel)

private def box17503_15_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2357_right.bind (run row17503Orientation.signs 8 0x849090629251405195412150605454a16571405195a875a851a890a850a89285918487a384a1a08182a0))).map Grid.toRows)
private def box17503_15_gram2359_run0 : Option (Grid 11) := box17503_15_gram2359_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2359_run0_eq : (box17503_15_gram2357_right.bind (run row17503Orientation.signs 8 0x849090629251405195412150605454a16571405195a875a851a890a850a89285918487a384a1a08182a0)) = box17503_15_gram2359_run0 := by decide +kernel

private def box17503_15_gram2359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2359_run0.bind (run row17503Orientation.signs 8 0x849090629251405195412150605454a16571405195a875a851a8))).map Grid.toRows)
private def box17503_15_gram2359_run8 : Option (Grid 11) := box17503_15_gram2359_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2359_run8_eq : (box17503_15_gram2359_run0.bind (run row17503Orientation.signs 8 0x849090629251405195412150605454a16571405195a875a851a8)) = box17503_15_gram2359_run8 := by decide +kernel

private def box17503_15_gram2359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2359_run8.bind (run row17503Orientation.signs 5 0x84909062925140519541))).map Grid.toRows)
private def box17503_15_gram2359_run16 : Option (Grid 11) := box17503_15_gram2359_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2359_run16_eq : (box17503_15_gram2359_run8.bind (run row17503Orientation.signs 5 0x84909062925140519541)) = box17503_15_gram2359_run16 := by decide +kernel

private theorem box17503_15_gram2359_run : box17503_15_gram2357_right.bind (run row17503Orientation.signs 21 0x849090629251405195412150605454a16571405195a875a851a890a850a89285918487a384a1a08182a0) = box17503_15_gram2359_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x849090629251405195412150605454a16571405195a875a851a890a850a89285918487a384a1a08182a0 box17503_15_gram2359_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x849090629251405195412150605454a16571405195a875a851a8 box17503_15_gram2359_run8_eq (box17503_15_gram2359_run16_eq))

def box17503_15_gram2359 : Tree 11 := .close 21 0x849090629251405195412150605454a16571405195a875a851a890a850a89285918487a384a1a08182a0
private theorem box17503_15_gram2359_checked : box17503_15_gram2359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2357_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2359_run (by decide +kernel)

def box17503_15_gram2357 : Tree 11 := .split 21 0x5081a2519541213051a432549183425193a8a94354a1438193a853a851a851a487a184a1a381a081a941 8 10 (-23055288560168) box17503_15_gram2358 box17503_15_gram2359
private theorem box17503_15_gram2357_checked : box17503_15_gram2357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2351_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2357_run box17503_15_gram2357_left_eq box17503_15_gram2357_right_eq box17503_15_gram2358_checked box17503_15_gram2359_checked

def box17503_15_gram2351 : Tree 11 := .split 1 0x8031 1 10 (145841692991968) box17503_15_gram2352 box17503_15_gram2357
private theorem box17503_15_gram2351_checked : box17503_15_gram2351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2350_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2351_run box17503_15_gram2351_left_eq box17503_15_gram2351_right_eq box17503_15_gram2352_checked box17503_15_gram2357_checked

private def box17503_15_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2350_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a882a554a1a251a94191a851a8a38150818031))).map Grid.toRows)
private def box17503_15_gram2360_run0 : Option (Grid 11) := box17503_15_gram2360_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2360_run0_eq : (box17503_15_gram2350_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a882a554a1a251a94191a851a8a38150818031)) = box17503_15_gram2360_run0 := by decide +kernel

private def box17503_15_gram2360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2360_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a882a5))).map Grid.toRows)
private def box17503_15_gram2360_run8 : Option (Grid 11) := box17503_15_gram2360_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2360_run8_eq : (box17503_15_gram2360_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a882a5)) = box17503_15_gram2360_run8 := by decide +kernel

private theorem box17503_15_gram2360_run : box17503_15_gram2350_right.bind (run row17503Orientation.signs 14 0x918393a8a941918393a882a554a1a251a94191a851a8a38150818031) = box17503_15_gram2360_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a8a941918393a882a554a1a251a94191a851a8a38150818031 box17503_15_gram2360_run0_eq (box17503_15_gram2360_run8_eq)

private def box17503_15_gram2360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2360_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2360_left : Option (Grid 11) := box17503_15_gram2360_leftRows.map Grid.ofRows
private theorem box17503_15_gram2360_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2360_run8 0 0 1 10 (145841692991968) false = box17503_15_gram2360_left := by decide +kernel

private def box17503_15_gram2360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2360_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2360_right : Option (Grid 11) := box17503_15_gram2360_rightRows.map Grid.ofRows
private theorem box17503_15_gram2360_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2360_run8 0 0 1 10 (145841692991968) true = box17503_15_gram2360_right := by decide +kernel

private def box17503_15_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2360_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a890a850a884a140a1a381a081a9419541))).map Grid.toRows)
private def box17503_15_gram2361_run0 : Option (Grid 11) := box17503_15_gram2361_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2361_run0_eq : (box17503_15_gram2360_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a890a850a884a140a1a381a081a9419541)) = box17503_15_gram2361_run0 := by decide +kernel

private def box17503_15_gram2361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2361_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a8))).map Grid.toRows)
private def box17503_15_gram2361_run8 : Option (Grid 11) := box17503_15_gram2361_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2361_run8_eq : (box17503_15_gram2361_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a8)) = box17503_15_gram2361_run8 := by decide +kernel

private def box17503_15_gram2361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2361_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04184904098928590529541))).map Grid.toRows)
private def box17503_15_gram2361_run16 : Option (Grid 11) := box17503_15_gram2361_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2361_run16_eq : (box17503_15_gram2361_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04184904098928590529541)) = box17503_15_gram2361_run16 := by decide +kernel

private def box17503_15_gram2361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2361_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_15_gram2361_run24 : Option (Grid 11) := box17503_15_gram2361_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2361_run24_eq : (box17503_15_gram2361_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_15_gram2361_run24 := by decide +kernel

private theorem box17503_15_gram2361_run : box17503_15_gram2360_left.bind (run row17503Orientation.signs 26 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a890a850a884a140a1a381a081a9419541) = box17503_15_gram2361_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a890a850a884a140a1a381a081a9419541 box17503_15_gram2361_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a8 box17503_15_gram2361_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905250a140a1a04184904098928590529541 box17503_15_gram2361_run16_eq (box17503_15_gram2361_run24_eq)))

def box17503_15_gram2361 : Tree 11 := .close 26 0x8094905250a140a1a0418490409892859052954182a59285918354a1a251215093a851a890a850a884a140a1a381a081a9419541
private theorem box17503_15_gram2361_checked : box17503_15_gram2361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2360_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2361_run (by decide +kernel)

private def box17503_15_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2360_right.bind (run row17503Orientation.signs 8 0x849090a884a5905254a140a15081a0519541503153a851a8928591a451a454a1a0819541))).map Grid.toRows)
private def box17503_15_gram2362_run0 : Option (Grid 11) := box17503_15_gram2362_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2362_run0_eq : (box17503_15_gram2360_right.bind (run row17503Orientation.signs 8 0x849090a884a5905254a140a15081a0519541503153a851a8928591a451a454a1a0819541)) = box17503_15_gram2362_run0 := by decide +kernel

private def box17503_15_gram2362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2362_run0.bind (run row17503Orientation.signs 8 0x849090a884a5905254a140a15081a05195415031))).map Grid.toRows)
private def box17503_15_gram2362_run8 : Option (Grid 11) := box17503_15_gram2362_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2362_run8_eq : (box17503_15_gram2362_run0.bind (run row17503Orientation.signs 8 0x849090a884a5905254a140a15081a05195415031)) = box17503_15_gram2362_run8 := by decide +kernel

private def box17503_15_gram2362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2362_run8.bind (run row17503Orientation.signs 2 0x849090a8))).map Grid.toRows)
private def box17503_15_gram2362_run16 : Option (Grid 11) := box17503_15_gram2362_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2362_run16_eq : (box17503_15_gram2362_run8.bind (run row17503Orientation.signs 2 0x849090a8)) = box17503_15_gram2362_run16 := by decide +kernel

private theorem box17503_15_gram2362_run : box17503_15_gram2360_right.bind (run row17503Orientation.signs 18 0x849090a884a5905254a140a15081a0519541503153a851a8928591a451a454a1a0819541) = box17503_15_gram2362_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x849090a884a5905254a140a15081a0519541503153a851a8928591a451a454a1a0819541 box17503_15_gram2362_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x849090a884a5905254a140a15081a05195415031 box17503_15_gram2362_run8_eq (box17503_15_gram2362_run16_eq))

def box17503_15_gram2362 : Tree 11 := .close 18 0x849090a884a5905254a140a15081a0519541503153a851a8928591a451a454a1a0819541
private theorem box17503_15_gram2362_checked : box17503_15_gram2362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2360_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2362_run (by decide +kernel)

def box17503_15_gram2360 : Tree 11 := .split 14 0x918393a8a941918393a882a554a1a251a94191a851a8a38150818031 1 10 (145841692991968) box17503_15_gram2361 box17503_15_gram2362
private theorem box17503_15_gram2360_checked : box17503_15_gram2360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2350_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2360_run box17503_15_gram2360_left_eq box17503_15_gram2360_right_eq box17503_15_gram2361_checked box17503_15_gram2362_checked

def box17503_15_gram2350 : Tree 11 := .split 1 0x95a8 1 8 (189161105121101) box17503_15_gram2351 box17503_15_gram2360
private theorem box17503_15_gram2350_checked : box17503_15_gram2350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2349_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2350_run box17503_15_gram2350_left_eq box17503_15_gram2350_right_eq box17503_15_gram2351_checked box17503_15_gram2360_checked

private def box17503_15_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2349_right.bind (run row17503Orientation.signs 8 0x918393a832544251a9412130325491834251213093a832544251a941918354a195a893a853a851a89381a941))).map Grid.toRows)
private def box17503_15_gram2363_run0 : Option (Grid 11) := box17503_15_gram2363_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2363_run0_eq : (box17503_15_gram2349_right.bind (run row17503Orientation.signs 8 0x918393a832544251a9412130325491834251213093a832544251a941918354a195a893a853a851a89381a941)) = box17503_15_gram2363_run0 := by decide +kernel

private def box17503_15_gram2363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2363_run0.bind (run row17503Orientation.signs 8 0x918393a832544251a9412130325491834251213093a832544251a941))).map Grid.toRows)
private def box17503_15_gram2363_run8 : Option (Grid 11) := box17503_15_gram2363_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2363_run8_eq : (box17503_15_gram2363_run0.bind (run row17503Orientation.signs 8 0x918393a832544251a9412130325491834251213093a832544251a941)) = box17503_15_gram2363_run8 := by decide +kernel

private def box17503_15_gram2363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2363_run8.bind (run row17503Orientation.signs 6 0x918393a832544251a9412130))).map Grid.toRows)
private def box17503_15_gram2363_run16 : Option (Grid 11) := box17503_15_gram2363_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2363_run16_eq : (box17503_15_gram2363_run8.bind (run row17503Orientation.signs 6 0x918393a832544251a9412130)) = box17503_15_gram2363_run16 := by decide +kernel

private theorem box17503_15_gram2363_run : box17503_15_gram2349_right.bind (run row17503Orientation.signs 22 0x918393a832544251a9412130325491834251213093a832544251a941918354a195a893a853a851a89381a941) = box17503_15_gram2363_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x918393a832544251a9412130325491834251213093a832544251a941918354a195a893a853a851a89381a941 box17503_15_gram2363_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x918393a832544251a9412130325491834251213093a832544251a941 box17503_15_gram2363_run8_eq (box17503_15_gram2363_run16_eq))

private def box17503_15_gram2363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2363_run16 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2363_left : Option (Grid 11) := box17503_15_gram2363_leftRows.map Grid.ofRows
private theorem box17503_15_gram2363_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2363_run16 0 0 1 8 (189161105121101) false = box17503_15_gram2363_left := by decide +kernel

private def box17503_15_gram2363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2363_run16 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2363_right : Option (Grid 11) := box17503_15_gram2363_rightRows.map Grid.ofRows
private theorem box17503_15_gram2363_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2363_run16 0 0 1 8 (189161105121101) true = box17503_15_gram2363_right := by decide +kernel

private def box17503_15_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2363_left.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a384a1a381a0815081a251803121306120))).map Grid.toRows)
private def box17503_15_gram2364_run0 : Option (Grid 11) := box17503_15_gram2364_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run0_eq : (box17503_15_gram2363_left.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a384a1a381a0815081a251803121306120)) = box17503_15_gram2364_run0 := by decide +kernel

private def box17503_15_gram2364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2364_run0.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a3))).map Grid.toRows)
private def box17503_15_gram2364_run8 : Option (Grid 11) := box17503_15_gram2364_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run8_eq : (box17503_15_gram2364_run0.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a3)) = box17503_15_gram2364_run8 := by decide +kernel

private def box17503_15_gram2364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2364_run8.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a14381657140519541))).map Grid.toRows)
private def box17503_15_gram2364_run16 : Option (Grid 11) := box17503_15_gram2364_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run16_eq : (box17503_15_gram2364_run8.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a14381657140519541)) = box17503_15_gram2364_run16 := by decide +kernel

private def box17503_15_gram2364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2364_run16.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a9419541645021309285))).map Grid.toRows)
private def box17503_15_gram2364_run24 : Option (Grid 11) := box17503_15_gram2364_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run24_eq : (box17503_15_gram2364_run16.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a9419541645021309285)) = box17503_15_gram2364_run24 := by decide +kernel

private def box17503_15_gram2364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2364_run24.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254))).map Grid.toRows)
private def box17503_15_gram2364_run32 : Option (Grid 11) := box17503_15_gram2364_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run32_eq : (box17503_15_gram2364_run24.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254)) = box17503_15_gram2364_run32 := by decide +kernel

private def box17503_15_gram2364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2364_run32.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a492439062))).map Grid.toRows)
private def box17503_15_gram2364_run40 : Option (Grid 11) := box17503_15_gram2364_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run40_eq : (box17503_15_gram2364_run32.bind (run row17503Orientation.signs 8 0x4098809490629231849032402130429691a492439062)) = box17503_15_gram2364_run40 := by decide +kernel

private def box17503_15_gram2364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2364_run40.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_15_gram2364_run48 : Option (Grid 11) := box17503_15_gram2364_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2364_run48_eq : (box17503_15_gram2364_run40.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_15_gram2364_run48 := by decide +kernel

private theorem box17503_15_gram2364_run : box17503_15_gram2363_left.bind (run row17503Orientation.signs 51 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a384a1a381a0815081a251803121306120) = box17503_15_gram2364_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a384a1a381a0815081a251803121306120 box17503_15_gram2364_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a3 box17503_15_gram2364_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a14381657140519541 box17503_15_gram2364_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a9419541645021309285 box17503_15_gram2364_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254 box17503_15_gram2364_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x4098809490629231849032402130429691a492439062 box17503_15_gram2364_run40_eq (box17503_15_gram2364_run48_eq))))))

def box17503_15_gram2364 : Tree 11 := .close 51 0x4098809490629231849032402130429691a4924390629251a9803240213091a890a842963254906292514251a941954164502130928532546054918354a1438165714051954175a893a853a851a850a882a5918487a384a1a381a0815081a251803121306120
private theorem box17503_15_gram2364_checked : box17503_15_gram2364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2363_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2364_run (by decide +kernel)

private def box17503_15_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2363_right.bind (run row17503Orientation.signs 3 0xa18551a4a185))).map Grid.toRows)
private def box17503_15_gram2365_run0 : Option (Grid 11) := box17503_15_gram2365_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2365_run0_eq : (box17503_15_gram2363_right.bind (run row17503Orientation.signs 3 0xa18551a4a185)) = box17503_15_gram2365_run0 := by decide +kernel

private theorem box17503_15_gram2365_run : box17503_15_gram2363_right.bind (run row17503Orientation.signs 3 0xa18551a4a185) = box17503_15_gram2365_run0 :=
  box17503_15_gram2365_run0_eq

def box17503_15_gram2365 : Tree 11 := .close 3 0xa18551a4a185
private theorem box17503_15_gram2365_checked : box17503_15_gram2365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2363_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2365_run (by decide +kernel)

def box17503_15_gram2363 : Tree 11 := .split 22 0x918393a832544251a9412130325491834251213093a832544251a941918354a195a893a853a851a89381a941 1 8 (189161105121101) box17503_15_gram2364 box17503_15_gram2365
private theorem box17503_15_gram2363_checked : box17503_15_gram2363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2349_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2363_run box17503_15_gram2363_left_eq box17503_15_gram2363_right_eq box17503_15_gram2364_checked box17503_15_gram2365_checked

def box17503_15_gram2349 : Tree 11 := .split 12 0x9183938191839381918393814381904191a451a49183a371 8 10 (-16915968338578) box17503_15_gram2350 box17503_15_gram2363
theorem box17503_15_gram2349_checked : box17503_15_gram2349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2321_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2349_run box17503_15_gram2349_left_eq box17503_15_gram2349_right_eq box17503_15_gram2350_checked box17503_15_gram2363_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
