module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2275_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183))).map Grid.toRows)
private def box17503_13_gram2307_run0 : Option (Grid 11) := box17503_13_gram2307_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2307_run0_eq : (box17503_13_gram2275_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183)) = box17503_13_gram2307_run0 := by decide +kernel

private theorem box17503_13_gram2307_run : box17503_13_gram2275_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183) = box17503_13_gram2307_run0 :=
  box17503_13_gram2307_run0_eq

private def box17503_13_gram2307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2307_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2307_left : Option (Grid 11) := box17503_13_gram2307_leftRows.map Grid.ofRows
private theorem box17503_13_gram2307_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2307_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2307_left := by decide +kernel

private def box17503_13_gram2307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2307_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2307_right : Option (Grid 11) := box17503_13_gram2307_rightRows.map Grid.ofRows
private theorem box17503_13_gram2307_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2307_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2307_right := by decide +kernel

private def box17503_13_gram2308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2307_left.bind (run row17503Orientation.signs 6 0x91a451a4918354a151a8a371))).map Grid.toRows)
private def box17503_13_gram2308_run0 : Option (Grid 11) := box17503_13_gram2308_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2308_run0_eq : (box17503_13_gram2307_left.bind (run row17503Orientation.signs 6 0x91a451a4918354a151a8a371)) = box17503_13_gram2308_run0 := by decide +kernel

private theorem box17503_13_gram2308_run : box17503_13_gram2307_left.bind (run row17503Orientation.signs 6 0x91a451a4918354a151a8a371) = box17503_13_gram2308_run0 :=
  box17503_13_gram2308_run0_eq

private def box17503_13_gram2308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2308_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2308_left : Option (Grid 11) := box17503_13_gram2308_leftRows.map Grid.ofRows
private theorem box17503_13_gram2308_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2308_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram2308_left := by decide +kernel

private def box17503_13_gram2308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2308_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2308_right : Option (Grid 11) := box17503_13_gram2308_rightRows.map Grid.ofRows
private theorem box17503_13_gram2308_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2308_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram2308_right := by decide +kernel

private def box17503_13_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2308_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4a941918393a8a94191a4a941503184a551a454a195a853a851a8))).map Grid.toRows)
private def box17503_13_gram2309_run0 : Option (Grid 11) := box17503_13_gram2309_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2309_run0_eq : (box17503_13_gram2308_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4a941918393a8a94191a4a941503184a551a454a195a853a851a8)) = box17503_13_gram2309_run0 := by decide +kernel

private def box17503_13_gram2309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2309_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a4a941918393a8a94191a4))).map Grid.toRows)
private def box17503_13_gram2309_run8 : Option (Grid 11) := box17503_13_gram2309_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2309_run8_eq : (box17503_13_gram2309_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a4a941918393a8a94191a4)) = box17503_13_gram2309_run8 := by decide +kernel

private theorem box17503_13_gram2309_run : box17503_13_gram2308_left.bind (run row17503Orientation.signs 16 0x93a8a94191a4a941918393a8a94191a4a941503184a551a454a195a853a851a8) = box17503_13_gram2309_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a94191a4a941918393a8a94191a4a941503184a551a454a195a853a851a8 box17503_13_gram2309_run0_eq (box17503_13_gram2309_run8_eq)

private def box17503_13_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2309_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram2309_left : Option (Grid 11) := box17503_13_gram2309_leftRows.map Grid.ofRows
private theorem box17503_13_gram2309_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2309_run8 0 0 1 8 (188213684013902) false = box17503_13_gram2309_left := by decide +kernel

private def box17503_13_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2309_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram2309_right : Option (Grid 11) := box17503_13_gram2309_rightRows.map Grid.ofRows
private theorem box17503_13_gram2309_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2309_run8 0 0 1 8 (188213684013902) true = box17503_13_gram2309_right := by decide +kernel

private def box17503_13_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2309_left.bind (run row17503Orientation.signs 2 0x90318031))).map Grid.toRows)
private def box17503_13_gram2310_run0 : Option (Grid 11) := box17503_13_gram2310_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2310_run0_eq : (box17503_13_gram2309_left.bind (run row17503Orientation.signs 2 0x90318031)) = box17503_13_gram2310_run0 := by decide +kernel

private theorem box17503_13_gram2310_run : box17503_13_gram2309_left.bind (run row17503Orientation.signs 2 0x90318031) = box17503_13_gram2310_run0 :=
  box17503_13_gram2310_run0_eq

private def box17503_13_gram2310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2310_run0 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2310_left : Option (Grid 11) := box17503_13_gram2310_leftRows.map Grid.ofRows
private theorem box17503_13_gram2310_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2310_run0 0 0 1 10 (156913523330730) false = box17503_13_gram2310_left := by decide +kernel

private def box17503_13_gram2310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2310_run0 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2310_right : Option (Grid 11) := box17503_13_gram2310_rightRows.map Grid.ofRows
private theorem box17503_13_gram2310_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2310_run0 0 0 1 10 (156913523330730) true = box17503_13_gram2310_right := by decide +kernel

private def box17503_13_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2310_left.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a850a851a4918484a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram2311_run0 : Option (Grid 11) := box17503_13_gram2311_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2311_run0_eq : (box17503_13_gram2310_left.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a850a851a4918484a154a140a1a381a081)) = box17503_13_gram2311_run0 := by decide +kernel

private def box17503_13_gram2311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2311_run0.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a8))).map Grid.toRows)
private def box17503_13_gram2311_run8 : Option (Grid 11) := box17503_13_gram2311_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2311_run8_eq : (box17503_13_gram2311_run0.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a8)) = box17503_13_gram2311_run8 := by decide +kernel

private def box17503_13_gram2311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2311_run8.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a15081))).map Grid.toRows)
private def box17503_13_gram2311_run16 : Option (Grid 11) := box17503_13_gram2311_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2311_run16_eq : (box17503_13_gram2311_run8.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a15081)) = box17503_13_gram2311_run16 := by decide +kernel

private def box17503_13_gram2311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2311_run16.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a943905243819541849090529285))).map Grid.toRows)
private def box17503_13_gram2311_run24 : Option (Grid 11) := box17503_13_gram2311_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2311_run24_eq : (box17503_13_gram2311_run16.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a89184a943905243819541849090529285)) = box17503_13_gram2311_run24 := by decide +kernel

private def box17503_13_gram2311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2311_run24.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a8))).map Grid.toRows)
private def box17503_13_gram2311_run32 : Option (Grid 11) := box17503_13_gram2311_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2311_run32_eq : (box17503_13_gram2311_run24.bind (run row17503Orientation.signs 8 0xa140a09840989052a94195419180913093a890a8)) = box17503_13_gram2311_run32 := by decide +kernel

private def box17503_13_gram2311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2311_run32.bind (run row17503Orientation.signs 2 0xa140a098))).map Grid.toRows)
private def box17503_13_gram2311_run40 : Option (Grid 11) := box17503_13_gram2311_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2311_run40_eq : (box17503_13_gram2311_run32.bind (run row17503Orientation.signs 2 0xa140a098)) = box17503_13_gram2311_run40 := by decide +kernel

private theorem box17503_13_gram2311_run : box17503_13_gram2310_left.bind (run row17503Orientation.signs 42 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a850a851a4918484a154a140a1a381a081) = box17503_13_gram2311_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a850a851a4918484a154a140a1a381a081 box17503_13_gram2311_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a8 box17503_13_gram2311_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a15081 box17503_13_gram2311_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa140a09840989052a94195419180913093a890a89184a943905243819541849090529285 box17503_13_gram2311_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa140a09840989052a94195419180913093a890a8 box17503_13_gram2311_run32_eq (box17503_13_gram2311_run40_eq)))))

def box17503_13_gram2311 : Tree 11 := .close 42 0xa140a09840989052a94195419180913093a890a89184a94390524381954184909052928551a482a0a25195412150918354a1508193a890a851a4a94354a1438193a851a850a851a4918484a154a140a1a381a081
private theorem box17503_13_gram2311_checked : box17503_13_gram2311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2310_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2311_run (by decide +kernel)

private def box17503_13_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2310_right.bind (run row17503Orientation.signs 8 0x8490905250814051503151a492a3a943954354a153814381a25193a851a851a484a154a1a381))).map Grid.toRows)
private def box17503_13_gram2312_run0 : Option (Grid 11) := box17503_13_gram2312_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2312_run0_eq : (box17503_13_gram2310_right.bind (run row17503Orientation.signs 8 0x8490905250814051503151a492a3a943954354a153814381a25193a851a851a484a154a1a381)) = box17503_13_gram2312_run0 := by decide +kernel

private def box17503_13_gram2312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2312_run0.bind (run row17503Orientation.signs 8 0x8490905250814051503151a492a3a943954354a15381))).map Grid.toRows)
private def box17503_13_gram2312_run8 : Option (Grid 11) := box17503_13_gram2312_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2312_run8_eq : (box17503_13_gram2312_run0.bind (run row17503Orientation.signs 8 0x8490905250814051503151a492a3a943954354a15381)) = box17503_13_gram2312_run8 := by decide +kernel

private def box17503_13_gram2312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2312_run8.bind (run row17503Orientation.signs 3 0x849090525081))).map Grid.toRows)
private def box17503_13_gram2312_run16 : Option (Grid 11) := box17503_13_gram2312_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2312_run16_eq : (box17503_13_gram2312_run8.bind (run row17503Orientation.signs 3 0x849090525081)) = box17503_13_gram2312_run16 := by decide +kernel

private theorem box17503_13_gram2312_run : box17503_13_gram2310_right.bind (run row17503Orientation.signs 19 0x8490905250814051503151a492a3a943954354a153814381a25193a851a851a484a154a1a381) = box17503_13_gram2312_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8490905250814051503151a492a3a943954354a153814381a25193a851a851a484a154a1a381 box17503_13_gram2312_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8490905250814051503151a492a3a943954354a15381 box17503_13_gram2312_run8_eq (box17503_13_gram2312_run16_eq))

def box17503_13_gram2312 : Tree 11 := .close 19 0x8490905250814051503151a492a3a943954354a153814381a25193a851a851a484a154a1a381
private theorem box17503_13_gram2312_checked : box17503_13_gram2312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2310_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2312_run (by decide +kernel)

def box17503_13_gram2310 : Tree 11 := .split 2 0x90318031 1 10 (156913523330730) box17503_13_gram2311 box17503_13_gram2312
private theorem box17503_13_gram2310_checked : box17503_13_gram2310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2309_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2310_run box17503_13_gram2310_left_eq box17503_13_gram2310_right_eq box17503_13_gram2311_checked box17503_13_gram2312_checked

private def box17503_13_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2309_right.bind (run row17503Orientation.signs 8 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a9439543a381538143815081845190318031))).map Grid.toRows)
private def box17503_13_gram2313_run0 : Option (Grid 11) := box17503_13_gram2313_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2313_run0_eq : (box17503_13_gram2309_right.bind (run row17503Orientation.signs 8 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a9439543a381538143815081845190318031)) = box17503_13_gram2313_run0 := by decide +kernel

private def box17503_13_gram2313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2313_run0.bind (run row17503Orientation.signs 8 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a943))).map Grid.toRows)
private def box17503_13_gram2313_run8 : Option (Grid 11) := box17503_13_gram2313_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2313_run8_eq : (box17503_13_gram2313_run0.bind (run row17503Orientation.signs 8 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a943)) = box17503_13_gram2313_run8 := by decide +kernel

private def box17503_13_gram2313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2313_run8.bind (run row17503Orientation.signs 8 0x9043905292a140a143818451a251a0515031215095a8))).map Grid.toRows)
private def box17503_13_gram2313_run16 : Option (Grid 11) := box17503_13_gram2313_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2313_run16_eq : (box17503_13_gram2313_run8.bind (run row17503Orientation.signs 8 0x9043905292a140a143818451a251a0515031215095a8)) = box17503_13_gram2313_run16 := by decide +kernel

private def box17503_13_gram2313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2313_run16.bind (run row17503Orientation.signs 3 0x9043905292a1))).map Grid.toRows)
private def box17503_13_gram2313_run24 : Option (Grid 11) := box17503_13_gram2313_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2313_run24_eq : (box17503_13_gram2313_run16.bind (run row17503Orientation.signs 3 0x9043905292a1)) = box17503_13_gram2313_run24 := by decide +kernel

private theorem box17503_13_gram2313_run : box17503_13_gram2309_right.bind (run row17503Orientation.signs 27 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a9439543a381538143815081845190318031) = box17503_13_gram2313_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a9439543a381538143815081845190318031 box17503_13_gram2313_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a943 box17503_13_gram2313_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9043905292a140a143818451a251a0515031215095a8 box17503_13_gram2313_run16_eq (box17503_13_gram2313_run24_eq)))

def box17503_13_gram2313 : Tree 11 := .close 27 0x9043905292a140a143818451a251a0515031215095a893a851a8a385a185a08591a49183a9439543a381538143815081845190318031
private theorem box17503_13_gram2313_checked : box17503_13_gram2313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2309_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2313_run (by decide +kernel)

def box17503_13_gram2309 : Tree 11 := .split 16 0x93a8a94191a4a941918393a8a94191a4a941503184a551a454a195a853a851a8 1 8 (188213684013902) box17503_13_gram2310 box17503_13_gram2313
private theorem box17503_13_gram2309_checked : box17503_13_gram2309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2308_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2309_run box17503_13_gram2309_left_eq box17503_13_gram2309_right_eq box17503_13_gram2310_checked box17503_13_gram2313_checked

private def box17503_13_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2308_right.bind (run row17503Orientation.signs 8 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a25175a893a853a851a887a591a4a9419031))).map Grid.toRows)
private def box17503_13_gram2314_run0 : Option (Grid 11) := box17503_13_gram2314_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2314_run0_eq : (box17503_13_gram2308_right.bind (run row17503Orientation.signs 8 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a25175a893a853a851a887a591a4a9419031)) = box17503_13_gram2314_run0 := by decide +kernel

private def box17503_13_gram2314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2314_run0.bind (run row17503Orientation.signs 8 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a251))).map Grid.toRows)
private def box17503_13_gram2314_run8 : Option (Grid 11) := box17503_13_gram2314_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2314_run8_eq : (box17503_13_gram2314_run0.bind (run row17503Orientation.signs 8 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a251)) = box17503_13_gram2314_run8 := by decide +kernel

private def box17503_13_gram2314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2314_run8.bind (run row17503Orientation.signs 8 0x849090a884a59062a05140519285605454a150816571))).map Grid.toRows)
private def box17503_13_gram2314_run16 : Option (Grid 11) := box17503_13_gram2314_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2314_run16_eq : (box17503_13_gram2314_run8.bind (run row17503Orientation.signs 8 0x849090a884a59062a05140519285605454a150816571)) = box17503_13_gram2314_run16 := by decide +kernel

private def box17503_13_gram2314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2314_run16.bind (run row17503Orientation.signs 3 0x849090a884a5))).map Grid.toRows)
private def box17503_13_gram2314_run24 : Option (Grid 11) := box17503_13_gram2314_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2314_run24_eq : (box17503_13_gram2314_run16.bind (run row17503Orientation.signs 3 0x849090a884a5)) = box17503_13_gram2314_run24 := by decide +kernel

private theorem box17503_13_gram2314_run : box17503_13_gram2308_right.bind (run row17503Orientation.signs 27 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a25175a893a853a851a887a591a4a9419031) = box17503_13_gram2314_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a25175a893a853a851a887a591a4a9419031 box17503_13_gram2314_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a251 box17503_13_gram2314_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x849090a884a59062a05140519285605454a150816571 box17503_13_gram2314_run16_eq (box17503_13_gram2314_run24_eq)))

def box17503_13_gram2314 : Tree 11 := .close 27 0x849090a884a59062a05140519285605454a15081657140519541503182a551a4918354a1a25175a893a853a851a887a591a4a9419031
private theorem box17503_13_gram2314_checked : box17503_13_gram2314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2308_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2314_run (by decide +kernel)

def box17503_13_gram2308 : Tree 11 := .split 6 0x91a451a4918354a151a8a371 8 10 (-14568752610478) box17503_13_gram2309 box17503_13_gram2314
private theorem box17503_13_gram2308_checked : box17503_13_gram2308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2307_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2308_run box17503_13_gram2308_left_eq box17503_13_gram2308_right_eq box17503_13_gram2309_checked box17503_13_gram2314_checked

private def box17503_13_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2307_right.bind (run row17503Orientation.signs 8 0x108551a4a18551a4a18551a454a1a18551a454a151a454a151a851a4))).map Grid.toRows)
private def box17503_13_gram2315_run0 : Option (Grid 11) := box17503_13_gram2315_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2315_run0_eq : (box17503_13_gram2307_right.bind (run row17503Orientation.signs 8 0x108551a4a18551a4a18551a454a1a18551a454a151a454a151a851a4)) = box17503_13_gram2315_run0 := by decide +kernel

private def box17503_13_gram2315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2315_run0.bind (run row17503Orientation.signs 6 0x108551a4a18551a4a18551a4))).map Grid.toRows)
private def box17503_13_gram2315_run8 : Option (Grid 11) := box17503_13_gram2315_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2315_run8_eq : (box17503_13_gram2315_run0.bind (run row17503Orientation.signs 6 0x108551a4a18551a4a18551a4)) = box17503_13_gram2315_run8 := by decide +kernel

private theorem box17503_13_gram2315_run : box17503_13_gram2307_right.bind (run row17503Orientation.signs 14 0x108551a4a18551a4a18551a454a1a18551a454a151a454a151a851a4) = box17503_13_gram2315_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x108551a4a18551a4a18551a454a1a18551a454a151a454a151a851a4 box17503_13_gram2315_run0_eq (box17503_13_gram2315_run8_eq)

def box17503_13_gram2315 : Tree 11 := .close 14 0x108551a4a18551a4a18551a454a1a18551a454a151a454a151a851a4
private theorem box17503_13_gram2315_checked : box17503_13_gram2315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2307_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2315_run (by decide +kernel)

def box17503_13_gram2307 : Tree 11 := .split 5 0x93819183938191a49183 1 10 (163102426405524) box17503_13_gram2308 box17503_13_gram2315
theorem box17503_13_gram2307_checked : box17503_13_gram2307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2275_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2307_run box17503_13_gram2307_left_eq box17503_13_gram2307_right_eq box17503_13_gram2308_checked box17503_13_gram2315_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
