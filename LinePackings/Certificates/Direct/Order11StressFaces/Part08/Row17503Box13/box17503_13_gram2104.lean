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
private def box17503_13_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2103_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram2104_run0 : Option (Grid 11) := box17503_13_gram2104_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2104_run0_eq : (box17503_13_gram2103_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram2104_run0 := by decide +kernel

private theorem box17503_13_gram2104_run : box17503_13_gram2103_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram2104_run0 :=
  box17503_13_gram2104_run0_eq

private def box17503_13_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2104_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2104_left : Option (Grid 11) := box17503_13_gram2104_leftRows.map Grid.ofRows
private theorem box17503_13_gram2104_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2104_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2104_left := by decide +kernel

private def box17503_13_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2104_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2104_right : Option (Grid 11) := box17503_13_gram2104_rightRows.map Grid.ofRows
private theorem box17503_13_gram2104_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2104_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2104_right := by decide +kernel

private def box17503_13_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2104_left.bind (run row17503Orientation.signs 8 0x54a1a941903184a591a451a454a1938153a891a851a8a381))).map Grid.toRows)
private def box17503_13_gram2105_run0 : Option (Grid 11) := box17503_13_gram2105_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2105_run0_eq : (box17503_13_gram2104_left.bind (run row17503Orientation.signs 8 0x54a1a941903184a591a451a454a1938153a891a851a8a381)) = box17503_13_gram2105_run0 := by decide +kernel

private def box17503_13_gram2105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2105_run0.bind (run row17503Orientation.signs 4 0x54a1a941903184a5))).map Grid.toRows)
private def box17503_13_gram2105_run8 : Option (Grid 11) := box17503_13_gram2105_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2105_run8_eq : (box17503_13_gram2105_run0.bind (run row17503Orientation.signs 4 0x54a1a941903184a5)) = box17503_13_gram2105_run8 := by decide +kernel

private theorem box17503_13_gram2105_run : box17503_13_gram2104_left.bind (run row17503Orientation.signs 12 0x54a1a941903184a591a451a454a1938153a891a851a8a381) = box17503_13_gram2105_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a1a941903184a591a451a454a1938153a891a851a8a381 box17503_13_gram2105_run0_eq (box17503_13_gram2105_run8_eq)

private def box17503_13_gram2105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2105_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2105_left : Option (Grid 11) := box17503_13_gram2105_leftRows.map Grid.ofRows
private theorem box17503_13_gram2105_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2105_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2105_left := by decide +kernel

private def box17503_13_gram2105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2105_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2105_right : Option (Grid 11) := box17503_13_gram2105_rightRows.map Grid.ofRows
private theorem box17503_13_gram2105_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2105_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2105_right := by decide +kernel

private def box17503_13_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2105_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438184a1a38193818031))).map Grid.toRows)
private def box17503_13_gram2106_run0 : Option (Grid 11) := box17503_13_gram2106_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2106_run0_eq : (box17503_13_gram2105_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438184a1a38193818031)) = box17503_13_gram2106_run0 := by decide +kernel

private theorem box17503_13_gram2106_run : box17503_13_gram2105_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438184a1a38193818031) = box17503_13_gram2106_run0 :=
  box17503_13_gram2106_run0_eq

private def box17503_13_gram2106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2106_run0 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2106_left : Option (Grid 11) := box17503_13_gram2106_leftRows.map Grid.ofRows
private theorem box17503_13_gram2106_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2106_run0 0 0 1 10 (156913523330730) false = box17503_13_gram2106_left := by decide +kernel

private def box17503_13_gram2106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2106_run0 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2106_right : Option (Grid 11) := box17503_13_gram2106_rightRows.map Grid.ofRows
private theorem box17503_13_gram2106_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2106_run0 0 0 1 10 (156913523330730) true = box17503_13_gram2106_right := by decide +kernel

private def box17503_13_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2106_left.bind (run row17503Orientation.signs 8 0x809490a29052a28082a98295a285928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2107_run0 : Option (Grid 11) := box17503_13_gram2107_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2107_run0_eq : (box17503_13_gram2106_left.bind (run row17503Orientation.signs 8 0x809490a29052a28082a98295a285928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251)) = box17503_13_gram2107_run0 := by decide +kernel

private def box17503_13_gram2107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2107_run0.bind (run row17503Orientation.signs 8 0x809490a29052a28082a98295a285928582a095a8a285a943438182a0))).map Grid.toRows)
private def box17503_13_gram2107_run8 : Option (Grid 11) := box17503_13_gram2107_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2107_run8_eq : (box17503_13_gram2107_run0.bind (run row17503Orientation.signs 8 0x809490a29052a28082a98295a285928582a095a8a285a943438182a0)) = box17503_13_gram2107_run8 := by decide +kernel

private def box17503_13_gram2107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2107_run8.bind (run row17503Orientation.signs 6 0x809490a29052a28082a98295))).map Grid.toRows)
private def box17503_13_gram2107_run16 : Option (Grid 11) := box17503_13_gram2107_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2107_run16_eq : (box17503_13_gram2107_run8.bind (run row17503Orientation.signs 6 0x809490a29052a28082a98295)) = box17503_13_gram2107_run16 := by decide +kernel

private theorem box17503_13_gram2107_run : box17503_13_gram2106_left.bind (run row17503Orientation.signs 22 0x809490a29052a28082a98295a285928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251) = box17503_13_gram2107_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a28082a98295a285928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251 box17503_13_gram2107_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a28082a98295a285928582a095a8a285a943438182a0 box17503_13_gram2107_run8_eq (box17503_13_gram2107_run16_eq))

def box17503_13_gram2107 : Tree 11 := .close 22 0x809490a29052a28082a98295a285928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251
private theorem box17503_13_gram2107_checked : box17503_13_gram2107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2106_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2107_run (by decide +kernel)

private def box17503_13_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2106_right.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a891a487a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram2108_run0 : Option (Grid 11) := box17503_13_gram2108_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run0_eq : (box17503_13_gram2106_right.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a891a487a3a94387a184a140a1a381a081)) = box17503_13_gram2108_run0 := by decide +kernel

private def box17503_13_gram2108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2108_run0.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram2108_run8 : Option (Grid 11) := box17503_13_gram2108_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run8_eq : (box17503_13_gram2108_run0.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a8)) = box17503_13_gram2108_run8 := by decide +kernel

private def box17503_13_gram2108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2108_run8.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a2512150))).map Grid.toRows)
private def box17503_13_gram2108_run16 : Option (Grid 11) := box17503_13_gram2108_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run16_eq : (box17503_13_gram2108_run8.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a2512150)) = box17503_13_gram2108_run16 := by decide +kernel

private def box17503_13_gram2108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2108_run16.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a697))).map Grid.toRows)
private def box17503_13_gram2108_run24 : Option (Grid 11) := box17503_13_gram2108_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run24_eq : (box17503_13_gram2108_run16.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a697)) = box17503_13_gram2108_run24 := by decide +kernel

private def box17503_13_gram2108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2108_run24.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a9439052))).map Grid.toRows)
private def box17503_13_gram2108_run32 : Option (Grid 11) := box17503_13_gram2108_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run32_eq : (box17503_13_gram2108_run24.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a9439052)) = box17503_13_gram2108_run32 := by decide +kernel

private def box17503_13_gram2108_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2108_run32.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a8))).map Grid.toRows)
private def box17503_13_gram2108_run40 : Option (Grid 11) := box17503_13_gram2108_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run40_eq : (box17503_13_gram2108_run32.bind (run row17503Orientation.signs 8 0x42934392935292a1a280428091802180824032404230213093a8)) = box17503_13_gram2108_run40 := by decide +kernel

private def box17503_13_gram2108_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2108_run40.bind (run row17503Orientation.signs 5 0x42934392935292a1a280))).map Grid.toRows)
private def box17503_13_gram2108_run48 : Option (Grid 11) := box17503_13_gram2108_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2108_run48_eq : (box17503_13_gram2108_run40.bind (run row17503Orientation.signs 5 0x42934392935292a1a280)) = box17503_13_gram2108_run48 := by decide +kernel

private theorem box17503_13_gram2108_run : box17503_13_gram2106_right.bind (run row17503Orientation.signs 53 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a891a487a3a94387a184a140a1a381a081) = box17503_13_gram2108_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a891a487a3a94387a184a140a1a381a081 box17503_13_gram2108_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a8 box17503_13_gram2108_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a2512150 box17503_13_gram2108_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a697 box17503_13_gram2108_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a9439052 box17503_13_gram2108_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x42934392935292a1a280428091802180824032404230213093a8 box17503_13_gram2108_run40_eq (box17503_13_gram2108_run48_eq))))))

def box17503_13_gram2108 : Tree 11 := .close 53 0x42934392935292a1a280428091802180824032404230213093a832a842968295a285928591a4a94390529081425182a0648095a893a886a7a6978295a943605254a192a14381a251215064a997a895a893a853a891a851a850a891a487a3a94387a184a140a1a381a081
private theorem box17503_13_gram2108_checked : box17503_13_gram2108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2106_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2108_run (by decide +kernel)

def box17503_13_gram2106 : Tree 11 := .split 8 0x93a8a9439543438184a1a38193818031 1 10 (156913523330730) box17503_13_gram2107 box17503_13_gram2108
private theorem box17503_13_gram2106_checked : box17503_13_gram2106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2105_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2106_run box17503_13_gram2106_left_eq box17503_13_gram2106_right_eq box17503_13_gram2107_checked box17503_13_gram2108_checked

private def box17503_13_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2105_right.bind (run row17503Orientation.signs 8 0x91a891a4954350a193814381a08184318031))).map Grid.toRows)
private def box17503_13_gram2109_run0 : Option (Grid 11) := box17503_13_gram2109_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2109_run0_eq : (box17503_13_gram2105_right.bind (run row17503Orientation.signs 8 0x91a891a4954350a193814381a08184318031)) = box17503_13_gram2109_run0 := by decide +kernel

private def box17503_13_gram2109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2109_run0.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram2109_run8 : Option (Grid 11) := box17503_13_gram2109_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2109_run8_eq : (box17503_13_gram2109_run0.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram2109_run8 := by decide +kernel

private theorem box17503_13_gram2109_run : box17503_13_gram2105_right.bind (run row17503Orientation.signs 9 0x91a891a4954350a193814381a08184318031) = box17503_13_gram2109_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a891a4954350a193814381a08184318031 box17503_13_gram2109_run0_eq (box17503_13_gram2109_run8_eq)

private def box17503_13_gram2109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2109_run8 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2109_left : Option (Grid 11) := box17503_13_gram2109_leftRows.map Grid.ofRows
private theorem box17503_13_gram2109_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2109_run8 0 0 1 10 (156913523330730) false = box17503_13_gram2109_left := by decide +kernel

private def box17503_13_gram2109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2109_run8 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2109_right : Option (Grid 11) := box17503_13_gram2109_rightRows.map Grid.ofRows
private theorem box17503_13_gram2109_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2109_run8 0 0 1 10 (156913523330730) true = box17503_13_gram2109_right := by decide +kernel

private def box17503_13_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2109_left.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1438193a851a850a884a1a381a941a031))).map Grid.toRows)
private def box17503_13_gram2110_run0 : Option (Grid 11) := box17503_13_gram2110_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run0_eq : (box17503_13_gram2109_left.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1438193a851a850a884a1a381a941a031)) = box17503_13_gram2110_run0 := by decide +kernel

private def box17503_13_gram2110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run0.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1))).map Grid.toRows)
private def box17503_13_gram2110_run8 : Option (Grid 11) := box17503_13_gram2110_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run8_eq : (box17503_13_gram2110_run0.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1)) = box17503_13_gram2110_run8 := by decide +kernel

private def box17503_13_gram2110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run8.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3))).map Grid.toRows)
private def box17503_13_gram2110_run16 : Option (Grid 11) := box17503_13_gram2110_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run16_eq : (box17503_13_gram2110_run8.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3)) = box17503_13_gram2110_run16 := by decide +kernel

private def box17503_13_gram2110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run16.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130))).map Grid.toRows)
private def box17503_13_gram2110_run24 : Option (Grid 11) := box17503_13_gram2110_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run24_eq : (box17503_13_gram2110_run16.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130)) = box17503_13_gram2110_run24 := by decide +kernel

private def box17503_13_gram2110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run24.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a8))).map Grid.toRows)
private def box17503_13_gram2110_run32 : Option (Grid 11) := box17503_13_gram2110_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run32_eq : (box17503_13_gram2110_run24.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a8)) = box17503_13_gram2110_run32 := by decide +kernel

private def box17503_13_gram2110_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run32.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a9439052))).map Grid.toRows)
private def box17503_13_gram2110_run40 : Option (Grid 11) := box17503_13_gram2110_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run40_eq : (box17503_13_gram2110_run32.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a9439052)) = box17503_13_gram2110_run40 := by decide +kernel

private def box17503_13_gram2110_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run40.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130))).map Grid.toRows)
private def box17503_13_gram2110_run48 : Option (Grid 11) := box17503_13_gram2110_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run48_eq : (box17503_13_gram2110_run40.bind (run row17503Orientation.signs 8 0x321032a993a82194429392a142a1a2514251a94191802130)) = box17503_13_gram2110_run48 := by decide +kernel

private def box17503_13_gram2110_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2110_run48.bind (run row17503Orientation.signs 4 0x321032a993a82194))).map Grid.toRows)
private def box17503_13_gram2110_run56 : Option (Grid 11) := box17503_13_gram2110_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2110_run56_eq : (box17503_13_gram2110_run48.bind (run row17503Orientation.signs 4 0x321032a993a82194)) = box17503_13_gram2110_run56 := by decide +kernel

private theorem box17503_13_gram2110_run : box17503_13_gram2109_left.bind (run row17503Orientation.signs 60 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1438193a851a850a884a1a381a941a031) = box17503_13_gram2110_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1438193a851a850a884a1a381a941a031 box17503_13_gram2110_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1 box17503_13_gram2110_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3 box17503_13_gram2110_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130 box17503_13_gram2110_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a8 box17503_13_gram2110_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a9439052 box17503_13_gram2110_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a993a82194429392a142a1a2514251a94191802130 box17503_13_gram2110_run48_eq (box17503_13_gram2110_run56_eq)))))))

def box17503_13_gram2110 : Tree 11 := .close 60 0x321032a993a82194429392a142a1a2514251a94191802130321093a832a8429682a58295a943905292a19081a2512130321064a995a893a832a882a58295a28591a4a943a2512130321095a893a892a832a882a5829592a3a943a251215095a893a851a4a94354a1438193a851a850a884a1a381a941a031
private theorem box17503_13_gram2110_checked : box17503_13_gram2110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2109_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2110_run (by decide +kernel)

private def box17503_13_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2109_right.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a891a487a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram2111_run0 : Option (Grid 11) := box17503_13_gram2111_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2111_run0_eq : (box17503_13_gram2109_right.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a891a487a184a140a1a381a081a941a031)) = box17503_13_gram2111_run0 := by decide +kernel

private def box17503_13_gram2111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2111_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram2111_run8 : Option (Grid 11) := box17503_13_gram2111_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2111_run8_eq : (box17503_13_gram2111_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a8)) = box17503_13_gram2111_run8 := by decide +kernel

private def box17503_13_gram2111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2111_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a46052))).map Grid.toRows)
private def box17503_13_gram2111_run16 : Option (Grid 11) := box17503_13_gram2111_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2111_run16_eq : (box17503_13_gram2111_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a46052)) = box17503_13_gram2111_run16 := by decide +kernel

private def box17503_13_gram2111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2111_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a25142516480))).map Grid.toRows)
private def box17503_13_gram2111_run24 : Option (Grid 11) := box17503_13_gram2111_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2111_run24_eq : (box17503_13_gram2111_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a25142516480)) = box17503_13_gram2111_run24 := by decide +kernel

private def box17503_13_gram2111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2111_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5))).map Grid.toRows)
private def box17503_13_gram2111_run32 : Option (Grid 11) := box17503_13_gram2111_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2111_run32_eq : (box17503_13_gram2111_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a251a24121808240213032a8429682a5)) = box17503_13_gram2111_run32 := by decide +kernel

private def box17503_13_gram2111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2111_run32.bind (run row17503Orientation.signs 5 0x9052504254a192a19081))).map Grid.toRows)
private def box17503_13_gram2111_run40 : Option (Grid 11) := box17503_13_gram2111_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2111_run40_eq : (box17503_13_gram2111_run32.bind (run row17503Orientation.signs 5 0x9052504254a192a19081)) = box17503_13_gram2111_run40 := by decide +kernel

private theorem box17503_13_gram2111_run : box17503_13_gram2109_right.bind (run row17503Orientation.signs 45 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a891a487a184a140a1a381a081a941a031) = box17503_13_gram2111_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a891a487a184a140a1a381a081a941a031 box17503_13_gram2111_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a8 box17503_13_gram2111_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a46052 box17503_13_gram2111_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a25142516480 box17503_13_gram2111_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504254a192a19081a251a24121808240213032a8429682a5 box17503_13_gram2111_run32_eq (box17503_13_gram2111_run40_eq)))))

def box17503_13_gram2111 : Tree 11 := .close 45 0x9052504254a192a19081a251a24121808240213032a8429682a5829591a492a3a9434351a251425164802150321095a893a886a7a69751a4605254a1a941215097a853a891a851a850a891a487a184a140a1a381a081a941a031
private theorem box17503_13_gram2111_checked : box17503_13_gram2111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2109_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2111_run (by decide +kernel)

def box17503_13_gram2109 : Tree 11 := .split 9 0x91a891a4954350a193814381a08184318031 1 10 (156913523330730) box17503_13_gram2110 box17503_13_gram2111
private theorem box17503_13_gram2109_checked : box17503_13_gram2109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2105_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2109_run box17503_13_gram2109_left_eq box17503_13_gram2109_right_eq box17503_13_gram2110_checked box17503_13_gram2111_checked

def box17503_13_gram2105 : Tree 11 := .split 12 0x54a1a941903184a591a451a454a1938153a891a851a8a381 1 8 (164169362333132) box17503_13_gram2106 box17503_13_gram2109
private theorem box17503_13_gram2105_checked : box17503_13_gram2105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2104_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2105_run box17503_13_gram2105_left_eq box17503_13_gram2105_right_eq box17503_13_gram2106_checked box17503_13_gram2109_checked

private def box17503_13_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2104_right.bind (run row17503Orientation.signs 8 0x84a1a941903184a591a454a1938191a851a8))).map Grid.toRows)
private def box17503_13_gram2112_run0 : Option (Grid 11) := box17503_13_gram2112_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2112_run0_eq : (box17503_13_gram2104_right.bind (run row17503Orientation.signs 8 0x84a1a941903184a591a454a1938191a851a8)) = box17503_13_gram2112_run0 := by decide +kernel

private def box17503_13_gram2112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2112_run0.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_13_gram2112_run8 : Option (Grid 11) := box17503_13_gram2112_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2112_run8_eq : (box17503_13_gram2112_run0.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram2112_run8 := by decide +kernel

private theorem box17503_13_gram2112_run : box17503_13_gram2104_right.bind (run row17503Orientation.signs 9 0x84a1a941903184a591a454a1938191a851a8) = box17503_13_gram2112_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a1a941903184a591a454a1938191a851a8 box17503_13_gram2112_run0_eq (box17503_13_gram2112_run8_eq)

private def box17503_13_gram2112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2112_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2112_left : Option (Grid 11) := box17503_13_gram2112_leftRows.map Grid.ofRows
private theorem box17503_13_gram2112_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2112_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2112_left := by decide +kernel

private def box17503_13_gram2112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2112_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2112_right : Option (Grid 11) := box17503_13_gram2112_rightRows.map Grid.ofRows
private theorem box17503_13_gram2112_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2112_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2112_right := by decide +kernel

private def box17503_13_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2112_left.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2113_run0 : Option (Grid 11) := box17503_13_gram2113_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run0_eq : (box17503_13_gram2112_left.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a850a8a94384a1a38193814381a0818031)) = box17503_13_gram2113_run0 := by decide +kernel

private def box17503_13_gram2113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a8))).map Grid.toRows)
private def box17503_13_gram2113_run8 : Option (Grid 11) := box17503_13_gram2113_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run8_eq : (box17503_13_gram2113_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a8)) = box17503_13_gram2113_run8 := by decide +kernel

private def box17503_13_gram2113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943))).map Grid.toRows)
private def box17503_13_gram2113_run16 : Option (Grid 11) := box17503_13_gram2113_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run16_eq : (box17503_13_gram2113_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943)) = box17503_13_gram2113_run16 := by decide +kernel

private def box17503_13_gram2113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a943))).map Grid.toRows)
private def box17503_13_gram2113_run24 : Option (Grid 11) := box17503_13_gram2113_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run24_eq : (box17503_13_gram2113_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a943)) = box17503_13_gram2113_run24 := by decide +kernel

private def box17503_13_gram2113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285))).map Grid.toRows)
private def box17503_13_gram2113_run32 : Option (Grid 11) := box17503_13_gram2113_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run32_eq : (box17503_13_gram2113_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285)) = box17503_13_gram2113_run32 := by decide +kernel

private def box17503_13_gram2113_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a943))).map Grid.toRows)
private def box17503_13_gram2113_run40 : Option (Grid 11) := box17503_13_gram2113_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run40_eq : (box17503_13_gram2113_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a943)) = box17503_13_gram2113_run40 := by decide +kernel

private def box17503_13_gram2113_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490))).map Grid.toRows)
private def box17503_13_gram2113_run48 : Option (Grid 11) := box17503_13_gram2113_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run48_eq : (box17503_13_gram2113_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490)) = box17503_13_gram2113_run48 := by decide +kernel

private def box17503_13_gram2113_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run48.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298))).map Grid.toRows)
private def box17503_13_gram2113_run56 : Option (Grid 11) := box17503_13_gram2113_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run56_eq : (box17503_13_gram2113_run48.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298)) = box17503_13_gram2113_run56 := by decide +kernel

private def box17503_13_gram2113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run56.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a9219321))).map Grid.toRows)
private def box17503_13_gram2113_run64 : Option (Grid 11) := box17503_13_gram2113_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run64_eq : (box17503_13_gram2113_run56.bind (run row17503Orientation.signs 8 0x943292a142a1a29132914381a2519231a9219321)) = box17503_13_gram2113_run64 := by decide +kernel

private def box17503_13_gram2113_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2113_run64.bind (run row17503Orientation.signs 2 0x943292a1))).map Grid.toRows)
private def box17503_13_gram2113_run72 : Option (Grid 11) := box17503_13_gram2113_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2113_run72_eq : (box17503_13_gram2113_run64.bind (run row17503Orientation.signs 2 0x943292a1)) = box17503_13_gram2113_run72 := by decide +kernel

private theorem box17503_13_gram2113_run : box17503_13_gram2112_left.bind (run row17503Orientation.signs 74 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a850a8a94384a1a38193814381a0818031) = box17503_13_gram2113_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a850a8a94384a1a38193814381a0818031 box17503_13_gram2113_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a8 box17503_13_gram2113_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943 box17503_13_gram2113_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a943 box17503_13_gram2113_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285 box17503_13_gram2113_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a943 box17503_13_gram2113_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490 box17503_13_gram2113_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298 box17503_13_gram2113_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x943292a142a1a29132914381a2519231a9219321 box17503_13_gram2113_run64_eq (box17503_13_gram2113_run72_eq)))))))))

def box17503_13_gram2113 : Tree 11 := .close 74 0x943292a142a1a29132914381a2519231a921932132902130321032a921a993a890a8a298429851988295928591849052a9418490a9809180913095a890a8928591a4a94390524381408121a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a943954343814081a25193a853a851a890a850a8a94384a1a38193814381a0818031
private theorem box17503_13_gram2113_checked : box17503_13_gram2113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2112_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2113_run (by decide +kernel)

private def box17503_13_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2112_right.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a193a851a4a943954354a1438193a853a851a884a150a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram2114_run0 : Option (Grid 11) := box17503_13_gram2114_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2114_run0_eq : (box17503_13_gram2112_right.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a193a851a4a943954354a1438193a853a851a884a150a1a981a381a0818031)) = box17503_13_gram2114_run0 := by decide +kernel

private def box17503_13_gram2114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2114_run0.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a193a851a4a943954354a1438193a8))).map Grid.toRows)
private def box17503_13_gram2114_run8 : Option (Grid 11) := box17503_13_gram2114_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2114_run8_eq : (box17503_13_gram2114_run0.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a193a851a4a943954354a1438193a8)) = box17503_13_gram2114_run8 := by decide +kernel

private def box17503_13_gram2114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2114_run8.bind (run row17503Orientation.signs 4 0xa25193a851a4a943))).map Grid.toRows)
private def box17503_13_gram2114_run16 : Option (Grid 11) := box17503_13_gram2114_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2114_run16_eq : (box17503_13_gram2114_run8.bind (run row17503Orientation.signs 4 0xa25193a851a4a943)) = box17503_13_gram2114_run16 := by decide +kernel

private theorem box17503_13_gram2114_run : box17503_13_gram2112_right.bind (run row17503Orientation.signs 20 0xa25193a851a4a94354a193a851a4a943954354a1438193a853a851a884a150a1a981a381a0818031) = box17503_13_gram2114_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25193a851a4a94354a193a851a4a943954354a1438193a853a851a884a150a1a981a381a0818031 box17503_13_gram2114_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25193a851a4a94354a193a851a4a943954354a1438193a8 box17503_13_gram2114_run8_eq (box17503_13_gram2114_run16_eq))

private def box17503_13_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2114_run16 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram2114_left : Option (Grid 11) := box17503_13_gram2114_leftRows.map Grid.ofRows
private theorem box17503_13_gram2114_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2114_run16 0 0 8 10 (-57891074134034) false = box17503_13_gram2114_left := by decide +kernel

private def box17503_13_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2114_run16 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram2114_right : Option (Grid 11) := box17503_13_gram2114_rightRows.map Grid.ofRows
private theorem box17503_13_gram2114_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2114_run16 0 0 8 10 (-57891074134034) true = box17503_13_gram2114_right := by decide +kernel

private def box17503_13_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2114_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a851a890a850a882a5a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram2115_run0 : Option (Grid 11) := box17503_13_gram2115_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run0_eq : (box17503_13_gram2114_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a851a890a850a882a5a94384a1a381a081)) = box17503_13_gram2115_run0 := by decide +kernel

private def box17503_13_gram2115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2115_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a8))).map Grid.toRows)
private def box17503_13_gram2115_run8 : Option (Grid 11) := box17503_13_gram2115_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run8_eq : (box17503_13_gram2115_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a8)) = box17503_13_gram2115_run8 := by decide +kernel

private def box17503_13_gram2115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2115_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a582959285))).map Grid.toRows)
private def box17503_13_gram2115_run16 : Option (Grid 11) := box17503_13_gram2115_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run16_eq : (box17503_13_gram2115_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a582959285)) = box17503_13_gram2115_run16 := by decide +kernel

private def box17503_13_gram2115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2115_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4))).map Grid.toRows)
private def box17503_13_gram2115_run24 : Option (Grid 11) := box17503_13_gram2115_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run24_eq : (box17503_13_gram2115_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4)) = box17503_13_gram2115_run24 := by decide +kernel

private def box17503_13_gram2115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2115_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130))).map Grid.toRows)
private def box17503_13_gram2115_run32 : Option (Grid 11) := box17503_13_gram2115_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run32_eq : (box17503_13_gram2115_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130)) = box17503_13_gram2115_run32 := by decide +kernel

private def box17503_13_gram2115_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2115_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a84296))).map Grid.toRows)
private def box17503_13_gram2115_run40 : Option (Grid 11) := box17503_13_gram2115_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run40_eq : (box17503_13_gram2115_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a2514251a94191802130321093a832a84296)) = box17503_13_gram2115_run40 := by decide +kernel

private def box17503_13_gram2115_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2115_run40.bind (run row17503Orientation.signs 6 0x321021a43294429392a1a251))).map Grid.toRows)
private def box17503_13_gram2115_run48 : Option (Grid 11) := box17503_13_gram2115_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2115_run48_eq : (box17503_13_gram2115_run40.bind (run row17503Orientation.signs 6 0x321021a43294429392a1a251)) = box17503_13_gram2115_run48 := by decide +kernel

private theorem box17503_13_gram2115_run : box17503_13_gram2114_left.bind (run row17503Orientation.signs 54 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a851a890a850a882a5a94384a1a381a081) = box17503_13_gram2115_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a851a890a850a882a5a94384a1a381a081 box17503_13_gram2115_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a8 box17503_13_gram2115_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a582959285 box17503_13_gram2115_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4 box17503_13_gram2115_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130 box17503_13_gram2115_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a43294429392a1a2514251a94191802130321093a832a84296 box17503_13_gram2115_run40_eq (box17503_13_gram2115_run48_eq))))))

def box17503_13_gram2115 : Tree 11 := .close 54 0x321021a43294429392a1a2514251a94191802130321093a832a8429682a58295a285905292a19081a2512130321064a995a832a88295a285928591a4a943a251215095a893a882a58295928551a4a94354a14381a25195a893a891a851a890a850a882a5a94384a1a381a081
private theorem box17503_13_gram2115_checked : box17503_13_gram2115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2114_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2115_run (by decide +kernel)

private def box17503_13_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2114_right.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram2116_run0 : Option (Grid 11) := box17503_13_gram2116_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run0_eq : (box17503_13_gram2114_right.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_13_gram2116_run0 := by decide +kernel

private def box17503_13_gram2116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run0.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_13_gram2116_run8 : Option (Grid 11) := box17503_13_gram2116_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run8_eq : (box17503_13_gram2116_run0.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a8)) = box17503_13_gram2116_run8 := by decide +kernel

private def box17503_13_gram2116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run8.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4))).map Grid.toRows)
private def box17503_13_gram2116_run16 : Option (Grid 11) := box17503_13_gram2116_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run16_eq : (box17503_13_gram2116_run8.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4)) = box17503_13_gram2116_run16 := by decide +kernel

private def box17503_13_gram2116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run16.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043))).map Grid.toRows)
private def box17503_13_gram2116_run24 : Option (Grid 11) := box17503_13_gram2116_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run24_eq : (box17503_13_gram2116_run16.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043)) = box17503_13_gram2116_run24 := by decide +kernel

private def box17503_13_gram2116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run24.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a9435043905243814251))).map Grid.toRows)
private def box17503_13_gram2116_run32 : Option (Grid 11) := box17503_13_gram2116_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run32_eq : (box17503_13_gram2116_run24.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a9435043905243814251)) = box17503_13_gram2116_run32 := by decide +kernel

private def box17503_13_gram2116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run32.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a8))).map Grid.toRows)
private def box17503_13_gram2116_run40 : Option (Grid 11) := box17503_13_gram2116_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run40_eq : (box17503_13_gram2116_run32.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a8)) = box17503_13_gram2116_run40 := by decide +kernel

private def box17503_13_gram2116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run40.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052))).map Grid.toRows)
private def box17503_13_gram2116_run48 : Option (Grid 11) := box17503_13_gram2116_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run48_eq : (box17503_13_gram2116_run40.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052)) = box17503_13_gram2116_run48 := by decide +kernel

private def box17503_13_gram2116_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run48.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a9))).map Grid.toRows)
private def box17503_13_gram2116_run56 : Option (Grid 11) := box17503_13_gram2116_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run56_eq : (box17503_13_gram2116_run48.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a9)) = box17503_13_gram2116_run56 := by decide +kernel

private def box17503_13_gram2116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run56.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a280))).map Grid.toRows)
private def box17503_13_gram2116_run64 : Option (Grid 11) := box17503_13_gram2116_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run64_eq : (box17503_13_gram2116_run56.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a280)) = box17503_13_gram2116_run64 := by decide +kernel

private def box17503_13_gram2116_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run64.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a932))).map Grid.toRows)
private def box17503_13_gram2116_run72 : Option (Grid 11) := box17503_13_gram2116_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run72_eq : (box17503_13_gram2116_run64.bind (run row17503Orientation.signs 8 0x209492a342934093a943904393a290a2a392a0929052a932)) = box17503_13_gram2116_run72 := by decide +kernel

private def box17503_13_gram2116_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2116_run72.bind (run row17503Orientation.signs 4 0x209492a342934093))).map Grid.toRows)
private def box17503_13_gram2116_run80 : Option (Grid 11) := box17503_13_gram2116_run80Rows.map Grid.ofRows
private theorem box17503_13_gram2116_run80_eq : (box17503_13_gram2116_run72.bind (run row17503Orientation.signs 4 0x209492a342934093)) = box17503_13_gram2116_run80 := by decide +kernel

private theorem box17503_13_gram2116_run : box17503_13_gram2114_right.bind (run row17503Orientation.signs 84 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_13_gram2116_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a891a851a850a8a94384a140a1a381a081 box17503_13_gram2116_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a8 box17503_13_gram2116_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4 box17503_13_gram2116_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043 box17503_13_gram2116_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a9435043905243814251 box17503_13_gram2116_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a8 box17503_13_gram2116_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052 box17503_13_gram2116_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a9 box17503_13_gram2116_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a280 box17503_13_gram2116_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x209492a342934093a943904393a290a2a392a0929052a932 box17503_13_gram2116_run72_eq (box17503_13_gram2116_run80_eq))))))))))

def box17503_13_gram2116 : Tree 11 := .close 84 0x209492a342934093a943904393a290a2a392a0929052a93292a140a14381a941a32150218490a28042809180218042302130321082a932a993a890a8a298a28591a4a943a0829052438182a084902130321095a893a832a88295a2859285a943504390524381425182a0849095a88295a2859285a9435043905254a182a095a893a88295928551a4a94354a1a25182a0215095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram2116_checked : box17503_13_gram2116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2114_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2116_run (by decide +kernel)

def box17503_13_gram2114 : Tree 11 := .split 20 0xa25193a851a4a94354a193a851a4a943954354a1438193a853a851a884a150a1a981a381a0818031 8 10 (-57891074134034) box17503_13_gram2115 box17503_13_gram2116
private theorem box17503_13_gram2114_checked : box17503_13_gram2114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2112_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2114_run box17503_13_gram2114_left_eq box17503_13_gram2114_right_eq box17503_13_gram2115_checked box17503_13_gram2116_checked

def box17503_13_gram2112 : Tree 11 := .split 9 0x84a1a941903184a591a454a1938191a851a8 1 8 (164169362333132) box17503_13_gram2113 box17503_13_gram2114
private theorem box17503_13_gram2112_checked : box17503_13_gram2112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2104_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2112_run box17503_13_gram2112_left_eq box17503_13_gram2112_right_eq box17503_13_gram2113_checked box17503_13_gram2114_checked

def box17503_13_gram2104 : Tree 11 := .split 1 0x51a4 8 10 (-64079977208828) box17503_13_gram2105 box17503_13_gram2112
theorem box17503_13_gram2104_checked : box17503_13_gram2104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2103_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2104_run box17503_13_gram2104_left_eq box17503_13_gram2104_right_eq box17503_13_gram2105_checked box17503_13_gram2112_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
