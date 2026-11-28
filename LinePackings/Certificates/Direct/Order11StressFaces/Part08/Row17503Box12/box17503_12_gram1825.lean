module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1801_right.bind (run row17503Orientation.signs 6 0x9183938195a851a891839031))).map Grid.toRows)
private def box17503_12_gram1825_run0 : Option (Grid 11) := box17503_12_gram1825_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1825_run0_eq : (box17503_12_gram1801_right.bind (run row17503Orientation.signs 6 0x9183938195a851a891839031)) = box17503_12_gram1825_run0 := by decide +kernel

private theorem box17503_12_gram1825_run : box17503_12_gram1801_right.bind (run row17503Orientation.signs 6 0x9183938195a851a891839031) = box17503_12_gram1825_run0 :=
  box17503_12_gram1825_run0_eq

private def box17503_12_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1825_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1825_left : Option (Grid 11) := box17503_12_gram1825_leftRows.map Grid.ofRows
private theorem box17503_12_gram1825_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1825_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1825_left := by decide +kernel

private def box17503_12_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1825_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1825_right : Option (Grid 11) := box17503_12_gram1825_rightRows.map Grid.ofRows
private theorem box17503_12_gram1825_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1825_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1825_right := by decide +kernel

private def box17503_12_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1825_left.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a851a8439887a5918475a184a1a381a371))).map Grid.toRows)
private def box17503_12_gram1826_run0 : Option (Grid 11) := box17503_12_gram1826_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1826_run0_eq : (box17503_12_gram1825_left.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a851a8439887a5918475a184a1a381a371)) = box17503_12_gram1826_run0 := by decide +kernel

private def box17503_12_gram1826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a8))).map Grid.toRows)
private def box17503_12_gram1826_run8 : Option (Grid 11) := box17503_12_gram1826_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1826_run8_eq : (box17503_12_gram1826_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a8)) = box17503_12_gram1826_run8 := by decide +kernel

private def box17503_12_gram1826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a9419183))).map Grid.toRows)
private def box17503_12_gram1826_run16 : Option (Grid 11) := box17503_12_gram1826_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1826_run16_eq : (box17503_12_gram1826_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a9419183)) = box17503_12_gram1826_run16 := by decide +kernel

private def box17503_12_gram1826_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1826_run24 : Option (Grid 11) := box17503_12_gram1826_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1826_run24_eq : (box17503_12_gram1826_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8)) = box17503_12_gram1826_run24 := by decide +kernel

private def box17503_12_gram1826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_run24.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a8))).map Grid.toRows)
private def box17503_12_gram1826_run32 : Option (Grid 11) := box17503_12_gram1826_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1826_run32_eq : (box17503_12_gram1826_run24.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a8)) = box17503_12_gram1826_run32 := by decide +kernel

private def box17503_12_gram1826_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_run32.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a9412130))).map Grid.toRows)
private def box17503_12_gram1826_run40 : Option (Grid 11) := box17503_12_gram1826_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1826_run40_eq : (box17503_12_gram1826_run32.bind (run row17503Orientation.signs 8 0x93a8a94191a8325491834251a9412130)) = box17503_12_gram1826_run40 := by decide +kernel

private theorem box17503_12_gram1826_run : box17503_12_gram1825_left.bind (run row17503Orientation.signs 48 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a851a8439887a5918475a184a1a381a371) = box17503_12_gram1826_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a851a8439887a5918475a184a1a381a371 box17503_12_gram1826_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a8 box17503_12_gram1826_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a9419183 box17503_12_gram1826_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8 box17503_12_gram1826_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a8 box17503_12_gram1826_run32_eq (box17503_12_gram1826_run40_eq)))))

private def box17503_12_gram1826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1826_run40 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1826_left : Option (Grid 11) := box17503_12_gram1826_leftRows.map Grid.ofRows
private theorem box17503_12_gram1826_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1826_run40 0 0 1 8 (187740317091245) false = box17503_12_gram1826_left := by decide +kernel

private def box17503_12_gram1826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1826_run40 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1826_right : Option (Grid 11) := box17503_12_gram1826_rightRows.map Grid.ofRows
private theorem box17503_12_gram1826_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1826_run40 0 0 1 8 (187740317091245) true = box17503_12_gram1826_right := by decide +kernel

private def box17503_12_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_left.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a84398619891843254918387a184a1a3814381a081425180312130))).map Grid.toRows)
private def box17503_12_gram1827_run0 : Option (Grid 11) := box17503_12_gram1827_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1827_run0_eq : (box17503_12_gram1826_left.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a84398619891843254918387a184a1a3814381a081425180312130)) = box17503_12_gram1827_run0 := by decide +kernel

private def box17503_12_gram1827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1827_run0.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a843986198918432549183))).map Grid.toRows)
private def box17503_12_gram1827_run8 : Option (Grid 11) := box17503_12_gram1827_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1827_run8_eq : (box17503_12_gram1827_run0.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a843986198918432549183)) = box17503_12_gram1827_run8 := by decide +kernel

private def box17503_12_gram1827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1827_run8.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a83254605454a165714251a94140312130612075a8))).map Grid.toRows)
private def box17503_12_gram1827_run16 : Option (Grid 11) := box17503_12_gram1827_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1827_run16_eq : (box17503_12_gram1827_run8.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a83254605454a165714251a94140312130612075a8)) = box17503_12_gram1827_run16 := by decide +kernel

private def box17503_12_gram1827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1827_run16.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a832546054))).map Grid.toRows)
private def box17503_12_gram1827_run24 : Option (Grid 11) := box17503_12_gram1827_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1827_run24_eq : (box17503_12_gram1827_run16.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a832546054)) = box17503_12_gram1827_run24 := by decide +kernel

private def box17503_12_gram1827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1827_run24.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_12_gram1827_run32 : Option (Grid 11) := box17503_12_gram1827_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1827_run32_eq : (box17503_12_gram1827_run24.bind (run row17503Orientation.signs 1 0x8410)) = box17503_12_gram1827_run32 := by decide +kernel

private theorem box17503_12_gram1827_run : box17503_12_gram1826_left.bind (run row17503Orientation.signs 33 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a84398619891843254918387a184a1a3814381a081425180312130) = box17503_12_gram1827_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a84398619891843254918387a184a1a3814381a081425180312130 box17503_12_gram1827_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a843986198918432549183 box17503_12_gram1827_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098906292313240213091a83254605454a165714251a94140312130612075a8 box17503_12_gram1827_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098906292313240213091a832546054 box17503_12_gram1827_run24_eq (box17503_12_gram1827_run32_eq))))

def box17503_12_gram1827 : Tree 11 := .close 33 0x84104098906292313240213091a83254605454a165714251a94140312130612075a853a851a850a84398619891843254918387a184a1a3814381a081425180312130
private theorem box17503_12_gram1827_checked : box17503_12_gram1827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1826_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1827_run (by decide +kernel)

private def box17503_12_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1826_right.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a843986194918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1828_run0 : Option (Grid 11) := box17503_12_gram1828_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1828_run0_eq : (box17503_12_gram1826_right.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a843986194918384a1a3814381a0818031)) = box17503_12_gram1828_run0 := by decide +kernel

private def box17503_12_gram1828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1828_run0.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram1828_run8 : Option (Grid 11) := box17503_12_gram1828_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1828_run8_eq : (box17503_12_gram1828_run0.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a8)) = box17503_12_gram1828_run8 := by decide +kernel

private def box17503_12_gram1828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1828_run8.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240213093a891a832546054918354a16571))).map Grid.toRows)
private def box17503_12_gram1828_run16 : Option (Grid 11) := box17503_12_gram1828_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1828_run16_eq : (box17503_12_gram1828_run8.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240213093a891a832546054918354a16571)) = box17503_12_gram1828_run16 := by decide +kernel

private def box17503_12_gram1828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1828_run16.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240))).map Grid.toRows)
private def box17503_12_gram1828_run24 : Option (Grid 11) := box17503_12_gram1828_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1828_run24_eq : (box17503_12_gram1828_run16.bind (run row17503Orientation.signs 8 0x43104098849390629251954192313240)) = box17503_12_gram1828_run24 := by decide +kernel

private theorem box17503_12_gram1828_run : box17503_12_gram1826_right.bind (run row17503Orientation.signs 32 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a843986194918384a1a3814381a0818031) = box17503_12_gram1828_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a843986194918384a1a3814381a0818031 box17503_12_gram1828_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a8 box17503_12_gram1828_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x43104098849390629251954192313240213093a891a832546054918354a16571 box17503_12_gram1828_run16_eq (box17503_12_gram1828_run24_eq)))

def box17503_12_gram1828 : Tree 11 := .close 32 0x43104098849390629251954192313240213093a891a832546054918354a165714251a9414031612093a853a851a850a843986194918384a1a3814381a0818031
private theorem box17503_12_gram1828_checked : box17503_12_gram1828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1826_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1828_run (by decide +kernel)

def box17503_12_gram1826 : Tree 11 := .split 48 0x93a8a94191a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832544251a941918393a891a8a941918393a89381918354a19381a94175a853a851a8439887a5918475a184a1a381a371 1 8 (187740317091245) box17503_12_gram1827 box17503_12_gram1828
private theorem box17503_12_gram1826_checked : box17503_12_gram1826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1825_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1826_run box17503_12_gram1826_left_eq box17503_12_gram1826_right_eq box17503_12_gram1827_checked box17503_12_gram1828_checked

private def box17503_12_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1825_right.bind (run row17503Orientation.signs 8 0x93a882a5a94191836571a25193a8a94175a8918354a1938153a851a891a451a484a1a381a371))).map Grid.toRows)
private def box17503_12_gram1829_run0 : Option (Grid 11) := box17503_12_gram1829_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1829_run0_eq : (box17503_12_gram1825_right.bind (run row17503Orientation.signs 8 0x93a882a5a94191836571a25193a8a94175a8918354a1938153a851a891a451a484a1a381a371)) = box17503_12_gram1829_run0 := by decide +kernel

private def box17503_12_gram1829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1829_run0.bind (run row17503Orientation.signs 8 0x93a882a5a94191836571a25193a8a94175a8918354a1))).map Grid.toRows)
private def box17503_12_gram1829_run8 : Option (Grid 11) := box17503_12_gram1829_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1829_run8_eq : (box17503_12_gram1829_run0.bind (run row17503Orientation.signs 8 0x93a882a5a94191836571a25193a8a94175a8918354a1)) = box17503_12_gram1829_run8 := by decide +kernel

private def box17503_12_gram1829_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1829_run8.bind (run row17503Orientation.signs 3 0x93a882a5a941))).map Grid.toRows)
private def box17503_12_gram1829_run16 : Option (Grid 11) := box17503_12_gram1829_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1829_run16_eq : (box17503_12_gram1829_run8.bind (run row17503Orientation.signs 3 0x93a882a5a941)) = box17503_12_gram1829_run16 := by decide +kernel

private theorem box17503_12_gram1829_run : box17503_12_gram1825_right.bind (run row17503Orientation.signs 19 0x93a882a5a94191836571a25193a8a94175a8918354a1938153a851a891a451a484a1a381a371) = box17503_12_gram1829_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a882a5a94191836571a25193a8a94175a8918354a1938153a851a891a451a484a1a381a371 box17503_12_gram1829_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a882a5a94191836571a25193a8a94175a8918354a1 box17503_12_gram1829_run8_eq (box17503_12_gram1829_run16_eq))

private def box17503_12_gram1829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1829_run16 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1829_left : Option (Grid 11) := box17503_12_gram1829_leftRows.map Grid.ofRows
private theorem box17503_12_gram1829_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1829_run16 0 0 1 8 (187740317091245) false = box17503_12_gram1829_left := by decide +kernel

private def box17503_12_gram1829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1829_run16 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1829_right : Option (Grid 11) := box17503_12_gram1829_rightRows.map Grid.ofRows
private theorem box17503_12_gram1829_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1829_run16 0 0 1 8 (187740317091245) true = box17503_12_gram1829_right := by decide +kernel

private def box17503_12_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1829_left.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a3918384a1a3814381a0815081408142518031))).map Grid.toRows)
private def box17503_12_gram1830_run0 : Option (Grid 11) := box17503_12_gram1830_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1830_run0_eq : (box17503_12_gram1829_left.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a3918384a1a3814381a0815081408142518031)) = box17503_12_gram1830_run0 := by decide +kernel

private def box17503_12_gram1830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1830_run0.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a39183))).map Grid.toRows)
private def box17503_12_gram1830_run8 : Option (Grid 11) := box17503_12_gram1830_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1830_run8_eq : (box17503_12_gram1830_run0.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a39183)) = box17503_12_gram1830_run8 := by decide +kernel

private def box17503_12_gram1830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1830_run8.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a8))).map Grid.toRows)
private def box17503_12_gram1830_run16 : Option (Grid 11) := box17503_12_gram1830_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1830_run16_eq : (box17503_12_gram1830_run8.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a8)) = box17503_12_gram1830_run16 := by decide +kernel

private def box17503_12_gram1830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1830_run16.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1))).map Grid.toRows)
private def box17503_12_gram1830_run24 : Option (Grid 11) := box17503_12_gram1830_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1830_run24_eq : (box17503_12_gram1830_run16.bind (run row17503Orientation.signs 8 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1)) = box17503_12_gram1830_run24 := by decide +kernel

private def box17503_12_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1830_run24.bind (run row17503Orientation.signs 8 0x8094409390629251605140519541923121306120))).map Grid.toRows)
private def box17503_12_gram1830_run32 : Option (Grid 11) := box17503_12_gram1830_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1830_run32_eq : (box17503_12_gram1830_run24.bind (run row17503Orientation.signs 8 0x8094409390629251605140519541923121306120)) = box17503_12_gram1830_run32 := by decide +kernel

private def box17503_12_gram1830_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1830_run32.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_12_gram1830_run40 : Option (Grid 11) := box17503_12_gram1830_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1830_run40_eq : (box17503_12_gram1830_run32.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_12_gram1830_run40 := by decide +kernel

private theorem box17503_12_gram1830_run : box17503_12_gram1829_left.bind (run row17503Orientation.signs 42 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a3918384a1a3814381a0815081408142518031) = box17503_12_gram1830_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a3918384a1a3814381a0815081408142518031 box17503_12_gram1830_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a39183 box17503_12_gram1830_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a8 box17503_12_gram1830_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1 box17503_12_gram1830_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8094409390629251605140519541923121306120 box17503_12_gram1830_run32_eq (box17503_12_gram1830_run40_eq)))))

def box17503_12_gram1830 : Tree 11 := .close 42 0x809440939062925160514051954192312130612093a891a890a8619432546054918354a1657142514051a9416450213075a893a853a851a850a843989184325487a3918384a1a3814381a0815081408142518031
private theorem box17503_12_gram1830_checked : box17503_12_gram1830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1829_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1830_run (by decide +kernel)

private def box17503_12_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1829_right.bind (run row17503Orientation.signs 8 0xa84184909052925140519541215051a890a850a892859184918384a1a081508195418031))).map Grid.toRows)
private def box17503_12_gram1831_run0 : Option (Grid 11) := box17503_12_gram1831_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1831_run0_eq : (box17503_12_gram1829_right.bind (run row17503Orientation.signs 8 0xa84184909052925140519541215051a890a850a892859184918384a1a081508195418031)) = box17503_12_gram1831_run0 := by decide +kernel

private def box17503_12_gram1831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1831_run0.bind (run row17503Orientation.signs 8 0xa84184909052925140519541215051a890a850a8))).map Grid.toRows)
private def box17503_12_gram1831_run8 : Option (Grid 11) := box17503_12_gram1831_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1831_run8_eq : (box17503_12_gram1831_run0.bind (run row17503Orientation.signs 8 0xa84184909052925140519541215051a890a850a8)) = box17503_12_gram1831_run8 := by decide +kernel

private def box17503_12_gram1831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1831_run8.bind (run row17503Orientation.signs 2 0xa8418490))).map Grid.toRows)
private def box17503_12_gram1831_run16 : Option (Grid 11) := box17503_12_gram1831_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1831_run16_eq : (box17503_12_gram1831_run8.bind (run row17503Orientation.signs 2 0xa8418490)) = box17503_12_gram1831_run16 := by decide +kernel

private theorem box17503_12_gram1831_run : box17503_12_gram1829_right.bind (run row17503Orientation.signs 18 0xa84184909052925140519541215051a890a850a892859184918384a1a081508195418031) = box17503_12_gram1831_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa84184909052925140519541215051a890a850a892859184918384a1a081508195418031 box17503_12_gram1831_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa84184909052925140519541215051a890a850a8 box17503_12_gram1831_run8_eq (box17503_12_gram1831_run16_eq))

def box17503_12_gram1831 : Tree 11 := .close 18 0xa84184909052925140519541215051a890a850a892859184918384a1a081508195418031
private theorem box17503_12_gram1831_checked : box17503_12_gram1831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1829_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1831_run (by decide +kernel)

def box17503_12_gram1829 : Tree 11 := .split 19 0x93a882a5a94191836571a25193a8a94175a8918354a1938153a851a891a451a484a1a381a371 1 8 (187740317091245) box17503_12_gram1830 box17503_12_gram1831
private theorem box17503_12_gram1829_checked : box17503_12_gram1829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1825_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1829_run box17503_12_gram1829_left_eq box17503_12_gram1829_right_eq box17503_12_gram1830_checked box17503_12_gram1831_checked

def box17503_12_gram1825 : Tree 11 := .split 6 0x9183938195a851a891839031 1 10 (137670265682877) box17503_12_gram1826 box17503_12_gram1829
theorem box17503_12_gram1825_checked : box17503_12_gram1825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1801_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1825_run box17503_12_gram1825_left_eq box17503_12_gram1825_right_eq box17503_12_gram1826_checked box17503_12_gram1829_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
