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
private theorem box17503_15_gram1864_run : box17503_15_gram1863_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1863_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1863_left

private def box17503_15_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1863_left 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1864_left : Option (Grid 11) := box17503_15_gram1864_leftRows.map Grid.ofRows
private theorem box17503_15_gram1864_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1863_left 0 0 8 10 (-66030530111298) false = box17503_15_gram1864_left := by decide +kernel

private def box17503_15_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1863_left 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1864_right : Option (Grid 11) := box17503_15_gram1864_rightRows.map Grid.ofRows
private theorem box17503_15_gram1864_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1863_left 0 0 8 10 (-66030530111298) true = box17503_15_gram1864_right := by decide +kernel

private def box17503_15_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1864_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_15_gram1865_run0 : Option (Grid 11) := box17503_15_gram1865_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1865_run0_eq : (box17503_15_gram1864_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_15_gram1865_run0 := by decide +kernel

private theorem box17503_15_gram1865_run : box17503_15_gram1864_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_15_gram1865_run0 :=
  box17503_15_gram1865_run0_eq

private def box17503_15_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1865_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1865_left : Option (Grid 11) := box17503_15_gram1865_leftRows.map Grid.ofRows
private theorem box17503_15_gram1865_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1865_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1865_left := by decide +kernel

private def box17503_15_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1865_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1865_right : Option (Grid 11) := box17503_15_gram1865_rightRows.map Grid.ofRows
private theorem box17503_15_gram1865_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1865_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1865_right := by decide +kernel

private def box17503_15_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1865_left.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1866_run0 : Option (Grid 11) := box17503_15_gram1866_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1866_run0_eq : (box17503_15_gram1865_left.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031)) = box17503_15_gram1866_run0 := by decide +kernel

private def box17503_15_gram1866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1866_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a0a28582a0a98193814381))).map Grid.toRows)
private def box17503_15_gram1866_run8 : Option (Grid 11) := box17503_15_gram1866_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1866_run8_eq : (box17503_15_gram1866_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a0a28582a0a98193814381)) = box17503_15_gram1866_run8 := by decide +kernel

private def box17503_15_gram1866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1866_run8.bind (run row17503Orientation.signs 3 0x93a8a285a943))).map Grid.toRows)
private def box17503_15_gram1866_run16 : Option (Grid 11) := box17503_15_gram1866_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1866_run16_eq : (box17503_15_gram1866_run8.bind (run row17503Orientation.signs 3 0x93a8a285a943)) = box17503_15_gram1866_run16 := by decide +kernel

private theorem box17503_15_gram1866_run : box17503_15_gram1865_left.bind (run row17503Orientation.signs 19 0x93a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031) = box17503_15_gram1866_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031 box17503_15_gram1866_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a285a94382a0a28582a0a28582a0a98193814381 box17503_15_gram1866_run8_eq (box17503_15_gram1866_run16_eq))

private def box17503_15_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1866_run16 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1866_left : Option (Grid 11) := box17503_15_gram1866_leftRows.map Grid.ofRows
private theorem box17503_15_gram1866_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1866_run16 0 0 1 10 (133563052548788) false = box17503_15_gram1866_left := by decide +kernel

private def box17503_15_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1866_run16 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1866_right : Option (Grid 11) := box17503_15_gram1866_rightRows.map Grid.ofRows
private theorem box17503_15_gram1866_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1866_run16 0 0 1 10 (133563052548788) true = box17503_15_gram1866_right := by decide +kernel

private def box17503_15_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1866_left.bind (run row17503Orientation.signs 8 0x84104098905292a121a050a89184a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1867_run0 : Option (Grid 11) := box17503_15_gram1867_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1867_run0_eq : (box17503_15_gram1866_left.bind (run row17503Orientation.signs 8 0x84104098905292a121a050a89184a943954384a154a140a1a381a081)) = box17503_15_gram1867_run0 := by decide +kernel

private def box17503_15_gram1867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1867_run0.bind (run row17503Orientation.signs 6 0x84104098905292a121a050a8))).map Grid.toRows)
private def box17503_15_gram1867_run8 : Option (Grid 11) := box17503_15_gram1867_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1867_run8_eq : (box17503_15_gram1867_run0.bind (run row17503Orientation.signs 6 0x84104098905292a121a050a8)) = box17503_15_gram1867_run8 := by decide +kernel

private theorem box17503_15_gram1867_run : box17503_15_gram1866_left.bind (run row17503Orientation.signs 14 0x84104098905292a121a050a89184a943954384a154a140a1a381a081) = box17503_15_gram1867_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104098905292a121a050a89184a943954384a154a140a1a381a081 box17503_15_gram1867_run0_eq (box17503_15_gram1867_run8_eq)

def box17503_15_gram1867 : Tree 11 := .close 14 0x84104098905292a121a050a89184a943954384a154a140a1a381a081
private theorem box17503_15_gram1867_checked : box17503_15_gram1867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1866_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1867_run (by decide +kernel)

private def box17503_15_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1866_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a091a850a89184a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1868_run0 : Option (Grid 11) := box17503_15_gram1868_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1868_run0_eq : (box17503_15_gram1866_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a091a850a89184a943954384a154a140a1a381a081)) = box17503_15_gram1868_run0 := by decide +kernel

private def box17503_15_gram1868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1868_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a091a850a8))).map Grid.toRows)
private def box17503_15_gram1868_run8 : Option (Grid 11) := box17503_15_gram1868_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1868_run8_eq : (box17503_15_gram1868_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a091a850a8)) = box17503_15_gram1868_run8 := by decide +kernel

private theorem box17503_15_gram1868_run : box17503_15_gram1866_right.bind (run row17503Orientation.signs 16 0x8410409890a2905292a121a091a850a89184a943954384a154a140a1a381a081) = box17503_15_gram1868_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8410409890a2905292a121a091a850a89184a943954384a154a140a1a381a081 box17503_15_gram1868_run0_eq (box17503_15_gram1868_run8_eq)

def box17503_15_gram1868 : Tree 11 := .close 16 0x8410409890a2905292a121a091a850a89184a943954384a154a140a1a381a081
private theorem box17503_15_gram1868_checked : box17503_15_gram1868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1866_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1868_run (by decide +kernel)

def box17503_15_gram1866 : Tree 11 := .split 19 0x93a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031 1 10 (133563052548788) box17503_15_gram1867 box17503_15_gram1868
private theorem box17503_15_gram1866_checked : box17503_15_gram1866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1865_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1866_run box17503_15_gram1866_left_eq box17503_15_gram1866_right_eq box17503_15_gram1867_checked box17503_15_gram1868_checked

private def box17503_15_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1865_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a851a884a1a981a3818031))).map Grid.toRows)
private def box17503_15_gram1869_run0 : Option (Grid 11) := box17503_15_gram1869_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1869_run0_eq : (box17503_15_gram1865_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a851a884a1a981a3818031)) = box17503_15_gram1869_run0 := by decide +kernel

private def box17503_15_gram1869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1869_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_15_gram1869_run8 : Option (Grid 11) := box17503_15_gram1869_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1869_run8_eq : (box17503_15_gram1869_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_15_gram1869_run8 := by decide +kernel

private theorem box17503_15_gram1869_run : box17503_15_gram1865_right.bind (run row17503Orientation.signs 10 0x954354a19381438153a851a884a1a981a3818031) = box17503_15_gram1869_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a19381438153a851a884a1a981a3818031 box17503_15_gram1869_run0_eq (box17503_15_gram1869_run8_eq)

private def box17503_15_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1869_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1869_left : Option (Grid 11) := box17503_15_gram1869_leftRows.map Grid.ofRows
private theorem box17503_15_gram1869_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1869_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1869_left := by decide +kernel

private def box17503_15_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1869_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1869_right : Option (Grid 11) := box17503_15_gram1869_rightRows.map Grid.ofRows
private theorem box17503_15_gram1869_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1869_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1869_right := by decide +kernel

private def box17503_15_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1869_left.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1870_run0 : Option (Grid 11) := box17503_15_gram1870_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1870_run0_eq : (box17503_15_gram1869_left.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251)) = box17503_15_gram1870_run0 := by decide +kernel

private def box17503_15_gram1870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1870_run0.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a8))).map Grid.toRows)
private def box17503_15_gram1870_run8 : Option (Grid 11) := box17503_15_gram1870_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1870_run8_eq : (box17503_15_gram1870_run0.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a8)) = box17503_15_gram1870_run8 := by decide +kernel

private def box17503_15_gram1870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1870_run8.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8))).map Grid.toRows)
private def box17503_15_gram1870_run16 : Option (Grid 11) := box17503_15_gram1870_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1870_run16_eq : (box17503_15_gram1870_run8.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8)) = box17503_15_gram1870_run16 := by decide +kernel

private theorem box17503_15_gram1870_run : box17503_15_gram1869_left.bind (run row17503Orientation.signs 24 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251) = box17503_15_gram1870_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251 box17503_15_gram1870_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a8 box17503_15_gram1870_run8_eq (box17503_15_gram1870_run16_eq))

private def box17503_15_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1870_run16 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1870_left : Option (Grid 11) := box17503_15_gram1870_leftRows.map Grid.ofRows
private theorem box17503_15_gram1870_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1870_run16 0 0 8 10 (-72169850332888) false = box17503_15_gram1870_left := by decide +kernel

private def box17503_15_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1870_run16 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1870_right : Option (Grid 11) := box17503_15_gram1870_rightRows.map Grid.ofRows
private theorem box17503_15_gram1870_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1870_run16 0 0 8 10 (-72169850332888) true = box17503_15_gram1870_right := by decide +kernel

private def box17503_15_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1870_left.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8a28591849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1871_run0 : Option (Grid 11) := box17503_15_gram1871_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1871_run0_eq : (box17503_15_gram1870_left.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8a28591849084a94384a140a1a381a081)) = box17503_15_gram1871_run0 := by decide +kernel

private def box17503_15_gram1871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1871_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8))).map Grid.toRows)
private def box17503_15_gram1871_run8 : Option (Grid 11) := box17503_15_gram1871_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1871_run8_eq : (box17503_15_gram1871_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8)) = box17503_15_gram1871_run8 := by decide +kernel

private def box17503_15_gram1871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1871_run8.bind (run row17503Orientation.signs 6 0x908490a2a941a04184909140))).map Grid.toRows)
private def box17503_15_gram1871_run16 : Option (Grid 11) := box17503_15_gram1871_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1871_run16_eq : (box17503_15_gram1871_run8.bind (run row17503Orientation.signs 6 0x908490a2a941a04184909140)) = box17503_15_gram1871_run16 := by decide +kernel

private theorem box17503_15_gram1871_run : box17503_15_gram1870_left.bind (run row17503Orientation.signs 22 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8a28591849084a94384a140a1a381a081) = box17503_15_gram1871_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8a28591849084a94384a140a1a381a081 box17503_15_gram1871_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8 box17503_15_gram1871_run8_eq (box17503_15_gram1871_run16_eq))

def box17503_15_gram1871 : Tree 11 := .close 22 0x908490a2a941a04184909140913093a8409890a2905292a121a050a8a28591849084a94384a140a1a381a081
private theorem box17503_15_gram1871_checked : box17503_15_gram1871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1870_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1871_run (by decide +kernel)

private def box17503_15_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1870_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a94121a0918095a893a891a850a8a2859184908484a140a1a08182a0))).map Grid.toRows)
private def box17503_15_gram1872_run0 : Option (Grid 11) := box17503_15_gram1872_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1872_run0_eq : (box17503_15_gram1870_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a94121a0918095a893a891a850a8a2859184908484a140a1a08182a0)) = box17503_15_gram1872_run0 := by decide +kernel

private def box17503_15_gram1872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1872_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a94121a0918095a893a891a8))).map Grid.toRows)
private def box17503_15_gram1872_run8 : Option (Grid 11) := box17503_15_gram1872_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1872_run8_eq : (box17503_15_gram1872_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a94121a0918095a893a891a8)) = box17503_15_gram1872_run8 := by decide +kernel

private def box17503_15_gram1872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1872_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_15_gram1872_run16 : Option (Grid 11) := box17503_15_gram1872_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1872_run16_eq : (box17503_15_gram1872_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_15_gram1872_run16 := by decide +kernel

private theorem box17503_15_gram1872_run : box17503_15_gram1870_right.bind (run row17503Orientation.signs 18 0x80944093905292a1a94121a0918095a893a891a850a8a2859184908484a140a1a08182a0) = box17503_15_gram1872_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1a94121a0918095a893a891a850a8a2859184908484a140a1a08182a0 box17503_15_gram1872_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1a94121a0918095a893a891a8 box17503_15_gram1872_run8_eq (box17503_15_gram1872_run16_eq))

def box17503_15_gram1872 : Tree 11 := .close 18 0x80944093905292a1a94121a0918095a893a891a850a8a2859184908484a140a1a08182a0
private theorem box17503_15_gram1872_checked : box17503_15_gram1872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1870_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1872_run (by decide +kernel)

def box17503_15_gram1870 : Tree 11 := .split 24 0x9052928582a095a8a285a94382a093a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251 8 10 (-72169850332888) box17503_15_gram1871 box17503_15_gram1872
private theorem box17503_15_gram1870_checked : box17503_15_gram1870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1869_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1870_run box17503_15_gram1870_left_eq box17503_15_gram1870_right_eq box17503_15_gram1871_checked box17503_15_gram1872_checked

private def box17503_15_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1869_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a285a94382a093a8a9434381a25193a8a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1873_run0 : Option (Grid 11) := box17503_15_gram1873_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1873_run0_eq : (box17503_15_gram1869_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a285a94382a093a8a9434381a25193a8a94384a1a381a081)) = box17503_15_gram1873_run0 := by decide +kernel

private def box17503_15_gram1873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1873_run0.bind (run row17503Orientation.signs 7 0xa25121a093a8a285a94382a093a8))).map Grid.toRows)
private def box17503_15_gram1873_run8 : Option (Grid 11) := box17503_15_gram1873_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1873_run8_eq : (box17503_15_gram1873_run0.bind (run row17503Orientation.signs 7 0xa25121a093a8a285a94382a093a8)) = box17503_15_gram1873_run8 := by decide +kernel

private theorem box17503_15_gram1873_run : box17503_15_gram1869_right.bind (run row17503Orientation.signs 15 0xa25121a093a8a285a94382a093a8a9434381a25193a8a94384a1a381a081) = box17503_15_gram1873_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a093a8a285a94382a093a8a9434381a25193a8a94384a1a381a081 box17503_15_gram1873_run0_eq (box17503_15_gram1873_run8_eq)

private def box17503_15_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1873_run8 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1873_left : Option (Grid 11) := box17503_15_gram1873_leftRows.map Grid.ofRows
private theorem box17503_15_gram1873_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1873_run8 0 0 8 10 (-72169850332888) false = box17503_15_gram1873_left := by decide +kernel

private def box17503_15_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1873_run8 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1873_right : Option (Grid 11) := box17503_15_gram1873_rightRows.map Grid.ofRows
private theorem box17503_15_gram1873_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1873_run8 0 0 8 10 (-72169850332888) true = box17503_15_gram1873_right := by decide +kernel

private def box17503_15_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1873_left.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a851a8a2859184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1874_run0 : Option (Grid 11) := box17503_15_gram1874_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1874_run0_eq : (box17503_15_gram1873_left.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a851a8a2859184a94384a140a1a381a081)) = box17503_15_gram1874_run0 := by decide +kernel

private def box17503_15_gram1874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1874_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram1874_run8 : Option (Grid 11) := box17503_15_gram1874_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1874_run8_eq : (box17503_15_gram1874_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a8)) = box17503_15_gram1874_run8 := by decide +kernel

private def box17503_15_gram1874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1874_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a9435043))).map Grid.toRows)
private def box17503_15_gram1874_run16 : Option (Grid 11) := box17503_15_gram1874_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1874_run16_eq : (box17503_15_gram1874_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a9435043)) = box17503_15_gram1874_run16 := by decide +kernel

private def box17503_15_gram1874_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1874_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a285))).map Grid.toRows)
private def box17503_15_gram1874_run24 : Option (Grid 11) := box17503_15_gram1874_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1874_run24_eq : (box17503_15_gram1874_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a285)) = box17503_15_gram1874_run24 := by decide +kernel

private def box17503_15_gram1874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1874_run24.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a9))).map Grid.toRows)
private def box17503_15_gram1874_run32 : Option (Grid 11) := box17503_15_gram1874_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1874_run32_eq : (box17503_15_gram1874_run24.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a1a28021802130321082a9)) = box17503_15_gram1874_run32 := by decide +kernel

private def box17503_15_gram1874_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1874_run32.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_15_gram1874_run40 : Option (Grid 11) := box17503_15_gram1874_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1874_run40_eq : (box17503_15_gram1874_run32.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_15_gram1874_run40 := by decide +kernel

private theorem box17503_15_gram1874_run : box17503_15_gram1873_left.bind (run row17503Orientation.signs 42 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a851a8a2859184a94384a140a1a381a081) = box17503_15_gram1874_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a851a8a2859184a94384a140a1a381a081 box17503_15_gram1874_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a8 box17503_15_gram1874_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a9435043 box17503_15_gram1874_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a285 box17503_15_gram1874_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8094409390a2a09292a1a28021802130321082a9 box17503_15_gram1874_run32_eq (box17503_15_gram1874_run40_eq)))))

def box17503_15_gram1874 : Tree 11 := .close 42 0x8094409390a2a09292a1a28021802130321082a932a9a2859285a94182a091808295a2859043905295a893a882959285a943504354a1438182a021a095a893a853a891a851a8a2859184a94384a140a1a381a081
private theorem box17503_15_gram1874_checked : box17503_15_gram1874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1873_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1874_run (by decide +kernel)

private def box17503_15_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1873_right.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1875_run0 : Option (Grid 11) := box17503_15_gram1875_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1875_run0_eq : (box17503_15_gram1873_right.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8a2859184a94384a140a1a381a08182a0)) = box17503_15_gram1875_run0 := by decide +kernel

private def box17503_15_gram1875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1875_run0.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1875_run8 : Option (Grid 11) := box17503_15_gram1875_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1875_run8_eq : (box17503_15_gram1875_run0.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8)) = box17503_15_gram1875_run8 := by decide +kernel

private def box17503_15_gram1875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1875_run8.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251))).map Grid.toRows)
private def box17503_15_gram1875_run16 : Option (Grid 11) := box17503_15_gram1875_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1875_run16_eq : (box17503_15_gram1875_run8.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251)) = box17503_15_gram1875_run16 := by decide +kernel

private def box17503_15_gram1875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1875_run16.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a842984098))).map Grid.toRows)
private def box17503_15_gram1875_run24 : Option (Grid 11) := box17503_15_gram1875_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1875_run24_eq : (box17503_15_gram1875_run16.bind (run row17503Orientation.signs 8 0x4293438184904280324082a932a993a842984098)) = box17503_15_gram1875_run24 := by decide +kernel

private def box17503_15_gram1875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1875_run24.bind (run row17503Orientation.signs 2 0x42934381))).map Grid.toRows)
private def box17503_15_gram1875_run32 : Option (Grid 11) := box17503_15_gram1875_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1875_run32_eq : (box17503_15_gram1875_run24.bind (run row17503Orientation.signs 2 0x42934381)) = box17503_15_gram1875_run32 := by decide +kernel

private theorem box17503_15_gram1875_run : box17503_15_gram1873_right.bind (run row17503Orientation.signs 34 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8a2859184a94384a140a1a381a08182a0) = box17503_15_gram1875_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8a2859184a94384a140a1a381a08182a0 box17503_15_gram1875_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8 box17503_15_gram1875_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251 box17503_15_gram1875_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4293438184904280324082a932a993a842984098 box17503_15_gram1875_run24_eq (box17503_15_gram1875_run32_eq))))

def box17503_15_gram1875 : Tree 11 := .close 34 0x4293438184904280324082a932a993a8429840988295a2859285a943905292a14381a251425182a021a095a893a891a851a850a8a2859184a94384a140a1a381a08182a0
private theorem box17503_15_gram1875_checked : box17503_15_gram1875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1873_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1875_run (by decide +kernel)

def box17503_15_gram1873 : Tree 11 := .split 15 0xa25121a093a8a285a94382a093a8a9434381a25193a8a94384a1a381a081 8 10 (-72169850332888) box17503_15_gram1874 box17503_15_gram1875
private theorem box17503_15_gram1873_checked : box17503_15_gram1873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1869_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1873_run box17503_15_gram1873_left_eq box17503_15_gram1873_right_eq box17503_15_gram1874_checked box17503_15_gram1875_checked

def box17503_15_gram1869 : Tree 11 := .split 10 0x954354a19381438153a851a884a1a981a3818031 1 10 (133563052548788) box17503_15_gram1870 box17503_15_gram1873
private theorem box17503_15_gram1869_checked : box17503_15_gram1869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1865_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1869_run box17503_15_gram1869_left_eq box17503_15_gram1869_right_eq box17503_15_gram1870_checked box17503_15_gram1873_checked

def box17503_15_gram1865 : Tree 11 := .split 3 0x9031938191a8 1 8 (165292165390749) box17503_15_gram1866 box17503_15_gram1869
private theorem box17503_15_gram1865_checked : box17503_15_gram1865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1864_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1865_run box17503_15_gram1865_left_eq box17503_15_gram1865_right_eq box17503_15_gram1866_checked box17503_15_gram1869_checked

private def box17503_15_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1864_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram1876_run0 : Option (Grid 11) := box17503_15_gram1876_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1876_run0_eq : (box17503_15_gram1864_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram1876_run0 := by decide +kernel

private theorem box17503_15_gram1876_run : box17503_15_gram1864_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram1876_run0 :=
  box17503_15_gram1876_run0_eq

private def box17503_15_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1876_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1876_left : Option (Grid 11) := box17503_15_gram1876_leftRows.map Grid.ofRows
private theorem box17503_15_gram1876_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1876_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1876_left := by decide +kernel

private def box17503_15_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1876_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1876_right : Option (Grid 11) := box17503_15_gram1876_rightRows.map Grid.ofRows
private theorem box17503_15_gram1876_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1876_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1876_right := by decide +kernel

private def box17503_15_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1876_left.bind (run row17503Orientation.signs 8 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1877_run0 : Option (Grid 11) := box17503_15_gram1877_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1877_run0_eq : (box17503_15_gram1876_left.bind (run row17503Orientation.signs 8 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a851a850a8918484a1a3819381a0818031)) = box17503_15_gram1877_run0 := by decide +kernel

private def box17503_15_gram1877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1877_run0.bind (run row17503Orientation.signs 8 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a8))).map Grid.toRows)
private def box17503_15_gram1877_run8 : Option (Grid 11) := box17503_15_gram1877_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1877_run8_eq : (box17503_15_gram1877_run0.bind (run row17503Orientation.signs 8 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a8)) = box17503_15_gram1877_run8 := by decide +kernel

private def box17503_15_gram1877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1877_run8.bind (run row17503Orientation.signs 8 0xa285928582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1877_run16 : Option (Grid 11) := box17503_15_gram1877_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1877_run16_eq : (box17503_15_gram1877_run8.bind (run row17503Orientation.signs 8 0xa285928582a0a28582a0a28582a0a28582a0)) = box17503_15_gram1877_run16 := by decide +kernel

private def box17503_15_gram1877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1877_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1877_run24 : Option (Grid 11) := box17503_15_gram1877_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1877_run24_eq : (box17503_15_gram1877_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1877_run24 := by decide +kernel

private theorem box17503_15_gram1877_run : box17503_15_gram1876_left.bind (run row17503Orientation.signs 25 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a851a850a8918484a1a3819381a0818031) = box17503_15_gram1877_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a851a850a8918484a1a3819381a0818031 box17503_15_gram1877_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a8 box17503_15_gram1877_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa285928582a0a28582a0a28582a0a28582a0 box17503_15_gram1877_run16_eq (box17503_15_gram1877_run24_eq)))

private def box17503_15_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1877_run24 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1877_left : Option (Grid 11) := box17503_15_gram1877_leftRows.map Grid.ofRows
private theorem box17503_15_gram1877_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1877_run24 0 0 1 10 (133563052548788) false = box17503_15_gram1877_left := by decide +kernel

private def box17503_15_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1877_run24 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1877_right : Option (Grid 11) := box17503_15_gram1877_rightRows.map Grid.ofRows
private theorem box17503_15_gram1877_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1877_run24 0 0 1 10 (133563052548788) true = box17503_15_gram1877_right := by decide +kernel

private def box17503_15_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1877_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a940a28591849084905284a140a1a981a08182a0))).map Grid.toRows)
private def box17503_15_gram1878_run0 : Option (Grid 11) := box17503_15_gram1878_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1878_run0_eq : (box17503_15_gram1877_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a940a28591849084905284a140a1a981a08182a0)) = box17503_15_gram1878_run0 := by decide +kernel

private def box17503_15_gram1878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1878_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a940a285))).map Grid.toRows)
private def box17503_15_gram1878_run8 : Option (Grid 11) := box17503_15_gram1878_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1878_run8_eq : (box17503_15_gram1878_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a940a285)) = box17503_15_gram1878_run8 := by decide +kernel

private def box17503_15_gram1878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1878_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_15_gram1878_run16 : Option (Grid 11) := box17503_15_gram1878_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1878_run16_eq : (box17503_15_gram1878_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_15_gram1878_run16 := by decide +kernel

private theorem box17503_15_gram1878_run : box17503_15_gram1877_left.bind (run row17503Orientation.signs 17 0x4098809490a2905292a1408121a0a940a28591849084905284a140a1a981a08182a0) = box17503_15_gram1878_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4098809490a2905292a1408121a0a940a28591849084905284a140a1a981a08182a0 box17503_15_gram1878_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490a2905292a1408121a0a940a285 box17503_15_gram1878_run8_eq (box17503_15_gram1878_run16_eq))

def box17503_15_gram1878 : Tree 11 := .close 17 0x4098809490a2905292a1408121a0a940a28591849084905284a140a1a981a08182a0
private theorem box17503_15_gram1878_checked : box17503_15_gram1878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1877_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1878_run (by decide +kernel)

private def box17503_15_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1877_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a94091a850a891849084905284a140a1a981a081))).map Grid.toRows)
private def box17503_15_gram1879_run0 : Option (Grid 11) := box17503_15_gram1879_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1879_run0_eq : (box17503_15_gram1877_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a94091a850a891849084905284a140a1a981a081)) = box17503_15_gram1879_run0 := by decide +kernel

private def box17503_15_gram1879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1879_run0.bind (run row17503Orientation.signs 7 0x409890a2905292a121a0a94091a8))).map Grid.toRows)
private def box17503_15_gram1879_run8 : Option (Grid 11) := box17503_15_gram1879_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1879_run8_eq : (box17503_15_gram1879_run0.bind (run row17503Orientation.signs 7 0x409890a2905292a121a0a94091a8)) = box17503_15_gram1879_run8 := by decide +kernel

private theorem box17503_15_gram1879_run : box17503_15_gram1877_right.bind (run row17503Orientation.signs 15 0x409890a2905292a121a0a94091a850a891849084905284a140a1a981a081) = box17503_15_gram1879_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x409890a2905292a121a0a94091a850a891849084905284a140a1a981a081 box17503_15_gram1879_run0_eq (box17503_15_gram1879_run8_eq)

def box17503_15_gram1879 : Tree 11 := .close 15 0x409890a2905292a121a0a94091a850a891849084905284a140a1a981a081
private theorem box17503_15_gram1879_checked : box17503_15_gram1879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1877_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1879_run (by decide +kernel)

def box17503_15_gram1877 : Tree 11 := .split 25 0xa285928582a0a28582a0a28582a0a28582a0954354a193814381a2519031215053a851a850a8918484a1a3819381a0818031 1 10 (133563052548788) box17503_15_gram1878 box17503_15_gram1879
private theorem box17503_15_gram1877_checked : box17503_15_gram1877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1876_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1877_run box17503_15_gram1877_left_eq box17503_15_gram1877_right_eq box17503_15_gram1878_checked box17503_15_gram1879_checked

private def box17503_15_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1876_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a890a4918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1880_run0 : Option (Grid 11) := box17503_15_gram1880_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1880_run0_eq : (box17503_15_gram1876_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a890a4918484a140a1a981a0818031)) = box17503_15_gram1880_run0 := by decide +kernel

private def box17503_15_gram1880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1880_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25191a8))).map Grid.toRows)
private def box17503_15_gram1880_run8 : Option (Grid 11) := box17503_15_gram1880_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1880_run8_eq : (box17503_15_gram1880_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25191a8)) = box17503_15_gram1880_run8 := by decide +kernel

private def box17503_15_gram1880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1880_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1880_run16 : Option (Grid 11) := box17503_15_gram1880_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1880_run16_eq : (box17503_15_gram1880_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram1880_run16 := by decide +kernel

private theorem box17503_15_gram1880_run : box17503_15_gram1876_right.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a890a4918484a140a1a981a0818031) = box17503_15_gram1880_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a890a4918484a140a1a981a0818031 box17503_15_gram1880_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a093814381a25191a8 box17503_15_gram1880_run8_eq (box17503_15_gram1880_run16_eq))

private def box17503_15_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1880_run16 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1880_left : Option (Grid 11) := box17503_15_gram1880_leftRows.map Grid.ofRows
private theorem box17503_15_gram1880_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1880_run16 0 0 1 10 (133563052548788) false = box17503_15_gram1880_left := by decide +kernel

private def box17503_15_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1880_run16 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1880_right : Option (Grid 11) := box17503_15_gram1880_rightRows.map Grid.ofRows
private theorem box17503_15_gram1880_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1880_run16 0 0 1 10 (133563052548788) true = box17503_15_gram1880_right := by decide +kernel

private def box17503_15_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1880_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a891849084a94384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1881_run0 : Option (Grid 11) := box17503_15_gram1881_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1881_run0_eq : (box17503_15_gram1880_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a891849084a94384a140a1a381a081a941)) = box17503_15_gram1881_run0 := by decide +kernel

private def box17503_15_gram1881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1881_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram1881_run8 : Option (Grid 11) := box17503_15_gram1881_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1881_run8_eq : (box17503_15_gram1881_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a8)) = box17503_15_gram1881_run8 := by decide +kernel

private def box17503_15_gram1881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1881_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a28592859543))).map Grid.toRows)
private def box17503_15_gram1881_run16 : Option (Grid 11) := box17503_15_gram1881_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1881_run16_eq : (box17503_15_gram1881_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a28592859543)) = box17503_15_gram1881_run16 := by decide +kernel

private def box17503_15_gram1881_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1881_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a8))).map Grid.toRows)
private def box17503_15_gram1881_run24 : Option (Grid 11) := box17503_15_gram1881_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1881_run24_eq : (box17503_15_gram1881_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a041a9809180913093a8)) = box17503_15_gram1881_run24 := by decide +kernel

private def box17503_15_gram1881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1881_run24.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_15_gram1881_run32 : Option (Grid 11) := box17503_15_gram1881_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1881_run32_eq : (box17503_15_gram1881_run24.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_15_gram1881_run32 := by decide +kernel

private theorem box17503_15_gram1881_run : box17503_15_gram1880_left.bind (run row17503Orientation.signs 34 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a891849084a94384a140a1a381a081a941) = box17503_15_gram1881_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a891849084a94384a140a1a381a081a941 box17503_15_gram1881_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a8 box17503_15_gram1881_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a28592859543 box17503_15_gram1881_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a190a150a1a941a041a9809180913093a8 box17503_15_gram1881_run24_eq (box17503_15_gram1881_run32_eq))))

def box17503_15_gram1881 : Tree 11 := .close 34 0x905292a190a150a1a941a041a9809180913093a84098a285a943905282a0a2859285954354a1438182a021a093a853a851a850a891849084a94384a140a1a381a081a941
private theorem box17503_15_gram1881_checked : box17503_15_gram1881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1880_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1881_run (by decide +kernel)

private def box17503_15_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1880_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1882_run0 : Option (Grid 11) := box17503_15_gram1882_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1882_run0_eq : (box17503_15_gram1880_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941)) = box17503_15_gram1882_run0 := by decide +kernel

private def box17503_15_gram1882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1882_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_15_gram1882_run8 : Option (Grid 11) := box17503_15_gram1882_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1882_run8_eq : (box17503_15_gram1882_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a8)) = box17503_15_gram1882_run8 := by decide +kernel

private def box17503_15_gram1882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1882_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a285))).map Grid.toRows)
private def box17503_15_gram1882_run16 : Option (Grid 11) := box17503_15_gram1882_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1882_run16_eq : (box17503_15_gram1882_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a285)) = box17503_15_gram1882_run16 := by decide +kernel

private def box17503_15_gram1882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1882_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381))).map Grid.toRows)
private def box17503_15_gram1882_run24 : Option (Grid 11) := box17503_15_gram1882_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1882_run24_eq : (box17503_15_gram1882_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381)) = box17503_15_gram1882_run24 := by decide +kernel

private def box17503_15_gram1882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1882_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a8))).map Grid.toRows)
private def box17503_15_gram1882_run32 : Option (Grid 11) := box17503_15_gram1882_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1882_run32_eq : (box17503_15_gram1882_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a0419130a92093a8)) = box17503_15_gram1882_run32 := by decide +kernel

private def box17503_15_gram1882_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1882_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram1882_run40 : Option (Grid 11) := box17503_15_gram1882_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1882_run40_eq : (box17503_15_gram1882_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram1882_run40 := by decide +kernel

private theorem box17503_15_gram1882_run : box17503_15_gram1880_right.bind (run row17503Orientation.signs 41 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941) = box17503_15_gram1882_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941 box17503_15_gram1882_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a8 box17503_15_gram1882_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a285 box17503_15_gram1882_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381 box17503_15_gram1882_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a941a0419130a92093a8 box17503_15_gram1882_run32_eq (box17503_15_gram1882_run40_eq)))))

def box17503_15_gram1882 : Tree 11 := .close 41 0x905292a190a150a1a941a0419130a92093a850a8409891849084a943905240a14381a041849040989285905221a095a8a2859285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941
private theorem box17503_15_gram1882_checked : box17503_15_gram1882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1880_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1882_run (by decide +kernel)

def box17503_15_gram1880 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a890a4918484a140a1a981a0818031 1 10 (133563052548788) box17503_15_gram1881 box17503_15_gram1882
private theorem box17503_15_gram1880_checked : box17503_15_gram1880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1876_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1880_run box17503_15_gram1880_left_eq box17503_15_gram1880_right_eq box17503_15_gram1881_checked box17503_15_gram1882_checked

def box17503_15_gram1876 : Tree 11 := .split 1 0x91a8 1 8 (165292165390749) box17503_15_gram1877 box17503_15_gram1880
private theorem box17503_15_gram1876_checked : box17503_15_gram1876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1864_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1876_run box17503_15_gram1876_left_eq box17503_15_gram1876_right_eq box17503_15_gram1877_checked box17503_15_gram1880_checked

def box17503_15_gram1864 : Tree 11 := .split 0 0x0 8 10 (-66030530111298) box17503_15_gram1865 box17503_15_gram1876
theorem box17503_15_gram1864_checked : box17503_15_gram1864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1863_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1864_run box17503_15_gram1864_left_eq box17503_15_gram1864_right_eq box17503_15_gram1865_checked box17503_15_gram1876_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
