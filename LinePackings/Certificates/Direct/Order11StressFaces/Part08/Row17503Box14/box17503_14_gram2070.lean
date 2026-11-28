module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2038_right.bind (run row17503Orientation.signs 4 0x938191a451a49183))).map Grid.toRows)
private def box17503_14_gram2070_run0 : Option (Grid 11) := box17503_14_gram2070_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2070_run0_eq : (box17503_14_gram2038_right.bind (run row17503Orientation.signs 4 0x938191a451a49183)) = box17503_14_gram2070_run0 := by decide +kernel

private theorem box17503_14_gram2070_run : box17503_14_gram2038_right.bind (run row17503Orientation.signs 4 0x938191a451a49183) = box17503_14_gram2070_run0 :=
  box17503_14_gram2070_run0_eq

private def box17503_14_gram2070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2070_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2070_left : Option (Grid 11) := box17503_14_gram2070_leftRows.map Grid.ofRows
private theorem box17503_14_gram2070_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2070_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2070_left := by decide +kernel

private def box17503_14_gram2070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2070_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2070_right : Option (Grid 11) := box17503_14_gram2070_rightRows.map Grid.ofRows
private theorem box17503_14_gram2070_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2070_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2070_right := by decide +kernel

private def box17503_14_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2070_left.bind (run row17503Orientation.signs 6 0x84a554a1a941903191a851a8))).map Grid.toRows)
private def box17503_14_gram2071_run0 : Option (Grid 11) := box17503_14_gram2071_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2071_run0_eq : (box17503_14_gram2070_left.bind (run row17503Orientation.signs 6 0x84a554a1a941903191a851a8)) = box17503_14_gram2071_run0 := by decide +kernel

private theorem box17503_14_gram2071_run : box17503_14_gram2070_left.bind (run row17503Orientation.signs 6 0x84a554a1a941903191a851a8) = box17503_14_gram2071_run0 :=
  box17503_14_gram2071_run0_eq

private def box17503_14_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2071_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2071_left : Option (Grid 11) := box17503_14_gram2071_leftRows.map Grid.ofRows
private theorem box17503_14_gram2071_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2071_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2071_left := by decide +kernel

private def box17503_14_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2071_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2071_right : Option (Grid 11) := box17503_14_gram2071_rightRows.map Grid.ofRows
private theorem box17503_14_gram2071_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2071_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2071_right := by decide +kernel

private def box17503_14_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2071_left.bind (run row17503Orientation.signs 8 0x9543438193a853a884a150a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2072_run0 : Option (Grid 11) := box17503_14_gram2072_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2072_run0_eq : (box17503_14_gram2071_left.bind (run row17503Orientation.signs 8 0x9543438193a853a884a150a1a381a0818031)) = box17503_14_gram2072_run0 := by decide +kernel

private def box17503_14_gram2072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2072_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_14_gram2072_run8 : Option (Grid 11) := box17503_14_gram2072_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2072_run8_eq : (box17503_14_gram2072_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_14_gram2072_run8 := by decide +kernel

private theorem box17503_14_gram2072_run : box17503_14_gram2071_left.bind (run row17503Orientation.signs 9 0x9543438193a853a884a150a1a381a0818031) = box17503_14_gram2072_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9543438193a853a884a150a1a381a0818031 box17503_14_gram2072_run0_eq (box17503_14_gram2072_run8_eq)

private def box17503_14_gram2072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2072_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2072_left : Option (Grid 11) := box17503_14_gram2072_leftRows.map Grid.ofRows
private theorem box17503_14_gram2072_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2072_run8 0 0 1 10 (145188335813993) false = box17503_14_gram2072_left := by decide +kernel

private def box17503_14_gram2072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2072_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2072_right : Option (Grid 11) := box17503_14_gram2072_rightRows.map Grid.ofRows
private theorem box17503_14_gram2072_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2072_run8 0 0 1 10 (145188335813993) true = box17503_14_gram2072_right := by decide +kernel

private def box17503_14_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2072_left.bind (run row17503Orientation.signs 5 0x93a8a943438184a1a381))).map Grid.toRows)
private def box17503_14_gram2073_run0 : Option (Grid 11) := box17503_14_gram2073_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2073_run0_eq : (box17503_14_gram2072_left.bind (run row17503Orientation.signs 5 0x93a8a943438184a1a381)) = box17503_14_gram2073_run0 := by decide +kernel

private theorem box17503_14_gram2073_run : box17503_14_gram2072_left.bind (run row17503Orientation.signs 5 0x93a8a943438184a1a381) = box17503_14_gram2073_run0 :=
  box17503_14_gram2073_run0_eq

private def box17503_14_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2073_run0 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2073_left : Option (Grid 11) := box17503_14_gram2073_leftRows.map Grid.ofRows
private theorem box17503_14_gram2073_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2073_run0 0 0 8 10 (-46561892958370) false = box17503_14_gram2073_left := by decide +kernel

private def box17503_14_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2073_run0 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2073_right : Option (Grid 11) := box17503_14_gram2073_rightRows.map Grid.ofRows
private theorem box17503_14_gram2073_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2073_run0 0 0 8 10 (-46561892958370) true = box17503_14_gram2073_right := by decide +kernel

private def box17503_14_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2073_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a850a89184a943904384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2074_run0 : Option (Grid 11) := box17503_14_gram2074_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2074_run0_eq : (box17503_14_gram2073_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a850a89184a943904384a140a1a381a081)) = box17503_14_gram2074_run0 := by decide +kernel

private def box17503_14_gram2074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2074_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a8))).map Grid.toRows)
private def box17503_14_gram2074_run8 : Option (Grid 11) := box17503_14_gram2074_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2074_run8_eq : (box17503_14_gram2074_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a8)) = box17503_14_gram2074_run8 := by decide +kernel

private def box17503_14_gram2074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2074_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04192a095a8a0984098a9439052))).map Grid.toRows)
private def box17503_14_gram2074_run16 : Option (Grid 11) := box17503_14_gram2074_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2074_run16_eq : (box17503_14_gram2074_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04192a095a8a0984098a9439052)) = box17503_14_gram2074_run16 := by decide +kernel

private def box17503_14_gram2074_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2074_run16.bind (run row17503Orientation.signs 4 0x40988094905250a1))).map Grid.toRows)
private def box17503_14_gram2074_run24 : Option (Grid 11) := box17503_14_gram2074_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2074_run24_eq : (box17503_14_gram2074_run16.bind (run row17503Orientation.signs 4 0x40988094905250a1)) = box17503_14_gram2074_run24 := by decide +kernel

private theorem box17503_14_gram2074_run : box17503_14_gram2073_left.bind (run row17503Orientation.signs 28 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a850a89184a943904384a140a1a381a081) = box17503_14_gram2074_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a850a89184a943904384a140a1a381a081 box17503_14_gram2074_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a8 box17503_14_gram2074_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905250a140a1a04192a095a8a0984098a9439052 box17503_14_gram2074_run16_eq (box17503_14_gram2074_run24_eq)))

def box17503_14_gram2074 : Tree 11 := .close 28 0x40988094905250a140a1a04192a095a8a0984098a943905292a14381a251215095a893a891a851a850a89184a943904384a140a1a381a081
private theorem box17503_14_gram2074_checked : box17503_14_gram2074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2073_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2074_run (by decide +kernel)

private def box17503_14_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2073_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251215095a893a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2075_run0 : Option (Grid 11) := box17503_14_gram2075_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2075_run0_eq : (box17503_14_gram2073_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251215095a893a851a850a89184a94384a140a1a381a081)) = box17503_14_gram2075_run0 := by decide +kernel

private def box17503_14_gram2075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2075_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251215095a893a8))).map Grid.toRows)
private def box17503_14_gram2075_run8 : Option (Grid 11) := box17503_14_gram2075_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2075_run8_eq : (box17503_14_gram2075_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251215095a893a8)) = box17503_14_gram2075_run8 := by decide +kernel

private def box17503_14_gram2075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2075_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2075_run16 : Option (Grid 11) := box17503_14_gram2075_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2075_run16_eq : (box17503_14_gram2075_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2075_run16 := by decide +kernel

private theorem box17503_14_gram2075_run : box17503_14_gram2073_right.bind (run row17503Orientation.signs 17 0x409880944093905292a1a251215095a893a851a850a89184a94384a140a1a381a081) = box17503_14_gram2075_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x409880944093905292a1a251215095a893a851a850a89184a94384a140a1a381a081 box17503_14_gram2075_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x409880944093905292a1a251215095a893a8 box17503_14_gram2075_run8_eq (box17503_14_gram2075_run16_eq))

def box17503_14_gram2075 : Tree 11 := .close 17 0x409880944093905292a1a251215095a893a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2075_checked : box17503_14_gram2075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2073_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2075_run (by decide +kernel)

def box17503_14_gram2073 : Tree 11 := .split 5 0x93a8a943438184a1a381 8 10 (-46561892958370) box17503_14_gram2074 box17503_14_gram2075
private theorem box17503_14_gram2073_checked : box17503_14_gram2073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2072_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2073_run box17503_14_gram2073_left_eq box17503_14_gram2073_right_eq box17503_14_gram2074_checked box17503_14_gram2075_checked

private def box17503_14_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2072_right.bind (run row17503Orientation.signs 8 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a251215093a851a850a851a4a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2076_run0 : Option (Grid 11) := box17503_14_gram2076_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2076_run0_eq : (box17503_14_gram2072_right.bind (run row17503Orientation.signs 8 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a251215093a851a850a851a4a94384a1a381a081)) = box17503_14_gram2076_run0 := by decide +kernel

private def box17503_14_gram2076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2076_run0.bind (run row17503Orientation.signs 8 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a2512150))).map Grid.toRows)
private def box17503_14_gram2076_run8 : Option (Grid 11) := box17503_14_gram2076_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2076_run8_eq : (box17503_14_gram2076_run0.bind (run row17503Orientation.signs 8 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a2512150)) = box17503_14_gram2076_run8 := by decide +kernel

private def box17503_14_gram2076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2076_run8.bind (run row17503Orientation.signs 8 0x928582a0829595a893a8a285a94393a882959285a94382a0))).map Grid.toRows)
private def box17503_14_gram2076_run16 : Option (Grid 11) := box17503_14_gram2076_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2076_run16_eq : (box17503_14_gram2076_run8.bind (run row17503Orientation.signs 8 0x928582a0829595a893a8a285a94393a882959285a94382a0)) = box17503_14_gram2076_run16 := by decide +kernel

private def box17503_14_gram2076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2076_run16.bind (run row17503Orientation.signs 4 0x928582a0829595a8))).map Grid.toRows)
private def box17503_14_gram2076_run24 : Option (Grid 11) := box17503_14_gram2076_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2076_run24_eq : (box17503_14_gram2076_run16.bind (run row17503Orientation.signs 4 0x928582a0829595a8)) = box17503_14_gram2076_run24 := by decide +kernel

private theorem box17503_14_gram2076_run : box17503_14_gram2072_right.bind (run row17503Orientation.signs 28 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a251215093a851a850a851a4a94384a1a381a081) = box17503_14_gram2076_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a251215093a851a850a851a4a94384a1a381a081 box17503_14_gram2076_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a2512150 box17503_14_gram2076_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x928582a0829595a893a8a285a94393a882959285a94382a0 box17503_14_gram2076_run16_eq (box17503_14_gram2076_run24_eq)))

private def box17503_14_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2076_run24 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2076_left : Option (Grid 11) := box17503_14_gram2076_leftRows.map Grid.ofRows
private theorem box17503_14_gram2076_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2076_run24 0 0 8 10 (-46561892958370) false = box17503_14_gram2076_left := by decide +kernel

private def box17503_14_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2076_run24 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2076_right : Option (Grid 11) := box17503_14_gram2076_rightRows.map Grid.ofRows
private theorem box17503_14_gram2076_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2076_run24 0 0 8 10 (-46561892958370) true = box17503_14_gram2076_right := by decide +kernel

private def box17503_14_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2076_left.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a850a8a28591a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2077_run0 : Option (Grid 11) := box17503_14_gram2077_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2077_run0_eq : (box17503_14_gram2076_left.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a850a8a28591a4a94384a140a1a381a081)) = box17503_14_gram2077_run0 := by decide +kernel

private def box17503_14_gram2077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2077_run0.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram2077_run8 : Option (Grid 11) := box17503_14_gram2077_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2077_run8_eq : (box17503_14_gram2077_run0.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a8)) = box17503_14_gram2077_run8 := by decide +kernel

private def box17503_14_gram2077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2077_run8.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381))).map Grid.toRows)
private def box17503_14_gram2077_run16 : Option (Grid 11) := box17503_14_gram2077_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2077_run16_eq : (box17503_14_gram2077_run8.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381)) = box17503_14_gram2077_run16 := by decide +kernel

private def box17503_14_gram2077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2077_run16.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a8))).map Grid.toRows)
private def box17503_14_gram2077_run24 : Option (Grid 11) := box17503_14_gram2077_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2077_run24_eq : (box17503_14_gram2077_run16.bind (run row17503Orientation.signs 8 0x8410409880944093905292a150a14381a251a04121a0849095a8)) = box17503_14_gram2077_run24 := by decide +kernel

private def box17503_14_gram2077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2077_run24.bind (run row17503Orientation.signs 5 0x84104098809440939052))).map Grid.toRows)
private def box17503_14_gram2077_run32 : Option (Grid 11) := box17503_14_gram2077_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2077_run32_eq : (box17503_14_gram2077_run24.bind (run row17503Orientation.signs 5 0x84104098809440939052)) = box17503_14_gram2077_run32 := by decide +kernel

private theorem box17503_14_gram2077_run : box17503_14_gram2076_left.bind (run row17503Orientation.signs 37 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a850a8a28591a4a94384a140a1a381a081) = box17503_14_gram2077_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a850a8a28591a4a94384a140a1a381a081 box17503_14_gram2077_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a8 box17503_14_gram2077_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381 box17503_14_gram2077_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8410409880944093905292a150a14381a251a04121a0849095a8 box17503_14_gram2077_run24_eq (box17503_14_gram2077_run32_eq))))

def box17503_14_gram2077 : Tree 11 := .close 37 0x8410409880944093905292a150a14381a251a04121a0849095a893a8a0984098a9435043905254a14381a2515031215095a893a853a891a851a850a8a28591a4a94384a140a1a381a081
private theorem box17503_14_gram2077_checked : box17503_14_gram2077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2076_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2077_run (by decide +kernel)

private def box17503_14_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2076_right.bind (run row17503Orientation.signs 8 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2078_run0 : Option (Grid 11) := box17503_14_gram2078_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2078_run0_eq : (box17503_14_gram2076_right.bind (run row17503Orientation.signs 8 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_14_gram2078_run0 := by decide +kernel

private def box17503_14_gram2078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2078_run0.bind (run row17503Orientation.signs 8 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a8))).map Grid.toRows)
private def box17503_14_gram2078_run8 : Option (Grid 11) := box17503_14_gram2078_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2078_run8_eq : (box17503_14_gram2078_run0.bind (run row17503Orientation.signs 8 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a8)) = box17503_14_gram2078_run8 := by decide +kernel

private def box17503_14_gram2078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2078_run8.bind (run row17503Orientation.signs 8 0xa8408410a098409880944093a9439052))).map Grid.toRows)
private def box17503_14_gram2078_run16 : Option (Grid 11) := box17503_14_gram2078_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2078_run16_eq : (box17503_14_gram2078_run8.bind (run row17503Orientation.signs 8 0xa8408410a098409880944093a9439052)) = box17503_14_gram2078_run16 := by decide +kernel

private theorem box17503_14_gram2078_run : box17503_14_gram2076_right.bind (run row17503Orientation.signs 24 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_14_gram2078_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_14_gram2078_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a8 box17503_14_gram2078_run8_eq (box17503_14_gram2078_run16_eq))

def box17503_14_gram2078 : Tree 11 := .close 24 0xa8408410a098409880944093a943905292a1a2515031215095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_14_gram2078_checked : box17503_14_gram2078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2076_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2078_run (by decide +kernel)

def box17503_14_gram2076 : Tree 11 := .split 28 0x928582a0829595a893a8a285a94393a882959285a94382a095a893a851a4a94354a14381a251215093a851a850a851a4a94384a1a381a081 8 10 (-46561892958370) box17503_14_gram2077 box17503_14_gram2078
private theorem box17503_14_gram2076_checked : box17503_14_gram2076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2072_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2076_run box17503_14_gram2076_left_eq box17503_14_gram2076_right_eq box17503_14_gram2077_checked box17503_14_gram2078_checked

def box17503_14_gram2072 : Tree 11 := .split 9 0x9543438193a853a884a150a1a381a0818031 1 10 (145188335813993) box17503_14_gram2073 box17503_14_gram2076
private theorem box17503_14_gram2072_checked : box17503_14_gram2072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2071_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2072_run box17503_14_gram2072_left_eq box17503_14_gram2072_right_eq box17503_14_gram2073_checked box17503_14_gram2076_checked

private def box17503_14_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2071_right.bind (run row17503Orientation.signs 8 0x954354a193a853a891a851a8a381438150818031))).map Grid.toRows)
private def box17503_14_gram2079_run0 : Option (Grid 11) := box17503_14_gram2079_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2079_run0_eq : (box17503_14_gram2071_right.bind (run row17503Orientation.signs 8 0x954354a193a853a891a851a8a381438150818031)) = box17503_14_gram2079_run0 := by decide +kernel

private def box17503_14_gram2079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2079_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_14_gram2079_run8 : Option (Grid 11) := box17503_14_gram2079_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2079_run8_eq : (box17503_14_gram2079_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_14_gram2079_run8 := by decide +kernel

private theorem box17503_14_gram2079_run : box17503_14_gram2071_right.bind (run row17503Orientation.signs 10 0x954354a193a853a891a851a8a381438150818031) = box17503_14_gram2079_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a193a853a891a851a8a381438150818031 box17503_14_gram2079_run0_eq (box17503_14_gram2079_run8_eq)

private def box17503_14_gram2079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2079_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2079_left : Option (Grid 11) := box17503_14_gram2079_leftRows.map Grid.ofRows
private theorem box17503_14_gram2079_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2079_run8 0 0 1 10 (145188335813993) false = box17503_14_gram2079_left := by decide +kernel

private def box17503_14_gram2079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2079_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2079_right : Option (Grid 11) := box17503_14_gram2079_rightRows.map Grid.ofRows
private theorem box17503_14_gram2079_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2079_run8 0 0 1 10 (145188335813993) true = box17503_14_gram2079_right := by decide +kernel

private def box17503_14_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2079_left.bind (run row17503Orientation.signs 5 0x93a8a9434381503184a1))).map Grid.toRows)
private def box17503_14_gram2080_run0 : Option (Grid 11) := box17503_14_gram2080_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2080_run0_eq : (box17503_14_gram2079_left.bind (run row17503Orientation.signs 5 0x93a8a9434381503184a1)) = box17503_14_gram2080_run0 := by decide +kernel

private theorem box17503_14_gram2080_run : box17503_14_gram2079_left.bind (run row17503Orientation.signs 5 0x93a8a9434381503184a1) = box17503_14_gram2080_run0 :=
  box17503_14_gram2080_run0_eq

private def box17503_14_gram2080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2080_run0 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram2080_left : Option (Grid 11) := box17503_14_gram2080_leftRows.map Grid.ofRows
private theorem box17503_14_gram2080_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2080_run0 0 0 8 10 (-46561892958370) false = box17503_14_gram2080_left := by decide +kernel

private def box17503_14_gram2080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2080_run0 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram2080_right : Option (Grid 11) := box17503_14_gram2080_rightRows.map Grid.ofRows
private theorem box17503_14_gram2080_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2080_run0 0 0 8 10 (-46561892958370) true = box17503_14_gram2080_right := by decide +kernel

private def box17503_14_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2080_left.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a853a891a851a850a8a94340a1a381a081))).map Grid.toRows)
private def box17503_14_gram2081_run0 : Option (Grid 11) := box17503_14_gram2081_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2081_run0_eq : (box17503_14_gram2080_left.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a853a891a851a850a8a94340a1a381a081)) = box17503_14_gram2081_run0 := by decide +kernel

private def box17503_14_gram2081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2081_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a8))).map Grid.toRows)
private def box17503_14_gram2081_run8 : Option (Grid 11) := box17503_14_gram2081_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2081_run8_eq : (box17503_14_gram2081_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a8)) = box17503_14_gram2081_run8 := by decide +kernel

private def box17503_14_gram2081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2081_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a94390439052))).map Grid.toRows)
private def box17503_14_gram2081_run16 : Option (Grid 11) := box17503_14_gram2081_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2081_run16_eq : (box17503_14_gram2081_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a94390439052)) = box17503_14_gram2081_run16 := by decide +kernel

private def box17503_14_gram2081_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2081_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a94191802150))).map Grid.toRows)
private def box17503_14_gram2081_run24 : Option (Grid 11) := box17503_14_gram2081_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2081_run24_eq : (box17503_14_gram2081_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a94191802150)) = box17503_14_gram2081_run24 := by decide +kernel

private def box17503_14_gram2081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2081_run24.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a8))).map Grid.toRows)
private def box17503_14_gram2081_run32 : Option (Grid 11) := box17503_14_gram2081_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2081_run32_eq : (box17503_14_gram2081_run24.bind (run row17503Orientation.signs 8 0x20544293509292a190415021a280913021304310321082a932a993a8)) = box17503_14_gram2081_run32 := by decide +kernel

private def box17503_14_gram2081_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2081_run32.bind (run row17503Orientation.signs 6 0x20544293509292a190415021))).map Grid.toRows)
private def box17503_14_gram2081_run40 : Option (Grid 11) := box17503_14_gram2081_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2081_run40_eq : (box17503_14_gram2081_run32.bind (run row17503Orientation.signs 6 0x20544293509292a190415021)) = box17503_14_gram2081_run40 := by decide +kernel

private theorem box17503_14_gram2081_run : box17503_14_gram2080_left.bind (run row17503Orientation.signs 46 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a853a891a851a850a8a94340a1a381a081) = box17503_14_gram2081_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a853a891a851a850a8a94340a1a381a081 box17503_14_gram2081_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a8 box17503_14_gram2081_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a94390439052 box17503_14_gram2081_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a94191802150 box17503_14_gram2081_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x20544293509292a190415021a280913021304310321082a932a993a8 box17503_14_gram2081_run32_eq (box17503_14_gram2081_run40_eq)))))

def box17503_14_gram2081 : Tree 11 := .close 46 0x20544293509292a190415021a280913021304310321082a932a993a840989052a25192514251a9419180215095a892a8509882a58295a9439043905254a192a14351a2515031215095a893a853a891a851a850a8a94340a1a381a081
private theorem box17503_14_gram2081_checked : box17503_14_gram2081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2080_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2081_run (by decide +kernel)

private def box17503_14_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2080_right.bind (run row17503Orientation.signs 8 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2082_run0 : Option (Grid 11) := box17503_14_gram2082_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2082_run0_eq : (box17503_14_gram2080_right.bind (run row17503Orientation.signs 8 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081)) = box17503_14_gram2082_run0 := by decide +kernel

private def box17503_14_gram2082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2082_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a8))).map Grid.toRows)
private def box17503_14_gram2082_run8 : Option (Grid 11) := box17503_14_gram2082_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2082_run8_eq : (box17503_14_gram2082_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a8)) = box17503_14_gram2082_run8 := by decide +kernel

private def box17503_14_gram2082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2082_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a25150419180215095a850984098a94390439052))).map Grid.toRows)
private def box17503_14_gram2082_run16 : Option (Grid 11) := box17503_14_gram2082_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2082_run16_eq : (box17503_14_gram2082_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a25150419180215095a850984098a94390439052)) = box17503_14_gram2082_run16 := by decide +kernel

private def box17503_14_gram2082_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2082_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a2515041))).map Grid.toRows)
private def box17503_14_gram2082_run24 : Option (Grid 11) := box17503_14_gram2082_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2082_run24_eq : (box17503_14_gram2082_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a2515041)) = box17503_14_gram2082_run24 := by decide +kernel

private theorem box17503_14_gram2082_run : box17503_14_gram2080_right.bind (run row17503Orientation.signs 29 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081) = box17503_14_gram2082_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081 box17503_14_gram2082_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a8 box17503_14_gram2082_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a25150419180215095a850984098a94390439052 box17503_14_gram2082_run16_eq (box17503_14_gram2082_run24_eq)))

def box17503_14_gram2082 : Tree 11 := .close 29 0x8094905292a1a25150419180215095a850984098a9439043905254a192a14381a2515031215095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram2082_checked : box17503_14_gram2082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2080_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2082_run (by decide +kernel)

def box17503_14_gram2080 : Tree 11 := .split 5 0x93a8a9434381503184a1 8 10 (-46561892958370) box17503_14_gram2081 box17503_14_gram2082
private theorem box17503_14_gram2080_checked : box17503_14_gram2080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2079_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2080_run box17503_14_gram2080_left_eq box17503_14_gram2080_right_eq box17503_14_gram2081_checked box17503_14_gram2082_checked

private def box17503_14_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2079_right.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a475a184a140a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_14_gram2083_run0 : Option (Grid 11) := box17503_14_gram2083_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run0_eq : (box17503_14_gram2079_right.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a475a184a140a1a381a081a251a941a031)) = box17503_14_gram2083_run0 := by decide +kernel

private def box17503_14_gram2083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run0.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a4))).map Grid.toRows)
private def box17503_14_gram2083_run8 : Option (Grid 11) := box17503_14_gram2083_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run8_eq : (box17503_14_gram2083_run0.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a4)) = box17503_14_gram2083_run8 := by decide +kernel

private def box17503_14_gram2083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run8.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a14381657150312150))).map Grid.toRows)
private def box17503_14_gram2083_run16 : Option (Grid 11) := box17503_14_gram2083_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run16_eq : (box17503_14_gram2083_run8.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a14381657150312150)) = box17503_14_gram2083_run16 := by decide +kernel

private def box17503_14_gram2083_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run16.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194))).map Grid.toRows)
private def box17503_14_gram2083_run24 : Option (Grid 11) := box17503_14_gram2083_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run24_eq : (box17503_14_gram2083_run16.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194)) = box17503_14_gram2083_run24 := by decide +kernel

private def box17503_14_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run24.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a2514251))).map Grid.toRows)
private def box17503_14_gram2083_run32 : Option (Grid 11) := box17503_14_gram2083_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run32_eq : (box17503_14_gram2083_run24.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a2514251)) = box17503_14_gram2083_run32 := by decide +kernel

private def box17503_14_gram2083_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run32.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194))).map Grid.toRows)
private def box17503_14_gram2083_run40 : Option (Grid 11) := box17503_14_gram2083_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run40_eq : (box17503_14_gram2083_run32.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194)) = box17503_14_gram2083_run40 := by decide +kernel

private def box17503_14_gram2083_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run40.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381))).map Grid.toRows)
private def box17503_14_gram2083_run48 : Option (Grid 11) := box17503_14_gram2083_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run48_eq : (box17503_14_gram2083_run40.bind (run row17503Orientation.signs 8 0x312032542154429392434381425184902150321093a850984296a94390524381)) = box17503_14_gram2083_run48 := by decide +kernel

private def box17503_14_gram2083_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2083_run48.bind (run row17503Orientation.signs 8 0x31203254215442939243438142518490))).map Grid.toRows)
private def box17503_14_gram2083_run56 : Option (Grid 11) := box17503_14_gram2083_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2083_run56_eq : (box17503_14_gram2083_run48.bind (run row17503Orientation.signs 8 0x31203254215442939243438142518490)) = box17503_14_gram2083_run56 := by decide +kernel

private theorem box17503_14_gram2083_run : box17503_14_gram2079_right.bind (run row17503Orientation.signs 64 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a475a184a140a1a381a081a251a941a031) = box17503_14_gram2083_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a475a184a140a1a381a081a251a941a031 box17503_14_gram2083_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a4 box17503_14_gram2083_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a14381657150312150 box17503_14_gram2083_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194 box17503_14_gram2083_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a2514251 box17503_14_gram2083_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194 box17503_14_gram2083_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x312032542154429392434381425184902150321093a850984296a94390524381 box17503_14_gram2083_run48_eq (box17503_14_gram2083_run56_eq)))))))

def box17503_14_gram2083 : Tree 11 := .close 64 0x312032542154429392434381425184902150321093a850984296a94390524381645195a893a892a884a582a582956194a943924354a1438165716451a251425190315031215095a893a884a551a46194a94375a154a192a1438165715031215064a993a891a861a851a850a891a451a475a184a140a1a381a081a251a941a031
private theorem box17503_14_gram2083_checked : box17503_14_gram2083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2079_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2083_run (by decide +kernel)

def box17503_14_gram2079 : Tree 11 := .split 10 0x954354a193a853a891a851a8a381438150818031 1 10 (145188335813993) box17503_14_gram2080 box17503_14_gram2083
private theorem box17503_14_gram2079_checked : box17503_14_gram2079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2071_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2079_run box17503_14_gram2079_left_eq box17503_14_gram2079_right_eq box17503_14_gram2080_checked box17503_14_gram2083_checked

def box17503_14_gram2071 : Tree 11 := .split 6 0x84a554a1a941903191a851a8 1 8 (188687280159868) box17503_14_gram2072 box17503_14_gram2079
private theorem box17503_14_gram2071_checked : box17503_14_gram2071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2070_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2071_run box17503_14_gram2071_left_eq box17503_14_gram2071_right_eq box17503_14_gram2072_checked box17503_14_gram2079_checked

private def box17503_14_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2070_right.bind (run row17503Orientation.signs 2 0x95a891a8))).map Grid.toRows)
private def box17503_14_gram2084_run0 : Option (Grid 11) := box17503_14_gram2084_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2084_run0_eq : (box17503_14_gram2070_right.bind (run row17503Orientation.signs 2 0x95a891a8)) = box17503_14_gram2084_run0 := by decide +kernel

private theorem box17503_14_gram2084_run : box17503_14_gram2070_right.bind (run row17503Orientation.signs 2 0x95a891a8) = box17503_14_gram2084_run0 :=
  box17503_14_gram2084_run0_eq

private def box17503_14_gram2084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2084_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2084_left : Option (Grid 11) := box17503_14_gram2084_leftRows.map Grid.ofRows
private theorem box17503_14_gram2084_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2084_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2084_left := by decide +kernel

private def box17503_14_gram2084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2084_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2084_right : Option (Grid 11) := box17503_14_gram2084_rightRows.map Grid.ofRows
private theorem box17503_14_gram2084_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2084_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2084_right := by decide +kernel

private def box17503_14_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2084_left.bind (run row17503Orientation.signs 8 0x93a8a9434381a25193a851a884a1a3815081a94190318031))).map Grid.toRows)
private def box17503_14_gram2085_run0 : Option (Grid 11) := box17503_14_gram2085_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2085_run0_eq : (box17503_14_gram2084_left.bind (run row17503Orientation.signs 8 0x93a8a9434381a25193a851a884a1a3815081a94190318031)) = box17503_14_gram2085_run0 := by decide +kernel

private def box17503_14_gram2085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2085_run0.bind (run row17503Orientation.signs 4 0x93a8a9434381a251))).map Grid.toRows)
private def box17503_14_gram2085_run8 : Option (Grid 11) := box17503_14_gram2085_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2085_run8_eq : (box17503_14_gram2085_run0.bind (run row17503Orientation.signs 4 0x93a8a9434381a251)) = box17503_14_gram2085_run8 := by decide +kernel

private theorem box17503_14_gram2085_run : box17503_14_gram2084_left.bind (run row17503Orientation.signs 12 0x93a8a9434381a25193a851a884a1a3815081a94190318031) = box17503_14_gram2085_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a9434381a25193a851a884a1a3815081a94190318031 box17503_14_gram2085_run0_eq (box17503_14_gram2085_run8_eq)

private def box17503_14_gram2085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2085_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2085_left : Option (Grid 11) := box17503_14_gram2085_leftRows.map Grid.ofRows
private theorem box17503_14_gram2085_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2085_run8 0 0 1 10 (145188335813993) false = box17503_14_gram2085_left := by decide +kernel

private def box17503_14_gram2085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2085_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2085_right : Option (Grid 11) := box17503_14_gram2085_rightRows.map Grid.ofRows
private theorem box17503_14_gram2085_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2085_run8 0 0 1 10 (145188335813993) true = box17503_14_gram2085_right := by decide +kernel

private def box17503_14_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2085_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a8a94384a1a381))).map Grid.toRows)
private def box17503_14_gram2086_run0 : Option (Grid 11) := box17503_14_gram2086_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2086_run0_eq : (box17503_14_gram2085_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a8a94384a1a381)) = box17503_14_gram2086_run0 := by decide +kernel

private def box17503_14_gram2086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2086_run0.bind (run row17503Orientation.signs 3 0x93a8a9439543))).map Grid.toRows)
private def box17503_14_gram2086_run8 : Option (Grid 11) := box17503_14_gram2086_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2086_run8_eq : (box17503_14_gram2086_run0.bind (run row17503Orientation.signs 3 0x93a8a9439543)) = box17503_14_gram2086_run8 := by decide +kernel

private theorem box17503_14_gram2086_run : box17503_14_gram2085_left.bind (run row17503Orientation.signs 11 0x93a8a943954354a1438193a853a851a8a94384a1a381) = box17503_14_gram2086_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a943954354a1438193a853a851a8a94384a1a381 box17503_14_gram2086_run0_eq (box17503_14_gram2086_run8_eq)

private def box17503_14_gram2086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2086_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2086_left : Option (Grid 11) := box17503_14_gram2086_leftRows.map Grid.ofRows
private theorem box17503_14_gram2086_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2086_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram2086_left := by decide +kernel

private def box17503_14_gram2086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2086_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2086_right : Option (Grid 11) := box17503_14_gram2086_rightRows.map Grid.ofRows
private theorem box17503_14_gram2086_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2086_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram2086_right := by decide +kernel

private def box17503_14_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2086_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251215095a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2087_run0 : Option (Grid 11) := box17503_14_gram2087_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2087_run0_eq : (box17503_14_gram2086_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251215095a850a89184a94384a140a1a381a081)) = box17503_14_gram2087_run0 := by decide +kernel

private def box17503_14_gram2087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2087_run0.bind (run row17503Orientation.signs 5 0x4098905292a1a2512150))).map Grid.toRows)
private def box17503_14_gram2087_run8 : Option (Grid 11) := box17503_14_gram2087_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2087_run8_eq : (box17503_14_gram2087_run0.bind (run row17503Orientation.signs 5 0x4098905292a1a2512150)) = box17503_14_gram2087_run8 := by decide +kernel

private theorem box17503_14_gram2087_run : box17503_14_gram2086_left.bind (run row17503Orientation.signs 13 0x4098905292a1a251215095a850a89184a94384a140a1a381a081) = box17503_14_gram2087_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x4098905292a1a251215095a850a89184a94384a140a1a381a081 box17503_14_gram2087_run0_eq (box17503_14_gram2087_run8_eq)

def box17503_14_gram2087 : Tree 11 := .close 13 0x4098905292a1a251215095a850a89184a94384a140a1a381a081
private theorem box17503_14_gram2087_checked : box17503_14_gram2087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2086_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2087_run (by decide +kernel)

private def box17503_14_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2086_right.bind (run row17503Orientation.signs 8 0x843043104098905292a1a251215095a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2088_run0 : Option (Grid 11) := box17503_14_gram2088_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2088_run0_eq : (box17503_14_gram2086_right.bind (run row17503Orientation.signs 8 0x843043104098905292a1a251215095a850a8a94384a140a1a381a081)) = box17503_14_gram2088_run0 := by decide +kernel

private def box17503_14_gram2088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2088_run0.bind (run row17503Orientation.signs 6 0x843043104098905292a1a251))).map Grid.toRows)
private def box17503_14_gram2088_run8 : Option (Grid 11) := box17503_14_gram2088_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2088_run8_eq : (box17503_14_gram2088_run0.bind (run row17503Orientation.signs 6 0x843043104098905292a1a251)) = box17503_14_gram2088_run8 := by decide +kernel

private theorem box17503_14_gram2088_run : box17503_14_gram2086_right.bind (run row17503Orientation.signs 14 0x843043104098905292a1a251215095a850a8a94384a140a1a381a081) = box17503_14_gram2088_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x843043104098905292a1a251215095a850a8a94384a140a1a381a081 box17503_14_gram2088_run0_eq (box17503_14_gram2088_run8_eq)

def box17503_14_gram2088 : Tree 11 := .close 14 0x843043104098905292a1a251215095a850a8a94384a140a1a381a081
private theorem box17503_14_gram2088_checked : box17503_14_gram2088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2086_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2088_run (by decide +kernel)

def box17503_14_gram2086 : Tree 11 := .split 11 0x93a8a943954354a1438193a853a851a8a94384a1a381 8 10 (-34233587601417) box17503_14_gram2087 box17503_14_gram2088
private theorem box17503_14_gram2086_checked : box17503_14_gram2086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2085_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2086_run box17503_14_gram2086_left_eq box17503_14_gram2086_right_eq box17503_14_gram2087_checked box17503_14_gram2088_checked

private def box17503_14_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2085_right.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2089_run0 : Option (Grid 11) := box17503_14_gram2089_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2089_run0_eq : (box17503_14_gram2085_right.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_14_gram2089_run0 := by decide +kernel

private def box17503_14_gram2089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2089_run0.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a8))).map Grid.toRows)
private def box17503_14_gram2089_run8 : Option (Grid 11) := box17503_14_gram2089_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2089_run8_eq : (box17503_14_gram2089_run0.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a8)) = box17503_14_gram2089_run8 := by decide +kernel

private def box17503_14_gram2089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2089_run8.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943))).map Grid.toRows)
private def box17503_14_gram2089_run16 : Option (Grid 11) := box17503_14_gram2089_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2089_run16_eq : (box17503_14_gram2089_run8.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943)) = box17503_14_gram2089_run16 := by decide +kernel

private def box17503_14_gram2089_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2089_run16.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a9439043))).map Grid.toRows)
private def box17503_14_gram2089_run24 : Option (Grid 11) := box17503_14_gram2089_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2089_run24_eq : (box17503_14_gram2089_run16.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a9439043)) = box17503_14_gram2089_run24 := by decide +kernel

private def box17503_14_gram2089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2089_run24.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052))).map Grid.toRows)
private def box17503_14_gram2089_run32 : Option (Grid 11) := box17503_14_gram2089_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2089_run32_eq : (box17503_14_gram2089_run24.bind (run row17503Orientation.signs 8 0x841040988094905250a140a1a041849095a840989285a9439052)) = box17503_14_gram2089_run32 := by decide +kernel

private def box17503_14_gram2089_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2089_run32.bind (run row17503Orientation.signs 5 0x841040988094905250a1))).map Grid.toRows)
private def box17503_14_gram2089_run40 : Option (Grid 11) := box17503_14_gram2089_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2089_run40_eq : (box17503_14_gram2089_run32.bind (run row17503Orientation.signs 5 0x841040988094905250a1)) = box17503_14_gram2089_run40 := by decide +kernel

private theorem box17503_14_gram2089_run : box17503_14_gram2085_right.bind (run row17503Orientation.signs 45 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a850a851a4a94384a154a140a1a381a081) = box17503_14_gram2089_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a850a851a4a94384a154a140a1a381a081 box17503_14_gram2089_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a8 box17503_14_gram2089_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943 box17503_14_gram2089_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a9439043 box17503_14_gram2089_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x841040988094905250a140a1a041849095a840989285a9439052 box17503_14_gram2089_run32_eq (box17503_14_gram2089_run40_eq)))))

def box17503_14_gram2089 : Tree 11 := .close 45 0x841040988094905250a140a1a041849095a840989285a9439052438182a0849095a893a89285a94390439052a25182a095a893a8928551a4a943954354a14381a25182a093a853a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_14_gram2089_checked : box17503_14_gram2089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2085_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2089_run (by decide +kernel)

def box17503_14_gram2085 : Tree 11 := .split 12 0x93a8a9434381a25193a851a884a1a3815081a94190318031 1 10 (145188335813993) box17503_14_gram2086 box17503_14_gram2089
private theorem box17503_14_gram2085_checked : box17503_14_gram2085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2084_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2085_run box17503_14_gram2085_left_eq box17503_14_gram2085_right_eq box17503_14_gram2086_checked box17503_14_gram2089_checked

private def box17503_14_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2084_right.bind (run row17503Orientation.signs 8 0x93a8a943954393a8a94354a14381215093a853a851a884a1a3815081a94190318031))).map Grid.toRows)
private def box17503_14_gram2090_run0 : Option (Grid 11) := box17503_14_gram2090_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2090_run0_eq : (box17503_14_gram2084_right.bind (run row17503Orientation.signs 8 0x93a8a943954393a8a94354a14381215093a853a851a884a1a3815081a94190318031)) = box17503_14_gram2090_run0 := by decide +kernel

private def box17503_14_gram2090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2090_run0.bind (run row17503Orientation.signs 8 0x93a8a943954393a8a94354a14381215093a8))).map Grid.toRows)
private def box17503_14_gram2090_run8 : Option (Grid 11) := box17503_14_gram2090_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2090_run8_eq : (box17503_14_gram2090_run0.bind (run row17503Orientation.signs 8 0x93a8a943954393a8a94354a14381215093a8)) = box17503_14_gram2090_run8 := by decide +kernel

private def box17503_14_gram2090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2090_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_14_gram2090_run16 : Option (Grid 11) := box17503_14_gram2090_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2090_run16_eq : (box17503_14_gram2090_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_14_gram2090_run16 := by decide +kernel

private theorem box17503_14_gram2090_run : box17503_14_gram2084_right.bind (run row17503Orientation.signs 17 0x93a8a943954393a8a94354a14381215093a853a851a884a1a3815081a94190318031) = box17503_14_gram2090_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a943954393a8a94354a14381215093a853a851a884a1a3815081a94190318031 box17503_14_gram2090_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a943954393a8a94354a14381215093a8 box17503_14_gram2090_run8_eq (box17503_14_gram2090_run16_eq))

private def box17503_14_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2090_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2090_left : Option (Grid 11) := box17503_14_gram2090_leftRows.map Grid.ofRows
private theorem box17503_14_gram2090_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2090_run16 0 0 1 10 (145188335813993) false = box17503_14_gram2090_left := by decide +kernel

private def box17503_14_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2090_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2090_right : Option (Grid 11) := box17503_14_gram2090_rightRows.map Grid.ofRows
private theorem box17503_14_gram2090_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2090_run16 0 0 1 10 (145188335813993) true = box17503_14_gram2090_right := by decide +kernel

private def box17503_14_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2090_left.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2091_run0 : Option (Grid 11) := box17503_14_gram2091_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run0_eq : (box17503_14_gram2090_left.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251)) = box17503_14_gram2091_run0 := by decide +kernel

private def box17503_14_gram2091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run0.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a8))).map Grid.toRows)
private def box17503_14_gram2091_run8 : Option (Grid 11) := box17503_14_gram2091_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run8_eq : (box17503_14_gram2091_run0.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a8)) = box17503_14_gram2091_run8 := by decide +kernel

private def box17503_14_gram2091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run8.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a943))).map Grid.toRows)
private def box17503_14_gram2091_run16 : Option (Grid 11) := box17503_14_gram2091_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run16_eq : (box17503_14_gram2091_run8.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a943)) = box17503_14_gram2091_run16 := by decide +kernel

private def box17503_14_gram2091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run16.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285))).map Grid.toRows)
private def box17503_14_gram2091_run24 : Option (Grid 11) := box17503_14_gram2091_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run24_eq : (box17503_14_gram2091_run16.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285)) = box17503_14_gram2091_run24 := by decide +kernel

private def box17503_14_gram2091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run24.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a9439052))).map Grid.toRows)
private def box17503_14_gram2091_run32 : Option (Grid 11) := box17503_14_gram2091_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run32_eq : (box17503_14_gram2091_run24.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a9439052)) = box17503_14_gram2091_run32 := by decide +kernel

private def box17503_14_gram2091_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run32.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a041))).map Grid.toRows)
private def box17503_14_gram2091_run40 : Option (Grid 11) := box17503_14_gram2091_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run40_eq : (box17503_14_gram2091_run32.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a041)) = box17503_14_gram2091_run40 := by decide +kernel

private def box17503_14_gram2091_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run40.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a0849091809130))).map Grid.toRows)
private def box17503_14_gram2091_run48 : Option (Grid 11) := box17503_14_gram2091_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run48_eq : (box17503_14_gram2091_run40.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a1a251a941a04121a0849091809130)) = box17503_14_gram2091_run48 := by decide +kernel

private def box17503_14_gram2091_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2091_run48.bind (run row17503Orientation.signs 6 0x8430431040988094905292a1))).map Grid.toRows)
private def box17503_14_gram2091_run56 : Option (Grid 11) := box17503_14_gram2091_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2091_run56_eq : (box17503_14_gram2091_run48.bind (run row17503Orientation.signs 6 0x8430431040988094905292a1)) = box17503_14_gram2091_run56 := by decide +kernel

private theorem box17503_14_gram2091_run : box17503_14_gram2090_left.bind (run row17503Orientation.signs 62 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251) = box17503_14_gram2091_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251 box17503_14_gram2091_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a8 box17503_14_gram2091_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a943 box17503_14_gram2091_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285 box17503_14_gram2091_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a9439052 box17503_14_gram2091_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a041 box17503_14_gram2091_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x8430431040988094905292a150a1a251a941a04121a0849091809130 box17503_14_gram2091_run48_eq (box17503_14_gram2091_run56_eq)))))))

def box17503_14_gram2091 : Tree 11 := .close 62 0x8430431040988094905292a150a1a251a941a04121a084909180913095a84098a943905250a14381a251a04121a0849095a893a840989285a94390524381a251a04121a0849095a840989285a9439043905295a893a882a59285a9434381a2515031215095a893a853a851a850a882a5a94384a140a1a381a081a251
private theorem box17503_14_gram2091_checked : box17503_14_gram2091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2090_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2091_run (by decide +kernel)

private def box17503_14_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2090_right.bind (run row17503Orientation.signs 8 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a851a891a451a484a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2092_run0 : Option (Grid 11) := box17503_14_gram2092_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2092_run0_eq : (box17503_14_gram2090_right.bind (run row17503Orientation.signs 8 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a851a891a451a484a154a140a1a381a081)) = box17503_14_gram2092_run0 := by decide +kernel

private def box17503_14_gram2092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2092_run0.bind (run row17503Orientation.signs 8 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a8))).map Grid.toRows)
private def box17503_14_gram2092_run8 : Option (Grid 11) := box17503_14_gram2092_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2092_run8_eq : (box17503_14_gram2092_run0.bind (run row17503Orientation.signs 8 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a8)) = box17503_14_gram2092_run8 := by decide +kernel

private def box17503_14_gram2092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2092_run8.bind (run row17503Orientation.signs 8 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a8))).map Grid.toRows)
private def box17503_14_gram2092_run16 : Option (Grid 11) := box17503_14_gram2092_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2092_run16_eq : (box17503_14_gram2092_run8.bind (run row17503Orientation.signs 8 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a8)) = box17503_14_gram2092_run16 := by decide +kernel

private def box17503_14_gram2092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2092_run16.bind (run row17503Orientation.signs 8 0x80949052925195415041503184909180215091305098))).map Grid.toRows)
private def box17503_14_gram2092_run24 : Option (Grid 11) := box17503_14_gram2092_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2092_run24_eq : (box17503_14_gram2092_run16.bind (run row17503Orientation.signs 8 0x80949052925195415041503184909180215091305098)) = box17503_14_gram2092_run24 := by decide +kernel

private def box17503_14_gram2092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2092_run24.bind (run row17503Orientation.signs 3 0x809490529251))).map Grid.toRows)
private def box17503_14_gram2092_run32 : Option (Grid 11) := box17503_14_gram2092_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2092_run32_eq : (box17503_14_gram2092_run24.bind (run row17503Orientation.signs 3 0x809490529251)) = box17503_14_gram2092_run32 := by decide +kernel

private theorem box17503_14_gram2092_run : box17503_14_gram2090_right.bind (run row17503Orientation.signs 35 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a851a891a451a484a154a140a1a381a081) = box17503_14_gram2092_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a851a891a451a484a154a140a1a381a081 box17503_14_gram2092_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a8 box17503_14_gram2092_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a8 box17503_14_gram2092_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052925195415041503184909180215091305098 box17503_14_gram2092_run24_eq (box17503_14_gram2092_run32_eq))))

def box17503_14_gram2092 : Tree 11 := .close 35 0x8094905292519541504150318490918021509130509840989043905254a192a1a251215095a851a4a94354a143815081503193a891a851a891a451a484a154a140a1a381a081
private theorem box17503_14_gram2092_checked : box17503_14_gram2092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2090_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2092_run (by decide +kernel)

def box17503_14_gram2090 : Tree 11 := .split 17 0x93a8a943954393a8a94354a14381215093a853a851a884a1a3815081a94190318031 1 10 (145188335813993) box17503_14_gram2091 box17503_14_gram2092
private theorem box17503_14_gram2090_checked : box17503_14_gram2090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2084_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2090_run box17503_14_gram2090_left_eq box17503_14_gram2090_right_eq box17503_14_gram2091_checked box17503_14_gram2092_checked

def box17503_14_gram2084 : Tree 11 := .split 2 0x95a891a8 1 8 (188687280159868) box17503_14_gram2085 box17503_14_gram2090
private theorem box17503_14_gram2084_checked : box17503_14_gram2084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2070_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2084_run box17503_14_gram2084_left_eq box17503_14_gram2084_right_eq box17503_14_gram2085_checked box17503_14_gram2090_checked

def box17503_14_gram2070 : Tree 11 := .split 4 0x938191a451a49183 8 10 (-40397740279893) box17503_14_gram2071 box17503_14_gram2084
theorem box17503_14_gram2070_checked : box17503_14_gram2070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2038_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2070_run box17503_14_gram2070_left_eq box17503_14_gram2070_right_eq box17503_14_gram2071_checked box17503_14_gram2084_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
