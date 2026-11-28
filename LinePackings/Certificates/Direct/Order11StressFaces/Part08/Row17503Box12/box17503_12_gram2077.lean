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
private def box17503_12_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2076_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_12_gram2077_run0 : Option (Grid 11) := box17503_12_gram2077_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2077_run0_eq : (box17503_12_gram2076_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_12_gram2077_run0 := by decide +kernel

private theorem box17503_12_gram2077_run : box17503_12_gram2076_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_12_gram2077_run0 :=
  box17503_12_gram2077_run0_eq

private def box17503_12_gram2077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2077_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2077_left : Option (Grid 11) := box17503_12_gram2077_leftRows.map Grid.ofRows
private theorem box17503_12_gram2077_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2077_run0 0 0 1 10 (162524551325042) false = box17503_12_gram2077_left := by decide +kernel

private def box17503_12_gram2077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2077_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2077_right : Option (Grid 11) := box17503_12_gram2077_rightRows.map Grid.ofRows
private theorem box17503_12_gram2077_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2077_run0 0 0 1 10 (162524551325042) true = box17503_12_gram2077_right := by decide +kernel

private def box17503_12_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2077_left.bind (run row17503Orientation.signs 3 0x84a040a1a081))).map Grid.toRows)
private def box17503_12_gram2078_run0 : Option (Grid 11) := box17503_12_gram2078_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2078_run0_eq : (box17503_12_gram2077_left.bind (run row17503Orientation.signs 3 0x84a040a1a081)) = box17503_12_gram2078_run0 := by decide +kernel

private theorem box17503_12_gram2078_run : box17503_12_gram2077_left.bind (run row17503Orientation.signs 3 0x84a040a1a081) = box17503_12_gram2078_run0 :=
  box17503_12_gram2078_run0_eq

private def box17503_12_gram2078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2078_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2078_left : Option (Grid 11) := box17503_12_gram2078_leftRows.map Grid.ofRows
private theorem box17503_12_gram2078_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2078_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram2078_left := by decide +kernel

private def box17503_12_gram2078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2078_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2078_right : Option (Grid 11) := box17503_12_gram2078_rightRows.map Grid.ofRows
private theorem box17503_12_gram2078_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2078_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram2078_right := by decide +kernel

private def box17503_12_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2078_left.bind (run row17503Orientation.signs 5 0x903191a451a4938191a8))).map Grid.toRows)
private def box17503_12_gram2079_run0 : Option (Grid 11) := box17503_12_gram2079_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2079_run0_eq : (box17503_12_gram2078_left.bind (run row17503Orientation.signs 5 0x903191a451a4938191a8)) = box17503_12_gram2079_run0 := by decide +kernel

private theorem box17503_12_gram2079_run : box17503_12_gram2078_left.bind (run row17503Orientation.signs 5 0x903191a451a4938191a8) = box17503_12_gram2079_run0 :=
  box17503_12_gram2079_run0_eq

private def box17503_12_gram2079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2079_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2079_left : Option (Grid 11) := box17503_12_gram2079_leftRows.map Grid.ofRows
private theorem box17503_12_gram2079_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2079_run0 0 0 1 8 (163608991697155) false = box17503_12_gram2079_left := by decide +kernel

private def box17503_12_gram2079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2079_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2079_right : Option (Grid 11) := box17503_12_gram2079_rightRows.map Grid.ofRows
private theorem box17503_12_gram2079_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2079_run0 0 0 1 8 (163608991697155) true = box17503_12_gram2079_right := by decide +kernel

private def box17503_12_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2079_left.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2080_run0 : Option (Grid 11) := box17503_12_gram2080_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2080_run0_eq : (box17503_12_gram2079_left.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_12_gram2080_run0 := by decide +kernel

private def box17503_12_gram2080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2080_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a2512150))).map Grid.toRows)
private def box17503_12_gram2080_run8 : Option (Grid 11) := box17503_12_gram2080_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2080_run8_eq : (box17503_12_gram2080_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a2512150)) = box17503_12_gram2080_run8 := by decide +kernel

private def box17503_12_gram2080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2080_run8.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954382a093a8))).map Grid.toRows)
private def box17503_12_gram2080_run16 : Option (Grid 11) := box17503_12_gram2080_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2080_run16_eq : (box17503_12_gram2080_run8.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954382a093a8)) = box17503_12_gram2080_run16 := by decide +kernel

private def box17503_12_gram2080_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2080_run16.bind (run row17503Orientation.signs 2 0xa8408410))).map Grid.toRows)
private def box17503_12_gram2080_run24 : Option (Grid 11) := box17503_12_gram2080_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2080_run24_eq : (box17503_12_gram2080_run16.bind (run row17503Orientation.signs 2 0xa8408410)) = box17503_12_gram2080_run24 := by decide +kernel

private theorem box17503_12_gram2080_run : box17503_12_gram2079_left.bind (run row17503Orientation.signs 26 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_12_gram2080_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031 box17503_12_gram2080_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a2512150 box17503_12_gram2080_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa840841040989052928582a0a285954382a093a8 box17503_12_gram2080_run16_eq (box17503_12_gram2080_run24_eq)))

def box17503_12_gram2080 : Tree 11 := .close 26 0xa840841040989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram2080_checked : box17503_12_gram2080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2079_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2080_run (by decide +kernel)

private def box17503_12_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2079_right.bind (run row17503Orientation.signs 8 0x928582a095a893a8a943954393a8a94354a193814381a25153a891a851a884a150a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram2081_run0 : Option (Grid 11) := box17503_12_gram2081_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2081_run0_eq : (box17503_12_gram2079_right.bind (run row17503Orientation.signs 8 0x928582a095a893a8a943954393a8a94354a193814381a25153a891a851a884a150a1a981a381a0818031)) = box17503_12_gram2081_run0 := by decide +kernel

private def box17503_12_gram2081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2081_run0.bind (run row17503Orientation.signs 8 0x928582a095a893a8a943954393a8a94354a193814381a25153a8))).map Grid.toRows)
private def box17503_12_gram2081_run8 : Option (Grid 11) := box17503_12_gram2081_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2081_run8_eq : (box17503_12_gram2081_run0.bind (run row17503Orientation.signs 8 0x928582a095a893a8a943954393a8a94354a193814381a25153a8)) = box17503_12_gram2081_run8 := by decide +kernel

private def box17503_12_gram2081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2081_run8.bind (run row17503Orientation.signs 5 0x928582a095a893a8a943))).map Grid.toRows)
private def box17503_12_gram2081_run16 : Option (Grid 11) := box17503_12_gram2081_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2081_run16_eq : (box17503_12_gram2081_run8.bind (run row17503Orientation.signs 5 0x928582a095a893a8a943)) = box17503_12_gram2081_run16 := by decide +kernel

private theorem box17503_12_gram2081_run : box17503_12_gram2079_right.bind (run row17503Orientation.signs 21 0x928582a095a893a8a943954393a8a94354a193814381a25153a891a851a884a150a1a981a381a0818031) = box17503_12_gram2081_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x928582a095a893a8a943954393a8a94354a193814381a25153a891a851a884a150a1a981a381a0818031 box17503_12_gram2081_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x928582a095a893a8a943954393a8a94354a193814381a25153a8 box17503_12_gram2081_run8_eq (box17503_12_gram2081_run16_eq))

private def box17503_12_gram2081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2081_run16 0 0 1 10 (156310979914501) false).map Grid.toRows)
private def box17503_12_gram2081_left : Option (Grid 11) := box17503_12_gram2081_leftRows.map Grid.ofRows
private theorem box17503_12_gram2081_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2081_run16 0 0 1 10 (156310979914501) false = box17503_12_gram2081_left := by decide +kernel

private def box17503_12_gram2081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2081_run16 0 0 1 10 (156310979914501) true).map Grid.toRows)
private def box17503_12_gram2081_right : Option (Grid 11) := box17503_12_gram2081_rightRows.map Grid.ofRows
private theorem box17503_12_gram2081_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2081_run16 0 0 1 10 (156310979914501) true = box17503_12_gram2081_right := by decide +kernel

private def box17503_12_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2081_left.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989285a9439052438182a095a893a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2082_run0 : Option (Grid 11) := box17503_12_gram2082_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2082_run0_eq : (box17503_12_gram2081_left.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989285a9439052438182a095a893a850a8a94384a140a1a381a081a251)) = box17503_12_gram2082_run0 := by decide +kernel

private def box17503_12_gram2082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2082_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989285a9439052438182a095a8))).map Grid.toRows)
private def box17503_12_gram2082_run8 : Option (Grid 11) := box17503_12_gram2082_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2082_run8_eq : (box17503_12_gram2082_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a041849095a890a840989285a9439052438182a095a8)) = box17503_12_gram2082_run8 := by decide +kernel

private def box17503_12_gram2082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2082_run8.bind (run row17503Orientation.signs 7 0x40988094905240a1a041849095a8))).map Grid.toRows)
private def box17503_12_gram2082_run16 : Option (Grid 11) := box17503_12_gram2082_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2082_run16_eq : (box17503_12_gram2082_run8.bind (run row17503Orientation.signs 7 0x40988094905240a1a041849095a8)) = box17503_12_gram2082_run16 := by decide +kernel

private theorem box17503_12_gram2082_run : box17503_12_gram2081_left.bind (run row17503Orientation.signs 23 0x40988094905240a1a041849095a890a840989285a9439052438182a095a893a850a8a94384a140a1a381a081a251) = box17503_12_gram2082_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40988094905240a1a041849095a890a840989285a9439052438182a095a893a850a8a94384a140a1a381a081a251 box17503_12_gram2082_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905240a1a041849095a890a840989285a9439052438182a095a8 box17503_12_gram2082_run8_eq (box17503_12_gram2082_run16_eq))

def box17503_12_gram2082 : Tree 11 := .close 23 0x40988094905240a1a041849095a890a840989285a9439052438182a095a893a850a8a94384a140a1a381a081a251
private theorem box17503_12_gram2082_checked : box17503_12_gram2082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2081_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2082_run (by decide +kernel)

private def box17503_12_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2081_right.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram2083_run0 : Option (Grid 11) := box17503_12_gram2083_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2083_run0_eq : (box17503_12_gram2081_right.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a850a851a4a94384a154a140a1a381a081)) = box17503_12_gram2083_run0 := by decide +kernel

private def box17503_12_gram2083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2083_run0.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a8))).map Grid.toRows)
private def box17503_12_gram2083_run8 : Option (Grid 11) := box17503_12_gram2083_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2083_run8_eq : (box17503_12_gram2083_run0.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a8)) = box17503_12_gram2083_run8 := by decide +kernel

private def box17503_12_gram2083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2083_run8.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8))).map Grid.toRows)
private def box17503_12_gram2083_run16 : Option (Grid 11) := box17503_12_gram2083_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2083_run16_eq : (box17503_12_gram2083_run8.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8)) = box17503_12_gram2083_run16 := by decide +kernel

private def box17503_12_gram2083_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2083_run16.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a943))).map Grid.toRows)
private def box17503_12_gram2083_run24 : Option (Grid 11) := box17503_12_gram2083_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2083_run24_eq : (box17503_12_gram2083_run16.bind (run row17503Orientation.signs 8 0x9052504254a195a890a850a84298a09882959285a943)) = box17503_12_gram2083_run24 := by decide +kernel

private def box17503_12_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2083_run24.bind (run row17503Orientation.signs 3 0x9052504254a1))).map Grid.toRows)
private def box17503_12_gram2083_run32 : Option (Grid 11) := box17503_12_gram2083_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2083_run32_eq : (box17503_12_gram2083_run24.bind (run row17503Orientation.signs 3 0x9052504254a1)) = box17503_12_gram2083_run32 := by decide +kernel

private theorem box17503_12_gram2083_run : box17503_12_gram2081_right.bind (run row17503Orientation.signs 35 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a850a851a4a94384a154a140a1a381a081) = box17503_12_gram2083_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a850a851a4a94384a154a140a1a381a081 box17503_12_gram2083_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a8 box17503_12_gram2083_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8 box17503_12_gram2083_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504254a195a890a850a84298a09882959285a943 box17503_12_gram2083_run24_eq (box17503_12_gram2083_run32_eq))))

def box17503_12_gram2083 : Tree 11 := .close 35 0x9052504254a195a890a850a84298a09882959285a94390524381425182a0849095a893a890a8a94390524381a251215095a893a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_12_gram2083_checked : box17503_12_gram2083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2081_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2083_run (by decide +kernel)

def box17503_12_gram2081 : Tree 11 := .split 21 0x928582a095a893a8a943954393a8a94354a193814381a25153a891a851a884a150a1a981a381a0818031 1 10 (156310979914501) box17503_12_gram2082 box17503_12_gram2083
private theorem box17503_12_gram2081_checked : box17503_12_gram2081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2079_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2081_run box17503_12_gram2081_left_eq box17503_12_gram2081_right_eq box17503_12_gram2082_checked box17503_12_gram2083_checked

def box17503_12_gram2079 : Tree 11 := .split 5 0x903191a451a4938191a8 1 8 (163608991697155) box17503_12_gram2080 box17503_12_gram2081
private theorem box17503_12_gram2079_checked : box17503_12_gram2079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2078_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2079_run box17503_12_gram2079_left_eq box17503_12_gram2079_right_eq box17503_12_gram2080_checked box17503_12_gram2081_checked

private def box17503_12_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2078_right.bind (run row17503Orientation.signs 2 0x51a49041))).map Grid.toRows)
private def box17503_12_gram2084_run0 : Option (Grid 11) := box17503_12_gram2084_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2084_run0_eq : (box17503_12_gram2078_right.bind (run row17503Orientation.signs 2 0x51a49041)) = box17503_12_gram2084_run0 := by decide +kernel

private theorem box17503_12_gram2084_run : box17503_12_gram2078_right.bind (run row17503Orientation.signs 2 0x51a49041) = box17503_12_gram2084_run0 :=
  box17503_12_gram2084_run0_eq

private def box17503_12_gram2084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2084_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2084_left : Option (Grid 11) := box17503_12_gram2084_leftRows.map Grid.ofRows
private theorem box17503_12_gram2084_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2084_run0 0 0 1 8 (163608991697155) false = box17503_12_gram2084_left := by decide +kernel

private def box17503_12_gram2084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2084_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2084_right : Option (Grid 11) := box17503_12_gram2084_rightRows.map Grid.ofRows
private theorem box17503_12_gram2084_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2084_run0 0 0 1 8 (163608991697155) true = box17503_12_gram2084_right := by decide +kernel

private def box17503_12_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2084_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram2085_run0 : Option (Grid 11) := box17503_12_gram2085_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2085_run0_eq : (box17503_12_gram2084_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a3819381a0818031)) = box17503_12_gram2085_run0 := by decide +kernel

private def box17503_12_gram2085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2085_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a8))).map Grid.toRows)
private def box17503_12_gram2085_run8 : Option (Grid 11) := box17503_12_gram2085_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2085_run8_eq : (box17503_12_gram2085_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a8)) = box17503_12_gram2085_run8 := by decide +kernel

private def box17503_12_gram2085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2085_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2085_run16 : Option (Grid 11) := box17503_12_gram2085_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2085_run16_eq : (box17503_12_gram2085_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram2085_run16 := by decide +kernel

private theorem box17503_12_gram2085_run : box17503_12_gram2084_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a3819381a0818031) = box17503_12_gram2085_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a3819381a0818031 box17503_12_gram2085_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a8 box17503_12_gram2085_run8_eq (box17503_12_gram2085_run16_eq))

private def box17503_12_gram2085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2085_run16 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram2085_left : Option (Grid 11) := box17503_12_gram2085_leftRows.map Grid.ofRows
private theorem box17503_12_gram2085_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2085_run16 0 0 8 10 (-32039551703678) false = box17503_12_gram2085_left := by decide +kernel

private def box17503_12_gram2085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2085_run16 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram2085_right : Option (Grid 11) := box17503_12_gram2085_rightRows.map Grid.ofRows
private theorem box17503_12_gram2085_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2085_run16 0 0 8 10 (-32039551703678) true = box17503_12_gram2085_right := by decide +kernel

private def box17503_12_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2085_left.bind (run row17503Orientation.signs 8 0x431040989052408195a892a850a8a2859285a94384a1a981a381a08182a0))).map Grid.toRows)
private def box17503_12_gram2086_run0 : Option (Grid 11) := box17503_12_gram2086_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2086_run0_eq : (box17503_12_gram2085_left.bind (run row17503Orientation.signs 8 0x431040989052408195a892a850a8a2859285a94384a1a981a381a08182a0)) = box17503_12_gram2086_run0 := by decide +kernel

private def box17503_12_gram2086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2086_run0.bind (run row17503Orientation.signs 7 0x431040989052408195a892a850a8))).map Grid.toRows)
private def box17503_12_gram2086_run8 : Option (Grid 11) := box17503_12_gram2086_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2086_run8_eq : (box17503_12_gram2086_run0.bind (run row17503Orientation.signs 7 0x431040989052408195a892a850a8)) = box17503_12_gram2086_run8 := by decide +kernel

private theorem box17503_12_gram2086_run : box17503_12_gram2085_left.bind (run row17503Orientation.signs 15 0x431040989052408195a892a850a8a2859285a94384a1a981a381a08182a0) = box17503_12_gram2086_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x431040989052408195a892a850a8a2859285a94384a1a981a381a08182a0 box17503_12_gram2086_run0_eq (box17503_12_gram2086_run8_eq)

def box17503_12_gram2086 : Tree 11 := .close 15 0x431040989052408195a892a850a8a2859285a94384a1a981a381a08182a0
private theorem box17503_12_gram2086_checked : box17503_12_gram2086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2085_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2086_run (by decide +kernel)

private def box17503_12_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2085_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a14381408182a095a893a853a851a850a8a28584a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram2087_run0 : Option (Grid 11) := box17503_12_gram2087_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2087_run0_eq : (box17503_12_gram2085_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a14381408182a095a893a853a851a850a8a28584a1a381a08182a0)) = box17503_12_gram2087_run0 := by decide +kernel

private def box17503_12_gram2087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2087_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a14381408182a095a893a8))).map Grid.toRows)
private def box17503_12_gram2087_run8 : Option (Grid 11) := box17503_12_gram2087_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2087_run8_eq : (box17503_12_gram2087_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a14381408182a095a893a8)) = box17503_12_gram2087_run8 := by decide +kernel

private def box17503_12_gram2087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2087_run8.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_12_gram2087_run16 : Option (Grid 11) := box17503_12_gram2087_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2087_run16_eq : (box17503_12_gram2087_run8.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_12_gram2087_run16 := by decide +kernel

private theorem box17503_12_gram2087_run : box17503_12_gram2085_right.bind (run row17503Orientation.signs 19 0x4098809490529285954354a14381408182a095a893a853a851a850a8a28584a1a381a08182a0) = box17503_12_gram2087_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098809490529285954354a14381408182a095a893a853a851a850a8a28584a1a381a08182a0 box17503_12_gram2087_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4098809490529285954354a14381408182a095a893a8 box17503_12_gram2087_run8_eq (box17503_12_gram2087_run16_eq))

def box17503_12_gram2087 : Tree 11 := .close 19 0x4098809490529285954354a14381408182a095a893a853a851a850a8a28584a1a381a08182a0
private theorem box17503_12_gram2087_checked : box17503_12_gram2087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2085_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2087_run (by decide +kernel)

def box17503_12_gram2085 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a3819381a0818031 8 10 (-32039551703678) box17503_12_gram2086 box17503_12_gram2087
private theorem box17503_12_gram2085_checked : box17503_12_gram2085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2084_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2085_run box17503_12_gram2085_left_eq box17503_12_gram2085_right_eq box17503_12_gram2086_checked box17503_12_gram2087_checked

private def box17503_12_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2084_right.bind (run row17503Orientation.signs 8 0x93a893814381a251a94151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram2088_run0 : Option (Grid 11) := box17503_12_gram2088_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2088_run0_eq : (box17503_12_gram2084_right.bind (run row17503Orientation.signs 8 0x93a893814381a251a94151a89184918384a1a38193818031)) = box17503_12_gram2088_run0 := by decide +kernel

private def box17503_12_gram2088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2088_run0.bind (run row17503Orientation.signs 4 0x93a893814381a251))).map Grid.toRows)
private def box17503_12_gram2088_run8 : Option (Grid 11) := box17503_12_gram2088_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2088_run8_eq : (box17503_12_gram2088_run0.bind (run row17503Orientation.signs 4 0x93a893814381a251)) = box17503_12_gram2088_run8 := by decide +kernel

private theorem box17503_12_gram2088_run : box17503_12_gram2084_right.bind (run row17503Orientation.signs 12 0x93a893814381a251a94151a89184918384a1a38193818031) = box17503_12_gram2088_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a893814381a251a94151a89184918384a1a38193818031 box17503_12_gram2088_run0_eq (box17503_12_gram2088_run8_eq)

private def box17503_12_gram2088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2088_run8 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram2088_left : Option (Grid 11) := box17503_12_gram2088_leftRows.map Grid.ofRows
private theorem box17503_12_gram2088_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2088_run8 0 0 8 10 (-32039551703678) false = box17503_12_gram2088_left := by decide +kernel

private def box17503_12_gram2088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2088_run8 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram2088_right : Option (Grid 11) := box17503_12_gram2088_rightRows.map Grid.ofRows
private theorem box17503_12_gram2088_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2088_run8 0 0 8 10 (-32039551703678) true = box17503_12_gram2088_right := by decide +kernel

private def box17503_12_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2088_left.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954354a1438182a093a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram2089_run0 : Option (Grid 11) := box17503_12_gram2089_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2089_run0_eq : (box17503_12_gram2088_left.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954354a1438182a093a853a851a850a8a94384a1a381a081)) = box17503_12_gram2089_run0 := by decide +kernel

private def box17503_12_gram2089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2089_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954354a1438182a0))).map Grid.toRows)
private def box17503_12_gram2089_run8 : Option (Grid 11) := box17503_12_gram2089_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2089_run8_eq : (box17503_12_gram2089_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954354a1438182a0)) = box17503_12_gram2089_run8 := by decide +kernel

private def box17503_12_gram2089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2089_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_12_gram2089_run16 : Option (Grid 11) := box17503_12_gram2089_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2089_run16_eq : (box17503_12_gram2089_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_12_gram2089_run16 := by decide +kernel

private theorem box17503_12_gram2089_run : box17503_12_gram2088_left.bind (run row17503Orientation.signs 18 0x84104098905295a89285a943954354a1438182a093a853a851a850a8a94384a1a381a081) = box17503_12_gram2089_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84104098905295a89285a943954354a1438182a093a853a851a850a8a94384a1a381a081 box17503_12_gram2089_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098905295a89285a943954354a1438182a0 box17503_12_gram2089_run8_eq (box17503_12_gram2089_run16_eq))

def box17503_12_gram2089 : Tree 11 := .close 18 0x84104098905295a89285a943954354a1438182a093a853a851a850a8a94384a1a381a081
private theorem box17503_12_gram2089_checked : box17503_12_gram2089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2088_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2089_run (by decide +kernel)

private def box17503_12_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2088_right.bind (run row17503Orientation.signs 8 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a251215095a893a853a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_12_gram2090_run0 : Option (Grid 11) := box17503_12_gram2090_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2090_run0_eq : (box17503_12_gram2088_right.bind (run row17503Orientation.signs 8 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a251215095a893a853a851a850a8a943a381a081)) = box17503_12_gram2090_run0 := by decide +kernel

private def box17503_12_gram2090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2090_run0.bind (run row17503Orientation.signs 8 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a2512150))).map Grid.toRows)
private def box17503_12_gram2090_run8 : Option (Grid 11) := box17503_12_gram2090_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2090_run8_eq : (box17503_12_gram2090_run0.bind (run row17503Orientation.signs 8 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a2512150)) = box17503_12_gram2090_run8 := by decide +kernel

private def box17503_12_gram2090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2090_run8.bind (run row17503Orientation.signs 8 0x319091809130931091a49052a9809285905282a0a285))).map Grid.toRows)
private def box17503_12_gram2090_run16 : Option (Grid 11) := box17503_12_gram2090_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2090_run16_eq : (box17503_12_gram2090_run8.bind (run row17503Orientation.signs 8 0x319091809130931091a49052a9809285905282a0a285)) = box17503_12_gram2090_run16 := by decide +kernel

private def box17503_12_gram2090_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2090_run16.bind (run row17503Orientation.signs 3 0x319091809130))).map Grid.toRows)
private def box17503_12_gram2090_run24 : Option (Grid 11) := box17503_12_gram2090_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2090_run24_eq : (box17503_12_gram2090_run16.bind (run row17503Orientation.signs 3 0x319091809130)) = box17503_12_gram2090_run24 := by decide +kernel

private theorem box17503_12_gram2090_run : box17503_12_gram2088_right.bind (run row17503Orientation.signs 27 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a251215095a893a853a851a850a8a943a381a081) = box17503_12_gram2090_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a251215095a893a853a851a850a8a943a381a081 box17503_12_gram2090_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a2512150 box17503_12_gram2090_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x319091809130931091a49052a9809285905282a0a285 box17503_12_gram2090_run16_eq (box17503_12_gram2090_run24_eq)))

def box17503_12_gram2090 : Tree 11 := .close 27 0x319091809130931091a49052a9809285905282a0a285928582a090a8a943954354a1a251215095a893a853a851a850a8a943a381a081
private theorem box17503_12_gram2090_checked : box17503_12_gram2090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2088_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2090_run (by decide +kernel)

def box17503_12_gram2088 : Tree 11 := .split 12 0x93a893814381a251a94151a89184918384a1a38193818031 8 10 (-32039551703678) box17503_12_gram2089 box17503_12_gram2090
private theorem box17503_12_gram2088_checked : box17503_12_gram2088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2084_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2088_run box17503_12_gram2088_left_eq box17503_12_gram2088_right_eq box17503_12_gram2089_checked box17503_12_gram2090_checked

def box17503_12_gram2084 : Tree 11 := .split 2 0x51a49041 1 8 (163608991697155) box17503_12_gram2085 box17503_12_gram2088
private theorem box17503_12_gram2084_checked : box17503_12_gram2084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2078_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2084_run box17503_12_gram2084_left_eq box17503_12_gram2084_right_eq box17503_12_gram2085_checked box17503_12_gram2088_checked

def box17503_12_gram2078 : Tree 11 := .split 3 0x84a040a1a081 8 10 (-38253123114219) box17503_12_gram2079 box17503_12_gram2084
private theorem box17503_12_gram2078_checked : box17503_12_gram2078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2077_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2078_run box17503_12_gram2078_left_eq box17503_12_gram2078_right_eq box17503_12_gram2079_checked box17503_12_gram2084_checked

private def box17503_12_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2077_right.bind (run row17503Orientation.signs 4 0x84a554a151a851a4))).map Grid.toRows)
private def box17503_12_gram2091_run0 : Option (Grid 11) := box17503_12_gram2091_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2091_run0_eq : (box17503_12_gram2077_right.bind (run row17503Orientation.signs 4 0x84a554a151a851a4)) = box17503_12_gram2091_run0 := by decide +kernel

private theorem box17503_12_gram2091_run : box17503_12_gram2077_right.bind (run row17503Orientation.signs 4 0x84a554a151a851a4) = box17503_12_gram2091_run0 :=
  box17503_12_gram2091_run0_eq

private def box17503_12_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2091_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2091_left : Option (Grid 11) := box17503_12_gram2091_leftRows.map Grid.ofRows
private theorem box17503_12_gram2091_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2091_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram2091_left := by decide +kernel

private def box17503_12_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2091_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2091_right : Option (Grid 11) := box17503_12_gram2091_rightRows.map Grid.ofRows
private theorem box17503_12_gram2091_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2091_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram2091_right := by decide +kernel

private def box17503_12_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2091_left.bind (run row17503Orientation.signs 8 0xa251903193a851a454a151a454a19381a94191a851a891a484a1))).map Grid.toRows)
private def box17503_12_gram2092_run0 : Option (Grid 11) := box17503_12_gram2092_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2092_run0_eq : (box17503_12_gram2091_left.bind (run row17503Orientation.signs 8 0xa251903193a851a454a151a454a19381a94191a851a891a484a1)) = box17503_12_gram2092_run0 := by decide +kernel

private def box17503_12_gram2092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2092_run0.bind (run row17503Orientation.signs 5 0xa251903193a851a454a1))).map Grid.toRows)
private def box17503_12_gram2092_run8 : Option (Grid 11) := box17503_12_gram2092_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2092_run8_eq : (box17503_12_gram2092_run0.bind (run row17503Orientation.signs 5 0xa251903193a851a454a1)) = box17503_12_gram2092_run8 := by decide +kernel

private theorem box17503_12_gram2092_run : box17503_12_gram2091_left.bind (run row17503Orientation.signs 13 0xa251903193a851a454a151a454a19381a94191a851a891a484a1) = box17503_12_gram2092_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa251903193a851a454a151a454a19381a94191a851a891a484a1 box17503_12_gram2092_run0_eq (box17503_12_gram2092_run8_eq)

private def box17503_12_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2092_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2092_left : Option (Grid 11) := box17503_12_gram2092_leftRows.map Grid.ofRows
private theorem box17503_12_gram2092_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2092_run8 0 0 1 8 (163608991697155) false = box17503_12_gram2092_left := by decide +kernel

private def box17503_12_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2092_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2092_right : Option (Grid 11) := box17503_12_gram2092_rightRows.map Grid.ofRows
private theorem box17503_12_gram2092_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2092_run8 0 0 1 8 (163608991697155) true = box17503_12_gram2092_right := by decide +kernel

private def box17503_12_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2092_left.bind (run row17503Orientation.signs 8 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram2093_run0 : Option (Grid 11) := box17503_12_gram2093_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2093_run0_eq : (box17503_12_gram2092_left.bind (run row17503Orientation.signs 8 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031)) = box17503_12_gram2093_run0 := by decide +kernel

private def box17503_12_gram2093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2093_run0.bind (run row17503Orientation.signs 8 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a8))).map Grid.toRows)
private def box17503_12_gram2093_run8 : Option (Grid 11) := box17503_12_gram2093_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2093_run8_eq : (box17503_12_gram2093_run0.bind (run row17503Orientation.signs 8 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a8)) = box17503_12_gram2093_run8 := by decide +kernel

private def box17503_12_gram2093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2093_run8.bind (run row17503Orientation.signs 8 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_12_gram2093_run16 : Option (Grid 11) := box17503_12_gram2093_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2093_run16_eq : (box17503_12_gram2093_run8.bind (run row17503Orientation.signs 8 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8)) = box17503_12_gram2093_run16 := by decide +kernel

private def box17503_12_gram2093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2093_run16.bind (run row17503Orientation.signs 8 0x841040988094905240818490409892859052))).map Grid.toRows)
private def box17503_12_gram2093_run24 : Option (Grid 11) := box17503_12_gram2093_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2093_run24_eq : (box17503_12_gram2093_run16.bind (run row17503Orientation.signs 8 0x841040988094905240818490409892859052)) = box17503_12_gram2093_run24 := by decide +kernel

private def box17503_12_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2093_run24.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_12_gram2093_run32 : Option (Grid 11) := box17503_12_gram2093_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2093_run32_eq : (box17503_12_gram2093_run24.bind (run row17503Orientation.signs 1 0x8410)) = box17503_12_gram2093_run32 := by decide +kernel

private theorem box17503_12_gram2093_run : box17503_12_gram2092_left.bind (run row17503Orientation.signs 33 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031) = box17503_12_gram2093_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031 box17503_12_gram2093_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a8 box17503_12_gram2093_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8 box17503_12_gram2093_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x841040988094905240818490409892859052 box17503_12_gram2093_run24_eq (box17503_12_gram2093_run32_eq))))

def box17503_12_gram2093 : Tree 11 := .close 33 0x84104098809490524081849040989285905282a095a8a2859285a94382a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031
private theorem box17503_12_gram2093_checked : box17503_12_gram2093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2092_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2093_run (by decide +kernel)

private def box17503_12_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2092_right.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8a083a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram2094_run0 : Option (Grid 11) := box17503_12_gram2094_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run0_eq : (box17503_12_gram2092_right.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8a083a94384a150a1a3814381a0818031)) = box17503_12_gram2094_run0 := by decide +kernel

private def box17503_12_gram2094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram2094_run8 : Option (Grid 11) := box17503_12_gram2094_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run8_eq : (box17503_12_gram2094_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8)) = box17503_12_gram2094_run8 := by decide +kernel

private def box17503_12_gram2094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a9439543))).map Grid.toRows)
private def box17503_12_gram2094_run16 : Option (Grid 11) := box17503_12_gram2094_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run16_eq : (box17503_12_gram2094_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a9439543)) = box17503_12_gram2094_run16 := by decide +kernel

private def box17503_12_gram2094_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a943))).map Grid.toRows)
private def box17503_12_gram2094_run24 : Option (Grid 11) := box17503_12_gram2094_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run24_eq : (box17503_12_gram2094_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a943)) = box17503_12_gram2094_run24 := by decide +kernel

private def box17503_12_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run24.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a49043))).map Grid.toRows)
private def box17503_12_gram2094_run32 : Option (Grid 11) := box17503_12_gram2094_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run32_eq : (box17503_12_gram2094_run24.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a49043)) = box17503_12_gram2094_run32 := by decide +kernel

private def box17503_12_gram2094_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run32.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052))).map Grid.toRows)
private def box17503_12_gram2094_run40 : Option (Grid 11) := box17503_12_gram2094_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run40_eq : (box17503_12_gram2094_run32.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052)) = box17503_12_gram2094_run40 := by decide +kernel

private def box17503_12_gram2094_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run40.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a251849021509130))).map Grid.toRows)
private def box17503_12_gram2094_run48 : Option (Grid 11) := box17503_12_gram2094_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run48_eq : (box17503_12_gram2094_run40.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a251849021509130)) = box17503_12_gram2094_run48 := by decide +kernel

private def box17503_12_gram2094_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run48.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a8))).map Grid.toRows)
private def box17503_12_gram2094_run56 : Option (Grid 11) := box17503_12_gram2094_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run56_eq : (box17503_12_gram2094_run48.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a8)) = box17503_12_gram2094_run56 := by decide +kernel

private def box17503_12_gram2094_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run56.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943))).map Grid.toRows)
private def box17503_12_gram2094_run64 : Option (Grid 11) := box17503_12_gram2094_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run64_eq : (box17503_12_gram2094_run56.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943)) = box17503_12_gram2094_run64 := by decide +kernel

private def box17503_12_gram2094_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run64.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a08490))).map Grid.toRows)
private def box17503_12_gram2094_run72 : Option (Grid 11) := box17503_12_gram2094_run72Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run72_eq : (box17503_12_gram2094_run64.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a08490)) = box17503_12_gram2094_run72 := by decide +kernel

private def box17503_12_gram2094_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run72.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a285))).map Grid.toRows)
private def box17503_12_gram2094_run80 : Option (Grid 11) := box17503_12_gram2094_run80Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run80_eq : (box17503_12_gram2094_run72.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a285)) = box17503_12_gram2094_run80 := by decide +kernel

private def box17503_12_gram2094_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run80.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310))).map Grid.toRows)
private def box17503_12_gram2094_run88 : Option (Grid 11) := box17503_12_gram2094_run88Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run88_eq : (box17503_12_gram2094_run80.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310)) = box17503_12_gram2094_run88 := by decide +kernel

private def box17503_12_gram2094_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run88.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4))).map Grid.toRows)
private def box17503_12_gram2094_run96 : Option (Grid 11) := box17503_12_gram2094_run96Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run96_eq : (box17503_12_gram2094_run88.bind (run row17503Orientation.signs 8 0x9320321032a993a890a821988295928591a4)) = box17503_12_gram2094_run96 := by decide +kernel

private def box17503_12_gram2094_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2094_run96.bind (run row17503Orientation.signs 1 0x9320))).map Grid.toRows)
private def box17503_12_gram2094_run104 : Option (Grid 11) := box17503_12_gram2094_run104Rows.map Grid.ofRows
private theorem box17503_12_gram2094_run104_eq : (box17503_12_gram2094_run96.bind (run row17503Orientation.signs 1 0x9320)) = box17503_12_gram2094_run104 := by decide +kernel

private theorem box17503_12_gram2094_run : box17503_12_gram2092_right.bind (run row17503Orientation.signs 105 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8a083a94384a150a1a3814381a0818031) = box17503_12_gram2094_run104 :=
  run_from_eq row17503Orientation.signs 8 97 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8a083a94384a150a1a3814381a0818031 box17503_12_gram2094_run0_eq (run_from_eq row17503Orientation.signs 8 89 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8 box17503_12_gram2094_run8_eq (run_from_eq row17503Orientation.signs 8 81 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a9439543 box17503_12_gram2094_run16_eq (run_from_eq row17503Orientation.signs 8 73 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a943 box17503_12_gram2094_run24_eq (run_from_eq row17503Orientation.signs 8 65 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a49043 box17503_12_gram2094_run32_eq (run_from_eq row17503Orientation.signs 8 57 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052 box17503_12_gram2094_run40_eq (run_from_eq row17503Orientation.signs 8 49 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a251849021509130 box17503_12_gram2094_run48_eq (run_from_eq row17503Orientation.signs 8 41 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a8 box17503_12_gram2094_run56_eq (run_from_eq row17503Orientation.signs 8 33 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943 box17503_12_gram2094_run64_eq (run_from_eq row17503Orientation.signs 8 25 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a08490 box17503_12_gram2094_run72_eq (run_from_eq row17503Orientation.signs 8 17 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a285 box17503_12_gram2094_run80_eq (run_from_eq row17503Orientation.signs 8 9 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310 box17503_12_gram2094_run88_eq (run_from_eq row17503Orientation.signs 8 1 0x9320321032a993a890a821988295928591a4 box17503_12_gram2094_run96_eq (box17503_12_gram2094_run104_eq)))))))))))))

def box17503_12_gram2094 : Tree 11 := .close 105 0x9320321032a993a890a821988295928591a4a94390524381a25182a084902130a310321095a893a832a85198a0988295a2859285a943504390524381a25182a084909180215095a8a098509882959285a943504390524381a25182a08490215095a85098a94390524381a25184902150913050989285905282a05098a28592859052a251503182a08295a285928551a4904354a1a25195a882a58295928551a4a94354a1a25195a893a882a551a4a943954354a140a14381a25193a853a851a850a8a083a94384a150a1a3814381a0818031
private theorem box17503_12_gram2094_checked : box17503_12_gram2094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2092_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2094_run (by decide +kernel)

def box17503_12_gram2092 : Tree 11 := .split 13 0xa251903193a851a454a151a454a19381a94191a851a891a484a1 1 8 (163608991697155) box17503_12_gram2093 box17503_12_gram2094
private theorem box17503_12_gram2092_checked : box17503_12_gram2092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2091_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2092_run box17503_12_gram2092_left_eq box17503_12_gram2092_right_eq box17503_12_gram2093_checked box17503_12_gram2094_checked

private def box17503_12_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2091_right.bind (run row17503Orientation.signs 8 0xa25191a451a454a1a94191a451a495a891a851a8))).map Grid.toRows)
private def box17503_12_gram2095_run0 : Option (Grid 11) := box17503_12_gram2095_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2095_run0_eq : (box17503_12_gram2091_right.bind (run row17503Orientation.signs 8 0xa25191a451a454a1a94191a451a495a891a851a8)) = box17503_12_gram2095_run0 := by decide +kernel

private def box17503_12_gram2095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2095_run0.bind (run row17503Orientation.signs 2 0xa25191a4))).map Grid.toRows)
private def box17503_12_gram2095_run8 : Option (Grid 11) := box17503_12_gram2095_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2095_run8_eq : (box17503_12_gram2095_run0.bind (run row17503Orientation.signs 2 0xa25191a4)) = box17503_12_gram2095_run8 := by decide +kernel

private theorem box17503_12_gram2095_run : box17503_12_gram2091_right.bind (run row17503Orientation.signs 10 0xa25191a451a454a1a94191a451a495a891a851a8) = box17503_12_gram2095_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25191a451a454a1a94191a451a495a891a851a8 box17503_12_gram2095_run0_eq (box17503_12_gram2095_run8_eq)

private def box17503_12_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2095_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2095_left : Option (Grid 11) := box17503_12_gram2095_leftRows.map Grid.ofRows
private theorem box17503_12_gram2095_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2095_run8 0 0 1 8 (163608991697155) false = box17503_12_gram2095_left := by decide +kernel

private def box17503_12_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2095_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2095_right : Option (Grid 11) := box17503_12_gram2095_rightRows.map Grid.ofRows
private theorem box17503_12_gram2095_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2095_run8 0 0 1 8 (163608991697155) true = box17503_12_gram2095_right := by decide +kernel

private def box17503_12_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2095_left.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a89184918384a1a3819381a08150818031))).map Grid.toRows)
private def box17503_12_gram2096_run0 : Option (Grid 11) := box17503_12_gram2096_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2096_run0_eq : (box17503_12_gram2095_left.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a89184918384a1a3819381a08150818031)) = box17503_12_gram2096_run0 := by decide +kernel

private def box17503_12_gram2096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2096_run0.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a8))).map Grid.toRows)
private def box17503_12_gram2096_run8 : Option (Grid 11) := box17503_12_gram2096_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2096_run8_eq : (box17503_12_gram2096_run0.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a8)) = box17503_12_gram2096_run8 := by decide +kernel

private def box17503_12_gram2096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2096_run8.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943))).map Grid.toRows)
private def box17503_12_gram2096_run16 : Option (Grid 11) := box17503_12_gram2096_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2096_run16_eq : (box17503_12_gram2096_run8.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943)) = box17503_12_gram2096_run16 := by decide +kernel

private def box17503_12_gram2096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2096_run16.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a0))).map Grid.toRows)
private def box17503_12_gram2096_run24 : Option (Grid 11) := box17503_12_gram2096_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2096_run24_eq : (box17503_12_gram2096_run16.bind (run row17503Orientation.signs 8 0xa194a98091809130905292a8a28582a0a2859285954354a182a0)) = box17503_12_gram2096_run24 := by decide +kernel

private def box17503_12_gram2096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2096_run24.bind (run row17503Orientation.signs 5 0xa194a980918091309052))).map Grid.toRows)
private def box17503_12_gram2096_run32 : Option (Grid 11) := box17503_12_gram2096_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2096_run32_eq : (box17503_12_gram2096_run24.bind (run row17503Orientation.signs 5 0xa194a980918091309052)) = box17503_12_gram2096_run32 := by decide +kernel

private theorem box17503_12_gram2096_run : box17503_12_gram2095_left.bind (run row17503Orientation.signs 37 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a89184918384a1a3819381a08150818031) = box17503_12_gram2096_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a89184918384a1a3819381a08150818031 box17503_12_gram2096_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a8 box17503_12_gram2096_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943 box17503_12_gram2096_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa194a98091809130905292a8a28582a0a2859285954354a182a0 box17503_12_gram2096_run24_eq (box17503_12_gram2096_run32_eq))))

def box17503_12_gram2096 : Tree 11 := .close 37 0xa194a98091809130905292a8a28582a0a2859285954354a182a093a890a8a285a94382a093a8a285a943a98193814381903182a053a851a850a89184918384a1a3819381a08150818031
private theorem box17503_12_gram2096_checked : box17503_12_gram2096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2095_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2096_run (by decide +kernel)

private def box17503_12_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2095_right.bind (run row17503Orientation.signs 8 0x82a093a8a9434381a251a941903153a891a851a884a1a3819381a08150818031))).map Grid.toRows)
private def box17503_12_gram2097_run0 : Option (Grid 11) := box17503_12_gram2097_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2097_run0_eq : (box17503_12_gram2095_right.bind (run row17503Orientation.signs 8 0x82a093a8a9434381a251a941903153a891a851a884a1a3819381a08150818031)) = box17503_12_gram2097_run0 := by decide +kernel

private def box17503_12_gram2097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2097_run0.bind (run row17503Orientation.signs 8 0x82a093a8a9434381a251a941903153a8))).map Grid.toRows)
private def box17503_12_gram2097_run8 : Option (Grid 11) := box17503_12_gram2097_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2097_run8_eq : (box17503_12_gram2097_run0.bind (run row17503Orientation.signs 8 0x82a093a8a9434381a251a941903153a8)) = box17503_12_gram2097_run8 := by decide +kernel

private theorem box17503_12_gram2097_run : box17503_12_gram2095_right.bind (run row17503Orientation.signs 16 0x82a093a8a9434381a251a941903153a891a851a884a1a3819381a08150818031) = box17503_12_gram2097_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a093a8a9434381a251a941903153a891a851a884a1a3819381a08150818031 box17503_12_gram2097_run0_eq (box17503_12_gram2097_run8_eq)

private def box17503_12_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2097_run8 0 0 1 10 (168738122735583) false).map Grid.toRows)
private def box17503_12_gram2097_left : Option (Grid 11) := box17503_12_gram2097_leftRows.map Grid.ofRows
private theorem box17503_12_gram2097_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2097_run8 0 0 1 10 (168738122735583) false = box17503_12_gram2097_left := by decide +kernel

private def box17503_12_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2097_run8 0 0 1 10 (168738122735583) true).map Grid.toRows)
private def box17503_12_gram2097_right : Option (Grid 11) := box17503_12_gram2097_rightRows.map Grid.ofRows
private theorem box17503_12_gram2097_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2097_run8 0 0 1 10 (168738122735583) true = box17503_12_gram2097_right := by decide +kernel

private def box17503_12_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2097_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285a943954384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2098_run0 : Option (Grid 11) := box17503_12_gram2098_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2098_run0_eq : (box17503_12_gram2097_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285a943954384a154a140a1a381a081a251)) = box17503_12_gram2098_run0 := by decide +kernel

private def box17503_12_gram2098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2098_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285))).map Grid.toRows)
private def box17503_12_gram2098_run8 : Option (Grid 11) := box17503_12_gram2098_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2098_run8_eq : (box17503_12_gram2098_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285)) = box17503_12_gram2098_run8 := by decide +kernel

private def box17503_12_gram2098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2098_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a041849095a840989285))).map Grid.toRows)
private def box17503_12_gram2098_run16 : Option (Grid 11) := box17503_12_gram2098_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2098_run16_eq : (box17503_12_gram2098_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a1a041849095a840989285)) = box17503_12_gram2098_run16 := by decide +kernel

private def box17503_12_gram2098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2098_run16.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_12_gram2098_run24 : Option (Grid 11) := box17503_12_gram2098_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2098_run24_eq : (box17503_12_gram2098_run16.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_12_gram2098_run24 := by decide +kernel

private theorem box17503_12_gram2098_run : box17503_12_gram2097_left.bind (run row17503Orientation.signs 26 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285a943954384a154a140a1a381a081a251) = box17503_12_gram2098_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285a943954384a154a140a1a381a081a251 box17503_12_gram2098_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285 box17503_12_gram2098_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90844093905250a140a1a041849095a840989285 box17503_12_gram2098_run16_eq (box17503_12_gram2098_run24_eq)))

def box17503_12_gram2098 : Tree 11 := .close 26 0x90844093905250a140a1a041849095a840989285a9439052438182a095a893a850a89285a943954384a154a140a1a381a081a251
private theorem box17503_12_gram2098_checked : box17503_12_gram2098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2097_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2098_run (by decide +kernel)

private def box17503_12_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2097_right.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a8928551a4a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram2099_run0 : Option (Grid 11) := box17503_12_gram2099_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2099_run0_eq : (box17503_12_gram2097_right.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a8928551a4a943954384a154a140a1a381a081)) = box17503_12_gram2099_run0 := by decide +kernel

private def box17503_12_gram2099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2099_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a89285))).map Grid.toRows)
private def box17503_12_gram2099_run8 : Option (Grid 11) := box17503_12_gram2099_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2099_run8_eq : (box17503_12_gram2099_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a89285)) = box17503_12_gram2099_run8 := by decide +kernel

private def box17503_12_gram2099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2099_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a9439052))).map Grid.toRows)
private def box17503_12_gram2099_run16 : Option (Grid 11) := box17503_12_gram2099_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2099_run16_eq : (box17503_12_gram2099_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a9439052)) = box17503_12_gram2099_run16 := by decide +kernel

private def box17503_12_gram2099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2099_run16.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a8))).map Grid.toRows)
private def box17503_12_gram2099_run24 : Option (Grid 11) := box17503_12_gram2099_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2099_run24_eq : (box17503_12_gram2099_run16.bind (run row17503Orientation.signs 8 0x9043905250a140a143814351a04150318490952093a8)) = box17503_12_gram2099_run24 := by decide +kernel

private def box17503_12_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2099_run24.bind (run row17503Orientation.signs 3 0x9043905250a1))).map Grid.toRows)
private def box17503_12_gram2099_run32 : Option (Grid 11) := box17503_12_gram2099_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2099_run32_eq : (box17503_12_gram2099_run24.bind (run row17503Orientation.signs 3 0x9043905250a1)) = box17503_12_gram2099_run32 := by decide +kernel

private theorem box17503_12_gram2099_run : box17503_12_gram2097_right.bind (run row17503Orientation.signs 35 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a8928551a4a943954384a154a140a1a381a081) = box17503_12_gram2099_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a8928551a4a943954384a154a140a1a381a081 box17503_12_gram2099_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a89285 box17503_12_gram2099_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a9439052 box17503_12_gram2099_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9043905250a140a143814351a04150318490952093a8 box17503_12_gram2099_run24_eq (box17503_12_gram2099_run32_eq))))

def box17503_12_gram2099 : Tree 11 := .close 35 0x9043905250a140a143814351a04150318490952093a890a850a8a0984098928551a4a943905254a14381503182a095a851a850a8928551a4a943954384a154a140a1a381a081
private theorem box17503_12_gram2099_checked : box17503_12_gram2099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2097_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2099_run (by decide +kernel)

def box17503_12_gram2097 : Tree 11 := .split 16 0x82a093a8a9434381a251a941903153a891a851a884a1a3819381a08150818031 1 10 (168738122735583) box17503_12_gram2098 box17503_12_gram2099
private theorem box17503_12_gram2097_checked : box17503_12_gram2097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2095_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2097_run box17503_12_gram2097_left_eq box17503_12_gram2097_right_eq box17503_12_gram2098_checked box17503_12_gram2099_checked

def box17503_12_gram2095 : Tree 11 := .split 10 0xa25191a451a454a1a94191a451a495a891a851a8 1 8 (163608991697155) box17503_12_gram2096 box17503_12_gram2097
private theorem box17503_12_gram2095_checked : box17503_12_gram2095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2091_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2095_run box17503_12_gram2095_left_eq box17503_12_gram2095_right_eq box17503_12_gram2096_checked box17503_12_gram2097_checked

def box17503_12_gram2091 : Tree 11 := .split 4 0x84a554a151a851a4 8 10 (-38253123114219) box17503_12_gram2092 box17503_12_gram2095
private theorem box17503_12_gram2091_checked : box17503_12_gram2091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2077_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2091_run box17503_12_gram2091_left_eq box17503_12_gram2091_right_eq box17503_12_gram2092_checked box17503_12_gram2095_checked

def box17503_12_gram2077 : Tree 11 := .split 2 0xa0838031 1 10 (162524551325042) box17503_12_gram2078 box17503_12_gram2091
theorem box17503_12_gram2077_checked : box17503_12_gram2077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2076_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2077_run box17503_12_gram2077_left_eq box17503_12_gram2077_right_eq box17503_12_gram2078_checked box17503_12_gram2091_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
