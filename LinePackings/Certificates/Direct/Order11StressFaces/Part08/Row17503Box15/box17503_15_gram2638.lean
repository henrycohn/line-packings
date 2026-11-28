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
private def box17503_15_gram2638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2637_left.bind (run row17503Orientation.signs 2 0x84a554a1))).map Grid.toRows)
private def box17503_15_gram2638_run0 : Option (Grid 11) := box17503_15_gram2638_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2638_run0_eq : (box17503_15_gram2637_left.bind (run row17503Orientation.signs 2 0x84a554a1)) = box17503_15_gram2638_run0 := by decide +kernel

private theorem box17503_15_gram2638_run : box17503_15_gram2637_left.bind (run row17503Orientation.signs 2 0x84a554a1) = box17503_15_gram2638_run0 :=
  box17503_15_gram2638_run0_eq

private def box17503_15_gram2638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2638_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2638_left : Option (Grid 11) := box17503_15_gram2638_leftRows.map Grid.ofRows
private theorem box17503_15_gram2638_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2638_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2638_left := by decide +kernel

private def box17503_15_gram2638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2638_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2638_right : Option (Grid 11) := box17503_15_gram2638_rightRows.map Grid.ofRows
private theorem box17503_15_gram2638_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2638_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2638_right := by decide +kernel

private def box17503_15_gram2639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2638_left.bind (run row17503Orientation.signs 5 0x9031938191a891a484a1))).map Grid.toRows)
private def box17503_15_gram2639_run0 : Option (Grid 11) := box17503_15_gram2639_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2639_run0_eq : (box17503_15_gram2638_left.bind (run row17503Orientation.signs 5 0x9031938191a891a484a1)) = box17503_15_gram2639_run0 := by decide +kernel

private theorem box17503_15_gram2639_run : box17503_15_gram2638_left.bind (run row17503Orientation.signs 5 0x9031938191a891a484a1) = box17503_15_gram2639_run0 :=
  box17503_15_gram2639_run0_eq

private def box17503_15_gram2639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2639_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2639_left : Option (Grid 11) := box17503_15_gram2639_leftRows.map Grid.ofRows
private theorem box17503_15_gram2639_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2639_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2639_left := by decide +kernel

private def box17503_15_gram2639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2639_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2639_right : Option (Grid 11) := box17503_15_gram2639_rightRows.map Grid.ofRows
private theorem box17503_15_gram2639_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2639_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2639_right := by decide +kernel

private def box17503_15_gram2640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2639_left.bind (run row17503Orientation.signs 8 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2640_run0 : Option (Grid 11) := box17503_15_gram2640_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2640_run0_eq : (box17503_15_gram2639_left.bind (run row17503Orientation.signs 8 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031)) = box17503_15_gram2640_run0 := by decide +kernel

private def box17503_15_gram2640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2640_run0.bind (run row17503Orientation.signs 8 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381))).map Grid.toRows)
private def box17503_15_gram2640_run8 : Option (Grid 11) := box17503_15_gram2640_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2640_run8_eq : (box17503_15_gram2640_run0.bind (run row17503Orientation.signs 8 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381)) = box17503_15_gram2640_run8 := by decide +kernel

private def box17503_15_gram2640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2640_run8.bind (run row17503Orientation.signs 8 0x93a8a94382a093a8a285a94382a093a8a285a943))).map Grid.toRows)
private def box17503_15_gram2640_run16 : Option (Grid 11) := box17503_15_gram2640_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2640_run16_eq : (box17503_15_gram2640_run8.bind (run row17503Orientation.signs 8 0x93a8a94382a093a8a285a94382a093a8a285a943)) = box17503_15_gram2640_run16 := by decide +kernel

private def box17503_15_gram2640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2640_run16.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_15_gram2640_run24 : Option (Grid 11) := box17503_15_gram2640_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2640_run24_eq : (box17503_15_gram2640_run16.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_15_gram2640_run24 := by decide +kernel

private theorem box17503_15_gram2640_run : box17503_15_gram2639_left.bind (run row17503Orientation.signs 26 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031) = box17503_15_gram2640_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031 box17503_15_gram2640_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381 box17503_15_gram2640_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a94382a093a8a285a94382a093a8a285a943 box17503_15_gram2640_run16_eq (box17503_15_gram2640_run24_eq)))

private def box17503_15_gram2640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2640_run24 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2640_left : Option (Grid 11) := box17503_15_gram2640_leftRows.map Grid.ofRows
private theorem box17503_15_gram2640_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2640_run24 0 0 1 10 (158120333435148) false = box17503_15_gram2640_left := by decide +kernel

private def box17503_15_gram2640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2640_run24 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2640_right : Option (Grid 11) := box17503_15_gram2640_rightRows.map Grid.ofRows
private theorem box17503_15_gram2640_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2640_run24 0 0 1 10 (158120333435148) true = box17503_15_gram2640_right := by decide +kernel

private def box17503_15_gram2641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2640_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a89285a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2641_run0 : Option (Grid 11) := box17503_15_gram2641_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2641_run0_eq : (box17503_15_gram2640_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a89285a943954384a154a140a1a381a081)) = box17503_15_gram2641_run0 := by decide +kernel

private def box17503_15_gram2641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2641_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a8))).map Grid.toRows)
private def box17503_15_gram2641_run8 : Option (Grid 11) := box17503_15_gram2641_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2641_run8_eq : (box17503_15_gram2641_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a8)) = box17503_15_gram2641_run8 := by decide +kernel

private def box17503_15_gram2641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2641_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180a9409130409892859184))).map Grid.toRows)
private def box17503_15_gram2641_run16 : Option (Grid 11) := box17503_15_gram2641_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2641_run16_eq : (box17503_15_gram2641_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809180a9409130409892859184)) = box17503_15_gram2641_run16 := by decide +kernel

private def box17503_15_gram2641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2641_run16.bind (run row17503Orientation.signs 3 0x905290a150a1))).map Grid.toRows)
private def box17503_15_gram2641_run24 : Option (Grid 11) := box17503_15_gram2641_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2641_run24_eq : (box17503_15_gram2641_run16.bind (run row17503Orientation.signs 3 0x905290a150a1)) = box17503_15_gram2641_run24 := by decide +kernel

private theorem box17503_15_gram2641_run : box17503_15_gram2640_left.bind (run row17503Orientation.signs 27 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a89285a943954384a154a140a1a381a081) = box17503_15_gram2641_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a89285a943954384a154a140a1a381a081 box17503_15_gram2641_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a8 box17503_15_gram2641_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905290a150a1a041a9809180a9409130409892859184 box17503_15_gram2641_run16_eq (box17503_15_gram2641_run24_eq)))

def box17503_15_gram2641 : Tree 11 := .close 27 0x905290a150a1a041a9809180a940913040989285918490439052438182a095a893a851a850a89285a943954384a154a140a1a381a081
private theorem box17503_15_gram2641_checked : box17503_15_gram2641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2640_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2641_run (by decide +kernel)

private def box17503_15_gram2642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2640_right.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a892859184a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2642_run0 : Option (Grid 11) := box17503_15_gram2642_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2642_run0_eq : (box17503_15_gram2640_right.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a892859184a943954384a154a140a1a381a081)) = box17503_15_gram2642_run0 := by decide +kernel

private def box17503_15_gram2642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2642_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a89285))).map Grid.toRows)
private def box17503_15_gram2642_run8 : Option (Grid 11) := box17503_15_gram2642_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2642_run8_eq : (box17503_15_gram2642_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a89285)) = box17503_15_gram2642_run8 := by decide +kernel

private def box17503_15_gram2642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2642_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285))).map Grid.toRows)
private def box17503_15_gram2642_run16 : Option (Grid 11) := box17503_15_gram2642_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2642_run16_eq : (box17503_15_gram2642_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285)) = box17503_15_gram2642_run16 := by decide +kernel

private def box17503_15_gram2642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2642_run16.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a041))).map Grid.toRows)
private def box17503_15_gram2642_run24 : Option (Grid 11) := box17503_15_gram2642_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2642_run24_eq : (box17503_15_gram2642_run16.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a941a041)) = box17503_15_gram2642_run24 := by decide +kernel

private theorem box17503_15_gram2642_run : box17503_15_gram2640_right.bind (run row17503Orientation.signs 32 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a892859184a943954384a154a140a1a381a081) = box17503_15_gram2642_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a892859184a943954384a154a140a1a381a081 box17503_15_gram2642_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a89285 box17503_15_gram2642_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285 box17503_15_gram2642_run16_eq (box17503_15_gram2642_run24_eq)))

def box17503_15_gram2642 : Tree 11 := .close 32 0x9084409390a2905240a14381a941a0418490918093a890a8a2984098a2859285a9439052438182a095a892a850a892859184a943954384a154a140a1a381a081
private theorem box17503_15_gram2642_checked : box17503_15_gram2642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2640_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2642_run (by decide +kernel)

def box17503_15_gram2640 : Tree 11 := .split 26 0x93a8a94382a093a8a285a94382a093a8a285a94382a0a28582a0a28582a0a98193814381a25153a851a8918484a1a381a0818031 1 10 (158120333435148) box17503_15_gram2641 box17503_15_gram2642
private theorem box17503_15_gram2640_checked : box17503_15_gram2640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2639_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2640_run box17503_15_gram2640_left_eq box17503_15_gram2640_right_eq box17503_15_gram2641_checked box17503_15_gram2642_checked

private def box17503_15_gram2643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2639_right.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a94384a1a981a381938143818031))).map Grid.toRows)
private def box17503_15_gram2643_run0 : Option (Grid 11) := box17503_15_gram2643_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2643_run0_eq : (box17503_15_gram2639_right.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a94384a1a981a381938143818031)) = box17503_15_gram2643_run0 := by decide +kernel

private def box17503_15_gram2643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2643_run0.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a8))).map Grid.toRows)
private def box17503_15_gram2643_run8 : Option (Grid 11) := box17503_15_gram2643_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2643_run8_eq : (box17503_15_gram2643_run0.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a8)) = box17503_15_gram2643_run8 := by decide +kernel

private theorem box17503_15_gram2643_run : box17503_15_gram2639_right.bind (run row17503Orientation.signs 16 0x93a851a4a943954354a1438193a853a851a8a94384a1a981a381938143818031) = box17503_15_gram2643_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a851a4a943954354a1438193a853a851a8a94384a1a981a381938143818031 box17503_15_gram2643_run0_eq (box17503_15_gram2643_run8_eq)

private def box17503_15_gram2643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2643_run8 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2643_left : Option (Grid 11) := box17503_15_gram2643_leftRows.map Grid.ofRows
private theorem box17503_15_gram2643_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2643_run8 0 0 1 10 (158120333435148) false = box17503_15_gram2643_left := by decide +kernel

private def box17503_15_gram2643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2643_run8 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2643_right : Option (Grid 11) := box17503_15_gram2643_rightRows.map Grid.ofRows
private theorem box17503_15_gram2643_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2643_run8 0 0 1 10 (158120333435148) true = box17503_15_gram2643_right := by decide +kernel

private def box17503_15_gram2644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2643_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2644_run0 : Option (Grid 11) := box17503_15_gram2644_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run0_eq : (box17503_15_gram2643_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_15_gram2644_run0 := by decide +kernel

private def box17503_15_gram2644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2644_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2644_run8 : Option (Grid 11) := box17503_15_gram2644_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run8_eq : (box17503_15_gram2644_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a8)) = box17503_15_gram2644_run8 := by decide +kernel

private def box17503_15_gram2644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2644_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381))).map Grid.toRows)
private def box17503_15_gram2644_run16 : Option (Grid 11) := box17503_15_gram2644_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run16_eq : (box17503_15_gram2644_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381)) = box17503_15_gram2644_run16 := by decide +kernel

private def box17503_15_gram2644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2644_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295))).map Grid.toRows)
private def box17503_15_gram2644_run24 : Option (Grid 11) := box17503_15_gram2644_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run24_eq : (box17503_15_gram2644_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295)) = box17503_15_gram2644_run24 := by decide +kernel

private def box17503_15_gram2644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2644_run24.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a943))).map Grid.toRows)
private def box17503_15_gram2644_run32 : Option (Grid 11) := box17503_15_gram2644_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run32_eq : (box17503_15_gram2644_run24.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a943)) = box17503_15_gram2644_run32 := by decide +kernel

private def box17503_15_gram2644_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2644_run32.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052))).map Grid.toRows)
private def box17503_15_gram2644_run40 : Option (Grid 11) := box17503_15_gram2644_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run40_eq : (box17503_15_gram2644_run32.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a840989285a94350439052)) = box17503_15_gram2644_run40 := by decide +kernel

private def box17503_15_gram2644_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2644_run40.bind (run row17503Orientation.signs 4 0x40988094905250a1))).map Grid.toRows)
private def box17503_15_gram2644_run48 : Option (Grid 11) := box17503_15_gram2644_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2644_run48_eq : (box17503_15_gram2644_run40.bind (run row17503Orientation.signs 4 0x40988094905250a1)) = box17503_15_gram2644_run48 := by decide +kernel

private theorem box17503_15_gram2644_run : box17503_15_gram2643_left.bind (run row17503Orientation.signs 52 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_15_gram2644_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_15_gram2644_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a8 box17503_15_gram2644_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381 box17503_15_gram2644_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295 box17503_15_gram2644_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a943 box17503_15_gram2644_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905250a140a1a04195a840989285a94350439052 box17503_15_gram2644_run40_eq (box17503_15_gram2644_run48_eq))))))

def box17503_15_gram2644 : Tree 11 := .close 52 0x40988094905250a140a1a04195a840989285a94350439052438182a0849095a893a8a2859285a9435043905254a1438182a0849093a88295a2859285905282a095a89285a9434381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_15_gram2644_checked : box17503_15_gram2644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2643_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2644_run (by decide +kernel)

private def box17503_15_gram2645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2643_right.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4a943504384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2645_run0 : Option (Grid 11) := box17503_15_gram2645_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run0_eq : (box17503_15_gram2643_right.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4a943504384a154a140a1a381a081a251)) = box17503_15_gram2645_run0 := by decide +kernel

private def box17503_15_gram2645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run0.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4))).map Grid.toRows)
private def box17503_15_gram2645_run8 : Option (Grid 11) := box17503_15_gram2645_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run8_eq : (box17503_15_gram2645_run0.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4)) = box17503_15_gram2645_run8 := by decide +kernel

private def box17503_15_gram2645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run8.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381))).map Grid.toRows)
private def box17503_15_gram2645_run16 : Option (Grid 11) := box17503_15_gram2645_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run16_eq : (box17503_15_gram2645_run8.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381)) = box17503_15_gram2645_run16 := by decide +kernel

private def box17503_15_gram2645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run16.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a8))).map Grid.toRows)
private def box17503_15_gram2645_run24 : Option (Grid 11) := box17503_15_gram2645_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run24_eq : (box17503_15_gram2645_run16.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a8)) = box17503_15_gram2645_run24 := by decide +kernel

private def box17503_15_gram2645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run24.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285))).map Grid.toRows)
private def box17503_15_gram2645_run32 : Option (Grid 11) := box17503_15_gram2645_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run32_eq : (box17503_15_gram2645_run24.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285)) = box17503_15_gram2645_run32 := by decide +kernel

private def box17503_15_gram2645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run32.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a2514251))).map Grid.toRows)
private def box17503_15_gram2645_run40 : Option (Grid 11) := box17503_15_gram2645_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run40_eq : (box17503_15_gram2645_run32.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a2514251)) = box17503_15_gram2645_run40 := by decide +kernel

private def box17503_15_gram2645_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run40.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a285))).map Grid.toRows)
private def box17503_15_gram2645_run48 : Option (Grid 11) := box17503_15_gram2645_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run48_eq : (box17503_15_gram2645_run40.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a285)) = box17503_15_gram2645_run48 := by decide +kernel

private def box17503_15_gram2645_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run48.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1))).map Grid.toRows)
private def box17503_15_gram2645_run56 : Option (Grid 11) := box17503_15_gram2645_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run56_eq : (box17503_15_gram2645_run48.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1)) = box17503_15_gram2645_run56 := by decide +kernel

private def box17503_15_gram2645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run56.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298))).map Grid.toRows)
private def box17503_15_gram2645_run64 : Option (Grid 11) := box17503_15_gram2645_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run64_eq : (box17503_15_gram2645_run56.bind (run row17503Orientation.signs 8 0x205442935092905250a1a04192a03290324093a8a2984298)) = box17503_15_gram2645_run64 := by decide +kernel

private def box17503_15_gram2645_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2645_run64.bind (run row17503Orientation.signs 4 0x2054429350929052))).map Grid.toRows)
private def box17503_15_gram2645_run72 : Option (Grid 11) := box17503_15_gram2645_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2645_run72_eq : (box17503_15_gram2645_run64.bind (run row17503Orientation.signs 4 0x2054429350929052)) = box17503_15_gram2645_run72 := by decide +kernel

private theorem box17503_15_gram2645_run : box17503_15_gram2643_right.bind (run row17503Orientation.signs 76 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4a943504384a154a140a1a381a081a251) = box17503_15_gram2645_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4a943504384a154a140a1a381a081a251 box17503_15_gram2645_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4 box17503_15_gram2645_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381 box17503_15_gram2645_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a8 box17503_15_gram2645_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285 box17503_15_gram2645_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a2514251 box17503_15_gram2645_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a285 box17503_15_gram2645_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1 box17503_15_gram2645_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x205442935092905250a1a04192a03290324093a8a2984298 box17503_15_gram2645_run64_eq (box17503_15_gram2645_run72_eq)))))))))

def box17503_15_gram2645 : Tree 11 := .close 76 0x205442935092905250a1a04192a03290324093a8a2984298a09840988295a94390435043905240a1438182a0849095a893a8a0985098a2859285a9439043504390524381a251425182a08490215095a893a88295a2859285a9435043905254a1a25182a0215095a893a88295928551a4a943504354a14381a25182a095a893a853a851a850a851a4a943504384a154a140a1a381a081a251
private theorem box17503_15_gram2645_checked : box17503_15_gram2645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2643_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2645_run (by decide +kernel)

def box17503_15_gram2643 : Tree 11 := .split 16 0x93a851a4a943954354a1438193a853a851a8a94384a1a981a381938143818031 1 10 (158120333435148) box17503_15_gram2644 box17503_15_gram2645
private theorem box17503_15_gram2643_checked : box17503_15_gram2643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2639_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2643_run box17503_15_gram2643_left_eq box17503_15_gram2643_right_eq box17503_15_gram2644_checked box17503_15_gram2645_checked

def box17503_15_gram2639 : Tree 11 := .split 5 0x9031938191a891a484a1 1 8 (165292165390749) box17503_15_gram2640 box17503_15_gram2643
private theorem box17503_15_gram2639_checked : box17503_15_gram2639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2638_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2639_run box17503_15_gram2639_left_eq box17503_15_gram2639_right_eq box17503_15_gram2640_checked box17503_15_gram2643_checked

private def box17503_15_gram2646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2638_right.bind (run row17503Orientation.signs 4 0x51a4904195a840a1))).map Grid.toRows)
private def box17503_15_gram2646_run0 : Option (Grid 11) := box17503_15_gram2646_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2646_run0_eq : (box17503_15_gram2638_right.bind (run row17503Orientation.signs 4 0x51a4904195a840a1)) = box17503_15_gram2646_run0 := by decide +kernel

private theorem box17503_15_gram2646_run : box17503_15_gram2638_right.bind (run row17503Orientation.signs 4 0x51a4904195a840a1) = box17503_15_gram2646_run0 :=
  box17503_15_gram2646_run0_eq

private def box17503_15_gram2646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2646_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2646_left : Option (Grid 11) := box17503_15_gram2646_leftRows.map Grid.ofRows
private theorem box17503_15_gram2646_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2646_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2646_left := by decide +kernel

private def box17503_15_gram2646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2646_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2646_right : Option (Grid 11) := box17503_15_gram2646_rightRows.map Grid.ofRows
private theorem box17503_15_gram2646_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2646_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2646_right := by decide +kernel

private def box17503_15_gram2647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2646_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a093814381a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram2647_run0 : Option (Grid 11) := box17503_15_gram2647_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2647_run0_eq : (box17503_15_gram2646_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a093814381a25151a8918484a1a0818031)) = box17503_15_gram2647_run0 := by decide +kernel

private def box17503_15_gram2647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2647_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2647_run8 : Option (Grid 11) := box17503_15_gram2647_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2647_run8_eq : (box17503_15_gram2647_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a0)) = box17503_15_gram2647_run8 := by decide +kernel

private def box17503_15_gram2647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2647_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28591839381))).map Grid.toRows)
private def box17503_15_gram2647_run16 : Option (Grid 11) := box17503_15_gram2647_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2647_run16_eq : (box17503_15_gram2647_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28591839381)) = box17503_15_gram2647_run16 := by decide +kernel

private def box17503_15_gram2647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2647_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2647_run24 : Option (Grid 11) := box17503_15_gram2647_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2647_run24_eq : (box17503_15_gram2647_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_15_gram2647_run24 := by decide +kernel

private theorem box17503_15_gram2647_run : box17503_15_gram2646_left.bind (run row17503Orientation.signs 31 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a093814381a25151a8918484a1a0818031) = box17503_15_gram2647_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a093814381a25151a8918484a1a0818031 box17503_15_gram2647_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a0 box17503_15_gram2647_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28591839381 box17503_15_gram2647_run16_eq (box17503_15_gram2647_run24_eq)))

private def box17503_15_gram2647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2647_run24 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2647_left : Option (Grid 11) := box17503_15_gram2647_leftRows.map Grid.ofRows
private theorem box17503_15_gram2647_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2647_run24 0 0 1 10 (158120333435148) false = box17503_15_gram2647_left := by decide +kernel

private def box17503_15_gram2647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2647_run24 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2647_right : Option (Grid 11) := box17503_15_gram2647_rightRows.map Grid.ofRows
private theorem box17503_15_gram2647_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2647_run24 0 0 1 10 (158120333435148) true = box17503_15_gram2647_right := by decide +kernel

private def box17503_15_gram2648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2647_left.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a851a850a8a285918484a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2648_run0 : Option (Grid 11) := box17503_15_gram2648_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2648_run0_eq : (box17503_15_gram2647_left.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a851a850a8a285918484a1a381a08182a0)) = box17503_15_gram2648_run0 := by decide +kernel

private def box17503_15_gram2648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2648_run0.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_15_gram2648_run8 : Option (Grid 11) := box17503_15_gram2648_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2648_run8_eq : (box17503_15_gram2648_run0.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a8)) = box17503_15_gram2648_run8 := by decide +kernel

private def box17503_15_gram2648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2648_run8.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285))).map Grid.toRows)
private def box17503_15_gram2648_run16 : Option (Grid 11) := box17503_15_gram2648_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2648_run16_eq : (box17503_15_gram2648_run8.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285)) = box17503_15_gram2648_run16 := by decide +kernel

private def box17503_15_gram2648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2648_run16.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098))).map Grid.toRows)
private def box17503_15_gram2648_run24 : Option (Grid 11) := box17503_15_gram2648_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2648_run24_eq : (box17503_15_gram2648_run16.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098)) = box17503_15_gram2648_run24 := by decide +kernel

private def box17503_15_gram2648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2648_run24.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941))).map Grid.toRows)
private def box17503_15_gram2648_run32 : Option (Grid 11) := box17503_15_gram2648_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2648_run32_eq : (box17503_15_gram2648_run24.bind (run row17503Orientation.signs 8 0x90a2a092905295a192a190a150a1a941)) = box17503_15_gram2648_run32 := by decide +kernel

private theorem box17503_15_gram2648_run : box17503_15_gram2647_left.bind (run row17503Orientation.signs 40 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a851a850a8a285918484a1a381a08182a0) = box17503_15_gram2648_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a851a850a8a285918484a1a381a08182a0 box17503_15_gram2648_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a8 box17503_15_gram2648_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285 box17503_15_gram2648_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098 box17503_15_gram2648_run24_eq (box17503_15_gram2648_run32_eq))))

def box17503_15_gram2648 : Tree 11 := .close 40 0x90a2a092905295a192a190a150a1a941a04121a0a9809180913093a890a84098a285a943905282a093a892a8a2859285a943954354a1a9819381438182a053a851a850a8a285918484a1a381a08182a0
private theorem box17503_15_gram2648_checked : box17503_15_gram2648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2647_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2648_run (by decide +kernel)

private def box17503_15_gram2649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2647_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a093a853a850a8a94384a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2649_run0 : Option (Grid 11) := box17503_15_gram2649_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2649_run0_eq : (box17503_15_gram2647_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a093a853a850a8a94384a140a1a981a381a081)) = box17503_15_gram2649_run0 := by decide +kernel

private def box17503_15_gram2649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2649_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_15_gram2649_run8 : Option (Grid 11) := box17503_15_gram2649_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2649_run8_eq : (box17503_15_gram2649_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a1438182a093a8)) = box17503_15_gram2649_run8 := by decide +kernel

private def box17503_15_gram2649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2649_run8.bind (run row17503Orientation.signs 4 0x84104098905292a8))).map Grid.toRows)
private def box17503_15_gram2649_run16 : Option (Grid 11) := box17503_15_gram2649_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2649_run16_eq : (box17503_15_gram2649_run8.bind (run row17503Orientation.signs 4 0x84104098905292a8)) = box17503_15_gram2649_run16 := by decide +kernel

private theorem box17503_15_gram2649_run : box17503_15_gram2647_right.bind (run row17503Orientation.signs 20 0x84104098905292a8a2859285a943954354a1438182a093a853a850a8a94384a140a1a981a381a081) = box17503_15_gram2649_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x84104098905292a8a2859285a943954354a1438182a093a853a850a8a94384a140a1a981a381a081 box17503_15_gram2649_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905292a8a2859285a943954354a1438182a093a8 box17503_15_gram2649_run8_eq (box17503_15_gram2649_run16_eq))

def box17503_15_gram2649 : Tree 11 := .close 20 0x84104098905292a8a2859285a943954354a1438182a093a853a850a8a94384a140a1a981a381a081
private theorem box17503_15_gram2649_checked : box17503_15_gram2649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2647_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2649_run (by decide +kernel)

def box17503_15_gram2647 : Tree 11 := .split 31 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285918382a0a28582a0a28582a093814381a25151a8918484a1a0818031 1 10 (158120333435148) box17503_15_gram2648 box17503_15_gram2649
private theorem box17503_15_gram2647_checked : box17503_15_gram2647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2646_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2647_run box17503_15_gram2647_left_eq box17503_15_gram2647_right_eq box17503_15_gram2648_checked box17503_15_gram2649_checked

private def box17503_15_gram2650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2646_right.bind (run row17503Orientation.signs 8 0x51a454a193a893814381a94191a851a891a484a1a38150818031))).map Grid.toRows)
private def box17503_15_gram2650_run0 : Option (Grid 11) := box17503_15_gram2650_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2650_run0_eq : (box17503_15_gram2646_right.bind (run row17503Orientation.signs 8 0x51a454a193a893814381a94191a851a891a484a1a38150818031)) = box17503_15_gram2650_run0 := by decide +kernel

private def box17503_15_gram2650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2650_run0.bind (run row17503Orientation.signs 5 0x51a454a193a893814381))).map Grid.toRows)
private def box17503_15_gram2650_run8 : Option (Grid 11) := box17503_15_gram2650_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2650_run8_eq : (box17503_15_gram2650_run0.bind (run row17503Orientation.signs 5 0x51a454a193a893814381)) = box17503_15_gram2650_run8 := by decide +kernel

private theorem box17503_15_gram2650_run : box17503_15_gram2646_right.bind (run row17503Orientation.signs 13 0x51a454a193a893814381a94191a851a891a484a1a38150818031) = box17503_15_gram2650_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x51a454a193a893814381a94191a851a891a484a1a38150818031 box17503_15_gram2650_run0_eq (box17503_15_gram2650_run8_eq)

private def box17503_15_gram2650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2650_run8 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2650_left : Option (Grid 11) := box17503_15_gram2650_leftRows.map Grid.ofRows
private theorem box17503_15_gram2650_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2650_run8 0 0 1 10 (158120333435148) false = box17503_15_gram2650_left := by decide +kernel

private def box17503_15_gram2650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2650_run8 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2650_right : Option (Grid 11) := box17503_15_gram2650_rightRows.map Grid.ofRows
private theorem box17503_15_gram2650_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2650_run8 0 0 1 10 (158120333435148) true = box17503_15_gram2650_right := by decide +kernel

private def box17503_15_gram2651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2650_left.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2651_run0 : Option (Grid 11) := box17503_15_gram2651_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2651_run0_eq : (box17503_15_gram2650_left.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_15_gram2651_run0 := by decide +kernel

private def box17503_15_gram2651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2651_run0.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2651_run8 : Option (Grid 11) := box17503_15_gram2651_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2651_run8_eq : (box17503_15_gram2651_run0.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a8)) = box17503_15_gram2651_run8 := by decide +kernel

private def box17503_15_gram2651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2651_run8.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a1))).map Grid.toRows)
private def box17503_15_gram2651_run16 : Option (Grid 11) := box17503_15_gram2651_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2651_run16_eq : (box17503_15_gram2651_run8.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a1)) = box17503_15_gram2651_run16 := by decide +kernel

private def box17503_15_gram2651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2651_run16.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285))).map Grid.toRows)
private def box17503_15_gram2651_run24 : Option (Grid 11) := box17503_15_gram2651_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2651_run24_eq : (box17503_15_gram2651_run16.bind (run row17503Orientation.signs 8 0x9084905280a150a140a1a041849040989285)) = box17503_15_gram2651_run24 := by decide +kernel

private def box17503_15_gram2651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2651_run24.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_15_gram2651_run32 : Option (Grid 11) := box17503_15_gram2651_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2651_run32_eq : (box17503_15_gram2651_run24.bind (run row17503Orientation.signs 1 0x9084)) = box17503_15_gram2651_run32 := by decide +kernel

private theorem box17503_15_gram2651_run : box17503_15_gram2650_left.bind (run row17503Orientation.signs 33 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_15_gram2651_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_15_gram2651_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a8 box17503_15_gram2651_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a1 box17503_15_gram2651_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9084905280a150a140a1a041849040989285 box17503_15_gram2651_run24_eq (box17503_15_gram2651_run32_eq))))

def box17503_15_gram2651 : Tree 11 := .close 33 0x9084905280a150a140a1a041849040989285905282a095a890a89285a943954354a14381a25182a0215093a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_15_gram2651_checked : box17503_15_gram2651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2650_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2651_run (by decide +kernel)

private def box17503_15_gram2652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2650_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a853a851a850a8a94384a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2652_run0 : Option (Grid 11) := box17503_15_gram2652_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2652_run0_eq : (box17503_15_gram2650_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a853a851a850a8a94384a1a381a081a251)) = box17503_15_gram2652_run0 := by decide +kernel

private def box17503_15_gram2652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2652_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a8))).map Grid.toRows)
private def box17503_15_gram2652_run8 : Option (Grid 11) := box17503_15_gram2652_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2652_run8_eq : (box17503_15_gram2652_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a8)) = box17503_15_gram2652_run8 := by decide +kernel

private def box17503_15_gram2652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2652_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098928551a4905254a182a095a89285))).map Grid.toRows)
private def box17503_15_gram2652_run16 : Option (Grid 11) := box17503_15_gram2652_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2652_run16_eq : (box17503_15_gram2652_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098928551a4905254a182a095a89285)) = box17503_15_gram2652_run16 := by decide +kernel

private def box17503_15_gram2652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2652_run16.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041))).map Grid.toRows)
private def box17503_15_gram2652_run24 : Option (Grid 11) := box17503_15_gram2652_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2652_run24_eq : (box17503_15_gram2652_run16.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041)) = box17503_15_gram2652_run24 := by decide +kernel

private theorem box17503_15_gram2652_run : box17503_15_gram2650_right.bind (run row17503Orientation.signs 29 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a853a851a850a8a94384a1a381a081a251) = box17503_15_gram2652_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a853a851a850a8a94384a1a381a081a251 box17503_15_gram2652_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a8 box17503_15_gram2652_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250a140a1a0414098928551a4905254a182a095a89285 box17503_15_gram2652_run16_eq (box17503_15_gram2652_run24_eq)))

def box17503_15_gram2652 : Tree 11 := .close 29 0x8094905250a140a1a0414098928551a4905254a182a095a8928551a4a943954354a14381a25182a093a853a851a850a8a94384a1a381a081a251
private theorem box17503_15_gram2652_checked : box17503_15_gram2652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2650_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2652_run (by decide +kernel)

def box17503_15_gram2650 : Tree 11 := .split 13 0x51a454a193a893814381a94191a851a891a484a1a38150818031 1 10 (158120333435148) box17503_15_gram2651 box17503_15_gram2652
private theorem box17503_15_gram2650_checked : box17503_15_gram2650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2646_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2650_run box17503_15_gram2650_left_eq box17503_15_gram2650_right_eq box17503_15_gram2651_checked box17503_15_gram2652_checked

def box17503_15_gram2646 : Tree 11 := .split 4 0x51a4904195a840a1 1 8 (165292165390749) box17503_15_gram2647 box17503_15_gram2650
private theorem box17503_15_gram2646_checked : box17503_15_gram2646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2638_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2646_run box17503_15_gram2646_left_eq box17503_15_gram2646_right_eq box17503_15_gram2647_checked box17503_15_gram2650_checked

def box17503_15_gram2638 : Tree 11 := .split 2 0x84a554a1 8 10 (-41473249224938) box17503_15_gram2639 box17503_15_gram2646
theorem box17503_15_gram2638_checked : box17503_15_gram2638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2637_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2638_run box17503_15_gram2638_left_eq box17503_15_gram2638_right_eq box17503_15_gram2639_checked box17503_15_gram2646_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
