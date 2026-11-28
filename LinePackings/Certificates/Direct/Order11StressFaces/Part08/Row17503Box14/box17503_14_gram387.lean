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
private theorem box17503_14_gram387_run : box17503_14_gram353_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram353_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram353_right

private def box17503_14_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram353_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram387_left : Option (Grid 11) := box17503_14_gram387_leftRows.map Grid.ofRows
private theorem box17503_14_gram387_left_eq : splitChild? row17503Orientation.signs box17503_14_gram353_right 0 0 1 8 (176708850399454) false = box17503_14_gram387_left := by decide +kernel

private def box17503_14_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram353_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram387_right : Option (Grid 11) := box17503_14_gram387_rightRows.map Grid.ofRows
private theorem box17503_14_gram387_right_eq : splitChild? row17503Orientation.signs box17503_14_gram353_right 0 0 1 8 (176708850399454) true = box17503_14_gram387_right := by decide +kernel

private def box17503_14_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram387_left.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031))).map Grid.toRows)
private def box17503_14_gram388_run0 : Option (Grid 11) := box17503_14_gram388_run0Rows.map Grid.ofRows
private theorem box17503_14_gram388_run0_eq : (box17503_14_gram387_left.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031)) = box17503_14_gram388_run0 := by decide +kernel

private theorem box17503_14_gram388_run : box17503_14_gram387_left.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031) = box17503_14_gram388_run0 :=
  box17503_14_gram388_run0_eq

private def box17503_14_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram388_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram388_left : Option (Grid 11) := box17503_14_gram388_leftRows.map Grid.ofRows
private theorem box17503_14_gram388_left_eq : splitChild? row17503Orientation.signs box17503_14_gram388_run0 0 0 1 10 (65054350993799) false = box17503_14_gram388_left := by decide +kernel

private def box17503_14_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram388_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram388_right : Option (Grid 11) := box17503_14_gram388_rightRows.map Grid.ofRows
private theorem box17503_14_gram388_right_eq : splitChild? row17503Orientation.signs box17503_14_gram388_run0 0 0 1 10 (65054350993799) true = box17503_14_gram388_right := by decide +kernel

private def box17503_14_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram388_left.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8518353a8918484a1a381a081a371a041))).map Grid.toRows)
private def box17503_14_gram389_run0 : Option (Grid 11) := box17503_14_gram389_run0Rows.map Grid.ofRows
private theorem box17503_14_gram389_run0_eq : (box17503_14_gram388_left.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8518353a8918484a1a381a081a371a041)) = box17503_14_gram389_run0 := by decide +kernel

private def box17503_14_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram389_run0.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8))).map Grid.toRows)
private def box17503_14_gram389_run8 : Option (Grid 11) := box17503_14_gram389_run8Rows.map Grid.ofRows
private theorem box17503_14_gram389_run8_eq : (box17503_14_gram389_run0.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8)) = box17503_14_gram389_run8 := by decide +kernel

private def box17503_14_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram389_run8.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a1))).map Grid.toRows)
private def box17503_14_gram389_run16 : Option (Grid 11) := box17503_14_gram389_run16Rows.map Grid.ofRows
private theorem box17503_14_gram389_run16_eq : (box17503_14_gram389_run8.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a1)) = box17503_14_gram389_run16 := by decide +kernel

private def box17503_14_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram389_run16.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram389_run24 : Option (Grid 11) := box17503_14_gram389_run24Rows.map Grid.ofRows
private theorem box17503_14_gram389_run24_eq : (box17503_14_gram389_run16.bind (run row17503Orientation.signs 8 0xa285425182a021a0a28582a0a28582a0a28582a0)) = box17503_14_gram389_run24 := by decide +kernel

private def box17503_14_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram389_run24.bind (run row17503Orientation.signs 2 0xa2854251))).map Grid.toRows)
private def box17503_14_gram389_run32 : Option (Grid 11) := box17503_14_gram389_run32Rows.map Grid.ofRows
private theorem box17503_14_gram389_run32_eq : (box17503_14_gram389_run24.bind (run row17503Orientation.signs 2 0xa2854251)) = box17503_14_gram389_run32 := by decide +kernel

private theorem box17503_14_gram389_run : box17503_14_gram388_left.bind (run row17503Orientation.signs 34 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8518353a8918484a1a381a081a371a041) = box17503_14_gram389_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8518353a8918484a1a381a081a371a041 box17503_14_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8 box17503_14_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a1 box17503_14_gram389_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa285425182a021a0a28582a0a28582a0a28582a0 box17503_14_gram389_run24_eq (box17503_14_gram389_run32_eq))))

private def box17503_14_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram389_run32 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram389_left : Option (Grid 11) := box17503_14_gram389_leftRows.map Grid.ofRows
private theorem box17503_14_gram389_left_eq : splitChild? row17503Orientation.signs box17503_14_gram389_run32 0 0 8 10 (-114367572421611) false = box17503_14_gram389_left := by decide +kernel

private def box17503_14_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram389_run32 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram389_right : Option (Grid 11) := box17503_14_gram389_rightRows.map Grid.ofRows
private theorem box17503_14_gram389_right_eq : splitChild? row17503Orientation.signs box17503_14_gram389_run32 0 0 8 10 (-114367572421611) true = box17503_14_gram389_right := by decide +kernel

private def box17503_14_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram389_left.bind (run row17503Orientation.signs 8 0xa94242a1a92121a021a942989276a285976292a172a1978182a021a09276a285a984918484a172a182a0))).map Grid.toRows)
private def box17503_14_gram390_run0 : Option (Grid 11) := box17503_14_gram390_run0Rows.map Grid.ofRows
private theorem box17503_14_gram390_run0_eq : (box17503_14_gram389_left.bind (run row17503Orientation.signs 8 0xa94242a1a92121a021a942989276a285976292a172a1978182a021a09276a285a984918484a172a182a0)) = box17503_14_gram390_run0 := by decide +kernel

private def box17503_14_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram390_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a021a942989276a285976292a172a1978182a0))).map Grid.toRows)
private def box17503_14_gram390_run8 : Option (Grid 11) := box17503_14_gram390_run8Rows.map Grid.ofRows
private theorem box17503_14_gram390_run8_eq : (box17503_14_gram390_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a021a942989276a285976292a172a1978182a0)) = box17503_14_gram390_run8 := by decide +kernel

private def box17503_14_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram390_run8.bind (run row17503Orientation.signs 5 0xa94242a1a92121a021a9))).map Grid.toRows)
private def box17503_14_gram390_run16 : Option (Grid 11) := box17503_14_gram390_run16Rows.map Grid.ofRows
private theorem box17503_14_gram390_run16_eq : (box17503_14_gram390_run8.bind (run row17503Orientation.signs 5 0xa94242a1a92121a021a9)) = box17503_14_gram390_run16 := by decide +kernel

private theorem box17503_14_gram390_run : box17503_14_gram389_left.bind (run row17503Orientation.signs 21 0xa94242a1a92121a021a942989276a285976292a172a1978182a021a09276a285a984918484a172a182a0) = box17503_14_gram390_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa94242a1a92121a021a942989276a285976292a172a1978182a021a09276a285a984918484a172a182a0 box17503_14_gram390_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa94242a1a92121a021a942989276a285976292a172a1978182a0 box17503_14_gram390_run8_eq (box17503_14_gram390_run16_eq))

def box17503_14_gram390 : Tree 11 := .close 21 0xa94242a1a92121a021a942989276a285976292a172a1978182a021a09276a285a984918484a172a182a0
private theorem box17503_14_gram390_checked : box17503_14_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram389_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram390_run (by decide +kernel)

private def box17503_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram389_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a2857285a9849184708387a184a1a08182a0))).map Grid.toRows)
private def box17503_14_gram391_run0 : Option (Grid 11) := box17503_14_gram391_run0Rows.map Grid.ofRows
private theorem box17503_14_gram391_run0_eq : (box17503_14_gram389_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a2857285a9849184708387a184a1a08182a0)) = box17503_14_gram391_run0 := by decide +kernel

private def box17503_14_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram391_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a285))).map Grid.toRows)
private def box17503_14_gram391_run8 : Option (Grid 11) := box17503_14_gram391_run8Rows.map Grid.ofRows
private theorem box17503_14_gram391_run8_eq : (box17503_14_gram391_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a285)) = box17503_14_gram391_run8 := by decide +kernel

private def box17503_14_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram391_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285976275a192a1))).map Grid.toRows)
private def box17503_14_gram391_run16 : Option (Grid 11) := box17503_14_gram391_run16Rows.map Grid.ofRows
private theorem box17503_14_gram391_run16_eq : (box17503_14_gram391_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285976275a192a1)) = box17503_14_gram391_run16 := by decide +kernel

private def box17503_14_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram391_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_14_gram391_run24 : Option (Grid 11) := box17503_14_gram391_run24Rows.map Grid.ofRows
private theorem box17503_14_gram391_run24_eq : (box17503_14_gram391_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_14_gram391_run24 := by decide +kernel

private theorem box17503_14_gram391_run : box17503_14_gram389_right.bind (run row17503Orientation.signs 25 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a2857285a9849184708387a184a1a08182a0) = box17503_14_gram391_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a2857285a9849184708387a184a1a08182a0 box17503_14_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a285 box17503_14_gram391_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a2857285976275a192a1 box17503_14_gram391_run16_eq (box17503_14_gram391_run24_eq)))

def box17503_14_gram391 : Tree 11 := .close 25 0x21a7219772969276a2857285976275a192a172a1978182a021a05187a0879276a2857285a9849184708387a184a1a08182a0
private theorem box17503_14_gram391_checked : box17503_14_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram389_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram391_run (by decide +kernel)

def box17503_14_gram389 : Tree 11 := .split 34 0xa285425182a021a0a28582a0a28582a0a28582a0a28582a0a28554a182a0a251518775a197815187a087708387a187a575a151a8518353a8918484a1a381a081a371a041 8 10 (-114367572421611) box17503_14_gram390 box17503_14_gram391
private theorem box17503_14_gram389_checked : box17503_14_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram388_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram389_run box17503_14_gram389_left_eq box17503_14_gram389_right_eq box17503_14_gram390_checked box17503_14_gram391_checked

private def box17503_14_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram388_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram392_run0 : Option (Grid 11) := box17503_14_gram392_run0Rows.map Grid.ofRows
private theorem box17503_14_gram392_run0_eq : (box17503_14_gram388_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram392_run0 := by decide +kernel

private theorem box17503_14_gram392_run : box17503_14_gram388_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram392_run0 :=
  box17503_14_gram392_run0_eq

private def box17503_14_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram392_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram392_left : Option (Grid 11) := box17503_14_gram392_leftRows.map Grid.ofRows
private theorem box17503_14_gram392_left_eq : splitChild? row17503Orientation.signs box17503_14_gram392_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram392_left := by decide +kernel

private def box17503_14_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram392_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram392_right : Option (Grid 11) := box17503_14_gram392_rightRows.map Grid.ofRows
private theorem box17503_14_gram392_right_eq : splitChild? row17503Orientation.signs box17503_14_gram392_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram392_right := by decide +kernel

private def box17503_14_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram392_left.bind (run row17503Orientation.signs 6 0x875375a1a25151a8518353a8))).map Grid.toRows)
private def box17503_14_gram393_run0 : Option (Grid 11) := box17503_14_gram393_run0Rows.map Grid.ofRows
private theorem box17503_14_gram393_run0_eq : (box17503_14_gram392_left.bind (run row17503Orientation.signs 6 0x875375a1a25151a8518353a8)) = box17503_14_gram393_run0 := by decide +kernel

private theorem box17503_14_gram393_run : box17503_14_gram392_left.bind (run row17503Orientation.signs 6 0x875375a1a25151a8518353a8) = box17503_14_gram393_run0 :=
  box17503_14_gram393_run0_eq

private def box17503_14_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram393_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram393_left : Option (Grid 11) := box17503_14_gram393_leftRows.map Grid.ofRows
private theorem box17503_14_gram393_left_eq : splitChild? row17503Orientation.signs box17503_14_gram393_run0 0 0 1 8 (164730420639040) false = box17503_14_gram393_left := by decide +kernel

private def box17503_14_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram393_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram393_right : Option (Grid 11) := box17503_14_gram393_rightRows.map Grid.ofRows
private theorem box17503_14_gram393_right_eq : splitChild? row17503Orientation.signs box17503_14_gram393_run0 0 0 1 8 (164730420639040) true = box17503_14_gram393_right := by decide +kernel

private def box17503_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram393_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram394_run0 : Option (Grid 11) := box17503_14_gram394_run0Rows.map Grid.ofRows
private theorem box17503_14_gram394_run0_eq : (box17503_14_gram393_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031)) = box17503_14_gram394_run0 := by decide +kernel

private def box17503_14_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram394_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a9819781a251))).map Grid.toRows)
private def box17503_14_gram394_run8 : Option (Grid 11) := box17503_14_gram394_run8Rows.map Grid.ofRows
private theorem box17503_14_gram394_run8_eq : (box17503_14_gram394_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a9819781a251)) = box17503_14_gram394_run8 := by decide +kernel

private theorem box17503_14_gram394_run : box17503_14_gram393_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031) = box17503_14_gram394_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031 box17503_14_gram394_run0_eq (box17503_14_gram394_run8_eq)

def box17503_14_gram394 : Tree 11 := .close 15 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031
private theorem box17503_14_gram394_checked : box17503_14_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram393_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram394_run (by decide +kernel)

private def box17503_14_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram393_right.bind (run row17503Orientation.signs 8 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a021a051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram395_run0 : Option (Grid 11) := box17503_14_gram395_run0Rows.map Grid.ofRows
private theorem box17503_14_gram395_run0_eq : (box17503_14_gram393_right.bind (run row17503Orientation.signs 8 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a021a051a850a8918484a140a1a0818031)) = box17503_14_gram395_run0 := by decide +kernel

private def box17503_14_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram395_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a0))).map Grid.toRows)
private def box17503_14_gram395_run8 : Option (Grid 11) := box17503_14_gram395_run8Rows.map Grid.ofRows
private theorem box17503_14_gram395_run8_eq : (box17503_14_gram395_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a0)) = box17503_14_gram395_run8 := by decide +kernel

private def box17503_14_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram395_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121a0a980512021a99276))).map Grid.toRows)
private def box17503_14_gram395_run16 : Option (Grid 11) := box17503_14_gram395_run16Rows.map Grid.ofRows
private theorem box17503_14_gram395_run16_eq : (box17503_14_gram395_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121a0a980512021a99276)) = box17503_14_gram395_run16 := by decide +kernel

private theorem box17503_14_gram395_run : box17503_14_gram393_right.bind (run row17503Orientation.signs 24 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a021a051a850a8918484a140a1a0818031) = box17503_14_gram395_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a021a051a850a8918484a140a1a0818031 box17503_14_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a0 box17503_14_gram395_run8_eq (box17503_14_gram395_run16_eq))

def box17503_14_gram395 : Tree 11 := .close 24 0xa291a251a92121a0a980512021a99276a285908497a190a1a9817251904182a021a051a850a8918484a140a1a0818031
private theorem box17503_14_gram395_checked : box17503_14_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram393_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram395_run (by decide +kernel)

def box17503_14_gram393 : Tree 11 := .split 6 0x875375a1a25151a8518353a8 1 8 (164730420639040) box17503_14_gram394 box17503_14_gram395
private theorem box17503_14_gram393_checked : box17503_14_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram392_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram393_run box17503_14_gram393_left_eq box17503_14_gram393_right_eq box17503_14_gram394_checked box17503_14_gram395_checked

private def box17503_14_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram392_right.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381408153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram396_run0 : Option (Grid 11) := box17503_14_gram396_run0Rows.map Grid.ofRows
private theorem box17503_14_gram396_run0_eq : (box17503_14_gram392_right.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381408153a8a984918487a384a1a381a081)) = box17503_14_gram396_run0 := by decide +kernel

private def box17503_14_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram396_run0.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381))).map Grid.toRows)
private def box17503_14_gram396_run8 : Option (Grid 11) := box17503_14_gram396_run8Rows.map Grid.ofRows
private theorem box17503_14_gram396_run8_eq : (box17503_14_gram396_run0.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381)) = box17503_14_gram396_run8 := by decide +kernel

private def box17503_14_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram396_run8.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1))).map Grid.toRows)
private def box17503_14_gram396_run16 : Option (Grid 11) := box17503_14_gram396_run16Rows.map Grid.ofRows
private theorem box17503_14_gram396_run16_eq : (box17503_14_gram396_run8.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1)) = box17503_14_gram396_run16 := by decide +kernel

private def box17503_14_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram396_run16.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram396_run24 : Option (Grid 11) := box17503_14_gram396_run24Rows.map Grid.ofRows
private theorem box17503_14_gram396_run24_eq : (box17503_14_gram396_run16.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a285)) = box17503_14_gram396_run24 := by decide +kernel

private def box17503_14_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram396_run24.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a0))).map Grid.toRows)
private def box17503_14_gram396_run32 : Option (Grid 11) := box17503_14_gram396_run32Rows.map Grid.ofRows
private theorem box17503_14_gram396_run32_eq : (box17503_14_gram396_run24.bind (run row17503Orientation.signs 8 0x918484939183934242a132404298927692a172a1978191a221a0)) = box17503_14_gram396_run32 := by decide +kernel

private def box17503_14_gram396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram396_run32.bind (run row17503Orientation.signs 5 0x918484939183934242a1))).map Grid.toRows)
private def box17503_14_gram396_run40 : Option (Grid 11) := box17503_14_gram396_run40Rows.map Grid.ofRows
private theorem box17503_14_gram396_run40_eq : (box17503_14_gram396_run32.bind (run row17503Orientation.signs 5 0x918484939183934242a1)) = box17503_14_gram396_run40 := by decide +kernel

private theorem box17503_14_gram396_run : box17503_14_gram392_right.bind (run row17503Orientation.signs 45 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381408153a8a984918487a384a1a381a081) = box17503_14_gram396_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381408153a8a984918487a384a1a381a081 box17503_14_gram396_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381 box17503_14_gram396_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1 box17503_14_gram396_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a285 box17503_14_gram396_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x918484939183934242a132404298927692a172a1978191a221a0 box17503_14_gram396_run32_eq (box17503_14_gram396_run40_eq)))))

def box17503_14_gram396 : Tree 11 := .close 45 0x918484939183934242a132404298927692a172a1978191a221a09276a28572a182a021a0a28582a0a28582a0a285425182a021a0a28582a054a1a25151a8a08793845183708387a14381408153a8a984918487a384a1a381a081
private theorem box17503_14_gram396_checked : box17503_14_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram392_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram396_run (by decide +kernel)

def box17503_14_gram392 : Tree 11 := .split 1 0xa371 8 10 (-114367572421611) box17503_14_gram393 box17503_14_gram396
private theorem box17503_14_gram392_checked : box17503_14_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram388_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram392_run box17503_14_gram392_left_eq box17503_14_gram392_right_eq box17503_14_gram393_checked box17503_14_gram396_checked

def box17503_14_gram388 : Tree 11 := .split 5 0x4081a08384a1a3818031 1 10 (65054350993799) box17503_14_gram389 box17503_14_gram392
private theorem box17503_14_gram388_checked : box17503_14_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram387_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram388_run box17503_14_gram388_left_eq box17503_14_gram388_right_eq box17503_14_gram389_checked box17503_14_gram392_checked

private def box17503_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram387_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_14_gram397_run0 : Option (Grid 11) := box17503_14_gram397_run0Rows.map Grid.ofRows
private theorem box17503_14_gram397_run0_eq : (box17503_14_gram387_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram397_run0 := by decide +kernel

private theorem box17503_14_gram397_run : box17503_14_gram387_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram397_run0 :=
  box17503_14_gram397_run0_eq

private def box17503_14_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram397_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram397_left : Option (Grid 11) := box17503_14_gram397_leftRows.map Grid.ofRows
private theorem box17503_14_gram397_left_eq : splitChild? row17503Orientation.signs box17503_14_gram397_run0 0 0 1 10 (65054350993799) false = box17503_14_gram397_left := by decide +kernel

private def box17503_14_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram397_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram397_right : Option (Grid 11) := box17503_14_gram397_rightRows.map Grid.ofRows
private theorem box17503_14_gram397_right_eq : splitChild? row17503Orientation.signs box17503_14_gram397_run0 0 0 1 10 (65054350993799) true = box17503_14_gram397_right := by decide +kernel

private def box17503_14_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram397_left.bind (run row17503Orientation.signs 4 0xa04140314381a371))).map Grid.toRows)
private def box17503_14_gram398_run0 : Option (Grid 11) := box17503_14_gram398_run0Rows.map Grid.ofRows
private theorem box17503_14_gram398_run0_eq : (box17503_14_gram397_left.bind (run row17503Orientation.signs 4 0xa04140314381a371)) = box17503_14_gram398_run0 := by decide +kernel

private theorem box17503_14_gram398_run : box17503_14_gram397_left.bind (run row17503Orientation.signs 4 0xa04140314381a371) = box17503_14_gram398_run0 :=
  box17503_14_gram398_run0_eq

private def box17503_14_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram398_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram398_left : Option (Grid 11) := box17503_14_gram398_leftRows.map Grid.ofRows
private theorem box17503_14_gram398_left_eq : splitChild? row17503Orientation.signs box17503_14_gram398_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram398_left := by decide +kernel

private def box17503_14_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram398_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram398_right : Option (Grid 11) := box17503_14_gram398_rightRows.map Grid.ofRows
private theorem box17503_14_gram398_right_eq : splitChild? row17503Orientation.signs box17503_14_gram398_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram398_right := by decide +kernel

private def box17503_14_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram398_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram399_run0 : Option (Grid 11) := box17503_14_gram399_run0Rows.map Grid.ofRows
private theorem box17503_14_gram399_run0_eq : (box17503_14_gram398_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram399_run0 := by decide +kernel

private theorem box17503_14_gram399_run : box17503_14_gram398_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram399_run0 :=
  box17503_14_gram399_run0_eq

private def box17503_14_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram399_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram399_left : Option (Grid 11) := box17503_14_gram399_leftRows.map Grid.ofRows
private theorem box17503_14_gram399_left_eq : splitChild? row17503Orientation.signs box17503_14_gram399_run0 0 0 1 8 (188687280159868) false = box17503_14_gram399_left := by decide +kernel

private def box17503_14_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram399_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram399_right : Option (Grid 11) := box17503_14_gram399_rightRows.map Grid.ofRows
private theorem box17503_14_gram399_right_eq : splitChild? row17503Orientation.signs box17503_14_gram399_run0 0 0 1 8 (188687280159868) true = box17503_14_gram399_right := by decide +kernel

private def box17503_14_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram399_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8a9849184904384a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram400_run0 : Option (Grid 11) := box17503_14_gram400_run0Rows.map Grid.ofRows
private theorem box17503_14_gram400_run0_eq : (box17503_14_gram399_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8a9849184904384a140a14381a0818031)) = box17503_14_gram400_run0 := by decide +kernel

private def box17503_14_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram400_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8))).map Grid.toRows)
private def box17503_14_gram400_run8 : Option (Grid 11) := box17503_14_gram400_run8Rows.map Grid.ofRows
private theorem box17503_14_gram400_run8_eq : (box17503_14_gram400_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8)) = box17503_14_gram400_run8 := by decide +kernel

private def box17503_14_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram400_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a980908475a1))).map Grid.toRows)
private def box17503_14_gram400_run16 : Option (Grid 11) := box17503_14_gram400_run16Rows.map Grid.ofRows
private theorem box17503_14_gram400_run16_eq : (box17503_14_gram400_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a980908475a1)) = box17503_14_gram400_run16 := by decide +kernel

private def box17503_14_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram400_run16.bind (run row17503Orientation.signs 4 0x8051512021a99276))).map Grid.toRows)
private def box17503_14_gram400_run24 : Option (Grid 11) := box17503_14_gram400_run24Rows.map Grid.ofRows
private theorem box17503_14_gram400_run24_eq : (box17503_14_gram400_run16.bind (run row17503Orientation.signs 4 0x8051512021a99276)) = box17503_14_gram400_run24 := by decide +kernel

private theorem box17503_14_gram400_run : box17503_14_gram399_left.bind (run row17503Orientation.signs 28 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8a9849184904384a140a14381a0818031) = box17503_14_gram400_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8a9849184904384a140a14381a0818031 box17503_14_gram400_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8 box17503_14_gram400_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8051512021a99276a28597a1725182a021a0a980908475a1 box17503_14_gram400_run16_eq (box17503_14_gram400_run24_eq)))

def box17503_14_gram400 : Tree 11 := .close 28 0x8051512021a99276a28597a1725182a021a0a980908475a1a25151a890a190412150512051a850a8a9849184904384a140a14381a0818031
private theorem box17503_14_gram400_checked : box17503_14_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram399_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram400_run (by decide +kernel)

private def box17503_14_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram399_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a04190414031512050a8918484a140a14381a08184318031))).map Grid.toRows)
private def box17503_14_gram401_run0 : Option (Grid 11) := box17503_14_gram401_run0Rows.map Grid.ofRows
private theorem box17503_14_gram401_run0_eq : (box17503_14_gram399_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a04190414031512050a8918484a140a14381a08184318031)) = box17503_14_gram401_run0 := by decide +kernel

private def box17503_14_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram401_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a041904140315120))).map Grid.toRows)
private def box17503_14_gram401_run8 : Option (Grid 11) := box17503_14_gram401_run8Rows.map Grid.ofRows
private theorem box17503_14_gram401_run8_eq : (box17503_14_gram401_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a041904140315120)) = box17503_14_gram401_run8 := by decide +kernel

private def box17503_14_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram401_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031))).map Grid.toRows)
private def box17503_14_gram401_run16 : Option (Grid 11) := box17503_14_gram401_run16Rows.map Grid.ofRows
private theorem box17503_14_gram401_run16_eq : (box17503_14_gram401_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031)) = box17503_14_gram401_run16 := by decide +kernel

private def box17503_14_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram401_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251))).map Grid.toRows)
private def box17503_14_gram401_run24 : Option (Grid 11) := box17503_14_gram401_run24Rows.map Grid.ofRows
private theorem box17503_14_gram401_run24_eq : (box17503_14_gram401_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251)) = box17503_14_gram401_run24 := by decide +kernel

private theorem box17503_14_gram401_run : box17503_14_gram399_right.bind (run row17503Orientation.signs 32 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a04190414031512050a8918484a140a14381a08184318031) = box17503_14_gram401_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a04190414031512050a8918484a140a14381a08184318031 box17503_14_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a041904140315120 box17503_14_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031 box17503_14_gram401_run16_eq (box17503_14_gram401_run24_eq)))

def box17503_14_gram401 : Tree 11 := .close 32 0xa25121a05120a21021a9927697a1a251725121a0a980908475a1a251a0414031215051a850a84381a04190414031512050a8918484a140a14381a08184318031
private theorem box17503_14_gram401_checked : box17503_14_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram399_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram401_run (by decide +kernel)

def box17503_14_gram399 : Tree 11 := .split 1 0x84a1 1 8 (188687280159868) box17503_14_gram400 box17503_14_gram401
private theorem box17503_14_gram399_checked : box17503_14_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram398_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram399_run box17503_14_gram399_left_eq box17503_14_gram399_right_eq box17503_14_gram400_checked box17503_14_gram401_checked

private def box17503_14_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram398_right.bind (run row17503Orientation.signs 4 0x518353a884a1a381))).map Grid.toRows)
private def box17503_14_gram402_run0 : Option (Grid 11) := box17503_14_gram402_run0Rows.map Grid.ofRows
private theorem box17503_14_gram402_run0_eq : (box17503_14_gram398_right.bind (run row17503Orientation.signs 4 0x518353a884a1a381)) = box17503_14_gram402_run0 := by decide +kernel

private theorem box17503_14_gram402_run : box17503_14_gram398_right.bind (run row17503Orientation.signs 4 0x518353a884a1a381) = box17503_14_gram402_run0 :=
  box17503_14_gram402_run0_eq

private def box17503_14_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram402_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram402_left : Option (Grid 11) := box17503_14_gram402_leftRows.map Grid.ofRows
private theorem box17503_14_gram402_left_eq : splitChild? row17503Orientation.signs box17503_14_gram402_run0 0 0 1 8 (188687280159868) false = box17503_14_gram402_left := by decide +kernel

private def box17503_14_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram402_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram402_right : Option (Grid 11) := box17503_14_gram402_rightRows.map Grid.ofRows
private theorem box17503_14_gram402_right_eq : splitChild? row17503Orientation.signs box17503_14_gram402_run0 0 0 1 8 (188687280159868) true = box17503_14_gram402_right := by decide +kernel

private def box17503_14_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram402_left.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram403_run0 : Option (Grid 11) := box17503_14_gram403_run0Rows.map Grid.ofRows
private theorem box17503_14_gram403_run0_eq : (box17503_14_gram402_left.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981a251215051a850a8918484a1a0818031)) = box17503_14_gram403_run0 := by decide +kernel

private def box17503_14_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram403_run0.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981))).map Grid.toRows)
private def box17503_14_gram403_run8 : Option (Grid 11) := box17503_14_gram403_run8Rows.map Grid.ofRows
private theorem box17503_14_gram403_run8_eq : (box17503_14_gram403_run0.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981)) = box17503_14_gram403_run8 := by decide +kernel

private def box17503_14_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram403_run8.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a192a1))).map Grid.toRows)
private def box17503_14_gram403_run16 : Option (Grid 11) := box17503_14_gram403_run16Rows.map Grid.ofRows
private theorem box17503_14_gram403_run16_eq : (box17503_14_gram403_run8.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a192a1)) = box17503_14_gram403_run16 := by decide +kernel

private def box17503_14_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram403_run16.bind (run row17503Orientation.signs 1 0x5421))).map Grid.toRows)
private def box17503_14_gram403_run24 : Option (Grid 11) := box17503_14_gram403_run24Rows.map Grid.ofRows
private theorem box17503_14_gram403_run24_eq : (box17503_14_gram403_run16.bind (run row17503Orientation.signs 1 0x5421)) = box17503_14_gram403_run24 := by decide +kernel

private theorem box17503_14_gram403_run : box17503_14_gram402_left.bind (run row17503Orientation.signs 25 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981a251215051a850a8918484a1a0818031) = box17503_14_gram403_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981a251215051a850a8918484a1a0818031 box17503_14_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981 box17503_14_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x542121a0512021a942989276a28597a192a1 box17503_14_gram403_run16_eq (box17503_14_gram403_run24_eq)))

def box17503_14_gram403 : Tree 11 := .close 25 0x542121a0512021a942989276a28597a192a1a2517251425182a021a075a154a1a981a251215051a850a8918484a1a0818031
private theorem box17503_14_gram403_checked : box17503_14_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram403_run (by decide +kernel)

private def box17503_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram402_right.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a850a89184904384a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram404_run0 : Option (Grid 11) := box17503_14_gram404_run0Rows.map Grid.ofRows
private theorem box17503_14_gram404_run0_eq : (box17503_14_gram402_right.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a850a89184904384a140a14381a0818031)) = box17503_14_gram404_run0 := by decide +kernel

private def box17503_14_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram404_run0.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a8))).map Grid.toRows)
private def box17503_14_gram404_run8 : Option (Grid 11) := box17503_14_gram404_run8Rows.map Grid.ofRows
private theorem box17503_14_gram404_run8_eq : (box17503_14_gram404_run0.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a8)) = box17503_14_gram404_run8 := by decide +kernel

private def box17503_14_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram404_run8.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a98093849084))).map Grid.toRows)
private def box17503_14_gram404_run16 : Option (Grid 11) := box17503_14_gram404_run16Rows.map Grid.ofRows
private theorem box17503_14_gram404_run16_eq : (box17503_14_gram404_run8.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a98093849084)) = box17503_14_gram404_run16 := by decide +kernel

private def box17503_14_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram404_run16.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1))).map Grid.toRows)
private def box17503_14_gram404_run24 : Option (Grid 11) := box17503_14_gram404_run24Rows.map Grid.ofRows
private theorem box17503_14_gram404_run24_eq : (box17503_14_gram404_run16.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1)) = box17503_14_gram404_run24 := by decide +kernel

private def box17503_14_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram404_run24.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a25142515021))).map Grid.toRows)
private def box17503_14_gram404_run32 : Option (Grid 11) := box17503_14_gram404_run32Rows.map Grid.ofRows
private theorem box17503_14_gram404_run32_eq : (box17503_14_gram404_run24.bind (run row17503Orientation.signs 8 0x90848493409390a24392a0929052a942934292a142a1a25142515021)) = box17503_14_gram404_run32 := by decide +kernel

private def box17503_14_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram404_run32.bind (run row17503Orientation.signs 6 0x90848493409390a24392a092))).map Grid.toRows)
private def box17503_14_gram404_run40 : Option (Grid 11) := box17503_14_gram404_run40Rows.map Grid.ofRows
private theorem box17503_14_gram404_run40_eq : (box17503_14_gram404_run32.bind (run row17503Orientation.signs 6 0x90848493409390a24392a092)) = box17503_14_gram404_run40 := by decide +kernel

private theorem box17503_14_gram404_run : box17503_14_gram402_right.bind (run row17503Orientation.signs 46 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a850a89184904384a140a14381a0818031) = box17503_14_gram404_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a850a89184904384a140a14381a0818031 box17503_14_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a8 box17503_14_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a98093849084 box17503_14_gram404_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1 box17503_14_gram404_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x90848493409390a24392a0929052a942934292a142a1a25142515021 box17503_14_gram404_run32_eq (box17503_14_gram404_run40_eq)))))

def box17503_14_gram404 : Tree 11 := .close 46 0x90848493409390a24392a0929052a942934292a142a1a2514251502121a03210429892769084954397a192a1a2517251403182a021a0a9809384908475a154a14381a25190414031215051a850a89184904384a140a14381a0818031
private theorem box17503_14_gram404_checked : box17503_14_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram404_run (by decide +kernel)

def box17503_14_gram402 : Tree 11 := .split 4 0x518353a884a1a381 1 8 (188687280159868) box17503_14_gram403 box17503_14_gram404
private theorem box17503_14_gram402_checked : box17503_14_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram398_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram402_run box17503_14_gram402_left_eq box17503_14_gram402_right_eq box17503_14_gram403_checked box17503_14_gram404_checked

def box17503_14_gram398 : Tree 11 := .split 4 0xa04140314381a371 8 10 (-114367572421611) box17503_14_gram399 box17503_14_gram402
private theorem box17503_14_gram398_checked : box17503_14_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram397_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram398_run box17503_14_gram398_left_eq box17503_14_gram398_right_eq box17503_14_gram399_checked box17503_14_gram402_checked

private def box17503_14_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram397_right.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_14_gram405_run0 : Option (Grid 11) := box17503_14_gram405_run0Rows.map Grid.ofRows
private theorem box17503_14_gram405_run0_eq : (box17503_14_gram397_right.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_14_gram405_run0 := by decide +kernel

private theorem box17503_14_gram405_run : box17503_14_gram397_right.bind (run row17503Orientation.signs 2 0x40314381) = box17503_14_gram405_run0 :=
  box17503_14_gram405_run0_eq

private def box17503_14_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram405_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram405_left : Option (Grid 11) := box17503_14_gram405_leftRows.map Grid.ofRows
private theorem box17503_14_gram405_left_eq : splitChild? row17503Orientation.signs box17503_14_gram405_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram405_left := by decide +kernel

private def box17503_14_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram405_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram405_right : Option (Grid 11) := box17503_14_gram405_rightRows.map Grid.ofRows
private theorem box17503_14_gram405_right_eq : splitChild? row17503Orientation.signs box17503_14_gram405_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram405_right := by decide +kernel

private def box17503_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram405_left.bind (run row17503Orientation.signs 7 0xa041a941904191a8a28540a1a081))).map Grid.toRows)
private def box17503_14_gram406_run0 : Option (Grid 11) := box17503_14_gram406_run0Rows.map Grid.ofRows
private theorem box17503_14_gram406_run0_eq : (box17503_14_gram405_left.bind (run row17503Orientation.signs 7 0xa041a941904191a8a28540a1a081)) = box17503_14_gram406_run0 := by decide +kernel

private theorem box17503_14_gram406_run : box17503_14_gram405_left.bind (run row17503Orientation.signs 7 0xa041a941904191a8a28540a1a081) = box17503_14_gram406_run0 :=
  box17503_14_gram406_run0_eq

private def box17503_14_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram406_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram406_left : Option (Grid 11) := box17503_14_gram406_leftRows.map Grid.ofRows
private theorem box17503_14_gram406_left_eq : splitChild? row17503Orientation.signs box17503_14_gram406_run0 0 0 1 8 (188687280159868) false = box17503_14_gram406_left := by decide +kernel

private def box17503_14_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram406_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram406_right : Option (Grid 11) := box17503_14_gram406_rightRows.map Grid.ofRows
private theorem box17503_14_gram406_right_eq : splitChild? row17503Orientation.signs box17503_14_gram406_run0 0 0 1 8 (188687280159868) true = box17503_14_gram406_right := by decide +kernel

private def box17503_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram406_left.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381512050a884a190a170a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram407_run0 : Option (Grid 11) := box17503_14_gram407_run0Rows.map Grid.ofRows
private theorem box17503_14_gram407_run0_eq : (box17503_14_gram406_left.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381512050a884a190a170a140a1a0818031)) = box17503_14_gram407_run0 := by decide +kernel

private def box17503_14_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram407_run0.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381))).map Grid.toRows)
private def box17503_14_gram407_run8 : Option (Grid 11) := box17503_14_gram407_run8Rows.map Grid.ofRows
private theorem box17503_14_gram407_run8_eq : (box17503_14_gram407_run0.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381)) = box17503_14_gram407_run8 := by decide +kernel

private def box17503_14_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram407_run8.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a2517251))).map Grid.toRows)
private def box17503_14_gram407_run16 : Option (Grid 11) := box17503_14_gram407_run16Rows.map Grid.ofRows
private theorem box17503_14_gram407_run16_eq : (box17503_14_gram407_run8.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a2517251)) = box17503_14_gram407_run16 := by decide +kernel

private def box17503_14_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram407_run16.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1))).map Grid.toRows)
private def box17503_14_gram407_run24 : Option (Grid 11) := box17503_14_gram407_run24Rows.map Grid.ofRows
private theorem box17503_14_gram407_run24_eq : (box17503_14_gram407_run16.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1)) = box17503_14_gram407_run24 := by decide +kernel

private def box17503_14_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram407_run24.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251))).map Grid.toRows)
private def box17503_14_gram407_run32 : Option (Grid 11) := box17503_14_gram407_run32Rows.map Grid.ofRows
private theorem box17503_14_gram407_run32_eq : (box17503_14_gram407_run24.bind (run row17503Orientation.signs 8 0x907390a27092976297a192a19381a2517251)) = box17503_14_gram407_run32 := by decide +kernel

private def box17503_14_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram407_run32.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_14_gram407_run40 : Option (Grid 11) := box17503_14_gram407_run40Rows.map Grid.ofRows
private theorem box17503_14_gram407_run40_eq : (box17503_14_gram407_run32.bind (run row17503Orientation.signs 1 0x9073)) = box17503_14_gram407_run40 := by decide +kernel

private theorem box17503_14_gram407_run : box17503_14_gram406_left.bind (run row17503Orientation.signs 41 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381512050a884a190a170a140a1a0818031) = box17503_14_gram407_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381512050a884a190a170a140a1a0818031 box17503_14_gram407_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381 box17503_14_gram407_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a2517251 box17503_14_gram407_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1 box17503_14_gram407_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x907390a27092976297a192a19381a2517251 box17503_14_gram407_run32_eq (box17503_14_gram407_run40_eq)))))

def box17503_14_gram407 : Tree 11 := .close 41 0x907390a27092976297a192a19381a2517251a94121a0a9207296927691a2905292a1a2517251502121a0927697a1a251725121a0a980908475a1a251403151a84381512050a884a190a170a140a1a0818031
private theorem box17503_14_gram407_checked : box17503_14_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram406_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram407_run (by decide +kernel)

private def box17503_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram406_right.bind (run row17503Orientation.signs 8 0x512050a8a04140319384438153a891a851a884a1a381a0818431))).map Grid.toRows)
private def box17503_14_gram408_run0 : Option (Grid 11) := box17503_14_gram408_run0Rows.map Grid.ofRows
private theorem box17503_14_gram408_run0_eq : (box17503_14_gram406_right.bind (run row17503Orientation.signs 8 0x512050a8a04140319384438153a891a851a884a1a381a0818431)) = box17503_14_gram408_run0 := by decide +kernel

private def box17503_14_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram408_run0.bind (run row17503Orientation.signs 5 0x512050a8a04140319384))).map Grid.toRows)
private def box17503_14_gram408_run8 : Option (Grid 11) := box17503_14_gram408_run8Rows.map Grid.ofRows
private theorem box17503_14_gram408_run8_eq : (box17503_14_gram408_run0.bind (run row17503Orientation.signs 5 0x512050a8a04140319384)) = box17503_14_gram408_run8 := by decide +kernel

private theorem box17503_14_gram408_run : box17503_14_gram406_right.bind (run row17503Orientation.signs 13 0x512050a8a04140319384438153a891a851a884a1a381a0818431) = box17503_14_gram408_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x512050a8a04140319384438153a891a851a884a1a381a0818431 box17503_14_gram408_run0_eq (box17503_14_gram408_run8_eq)

private def box17503_14_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram408_run8 0 0 1 10 (71218503672275) false).map Grid.toRows)
private def box17503_14_gram408_left : Option (Grid 11) := box17503_14_gram408_leftRows.map Grid.ofRows
private theorem box17503_14_gram408_left_eq : splitChild? row17503Orientation.signs box17503_14_gram408_run8 0 0 1 10 (71218503672275) false = box17503_14_gram408_left := by decide +kernel

private def box17503_14_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram408_run8 0 0 1 10 (71218503672275) true).map Grid.toRows)
private def box17503_14_gram408_right : Option (Grid 11) := box17503_14_gram408_rightRows.map Grid.ofRows
private theorem box17503_14_gram408_right_eq : splitChild? row17503Orientation.signs box17503_14_gram408_run8 0 0 1 10 (71218503672275) true = box17503_14_gram408_right := by decide +kernel

private def box17503_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram408_left.bind (run row17503Orientation.signs 8 0x21a77296927692a1a251725121a0a25121a051a897a175a1a941a041))).map Grid.toRows)
private def box17503_14_gram409_run0 : Option (Grid 11) := box17503_14_gram409_run0Rows.map Grid.ofRows
private theorem box17503_14_gram409_run0_eq : (box17503_14_gram408_left.bind (run row17503Orientation.signs 8 0x21a77296927692a1a251725121a0a25121a051a897a175a1a941a041)) = box17503_14_gram409_run0 := by decide +kernel

private def box17503_14_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram409_run0.bind (run row17503Orientation.signs 6 0x21a77296927692a1a2517251))).map Grid.toRows)
private def box17503_14_gram409_run8 : Option (Grid 11) := box17503_14_gram409_run8Rows.map Grid.ofRows
private theorem box17503_14_gram409_run8_eq : (box17503_14_gram409_run0.bind (run row17503Orientation.signs 6 0x21a77296927692a1a2517251)) = box17503_14_gram409_run8 := by decide +kernel

private theorem box17503_14_gram409_run : box17503_14_gram408_left.bind (run row17503Orientation.signs 14 0x21a77296927692a1a251725121a0a25121a051a897a175a1a941a041) = box17503_14_gram409_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296927692a1a251725121a0a25121a051a897a175a1a941a041 box17503_14_gram409_run0_eq (box17503_14_gram409_run8_eq)

def box17503_14_gram409 : Tree 11 := .close 14 0x21a77296927692a1a251725121a0a25121a051a897a175a1a941a041
private theorem box17503_14_gram409_checked : box17503_14_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram408_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram409_run (by decide +kernel)

private def box17503_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram408_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25121a051a851989184954397a184a154a1a081a941))).map Grid.toRows)
private def box17503_14_gram410_run0 : Option (Grid 11) := box17503_14_gram410_run0Rows.map Grid.ofRows
private theorem box17503_14_gram410_run0_eq : (box17503_14_gram408_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25121a051a851989184954397a184a154a1a081a941)) = box17503_14_gram410_run0 := by decide +kernel

private def box17503_14_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram410_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25121a051a8))).map Grid.toRows)
private def box17503_14_gram410_run8 : Option (Grid 11) := box17503_14_gram410_run8Rows.map Grid.ofRows
private theorem box17503_14_gram410_run8_eq : (box17503_14_gram410_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25121a051a8)) = box17503_14_gram410_run8 := by decide +kernel

private def box17503_14_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram410_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_14_gram410_run16 : Option (Grid 11) := box17503_14_gram410_run16Rows.map Grid.ofRows
private theorem box17503_14_gram410_run16_eq : (box17503_14_gram410_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_14_gram410_run16 := by decide +kernel

private theorem box17503_14_gram410_run : box17503_14_gram408_right.bind (run row17503Orientation.signs 18 0xa21021a99276a251725121a075a1a25121a051a851989184954397a184a154a1a081a941) = box17503_14_gram410_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a251725121a075a1a25121a051a851989184954397a184a154a1a081a941 box17503_14_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a251725121a075a1a25121a051a8 box17503_14_gram410_run8_eq (box17503_14_gram410_run16_eq))

def box17503_14_gram410 : Tree 11 := .close 18 0xa21021a99276a251725121a075a1a25121a051a851989184954397a184a154a1a081a941
private theorem box17503_14_gram410_checked : box17503_14_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram408_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram410_run (by decide +kernel)

def box17503_14_gram408 : Tree 11 := .split 13 0x512050a8a04140319384438153a891a851a884a1a381a0818431 1 10 (71218503672275) box17503_14_gram409 box17503_14_gram410
private theorem box17503_14_gram408_checked : box17503_14_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram406_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram408_run box17503_14_gram408_left_eq box17503_14_gram408_right_eq box17503_14_gram409_checked box17503_14_gram410_checked

def box17503_14_gram406 : Tree 11 := .split 7 0xa041a941904191a8a28540a1a081 1 8 (188687280159868) box17503_14_gram407 box17503_14_gram408
private theorem box17503_14_gram406_checked : box17503_14_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram405_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram406_run box17503_14_gram406_left_eq box17503_14_gram406_right_eq box17503_14_gram407_checked box17503_14_gram408_checked

private def box17503_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram405_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram411_run0 : Option (Grid 11) := box17503_14_gram411_run0Rows.map Grid.ofRows
private theorem box17503_14_gram411_run0_eq : (box17503_14_gram405_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram411_run0 := by decide +kernel

private theorem box17503_14_gram411_run : box17503_14_gram405_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram411_run0 :=
  box17503_14_gram411_run0_eq

private def box17503_14_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram411_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram411_left : Option (Grid 11) := box17503_14_gram411_leftRows.map Grid.ofRows
private theorem box17503_14_gram411_left_eq : splitChild? row17503Orientation.signs box17503_14_gram411_run0 0 0 1 8 (188687280159868) false = box17503_14_gram411_left := by decide +kernel

private def box17503_14_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram411_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram411_right : Option (Grid 11) := box17503_14_gram411_rightRows.map Grid.ofRows
private theorem box17503_14_gram411_right_eq : splitChild? row17503Orientation.signs box17503_14_gram411_run0 0 0 1 8 (188687280159868) true = box17503_14_gram411_right := by decide +kernel

private def box17503_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram411_left.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150512051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram412_run0 : Option (Grid 11) := box17503_14_gram412_run0Rows.map Grid.ofRows
private theorem box17503_14_gram412_run0_eq : (box17503_14_gram411_left.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150512051a850a8918484a140a1a0818031)) = box17503_14_gram412_run0 := by decide +kernel

private def box17503_14_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram412_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150))).map Grid.toRows)
private def box17503_14_gram412_run8 : Option (Grid 11) := box17503_14_gram412_run8Rows.map Grid.ofRows
private theorem box17503_14_gram412_run8_eq : (box17503_14_gram412_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150)) = box17503_14_gram412_run8 := by decide +kernel

private def box17503_14_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram412_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a8))).map Grid.toRows)
private def box17503_14_gram412_run16 : Option (Grid 11) := box17503_14_gram412_run16Rows.map Grid.ofRows
private theorem box17503_14_gram412_run16_eq : (box17503_14_gram412_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a8)) = box17503_14_gram412_run16 := by decide +kernel

private def box17503_14_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram412_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a2517251))).map Grid.toRows)
private def box17503_14_gram412_run24 : Option (Grid 11) := box17503_14_gram412_run24Rows.map Grid.ofRows
private theorem box17503_14_gram412_run24_eq : (box17503_14_gram412_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a021a942989276a28592a1a2517251)) = box17503_14_gram412_run24 := by decide +kernel

private def box17503_14_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram412_run24.bind (run row17503Orientation.signs 6 0xa0929052a94292a142a1a251))).map Grid.toRows)
private def box17503_14_gram412_run32 : Option (Grid 11) := box17503_14_gram412_run32Rows.map Grid.ofRows
private theorem box17503_14_gram412_run32_eq : (box17503_14_gram412_run24.bind (run row17503Orientation.signs 6 0xa0929052a94292a142a1a251)) = box17503_14_gram412_run32 := by decide +kernel

private theorem box17503_14_gram412_run : box17503_14_gram411_left.bind (run row17503Orientation.signs 38 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150512051a850a8918484a140a1a0818031) = box17503_14_gram412_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150512051a850a8918484a140a1a0818031 box17503_14_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150 box17503_14_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a8 box17503_14_gram412_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa0929052a94292a142a1a25121a021a942989276a28592a1a2517251 box17503_14_gram412_run24_eq (box17503_14_gram412_run32_eq))))

def box17503_14_gram412 : Tree 11 := .close 38 0xa0929052a94292a142a1a25121a021a942989276a28592a1a251725182a042a021a097a175a1a251a98051a89084904390a143814081a94190412150512051a850a8918484a140a1a0818031
private theorem box17503_14_gram412_checked : box17503_14_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram411_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram412_run (by decide +kernel)

private def box17503_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram411_right.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a94190412150512091a851a850a8a08184318031))).map Grid.toRows)
private def box17503_14_gram413_run0 : Option (Grid 11) := box17503_14_gram413_run0Rows.map Grid.ofRows
private theorem box17503_14_gram413_run0_eq : (box17503_14_gram411_right.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a94190412150512091a851a850a8a08184318031)) = box17503_14_gram413_run0 := by decide +kernel

private def box17503_14_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram413_run0.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a9419041))).map Grid.toRows)
private def box17503_14_gram413_run8 : Option (Grid 11) := box17503_14_gram413_run8Rows.map Grid.ofRows
private theorem box17503_14_gram413_run8_eq : (box17503_14_gram413_run0.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a9419041)) = box17503_14_gram413_run8 := by decide +kernel

private def box17503_14_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram413_run8.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram413_run16 : Option (Grid 11) := box17503_14_gram413_run16Rows.map Grid.ofRows
private theorem box17503_14_gram413_run16_eq : (box17503_14_gram413_run8.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a0)) = box17503_14_gram413_run16 := by decide +kernel

private def box17503_14_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram413_run16.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a2517251))).map Grid.toRows)
private def box17503_14_gram413_run24 : Option (Grid 11) := box17503_14_gram413_run24Rows.map Grid.ofRows
private theorem box17503_14_gram413_run24_eq : (box17503_14_gram413_run16.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a941927691a2a2517251)) = box17503_14_gram413_run24 := by decide +kernel

private def box17503_14_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram413_run24.bind (run row17503Orientation.signs 6 0x421021a94098927690a29052))).map Grid.toRows)
private def box17503_14_gram413_run32 : Option (Grid 11) := box17503_14_gram413_run32Rows.map Grid.ofRows
private theorem box17503_14_gram413_run32_eq : (box17503_14_gram413_run24.bind (run row17503Orientation.signs 6 0x421021a94098927690a29052)) = box17503_14_gram413_run32 := by decide +kernel

private theorem box17503_14_gram413_run : box17503_14_gram411_right.bind (run row17503Orientation.signs 38 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a94190412150512091a851a850a8a08184318031) = box17503_14_gram413_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a94190412150512091a851a850a8a08184318031 box17503_14_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a9419041 box17503_14_gram413_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a0 box17503_14_gram413_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x421021a94098927690a2905297a192a142a1a941927691a2a2517251 box17503_14_gram413_run24_eq (box17503_14_gram413_run32_eq))))

def box17503_14_gram413 : Tree 11 := .close 38 0x421021a94098927690a2905297a192a142a1a941927691a2a251725121a09276a2517251425121a0a25121a075a154a1a25151a897a190a1a94190412150512091a851a850a8a08184318031
private theorem box17503_14_gram413_checked : box17503_14_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram411_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram413_run (by decide +kernel)

def box17503_14_gram411 : Tree 11 := .split 1 0xa041 1 8 (188687280159868) box17503_14_gram412 box17503_14_gram413
private theorem box17503_14_gram411_checked : box17503_14_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram405_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram411_run box17503_14_gram411_left_eq box17503_14_gram411_right_eq box17503_14_gram412_checked box17503_14_gram413_checked

def box17503_14_gram405 : Tree 11 := .split 2 0x40314381 8 10 (-114367572421611) box17503_14_gram406 box17503_14_gram411
private theorem box17503_14_gram405_checked : box17503_14_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram397_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram405_run box17503_14_gram405_left_eq box17503_14_gram405_right_eq box17503_14_gram406_checked box17503_14_gram411_checked

def box17503_14_gram397 : Tree 11 := .split 1 0x8431 1 10 (65054350993799) box17503_14_gram398 box17503_14_gram405
private theorem box17503_14_gram397_checked : box17503_14_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram387_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram397_run box17503_14_gram397_left_eq box17503_14_gram397_right_eq box17503_14_gram398_checked box17503_14_gram405_checked

def box17503_14_gram387 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram388 box17503_14_gram397
theorem box17503_14_gram387_checked : box17503_14_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram353_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram387_run box17503_14_gram387_left_eq box17503_14_gram387_right_eq box17503_14_gram388_checked box17503_14_gram397_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
