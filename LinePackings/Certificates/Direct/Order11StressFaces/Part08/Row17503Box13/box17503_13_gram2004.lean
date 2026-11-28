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
private def box17503_13_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1988_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_13_gram2004_run0 : Option (Grid 11) := box17503_13_gram2004_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2004_run0_eq : (box17503_13_gram1988_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_13_gram2004_run0 := by decide +kernel

private theorem box17503_13_gram2004_run : box17503_13_gram1988_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_13_gram2004_run0 :=
  box17503_13_gram2004_run0_eq

private def box17503_13_gram2004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2004_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2004_left : Option (Grid 11) := box17503_13_gram2004_leftRows.map Grid.ofRows
private theorem box17503_13_gram2004_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2004_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2004_left := by decide +kernel

private def box17503_13_gram2004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2004_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2004_right : Option (Grid 11) := box17503_13_gram2004_rightRows.map Grid.ofRows
private theorem box17503_13_gram2004_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2004_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2004_right := by decide +kernel

private def box17503_13_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2004_left.bind (run row17503Orientation.signs 4 0x938191a451a4a031))).map Grid.toRows)
private def box17503_13_gram2005_run0 : Option (Grid 11) := box17503_13_gram2005_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2005_run0_eq : (box17503_13_gram2004_left.bind (run row17503Orientation.signs 4 0x938191a451a4a031)) = box17503_13_gram2005_run0 := by decide +kernel

private theorem box17503_13_gram2005_run : box17503_13_gram2004_left.bind (run row17503Orientation.signs 4 0x938191a451a4a031) = box17503_13_gram2005_run0 :=
  box17503_13_gram2005_run0_eq

private def box17503_13_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2005_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram2005_left : Option (Grid 11) := box17503_13_gram2005_leftRows.map Grid.ofRows
private theorem box17503_13_gram2005_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2005_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram2005_left := by decide +kernel

private def box17503_13_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2005_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram2005_right : Option (Grid 11) := box17503_13_gram2005_rightRows.map Grid.ofRows
private theorem box17503_13_gram2005_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2005_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram2005_right := by decide +kernel

private def box17503_13_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2005_left.bind (run row17503Orientation.signs 6 0x9031503153a891a851a8a381))).map Grid.toRows)
private def box17503_13_gram2006_run0 : Option (Grid 11) := box17503_13_gram2006_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2006_run0_eq : (box17503_13_gram2005_left.bind (run row17503Orientation.signs 6 0x9031503153a891a851a8a381)) = box17503_13_gram2006_run0 := by decide +kernel

private theorem box17503_13_gram2006_run : box17503_13_gram2005_left.bind (run row17503Orientation.signs 6 0x9031503153a891a851a8a381) = box17503_13_gram2006_run0 :=
  box17503_13_gram2006_run0_eq

private def box17503_13_gram2006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2006_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2006_left : Option (Grid 11) := box17503_13_gram2006_leftRows.map Grid.ofRows
private theorem box17503_13_gram2006_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2006_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2006_left := by decide +kernel

private def box17503_13_gram2006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2006_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2006_right : Option (Grid 11) := box17503_13_gram2006_rightRows.map Grid.ofRows
private theorem box17503_13_gram2006_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2006_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2006_right := by decide +kernel

private def box17503_13_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2006_left.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a251215051a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram2007_run0 : Option (Grid 11) := box17503_13_gram2007_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2007_run0_eq : (box17503_13_gram2006_left.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a251215051a850a891a484a1a981a381a0818031)) = box17503_13_gram2007_run0 := by decide +kernel

private def box17503_13_gram2007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2007_run0.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a2512150))).map Grid.toRows)
private def box17503_13_gram2007_run8 : Option (Grid 11) := box17503_13_gram2007_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2007_run8_eq : (box17503_13_gram2007_run0.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a2512150)) = box17503_13_gram2007_run8 := by decide +kernel

private def box17503_13_gram2007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2007_run8.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a943))).map Grid.toRows)
private def box17503_13_gram2007_run16 : Option (Grid 11) := box17503_13_gram2007_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2007_run16_eq : (box17503_13_gram2007_run8.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a943)) = box17503_13_gram2007_run16 := by decide +kernel

private def box17503_13_gram2007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2007_run16.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a49052))).map Grid.toRows)
private def box17503_13_gram2007_run24 : Option (Grid 11) := box17503_13_gram2007_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2007_run24_eq : (box17503_13_gram2007_run16.bind (run row17503Orientation.signs 8 0x321095a8a943905292a1938121a09180a28591a49052)) = box17503_13_gram2007_run24 := by decide +kernel

private def box17503_13_gram2007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2007_run24.bind (run row17503Orientation.signs 3 0x321095a8a943))).map Grid.toRows)
private def box17503_13_gram2007_run32 : Option (Grid 11) := box17503_13_gram2007_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2007_run32_eq : (box17503_13_gram2007_run24.bind (run row17503Orientation.signs 3 0x321095a8a943)) = box17503_13_gram2007_run32 := by decide +kernel

private theorem box17503_13_gram2007_run : box17503_13_gram2006_left.bind (run row17503Orientation.signs 35 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a251215051a850a891a484a1a981a381a0818031) = box17503_13_gram2007_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a251215051a850a891a484a1a981a381a0818031 box17503_13_gram2007_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a2512150 box17503_13_gram2007_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a943 box17503_13_gram2007_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321095a8a943905292a1938121a09180a28591a49052 box17503_13_gram2007_run24_eq (box17503_13_gram2007_run32_eq))))

private def box17503_13_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2007_run32 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2007_left : Option (Grid 11) := box17503_13_gram2007_leftRows.map Grid.ofRows
private theorem box17503_13_gram2007_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2007_run32 0 0 1 10 (156913523330730) false = box17503_13_gram2007_left := by decide +kernel

private def box17503_13_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2007_run32 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2007_right : Option (Grid 11) := box17503_13_gram2007_rightRows.map Grid.ofRows
private theorem box17503_13_gram2007_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2007_run32 0 0 1 10 (156913523330730) true = box17503_13_gram2007_right := by decide +kernel

private def box17503_13_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2007_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180905284a192a1a08121a0))).map Grid.toRows)
private def box17503_13_gram2008_run0 : Option (Grid 11) := box17503_13_gram2008_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2008_run0_eq : (box17503_13_gram2007_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180905284a192a1a08121a0)) = box17503_13_gram2008_run0 := by decide +kernel

private def box17503_13_gram2008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2008_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a14081))).map Grid.toRows)
private def box17503_13_gram2008_run8 : Option (Grid 11) := box17503_13_gram2008_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2008_run8_eq : (box17503_13_gram2008_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a14081)) = box17503_13_gram2008_run8 := by decide +kernel

private theorem box17503_13_gram2008_run : box17503_13_gram2007_left.bind (run row17503Orientation.signs 13 0x809490a2905292a14081a94121a09180905284a192a1a08121a0) = box17503_13_gram2008_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a14081a94121a09180905284a192a1a08121a0 box17503_13_gram2008_run0_eq (box17503_13_gram2008_run8_eq)

def box17503_13_gram2008 : Tree 11 := .close 13 0x809490a2905292a14081a94121a09180905284a192a1a08121a0
private theorem box17503_13_gram2008_checked : box17503_13_gram2008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2007_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2008_run (by decide +kernel)

private def box17503_13_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2007_right.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a943905287a184a192a140a1a3819381a0819180))).map Grid.toRows)
private def box17503_13_gram2009_run0 : Option (Grid 11) := box17503_13_gram2009_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2009_run0_eq : (box17503_13_gram2007_right.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a943905287a184a192a140a1a3819381a0819180)) = box17503_13_gram2009_run0 := by decide +kernel

private def box17503_13_gram2009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2009_run0.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a9439052))).map Grid.toRows)
private def box17503_13_gram2009_run8 : Option (Grid 11) := box17503_13_gram2009_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2009_run8_eq : (box17503_13_gram2009_run0.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a9439052)) = box17503_13_gram2009_run8 := by decide +kernel

private def box17503_13_gram2009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2009_run8.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a9))).map Grid.toRows)
private def box17503_13_gram2009_run16 : Option (Grid 11) := box17503_13_gram2009_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2009_run16_eq : (box17503_13_gram2009_run8.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a9)) = box17503_13_gram2009_run16 := by decide +kernel

private def box17503_13_gram2009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2009_run16.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a19781))).map Grid.toRows)
private def box17503_13_gram2009_run24 : Option (Grid 11) := box17503_13_gram2009_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2009_run24_eq : (box17503_13_gram2009_run16.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a19781)) = box17503_13_gram2009_run24 := by decide +kernel

private def box17503_13_gram2009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2009_run24.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a48694619460946084))).map Grid.toRows)
private def box17503_13_gram2009_run32 : Option (Grid 11) := box17503_13_gram2009_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2009_run32_eq : (box17503_13_gram2009_run24.bind (run row17503Orientation.signs 8 0x7291976172617251618061302130321032a9a28591a48694619460946084)) = box17503_13_gram2009_run32 := by decide +kernel

private def box17503_13_gram2009_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2009_run32.bind (run row17503Orientation.signs 7 0x7291976172617251618061302130))).map Grid.toRows)
private def box17503_13_gram2009_run40 : Option (Grid 11) := box17503_13_gram2009_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2009_run40_eq : (box17503_13_gram2009_run32.bind (run row17503Orientation.signs 7 0x7291976172617251618061302130)) = box17503_13_gram2009_run40 := by decide +kernel

private theorem box17503_13_gram2009_run : box17503_13_gram2007_right.bind (run row17503Orientation.signs 47 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a943905287a184a192a140a1a3819381a0819180) = box17503_13_gram2009_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a943905287a184a192a140a1a3819381a0819180 box17503_13_gram2009_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a9439052 box17503_13_gram2009_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a9 box17503_13_gram2009_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a19781 box17503_13_gram2009_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x7291976172617251618061302130321032a9a28591a48694619460946084 box17503_13_gram2009_run32_eq (box17503_13_gram2009_run40_eq)))))

def box17503_13_gram2009 : Tree 11 := .close 47 0x7291976172617251618061302130321032a9a28591a486946194609460847183a9439052605287a175a192a1978193814381a37182a064809180213032a975a851a850a886a791a47183a943905287a184a192a140a1a3819381a0819180
private theorem box17503_13_gram2009_checked : box17503_13_gram2009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2007_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2009_run (by decide +kernel)

def box17503_13_gram2007 : Tree 11 := .split 35 0x321095a8a943905292a1938121a09180a28591a4905292a182a021a095a8a28582a06380a9439543605254a1938143819081a251215051a850a891a484a1a981a381a0818031 1 10 (156913523330730) box17503_13_gram2008 box17503_13_gram2009
private theorem box17503_13_gram2007_checked : box17503_13_gram2007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2006_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2007_run box17503_13_gram2007_left_eq box17503_13_gram2007_right_eq box17503_13_gram2008_checked box17503_13_gram2009_checked

private def box17503_13_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2006_right.bind (run row17503Orientation.signs 8 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4718387a184a140a1a981a08190818031))).map Grid.toRows)
private def box17503_13_gram2010_run0 : Option (Grid 11) := box17503_13_gram2010_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2010_run0_eq : (box17503_13_gram2006_right.bind (run row17503Orientation.signs 8 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4718387a184a140a1a981a08190818031)) = box17503_13_gram2010_run0 := by decide +kernel

private def box17503_13_gram2010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2010_run0.bind (run row17503Orientation.signs 8 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4))).map Grid.toRows)
private def box17503_13_gram2010_run8 : Option (Grid 11) := box17503_13_gram2010_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2010_run8_eq : (box17503_13_gram2010_run0.bind (run row17503Orientation.signs 8 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4)) = box17503_13_gram2010_run8 := by decide +kernel

private def box17503_13_gram2010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2010_run8.bind (run row17503Orientation.signs 8 0x61946480867161948490648095a895a36052))).map Grid.toRows)
private def box17503_13_gram2010_run16 : Option (Grid 11) := box17503_13_gram2010_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2010_run16_eq : (box17503_13_gram2010_run8.bind (run row17503Orientation.signs 8 0x61946480867161948490648095a895a36052)) = box17503_13_gram2010_run16 := by decide +kernel

private def box17503_13_gram2010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2010_run16.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_13_gram2010_run24 : Option (Grid 11) := box17503_13_gram2010_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2010_run24_eq : (box17503_13_gram2010_run16.bind (run row17503Orientation.signs 1 0x6194)) = box17503_13_gram2010_run24 := by decide +kernel

private theorem box17503_13_gram2010_run : box17503_13_gram2006_right.bind (run row17503Orientation.signs 25 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4718387a184a140a1a981a08190818031) = box17503_13_gram2010_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4718387a184a140a1a981a08190818031 box17503_13_gram2010_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4 box17503_13_gram2010_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x61946480867161948490648095a895a36052 box17503_13_gram2010_run16_eq (box17503_13_gram2010_run24_eq)))

private def box17503_13_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2010_run24 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2010_left : Option (Grid 11) := box17503_13_gram2010_leftRows.map Grid.ofRows
private theorem box17503_13_gram2010_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2010_run24 0 0 1 10 (156913523330730) false = box17503_13_gram2010_left := by decide +kernel

private def box17503_13_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2010_run24 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2010_right : Option (Grid 11) := box17503_13_gram2010_rightRows.map Grid.ofRows
private theorem box17503_13_gram2010_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2010_run24 0 0 1 10 (156913523330730) true = box17503_13_gram2010_right := by decide +kernel

private def box17503_13_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2010_left.bind (run row17503Orientation.signs 8 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a891a4608484a154a140a1a0818671a941))).map Grid.toRows)
private def box17503_13_gram2011_run0 : Option (Grid 11) := box17503_13_gram2011_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2011_run0_eq : (box17503_13_gram2010_left.bind (run row17503Orientation.signs 8 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a891a4608484a154a140a1a0818671a941)) = box17503_13_gram2011_run0 := by decide +kernel

private def box17503_13_gram2011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2011_run0.bind (run row17503Orientation.signs 8 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a8))).map Grid.toRows)
private def box17503_13_gram2011_run8 : Option (Grid 11) := box17503_13_gram2011_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2011_run8_eq : (box17503_13_gram2011_run0.bind (run row17503Orientation.signs 8 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a8)) = box17503_13_gram2011_run8 := by decide +kernel

private def box17503_13_gram2011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2011_run8.bind (run row17503Orientation.signs 8 0x60525042657161304296619460949062605275a154a192a1))).map Grid.toRows)
private def box17503_13_gram2011_run16 : Option (Grid 11) := box17503_13_gram2011_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2011_run16_eq : (box17503_13_gram2011_run8.bind (run row17503Orientation.signs 8 0x60525042657161304296619460949062605275a154a192a1)) = box17503_13_gram2011_run16 := by decide +kernel

private def box17503_13_gram2011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2011_run16.bind (run row17503Orientation.signs 4 0x6052504265716130))).map Grid.toRows)
private def box17503_13_gram2011_run24 : Option (Grid 11) := box17503_13_gram2011_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2011_run24_eq : (box17503_13_gram2011_run16.bind (run row17503Orientation.signs 4 0x6052504265716130)) = box17503_13_gram2011_run24 := by decide +kernel

private theorem box17503_13_gram2011_run : box17503_13_gram2010_left.bind (run row17503Orientation.signs 28 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a891a4608484a154a140a1a0818671a941) = box17503_13_gram2011_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a891a4608484a154a140a1a0818671a941 box17503_13_gram2011_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a8 box17503_13_gram2011_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x60525042657161304296619460949062605275a154a192a1 box17503_13_gram2011_run16_eq (box17503_13_gram2011_run24_eq)))

def box17503_13_gram2011 : Tree 11 := .close 28 0x60525042657161304296619460949062605275a154a192a19081a2514251a9416480215051a850a891a4608484a154a140a1a0818671a941
private theorem box17503_13_gram2011_checked : box17503_13_gram2011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2010_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2011_run (by decide +kernel)

private def box17503_13_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2010_right.bind (run row17503Orientation.signs 8 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a484a154a140a1a381a0818671a941a031))).map Grid.toRows)
private def box17503_13_gram2012_run0 : Option (Grid 11) := box17503_13_gram2012_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2012_run0_eq : (box17503_13_gram2010_right.bind (run row17503Orientation.signs 8 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a484a154a140a1a381a0818671a941a031)) = box17503_13_gram2012_run0 := by decide +kernel

private def box17503_13_gram2012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2012_run0.bind (run row17503Orientation.signs 8 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a4))).map Grid.toRows)
private def box17503_13_gram2012_run8 : Option (Grid 11) := box17503_13_gram2012_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2012_run8_eq : (box17503_13_gram2012_run0.bind (run row17503Orientation.signs 8 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a4)) = box17503_13_gram2012_run8 := by decide +kernel

private def box17503_13_gram2012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2012_run8.bind (run row17503Orientation.signs 7 0xa0855042429654a392a14381a251))).map Grid.toRows)
private def box17503_13_gram2012_run16 : Option (Grid 11) := box17503_13_gram2012_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2012_run16_eq : (box17503_13_gram2012_run8.bind (run row17503Orientation.signs 7 0xa0855042429654a392a14381a251)) = box17503_13_gram2012_run16 := by decide +kernel

private theorem box17503_13_gram2012_run : box17503_13_gram2010_right.bind (run row17503Orientation.signs 23 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a484a154a140a1a381a0818671a941a031) = box17503_13_gram2012_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a484a154a140a1a381a0818671a941a031 box17503_13_gram2012_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a4 box17503_13_gram2012_run8_eq (box17503_13_gram2012_run16_eq))

def box17503_13_gram2012 : Tree 11 := .close 23 0xa0855042429654a392a14381a25142516480215053a851a850a8519891a484a154a140a1a381a0818671a941a031
private theorem box17503_13_gram2012_checked : box17503_13_gram2012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2010_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2012_run (by decide +kernel)

def box17503_13_gram2010 : Tree 11 := .split 25 0x61946480867161948490648095a895a3605293819081a941849091a850a886a791a4718387a184a140a1a981a08190818031 1 10 (156913523330730) box17503_13_gram2011 box17503_13_gram2012
private theorem box17503_13_gram2010_checked : box17503_13_gram2010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2006_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2010_run box17503_13_gram2010_left_eq box17503_13_gram2010_right_eq box17503_13_gram2011_checked box17503_13_gram2012_checked

def box17503_13_gram2006 : Tree 11 := .split 6 0x9031503153a891a851a8a381 1 8 (140125040652363) box17503_13_gram2007 box17503_13_gram2010
private theorem box17503_13_gram2006_checked : box17503_13_gram2006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2005_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2006_run box17503_13_gram2006_left_eq box17503_13_gram2006_right_eq box17503_13_gram2007_checked box17503_13_gram2010_checked

private def box17503_13_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2005_right.bind (run row17503Orientation.signs 5 0xa251903191a851a884a1))).map Grid.toRows)
private def box17503_13_gram2013_run0 : Option (Grid 11) := box17503_13_gram2013_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2013_run0_eq : (box17503_13_gram2005_right.bind (run row17503Orientation.signs 5 0xa251903191a851a884a1)) = box17503_13_gram2013_run0 := by decide +kernel

private theorem box17503_13_gram2013_run : box17503_13_gram2005_right.bind (run row17503Orientation.signs 5 0xa251903191a851a884a1) = box17503_13_gram2013_run0 :=
  box17503_13_gram2013_run0_eq

private def box17503_13_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2013_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2013_left : Option (Grid 11) := box17503_13_gram2013_leftRows.map Grid.ofRows
private theorem box17503_13_gram2013_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2013_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2013_left := by decide +kernel

private def box17503_13_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2013_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2013_right : Option (Grid 11) := box17503_13_gram2013_rightRows.map Grid.ofRows
private theorem box17503_13_gram2013_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2013_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2013_right := by decide +kernel

private def box17503_13_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2013_left.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2014_run0 : Option (Grid 11) := box17503_13_gram2014_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2014_run0_eq : (box17503_13_gram2013_left.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4a94384a1a981a38193814381a0818031)) = box17503_13_gram2014_run0 := by decide +kernel

private def box17503_13_gram2014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2014_run0.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4))).map Grid.toRows)
private def box17503_13_gram2014_run8 : Option (Grid 11) := box17503_13_gram2014_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2014_run8_eq : (box17503_13_gram2014_run0.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4)) = box17503_13_gram2014_run8 := by decide +kernel

private def box17503_13_gram2014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2014_run8.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a193814381))).map Grid.toRows)
private def box17503_13_gram2014_run16 : Option (Grid 11) := box17503_13_gram2014_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2014_run16_eq : (box17503_13_gram2014_run8.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a193814381)) = box17503_13_gram2014_run16 := by decide +kernel

private def box17503_13_gram2014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2014_run16.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a2859285))).map Grid.toRows)
private def box17503_13_gram2014_run24 : Option (Grid 11) := box17503_13_gram2014_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2014_run24_eq : (box17503_13_gram2014_run16.bind (run row17503Orientation.signs 8 0x908490a2a0924081a941849091809052a2859285)) = box17503_13_gram2014_run24 := by decide +kernel

private def box17503_13_gram2014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2014_run24.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_13_gram2014_run32 : Option (Grid 11) := box17503_13_gram2014_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2014_run32_eq : (box17503_13_gram2014_run24.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_13_gram2014_run32 := by decide +kernel

private theorem box17503_13_gram2014_run : box17503_13_gram2013_left.bind (run row17503Orientation.signs 34 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4a94384a1a981a38193814381a0818031) = box17503_13_gram2014_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4a94384a1a981a38193814381a0818031 box17503_13_gram2014_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4 box17503_13_gram2014_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a193814381 box17503_13_gram2014_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a2a0924081a941849091809052a2859285 box17503_13_gram2014_run24_eq (box17503_13_gram2014_run32_eq))))

def box17503_13_gram2014 : Tree 11 := .close 34 0x908490a2a0924081a941849091809052a285928582a095a8a285a943954354a1938143819081408182a053a851a890a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_13_gram2014_checked : box17503_13_gram2014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2013_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2014_run (by decide +kernel)

private def box17503_13_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2013_right.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a851a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram2015_run0 : Option (Grid 11) := box17503_13_gram2015_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run0_eq : (box17503_13_gram2013_right.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a851a850a884a190a1a981a381a0818031)) = box17503_13_gram2015_run0 := by decide +kernel

private def box17503_13_gram2015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run0.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a8))).map Grid.toRows)
private def box17503_13_gram2015_run8 : Option (Grid 11) := box17503_13_gram2015_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run8_eq : (box17503_13_gram2015_run0.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a8)) = box17503_13_gram2015_run8 := by decide +kernel

private def box17503_13_gram2015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run8.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543))).map Grid.toRows)
private def box17503_13_gram2015_run16 : Option (Grid 11) := box17503_13_gram2015_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run16_eq : (box17503_13_gram2015_run8.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543)) = box17503_13_gram2015_run16 := by decide +kernel

private def box17503_13_gram2015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run16.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285))).map Grid.toRows)
private def box17503_13_gram2015_run24 : Option (Grid 11) := box17503_13_gram2015_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run24_eq : (box17503_13_gram2015_run16.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285)) = box17503_13_gram2015_run24 := by decide +kernel

private def box17503_13_gram2015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run24.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180))).map Grid.toRows)
private def box17503_13_gram2015_run32 : Option (Grid 11) := box17503_13_gram2015_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run32_eq : (box17503_13_gram2015_run24.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180)) = box17503_13_gram2015_run32 := by decide +kernel

private def box17503_13_gram2015_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run32.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a9439381))).map Grid.toRows)
private def box17503_13_gram2015_run40 : Option (Grid 11) := box17503_13_gram2015_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run40_eq : (box17503_13_gram2015_run32.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a9439381)) = box17503_13_gram2015_run40 := by decide +kernel

private def box17503_13_gram2015_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run40.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a941))).map Grid.toRows)
private def box17503_13_gram2015_run48 : Option (Grid 11) := box17503_13_gram2015_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run48_eq : (box17503_13_gram2015_run40.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a941)) = box17503_13_gram2015_run48 := by decide +kernel

private def box17503_13_gram2015_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run48.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8))).map Grid.toRows)
private def box17503_13_gram2015_run56 : Option (Grid 11) := box17503_13_gram2015_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run56_eq : (box17503_13_gram2015_run48.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8)) = box17503_13_gram2015_run56 := by decide +kernel

private def box17503_13_gram2015_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run56.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a9419180))).map Grid.toRows)
private def box17503_13_gram2015_run64 : Option (Grid 11) := box17503_13_gram2015_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run64_eq : (box17503_13_gram2015_run56.bind (run row17503Orientation.signs 8 0x95a85198928591a49052a941918095a8928591a49052a9419180)) = box17503_13_gram2015_run64 := by decide +kernel

private def box17503_13_gram2015_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_run64.bind (run row17503Orientation.signs 5 0x95a85198928591a49052))).map Grid.toRows)
private def box17503_13_gram2015_run72 : Option (Grid 11) := box17503_13_gram2015_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2015_run72_eq : (box17503_13_gram2015_run64.bind (run row17503Orientation.signs 5 0x95a85198928591a49052)) = box17503_13_gram2015_run72 := by decide +kernel

private theorem box17503_13_gram2015_run : box17503_13_gram2013_right.bind (run row17503Orientation.signs 77 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a851a850a884a190a1a981a381a0818031) = box17503_13_gram2015_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a851a850a884a190a1a981a381a0818031 box17503_13_gram2015_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a8 box17503_13_gram2015_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543 box17503_13_gram2015_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285 box17503_13_gram2015_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180 box17503_13_gram2015_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a9439381 box17503_13_gram2015_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a941 box17503_13_gram2015_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8 box17503_13_gram2015_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x95a85198928591a49052a941918095a8928591a49052a9419180 box17503_13_gram2015_run64_eq (box17503_13_gram2015_run72_eq)))))))))

private def box17503_13_gram2015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2015_run72 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2015_left : Option (Grid 11) := box17503_13_gram2015_leftRows.map Grid.ofRows
private theorem box17503_13_gram2015_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2015_run72 0 0 1 10 (156913523330730) false = box17503_13_gram2015_left := by decide +kernel

private def box17503_13_gram2015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2015_run72 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2015_right : Option (Grid 11) := box17503_13_gram2015_rightRows.map Grid.ofRows
private theorem box17503_13_gram2015_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2015_run72 0 0 1 10 (156913523330730) true = box17503_13_gram2015_right := by decide +kernel

private def box17503_13_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_left.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4905284a154a140a1a381a081a9419180))).map Grid.toRows)
private def box17503_13_gram2016_run0 : Option (Grid 11) := box17503_13_gram2016_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2016_run0_eq : (box17503_13_gram2015_left.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4905284a154a140a1a381a081a9419180)) = box17503_13_gram2016_run0 := by decide +kernel

private def box17503_13_gram2016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2016_run0.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4))).map Grid.toRows)
private def box17503_13_gram2016_run8 : Option (Grid 11) := box17503_13_gram2016_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2016_run8_eq : (box17503_13_gram2016_run0.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4)) = box17503_13_gram2016_run8 := by decide +kernel

private def box17503_13_gram2016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2016_run8.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a941))).map Grid.toRows)
private def box17503_13_gram2016_run16 : Option (Grid 11) := box17503_13_gram2016_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2016_run16_eq : (box17503_13_gram2016_run8.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a941)) = box17503_13_gram2016_run16 := by decide +kernel

private def box17503_13_gram2016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2016_run16.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a842984098))).map Grid.toRows)
private def box17503_13_gram2016_run24 : Option (Grid 11) := box17503_13_gram2016_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2016_run24_eq : (box17503_13_gram2016_run16.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a842984098)) = box17503_13_gram2016_run24 := by decide +kernel

private def box17503_13_gram2016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2016_run24.bind (run row17503Orientation.signs 2 0x84212180))).map Grid.toRows)
private def box17503_13_gram2016_run32 : Option (Grid 11) := box17503_13_gram2016_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2016_run32_eq : (box17503_13_gram2016_run24.bind (run row17503Orientation.signs 2 0x84212180)) = box17503_13_gram2016_run32 := by decide +kernel

private theorem box17503_13_gram2016_run : box17503_13_gram2015_left.bind (run row17503Orientation.signs 34 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4905284a154a140a1a381a081a9419180) = box17503_13_gram2016_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4905284a154a140a1a381a081a9419180 box17503_13_gram2016_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4 box17503_13_gram2016_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a941 box17503_13_gram2016_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8421218082404230842082a932a993a842984098 box17503_13_gram2016_run24_eq (box17503_13_gram2016_run32_eq))))

def box17503_13_gram2016 : Tree 11 := .close 34 0x8421218082404230842082a932a993a8429840988295a2859285905292a143814251a94182a021a08490918095a851a8519891a4905284a154a140a1a381a081a9419180
private theorem box17503_13_gram2016_checked : box17503_13_gram2016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2015_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2016_run (by decide +kernel)

private def box17503_13_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2015_right.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a4905287a184a140a1a3819381a081a9419180))).map Grid.toRows)
private def box17503_13_gram2017_run0 : Option (Grid 11) := box17503_13_gram2017_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2017_run0_eq : (box17503_13_gram2015_right.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a4905287a184a140a1a3819381a081a9419180)) = box17503_13_gram2017_run0 := by decide +kernel

private def box17503_13_gram2017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2017_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a49052))).map Grid.toRows)
private def box17503_13_gram2017_run8 : Option (Grid 11) := box17503_13_gram2017_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2017_run8_eq : (box17503_13_gram2017_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a49052)) = box17503_13_gram2017_run8 := by decide +kernel

private def box17503_13_gram2017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2017_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180))).map Grid.toRows)
private def box17503_13_gram2017_run16 : Option (Grid 11) := box17503_13_gram2017_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2017_run16_eq : (box17503_13_gram2017_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180)) = box17503_13_gram2017_run16 := by decide +kernel

private def box17503_13_gram2017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2017_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a8))).map Grid.toRows)
private def box17503_13_gram2017_run24 : Option (Grid 11) := box17503_13_gram2017_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2017_run24_eq : (box17503_13_gram2017_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251a941a24191802180824032404230213032a993a853a8)) = box17503_13_gram2017_run24 := by decide +kernel

private def box17503_13_gram2017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2017_run24.bind (run row17503Orientation.signs 7 0x953292a19381a251a941a2419180))).map Grid.toRows)
private def box17503_13_gram2017_run32 : Option (Grid 11) := box17503_13_gram2017_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2017_run32_eq : (box17503_13_gram2017_run24.bind (run row17503Orientation.signs 7 0x953292a19381a251a941a2419180)) = box17503_13_gram2017_run32 := by decide +kernel

private theorem box17503_13_gram2017_run : box17503_13_gram2015_right.bind (run row17503Orientation.signs 39 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a4905287a184a140a1a3819381a081a9419180) = box17503_13_gram2017_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a4905287a184a140a1a3819381a081a9419180 box17503_13_gram2017_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a49052 box17503_13_gram2017_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180 box17503_13_gram2017_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x953292a19381a251a941a24191802180824032404230213032a993a853a8 box17503_13_gram2017_run24_eq (box17503_13_gram2017_run32_eq))))

def box17503_13_gram2017 : Tree 11 := .close 39 0x953292a19381a251a941a24191802180824032404230213032a993a853a84296829591a490524251a94164809180213032a995a8519886a7928591a4905287a184a140a1a3819381a081a9419180
private theorem box17503_13_gram2017_checked : box17503_13_gram2017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2015_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2017_run (by decide +kernel)

def box17503_13_gram2015 : Tree 11 := .split 77 0x95a85198928591a49052a941918095a8928591a49052a941918095a8928591a490529081a941918095a8928591a49052a941918095a89052a9419180928591a4905295a89285a94393819081918095a8a9439052938190819180a285928591a4905282a095a8a2859285a9439381908182a095a891a4a9439543605254a193814381a251215053a891a851a850a884a190a1a981a381a0818031 1 10 (156913523330730) box17503_13_gram2016 box17503_13_gram2017
private theorem box17503_13_gram2015_checked : box17503_13_gram2015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2013_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2015_run box17503_13_gram2015_left_eq box17503_13_gram2015_right_eq box17503_13_gram2016_checked box17503_13_gram2017_checked

def box17503_13_gram2013 : Tree 11 := .split 5 0xa251903191a851a884a1 1 8 (140125040652363) box17503_13_gram2014 box17503_13_gram2015
private theorem box17503_13_gram2013_checked : box17503_13_gram2013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2005_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2013_run box17503_13_gram2013_left_eq box17503_13_gram2013_right_eq box17503_13_gram2014_checked box17503_13_gram2015_checked

def box17503_13_gram2005 : Tree 11 := .split 4 0x938191a451a4a031 8 10 (-88835589508002) box17503_13_gram2006 box17503_13_gram2013
private theorem box17503_13_gram2005_checked : box17503_13_gram2005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2004_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2005_run box17503_13_gram2005_left_eq box17503_13_gram2005_right_eq box17503_13_gram2006_checked box17503_13_gram2013_checked

private def box17503_13_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2004_right.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a381a031))).map Grid.toRows)
private def box17503_13_gram2018_run0 : Option (Grid 11) := box17503_13_gram2018_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2018_run0_eq : (box17503_13_gram2004_right.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a381a031)) = box17503_13_gram2018_run0 := by decide +kernel

private def box17503_13_gram2018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2018_run0.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a8))).map Grid.toRows)
private def box17503_13_gram2018_run8 : Option (Grid 11) := box17503_13_gram2018_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2018_run8_eq : (box17503_13_gram2018_run0.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a8)) = box17503_13_gram2018_run8 := by decide +kernel

private theorem box17503_13_gram2018_run : box17503_13_gram2004_right.bind (run row17503Orientation.signs 16 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a381a031) = box17503_13_gram2018_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a381a031 box17503_13_gram2018_run0_eq (box17503_13_gram2018_run8_eq)

private def box17503_13_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2018_run8 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram2018_left : Option (Grid 11) := box17503_13_gram2018_leftRows.map Grid.ofRows
private theorem box17503_13_gram2018_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2018_run8 0 0 8 10 (-88835589508002) false = box17503_13_gram2018_left := by decide +kernel

private def box17503_13_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2018_run8 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram2018_right : Option (Grid 11) := box17503_13_gram2018_rightRows.map Grid.ofRows
private theorem box17503_13_gram2018_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2018_run8 0 0 8 10 (-88835589508002) true = box17503_13_gram2018_right := by decide +kernel

private def box17503_13_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2018_left.bind (run row17503Orientation.signs 8 0x6194a941648095a891a495a360529381a94191a861a850a886a791a4718387a140a1a981a081))).map Grid.toRows)
private def box17503_13_gram2019_run0 : Option (Grid 11) := box17503_13_gram2019_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2019_run0_eq : (box17503_13_gram2018_left.bind (run row17503Orientation.signs 8 0x6194a941648095a891a495a360529381a94191a861a850a886a791a4718387a140a1a981a081)) = box17503_13_gram2019_run0 := by decide +kernel

private def box17503_13_gram2019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2019_run0.bind (run row17503Orientation.signs 8 0x6194a941648095a891a495a360529381a94191a861a8))).map Grid.toRows)
private def box17503_13_gram2019_run8 : Option (Grid 11) := box17503_13_gram2019_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2019_run8_eq : (box17503_13_gram2019_run0.bind (run row17503Orientation.signs 8 0x6194a941648095a891a495a360529381a94191a861a8)) = box17503_13_gram2019_run8 := by decide +kernel

private def box17503_13_gram2019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2019_run8.bind (run row17503Orientation.signs 3 0x6194a9416480))).map Grid.toRows)
private def box17503_13_gram2019_run16 : Option (Grid 11) := box17503_13_gram2019_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2019_run16_eq : (box17503_13_gram2019_run8.bind (run row17503Orientation.signs 3 0x6194a9416480)) = box17503_13_gram2019_run16 := by decide +kernel

private theorem box17503_13_gram2019_run : box17503_13_gram2018_left.bind (run row17503Orientation.signs 19 0x6194a941648095a891a495a360529381a94191a861a850a886a791a4718387a140a1a981a081) = box17503_13_gram2019_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x6194a941648095a891a495a360529381a94191a861a850a886a791a4718387a140a1a981a081 box17503_13_gram2019_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x6194a941648095a891a495a360529381a94191a861a8 box17503_13_gram2019_run8_eq (box17503_13_gram2019_run16_eq))

private def box17503_13_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2019_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2019_left : Option (Grid 11) := box17503_13_gram2019_leftRows.map Grid.ofRows
private theorem box17503_13_gram2019_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2019_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2019_left := by decide +kernel

private def box17503_13_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2019_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2019_right : Option (Grid 11) := box17503_13_gram2019_rightRows.map Grid.ofRows
private theorem box17503_13_gram2019_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2019_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2019_right := by decide +kernel

private def box17503_13_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2019_left.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084718384a1849197819381a08186718031))).map Grid.toRows)
private def box17503_13_gram2020_run0 : Option (Grid 11) := box17503_13_gram2020_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2020_run0_eq : (box17503_13_gram2019_left.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084718384a1849197819381a08186718031)) = box17503_13_gram2020_run0 := by decide +kernel

private def box17503_13_gram2020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2020_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084))).map Grid.toRows)
private def box17503_13_gram2020_run8 : Option (Grid 11) := box17503_13_gram2020_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2020_run8_eq : (box17503_13_gram2020_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084)) = box17503_13_gram2020_run8 := by decide +kernel

private def box17503_13_gram2020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2020_run8.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a251))).map Grid.toRows)
private def box17503_13_gram2020_run16 : Option (Grid 11) := box17503_13_gram2020_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2020_run16_eq : (box17503_13_gram2020_run8.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a251)) = box17503_13_gram2020_run16 := by decide +kernel

private def box17503_13_gram2020_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2020_run16.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4))).map Grid.toRows)
private def box17503_13_gram2020_run24 : Option (Grid 11) := box17503_13_gram2020_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2020_run24_eq : (box17503_13_gram2020_run16.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4)) = box17503_13_gram2020_run24 := by decide +kernel

private def box17503_13_gram2020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2020_run24.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293))).map Grid.toRows)
private def box17503_13_gram2020_run32 : Option (Grid 11) := box17503_13_gram2020_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2020_run32_eq : (box17503_13_gram2020_run24.bind (run row17503Orientation.signs 8 0x321032a9219882a5a28591a492a382a3a293)) = box17503_13_gram2020_run32 := by decide +kernel

private def box17503_13_gram2020_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2020_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram2020_run40 : Option (Grid 11) := box17503_13_gram2020_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2020_run40_eq : (box17503_13_gram2020_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram2020_run40 := by decide +kernel

private theorem box17503_13_gram2020_run : box17503_13_gram2019_left.bind (run row17503Orientation.signs 41 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084718384a1849197819381a08186718031) = box17503_13_gram2020_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084718384a1849197819381a08186718031 box17503_13_gram2020_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084 box17503_13_gram2020_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a251 box17503_13_gram2020_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4 box17503_13_gram2020_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a9219882a5a28591a492a382a3a293 box17503_13_gram2020_run32_eq (box17503_13_gram2020_run40_eq)))))

def box17503_13_gram2020 : Tree 11 := .close 41 0x321032a9219882a5a28591a492a382a3a293a2539381a9419180324053a8429691a4a9439062605243819081a3719271a25142516480215090a850a8519891a46084718384a1849197819381a08186718031
private theorem box17503_13_gram2020_checked : box17503_13_gram2020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2019_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2020_run (by decide +kernel)

private def box17503_13_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2019_right.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a9814381a08186718031))).map Grid.toRows)
private def box17503_13_gram2021_run0 : Option (Grid 11) := box17503_13_gram2021_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2021_run0_eq : (box17503_13_gram2019_right.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a9814381a08186718031)) = box17503_13_gram2021_run0 := by decide +kernel

private def box17503_13_gram2021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2021_run0.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a3))).map Grid.toRows)
private def box17503_13_gram2021_run8 : Option (Grid 11) := box17503_13_gram2021_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2021_run8_eq : (box17503_13_gram2021_run0.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a3)) = box17503_13_gram2021_run8 := by decide +kernel

private def box17503_13_gram2021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2021_run8.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a8))).map Grid.toRows)
private def box17503_13_gram2021_run16 : Option (Grid 11) := box17503_13_gram2021_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2021_run16_eq : (box17503_13_gram2021_run8.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a8)) = box17503_13_gram2021_run16 := by decide +kernel

private def box17503_13_gram2021_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2021_run16.bind (run row17503Orientation.signs 5 0x3190931091a490626052))).map Grid.toRows)
private def box17503_13_gram2021_run24 : Option (Grid 11) := box17503_13_gram2021_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2021_run24_eq : (box17503_13_gram2021_run16.bind (run row17503Orientation.signs 5 0x3190931091a490626052)) = box17503_13_gram2021_run24 := by decide +kernel

private theorem box17503_13_gram2021_run : box17503_13_gram2019_right.bind (run row17503Orientation.signs 29 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a9814381a08186718031) = box17503_13_gram2021_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a9814381a08186718031 box17503_13_gram2021_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a3 box17503_13_gram2021_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x3190931091a4906260529381908192717251a9412150652097a8 box17503_13_gram2021_run16_eq (box17503_13_gram2021_run24_eq)))

def box17503_13_gram2021 : Tree 11 := .close 29 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a9814381a08186718031
private theorem box17503_13_gram2021_checked : box17503_13_gram2021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2019_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2021_run (by decide +kernel)

def box17503_13_gram2019 : Tree 11 := .split 19 0x6194a941648095a891a495a360529381a94191a861a850a886a791a4718387a140a1a981a081 1 8 (140125040652363) box17503_13_gram2020 box17503_13_gram2021
private theorem box17503_13_gram2019_checked : box17503_13_gram2019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2018_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2019_run box17503_13_gram2019_left_eq box17503_13_gram2019_right_eq box17503_13_gram2020_checked box17503_13_gram2021_checked

private def box17503_13_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2018_right.bind (run row17503Orientation.signs 3 0x91a4a94186a7))).map Grid.toRows)
private def box17503_13_gram2022_run0 : Option (Grid 11) := box17503_13_gram2022_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2022_run0_eq : (box17503_13_gram2018_right.bind (run row17503Orientation.signs 3 0x91a4a94186a7)) = box17503_13_gram2022_run0 := by decide +kernel

private theorem box17503_13_gram2022_run : box17503_13_gram2018_right.bind (run row17503Orientation.signs 3 0x91a4a94186a7) = box17503_13_gram2022_run0 :=
  box17503_13_gram2022_run0_eq

private def box17503_13_gram2022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2022_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2022_left : Option (Grid 11) := box17503_13_gram2022_leftRows.map Grid.ofRows
private theorem box17503_13_gram2022_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2022_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2022_left := by decide +kernel

private def box17503_13_gram2022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2022_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2022_right : Option (Grid 11) := box17503_13_gram2022_rightRows.map Grid.ofRows
private theorem box17503_13_gram2022_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2022_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2022_right := by decide +kernel

private def box17503_13_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2022_left.bind (run row17503Orientation.signs 8 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a891a495a3a94384a193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2023_run0 : Option (Grid 11) := box17503_13_gram2023_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2023_run0_eq : (box17503_13_gram2022_left.bind (run row17503Orientation.signs 8 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a891a495a3a94384a193814381a0818031)) = box17503_13_gram2023_run0 := by decide +kernel

private def box17503_13_gram2023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2023_run0.bind (run row17503Orientation.signs 8 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a8))).map Grid.toRows)
private def box17503_13_gram2023_run8 : Option (Grid 11) := box17503_13_gram2023_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2023_run8_eq : (box17503_13_gram2023_run0.bind (run row17503Orientation.signs 8 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a8)) = box17503_13_gram2023_run8 := by decide +kernel

private def box17503_13_gram2023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2023_run8.bind (run row17503Orientation.signs 8 0x108551a454204296928582a0648095a8a943605254a1))).map Grid.toRows)
private def box17503_13_gram2023_run16 : Option (Grid 11) := box17503_13_gram2023_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2023_run16_eq : (box17503_13_gram2023_run8.bind (run row17503Orientation.signs 8 0x108551a454204296928582a0648095a8a943605254a1)) = box17503_13_gram2023_run16 := by decide +kernel

private def box17503_13_gram2023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2023_run16.bind (run row17503Orientation.signs 3 0x108551a45420))).map Grid.toRows)
private def box17503_13_gram2023_run24 : Option (Grid 11) := box17503_13_gram2023_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2023_run24_eq : (box17503_13_gram2023_run16.bind (run row17503Orientation.signs 3 0x108551a45420)) = box17503_13_gram2023_run24 := by decide +kernel

private theorem box17503_13_gram2023_run : box17503_13_gram2022_left.bind (run row17503Orientation.signs 27 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a891a495a3a94384a193814381a0818031) = box17503_13_gram2023_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a891a495a3a94384a193814381a0818031 box17503_13_gram2023_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a8 box17503_13_gram2023_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x108551a454204296928582a0648095a8a943605254a1 box17503_13_gram2023_run16_eq (box17503_13_gram2023_run24_eq)))

def box17503_13_gram2023 : Tree 11 := .close 27 0x108551a454204296928582a0648095a8a943605254a1938143814081a2514251215051a850a891a495a3a94384a193814381a0818031
private theorem box17503_13_gram2023_checked : box17503_13_gram2023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2022_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2023_run (by decide +kernel)

private def box17503_13_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2022_right.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2024_run0 : Option (Grid 11) := box17503_13_gram2024_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run0_eq : (box17503_13_gram2022_right.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031)) = box17503_13_gram2024_run0 := by decide +kernel

private def box17503_13_gram2024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run0.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a943))).map Grid.toRows)
private def box17503_13_gram2024_run8 : Option (Grid 11) := box17503_13_gram2024_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run8_eq : (box17503_13_gram2024_run0.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a943)) = box17503_13_gram2024_run8 := by decide +kernel

private def box17503_13_gram2024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run8.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a8))).map Grid.toRows)
private def box17503_13_gram2024_run16 : Option (Grid 11) := box17503_13_gram2024_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run16_eq : (box17503_13_gram2024_run8.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a8)) = box17503_13_gram2024_run16 := by decide +kernel

private def box17503_13_gram2024_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run16.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a9436052))).map Grid.toRows)
private def box17503_13_gram2024_run24 : Option (Grid 11) := box17503_13_gram2024_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run24_eq : (box17503_13_gram2024_run16.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a9436052)) = box17503_13_gram2024_run24 := by decide +kernel

private def box17503_13_gram2024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run24.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a25172514251648021506120))).map Grid.toRows)
private def box17503_13_gram2024_run32 : Option (Grid 11) := box17503_13_gram2024_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run32_eq : (box17503_13_gram2024_run24.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a25172514251648021506120)) = box17503_13_gram2024_run32 := by decide +kernel

private def box17503_13_gram2024_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run32.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a8429693814381))).map Grid.toRows)
private def box17503_13_gram2024_run40 : Option (Grid 11) := box17503_13_gram2024_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run40_eq : (box17503_13_gram2024_run32.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a8429693814381)) = box17503_13_gram2024_run40 := by decide +kernel

private def box17503_13_gram2024_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run40.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3))).map Grid.toRows)
private def box17503_13_gram2024_run48 : Option (Grid 11) := box17503_13_gram2024_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run48_eq : (box17503_13_gram2024_run40.bind (run row17503Orientation.signs 8 0x428082404230842082a932a942968295a28584a392a382a3)) = box17503_13_gram2024_run48 := by decide +kernel

private def box17503_13_gram2024_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2024_run48.bind (run row17503Orientation.signs 4 0x4280824042308420))).map Grid.toRows)
private def box17503_13_gram2024_run56 : Option (Grid 11) := box17503_13_gram2024_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2024_run56_eq : (box17503_13_gram2024_run48.bind (run row17503Orientation.signs 4 0x4280824042308420)) = box17503_13_gram2024_run56 := by decide +kernel

private theorem box17503_13_gram2024_run : box17503_13_gram2022_right.bind (run row17503Orientation.signs 60 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031) = box17503_13_gram2024_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031 box17503_13_gram2024_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a943 box17503_13_gram2024_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a8 box17503_13_gram2024_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a9436052 box17503_13_gram2024_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a25172514251648021506120 box17503_13_gram2024_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a8429693814381 box17503_13_gram2024_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x428082404230842082a932a942968295a28584a392a382a3 box17503_13_gram2024_run48_eq (box17503_13_gram2024_run56_eq)))))))

def box17503_13_gram2024 : Tree 11 := .close 60 0x428082404230842082a932a942968295a28584a392a382a3a253a9436480324095a842969381438186719271a2517251425164802150612053a891a451a4619484a354a3a943605275a1978193814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031
private theorem box17503_13_gram2024_checked : box17503_13_gram2024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2022_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2024_run (by decide +kernel)

def box17503_13_gram2022 : Tree 11 := .split 3 0x91a4a94186a7 1 8 (140125040652363) box17503_13_gram2023 box17503_13_gram2024
private theorem box17503_13_gram2022_checked : box17503_13_gram2022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2018_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2022_run box17503_13_gram2022_left_eq box17503_13_gram2022_right_eq box17503_13_gram2023_checked box17503_13_gram2024_checked

def box17503_13_gram2018 : Tree 11 := .split 16 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a381a031 8 10 (-88835589508002) box17503_13_gram2019 box17503_13_gram2022
private theorem box17503_13_gram2018_checked : box17503_13_gram2018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2004_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2018_run box17503_13_gram2018_left_eq box17503_13_gram2018_right_eq box17503_13_gram2019_checked box17503_13_gram2022_checked

def box17503_13_gram2004 : Tree 11 := .split 2 0x93818031 1 10 (163102426405524) box17503_13_gram2005 box17503_13_gram2018
theorem box17503_13_gram2004_checked : box17503_13_gram2004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1988_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2004_run box17503_13_gram2004_left_eq box17503_13_gram2004_right_eq box17503_13_gram2005_checked box17503_13_gram2018_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
