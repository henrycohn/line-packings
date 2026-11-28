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
private theorem box17503_12_gram1398_run : box17503_12_gram1397_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1397_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1397_left

private def box17503_12_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1397_left 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1398_left : Option (Grid 11) := box17503_12_gram1398_leftRows.map Grid.ofRows
private theorem box17503_12_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1397_left 0 0 8 10 (-63107408756384) false = box17503_12_gram1398_left := by decide +kernel

private def box17503_12_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1397_left 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1398_right : Option (Grid 11) := box17503_12_gram1398_rightRows.map Grid.ofRows
private theorem box17503_12_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1397_left 0 0 8 10 (-63107408756384) true = box17503_12_gram1398_right := by decide +kernel

private def box17503_12_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1398_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_12_gram1399_run0 : Option (Grid 11) := box17503_12_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1399_run0_eq : (box17503_12_gram1398_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_12_gram1399_run0 := by decide +kernel

private theorem box17503_12_gram1399_run : box17503_12_gram1398_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_12_gram1399_run0 :=
  box17503_12_gram1399_run0_eq

private def box17503_12_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1399_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1399_left : Option (Grid 11) := box17503_12_gram1399_leftRows.map Grid.ofRows
private theorem box17503_12_gram1399_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1399_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1399_left := by decide +kernel

private def box17503_12_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1399_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1399_right : Option (Grid 11) := box17503_12_gram1399_rightRows.map Grid.ofRows
private theorem box17503_12_gram1399_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1399_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1399_right := by decide +kernel

private def box17503_12_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1399_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_12_gram1400_run0 : Option (Grid 11) := box17503_12_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1400_run0_eq : (box17503_12_gram1399_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a0818031)) = box17503_12_gram1400_run0 := by decide +kernel

private def box17503_12_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1400_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_12_gram1400_run8 : Option (Grid 11) := box17503_12_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1400_run8_eq : (box17503_12_gram1400_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_12_gram1400_run8 := by decide +kernel

private theorem box17503_12_gram1400_run : box17503_12_gram1399_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a25151a8a0818031) = box17503_12_gram1400_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a25151a8a0818031 box17503_12_gram1400_run0_eq (box17503_12_gram1400_run8_eq)

private def box17503_12_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1400_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1400_left : Option (Grid 11) := box17503_12_gram1400_leftRows.map Grid.ofRows
private theorem box17503_12_gram1400_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1400_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1400_left := by decide +kernel

private def box17503_12_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1400_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1400_right : Option (Grid 11) := box17503_12_gram1400_rightRows.map Grid.ofRows
private theorem box17503_12_gram1400_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1400_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1400_right := by decide +kernel

private def box17503_12_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1400_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1))).map Grid.toRows)
private def box17503_12_gram1401_run0 : Option (Grid 11) := box17503_12_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1401_run0_eq : (box17503_12_gram1400_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1)) = box17503_12_gram1401_run0 := by decide +kernel

private def box17503_12_gram1401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1401_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_12_gram1401_run8 : Option (Grid 11) := box17503_12_gram1401_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1401_run8_eq : (box17503_12_gram1401_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_12_gram1401_run8 := by decide +kernel

private theorem box17503_12_gram1401_run : box17503_12_gram1400_left.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918475a184a1) = box17503_12_gram1401_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918475a184a1 box17503_12_gram1401_run0_eq (box17503_12_gram1401_run8_eq)

def box17503_12_gram1401 : Tree 11 := .close 9 0x927697a192a1a981725121a0918475a184a1
private theorem box17503_12_gram1401_checked : box17503_12_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1400_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1401_run (by decide +kernel)

private def box17503_12_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1400_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a94121a091a8918475a184a1a081))).map Grid.toRows)
private def box17503_12_gram1402_run0 : Option (Grid 11) := box17503_12_gram1402_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1402_run0_eq : (box17503_12_gram1400_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a94121a091a8918475a184a1a081)) = box17503_12_gram1402_run0 := by decide +kernel

private def box17503_12_gram1402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1402_run0.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1))).map Grid.toRows)
private def box17503_12_gram1402_run8 : Option (Grid 11) := box17503_12_gram1402_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1402_run8_eq : (box17503_12_gram1402_run0.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1)) = box17503_12_gram1402_run8 := by decide +kernel

private theorem box17503_12_gram1402_run : box17503_12_gram1400_right.bind (run row17503Orientation.signs 15 0x21a7219772969276976297a192a17251a94121a091a8918475a184a1a081) = box17503_12_gram1402_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976297a192a17251a94121a091a8918475a184a1a081 box17503_12_gram1402_run0_eq (box17503_12_gram1402_run8_eq)

def box17503_12_gram1402 : Tree 11 := .close 15 0x21a7219772969276976297a192a17251a94121a091a8918475a184a1a081
private theorem box17503_12_gram1402_checked : box17503_12_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1400_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1402_run (by decide +kernel)

def box17503_12_gram1400 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a25151a8a0818031 1 10 (106602408630171) box17503_12_gram1401 box17503_12_gram1402
private theorem box17503_12_gram1400_checked : box17503_12_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1399_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1400_run box17503_12_gram1400_left_eq box17503_12_gram1400_right_eq box17503_12_gram1401_checked box17503_12_gram1402_checked

private def box17503_12_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1399_right.bind (run row17503Orientation.signs 8 0x87a575a190a1a251a9419031215091a851a850a8938484a14381a0818031))).map Grid.toRows)
private def box17503_12_gram1403_run0 : Option (Grid 11) := box17503_12_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1403_run0_eq : (box17503_12_gram1399_right.bind (run row17503Orientation.signs 8 0x87a575a190a1a251a9419031215091a851a850a8938484a14381a0818031)) = box17503_12_gram1403_run0 := by decide +kernel

private def box17503_12_gram1403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1403_run0.bind (run row17503Orientation.signs 7 0x87a575a190a1a251a94190312150))).map Grid.toRows)
private def box17503_12_gram1403_run8 : Option (Grid 11) := box17503_12_gram1403_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1403_run8_eq : (box17503_12_gram1403_run0.bind (run row17503Orientation.signs 7 0x87a575a190a1a251a94190312150)) = box17503_12_gram1403_run8 := by decide +kernel

private theorem box17503_12_gram1403_run : box17503_12_gram1399_right.bind (run row17503Orientation.signs 15 0x87a575a190a1a251a9419031215091a851a850a8938484a14381a0818031) = box17503_12_gram1403_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x87a575a190a1a251a9419031215091a851a850a8938484a14381a0818031 box17503_12_gram1403_run0_eq (box17503_12_gram1403_run8_eq)

private def box17503_12_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1403_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1403_left : Option (Grid 11) := box17503_12_gram1403_leftRows.map Grid.ofRows
private theorem box17503_12_gram1403_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1403_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1403_left := by decide +kernel

private def box17503_12_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1403_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1403_right : Option (Grid 11) := box17503_12_gram1403_rightRows.map Grid.ofRows
private theorem box17503_12_gram1403_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1403_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1403_right := by decide +kernel

private def box17503_12_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1403_left.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a893849184908475a184a140a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_12_gram1404_run0 : Option (Grid 11) := box17503_12_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1404_run0_eq : (box17503_12_gram1403_left.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a893849184908475a184a140a1a381a081a251a94121a0)) = box17503_12_gram1404_run0 := by decide +kernel

private def box17503_12_gram1404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1404_run0.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a8938491849084))).map Grid.toRows)
private def box17503_12_gram1404_run8 : Option (Grid 11) := box17503_12_gram1404_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1404_run8_eq : (box17503_12_gram1404_run0.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a8938491849084)) = box17503_12_gram1404_run8 := by decide +kernel

private def box17503_12_gram1404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1404_run8.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a941))).map Grid.toRows)
private def box17503_12_gram1404_run16 : Option (Grid 11) := box17503_12_gram1404_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1404_run16_eq : (box17503_12_gram1404_run8.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a941)) = box17503_12_gram1404_run16 := by decide +kernel

private def box17503_12_gram1404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1404_run16.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276))).map Grid.toRows)
private def box17503_12_gram1404_run24 : Option (Grid 11) := box17503_12_gram1404_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1404_run24_eq : (box17503_12_gram1404_run16.bind (run row17503Orientation.signs 8 0x90525042421021a940989276905292a1a2517251425121a09276)) = box17503_12_gram1404_run24 := by decide +kernel

private def box17503_12_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1404_run24.bind (run row17503Orientation.signs 5 0x90525042421021a94098))).map Grid.toRows)
private def box17503_12_gram1404_run32 : Option (Grid 11) := box17503_12_gram1404_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1404_run32_eq : (box17503_12_gram1404_run24.bind (run row17503Orientation.signs 5 0x90525042421021a94098)) = box17503_12_gram1404_run32 := by decide +kernel

private theorem box17503_12_gram1404_run : box17503_12_gram1403_left.bind (run row17503Orientation.signs 37 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a893849184908475a184a140a1a381a081a251a94121a0) = box17503_12_gram1404_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a893849184908475a184a140a1a381a081a251a94121a0 box17503_12_gram1404_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a8938491849084 box17503_12_gram1404_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a941 box17503_12_gram1404_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90525042421021a940989276905292a1a2517251425121a09276 box17503_12_gram1404_run24_eq (box17503_12_gram1404_run32_eq))))

def box17503_12_gram1404 : Tree 11 := .close 37 0x90525042421021a940989276905292a1a2517251425121a09276954397a175a154a14381a2517251a94121a093a853a851a850a893849184908475a184a140a1a381a081a251a94121a0
private theorem box17503_12_gram1404_checked : box17503_12_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1403_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1404_run (by decide +kernel)

private def box17503_12_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1403_right.bind (run row17503Orientation.signs 8 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251a94121a091a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_12_gram1405_run0 : Option (Grid 11) := box17503_12_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1405_run0_eq : (box17503_12_gram1403_right.bind (run row17503Orientation.signs 8 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251a94121a091a851a8918484a1a381a081)) = box17503_12_gram1405_run0 := by decide +kernel

private def box17503_12_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1405_run0.bind (run row17503Orientation.signs 8 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251))).map Grid.toRows)
private def box17503_12_gram1405_run8 : Option (Grid 11) := box17503_12_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1405_run8_eq : (box17503_12_gram1405_run0.bind (run row17503Orientation.signs 8 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251)) = box17503_12_gram1405_run8 := by decide +kernel

private def box17503_12_gram1405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1405_run8.bind (run row17503Orientation.signs 5 0x954397a1a25121a093a8))).map Grid.toRows)
private def box17503_12_gram1405_run16 : Option (Grid 11) := box17503_12_gram1405_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1405_run16_eq : (box17503_12_gram1405_run8.bind (run row17503Orientation.signs 5 0x954397a1a25121a093a8)) = box17503_12_gram1405_run16 := by decide +kernel

private theorem box17503_12_gram1405_run : box17503_12_gram1403_right.bind (run row17503Orientation.signs 21 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251a94121a091a851a8918484a1a381a081) = box17503_12_gram1405_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251a94121a091a851a8918484a1a381a081 box17503_12_gram1405_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251 box17503_12_gram1405_run8_eq (box17503_12_gram1405_run16_eq))

private def box17503_12_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1405_run16 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1405_left : Option (Grid 11) := box17503_12_gram1405_leftRows.map Grid.ofRows
private theorem box17503_12_gram1405_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1405_run16 0 0 8 10 (-69320980166925) false = box17503_12_gram1405_left := by decide +kernel

private def box17503_12_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1405_run16 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1405_right : Option (Grid 11) := box17503_12_gram1405_rightRows.map Grid.ofRows
private theorem box17503_12_gram1405_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1405_run16 0 0 8 10 (-69320980166925) true = box17503_12_gram1405_right := by decide +kernel

private def box17503_12_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1405_left.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184a94387a184a1a381a081a251725121a0))).map Grid.toRows)
private def box17503_12_gram1406_run0 : Option (Grid 11) := box17503_12_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1406_run0_eq : (box17503_12_gram1405_left.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184a94387a184a1a381a081a251725121a0)) = box17503_12_gram1406_run0 := by decide +kernel

private def box17503_12_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1406_run0.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184))).map Grid.toRows)
private def box17503_12_gram1406_run8 : Option (Grid 11) := box17503_12_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1406_run8_eq : (box17503_12_gram1406_run0.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184)) = box17503_12_gram1406_run8 := by decide +kernel

private def box17503_12_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1406_run8.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a0))).map Grid.toRows)
private def box17503_12_gram1406_run16 : Option (Grid 11) := box17503_12_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1406_run16_eq : (box17503_12_gram1406_run8.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a0)) = box17503_12_gram1406_run16 := by decide +kernel

private def box17503_12_gram1406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1406_run16.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a1))).map Grid.toRows)
private def box17503_12_gram1406_run24 : Option (Grid 11) := box17503_12_gram1406_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1406_run24_eq : (box17503_12_gram1406_run16.bind (run row17503Orientation.signs 8 0x421021a9a298409882a7729692768295a9439543905254a192a1)) = box17503_12_gram1406_run24 := by decide +kernel

private def box17503_12_gram1406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1406_run24.bind (run row17503Orientation.signs 5 0x421021a9a298409882a7))).map Grid.toRows)
private def box17503_12_gram1406_run32 : Option (Grid 11) := box17503_12_gram1406_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1406_run32_eq : (box17503_12_gram1406_run24.bind (run row17503Orientation.signs 5 0x421021a9a298409882a7)) = box17503_12_gram1406_run32 := by decide +kernel

private theorem box17503_12_gram1406_run : box17503_12_gram1405_left.bind (run row17503Orientation.signs 37 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184a94387a184a1a381a081a251725121a0) = box17503_12_gram1406_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184a94387a184a1a381a081a251725121a0 box17503_12_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184 box17503_12_gram1406_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a0 box17503_12_gram1406_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x421021a9a298409882a7729692768295a9439543905254a192a1 box17503_12_gram1406_run24_eq (box17503_12_gram1406_run32_eq))))

def box17503_12_gram1406 : Tree 11 := .close 37 0x421021a9a298409882a7729692768295a9439543905254a192a142a14381a25172514251a941502121a097a893a853a891a851a850a892769184a94387a184a1a381a081a251725121a0
private theorem box17503_12_gram1406_checked : box17503_12_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1405_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1406_run (by decide +kernel)

private def box17503_12_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1405_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a851a8729692769184a94387a184a192a1a381a0817251))).map Grid.toRows)
private def box17503_12_gram1407_run0 : Option (Grid 11) := box17503_12_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1407_run0_eq : (box17503_12_gram1405_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a851a8729692769184a94387a184a192a1a381a0817251)) = box17503_12_gram1407_run0 := by decide +kernel

private def box17503_12_gram1407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1407_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a851a872969276))).map Grid.toRows)
private def box17503_12_gram1407_run8 : Option (Grid 11) := box17503_12_gram1407_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1407_run8_eq : (box17503_12_gram1407_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a097a851a872969276)) = box17503_12_gram1407_run8 := by decide +kernel

private def box17503_12_gram1407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1407_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_12_gram1407_run16 : Option (Grid 11) := box17503_12_gram1407_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1407_run16_eq : (box17503_12_gram1407_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_12_gram1407_run16 := by decide +kernel

private theorem box17503_12_gram1407_run : box17503_12_gram1405_right.bind (run row17503Orientation.signs 21 0x21a7219772969276976292a1a251725121a097a851a8729692769184a94387a184a192a1a381a0817251) = box17503_12_gram1407_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976292a1a251725121a097a851a8729692769184a94387a184a192a1a381a0817251 box17503_12_gram1407_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976292a1a251725121a097a851a872969276 box17503_12_gram1407_run8_eq (box17503_12_gram1407_run16_eq))

def box17503_12_gram1407 : Tree 11 := .close 21 0x21a7219772969276976292a1a251725121a097a851a8729692769184a94387a184a192a1a381a0817251
private theorem box17503_12_gram1407_checked : box17503_12_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1405_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1407_run (by decide +kernel)

def box17503_12_gram1405 : Tree 11 := .split 21 0x954397a1a25121a093a8a943a25121a093a875a154a14381a251a94121a091a851a8918484a1a381a081 8 10 (-69320980166925) box17503_12_gram1406 box17503_12_gram1407
private theorem box17503_12_gram1405_checked : box17503_12_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1403_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1405_run box17503_12_gram1405_left_eq box17503_12_gram1405_right_eq box17503_12_gram1406_checked box17503_12_gram1407_checked

def box17503_12_gram1403 : Tree 11 := .split 15 0x87a575a190a1a251a9419031215091a851a850a8938484a14381a0818031 1 10 (106602408630171) box17503_12_gram1404 box17503_12_gram1405
private theorem box17503_12_gram1403_checked : box17503_12_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1399_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1403_run box17503_12_gram1403_left_eq box17503_12_gram1403_right_eq box17503_12_gram1404_checked box17503_12_gram1405_checked

def box17503_12_gram1399 : Tree 11 := .split 2 0xa083a381 1 8 (187740317091245) box17503_12_gram1400 box17503_12_gram1403
private theorem box17503_12_gram1399_checked : box17503_12_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1398_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1399_run box17503_12_gram1399_left_eq box17503_12_gram1399_right_eq box17503_12_gram1400_checked box17503_12_gram1403_checked

private def box17503_12_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1398_right.bind (run row17503Orientation.signs 3 0x87a575a151a8))).map Grid.toRows)
private def box17503_12_gram1408_run0 : Option (Grid 11) := box17503_12_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1408_run0_eq : (box17503_12_gram1398_right.bind (run row17503Orientation.signs 3 0x87a575a151a8)) = box17503_12_gram1408_run0 := by decide +kernel

private theorem box17503_12_gram1408_run : box17503_12_gram1398_right.bind (run row17503Orientation.signs 3 0x87a575a151a8) = box17503_12_gram1408_run0 :=
  box17503_12_gram1408_run0_eq

private def box17503_12_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1408_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1408_left : Option (Grid 11) := box17503_12_gram1408_leftRows.map Grid.ofRows
private theorem box17503_12_gram1408_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1408_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1408_left := by decide +kernel

private def box17503_12_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1408_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1408_right : Option (Grid 11) := box17503_12_gram1408_rightRows.map Grid.ofRows
private theorem box17503_12_gram1408_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1408_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1408_right := by decide +kernel

private def box17503_12_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1408_left.bind (run row17503Orientation.signs 8 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381a25151a89184918387a184a1a0818031))).map Grid.toRows)
private def box17503_12_gram1409_run0 : Option (Grid 11) := box17503_12_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1409_run0_eq : (box17503_12_gram1408_left.bind (run row17503Orientation.signs 8 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381a25151a89184918387a184a1a0818031)) = box17503_12_gram1409_run0 := by decide +kernel

private def box17503_12_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1409_run0.bind (run row17503Orientation.signs 8 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381))).map Grid.toRows)
private def box17503_12_gram1409_run8 : Option (Grid 11) := box17503_12_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1409_run8_eq : (box17503_12_gram1409_run0.bind (run row17503Orientation.signs 8 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381)) = box17503_12_gram1409_run8 := by decide +kernel

private def box17503_12_gram1409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1409_run8.bind (run row17503Orientation.signs 8 0xa285a94182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_12_gram1409_run16 : Option (Grid 11) := box17503_12_gram1409_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1409_run16_eq : (box17503_12_gram1409_run8.bind (run row17503Orientation.signs 8 0xa285a94182a0a2859183938182a0a285)) = box17503_12_gram1409_run16 := by decide +kernel

private theorem box17503_12_gram1409_run : box17503_12_gram1408_left.bind (run row17503Orientation.signs 24 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381a25151a89184918387a184a1a0818031) = box17503_12_gram1409_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381a25151a89184918387a184a1a0818031 box17503_12_gram1409_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381 box17503_12_gram1409_run8_eq (box17503_12_gram1409_run16_eq))

private def box17503_12_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1409_run16 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1409_left : Option (Grid 11) := box17503_12_gram1409_leftRows.map Grid.ofRows
private theorem box17503_12_gram1409_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1409_run16 0 0 8 10 (-56893837345843) false = box17503_12_gram1409_left := by decide +kernel

private def box17503_12_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1409_run16 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1409_right : Option (Grid 11) := box17503_12_gram1409_rightRows.map Grid.ofRows
private theorem box17503_12_gram1409_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1409_run16 0 0 8 10 (-56893837345843) true = box17503_12_gram1409_right := by decide +kernel

private def box17503_12_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1409_left.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a851a850a8a285918484a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1410_run0 : Option (Grid 11) := box17503_12_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1410_run0_eq : (box17503_12_gram1409_left.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a851a850a8a285918484a1a381a08182a0)) = box17503_12_gram1410_run0 := by decide +kernel

private def box17503_12_gram1410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1410_run0.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a8))).map Grid.toRows)
private def box17503_12_gram1410_run8 : Option (Grid 11) := box17503_12_gram1410_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1410_run8_eq : (box17503_12_gram1410_run0.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a8)) = box17503_12_gram1410_run8 := by decide +kernel

private def box17503_12_gram1410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1410_run8.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1))).map Grid.toRows)
private def box17503_12_gram1410_run16 : Option (Grid 11) := box17503_12_gram1410_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1410_run16_eq : (box17503_12_gram1410_run8.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1)) = box17503_12_gram1410_run16 := by decide +kernel

private def box17503_12_gram1410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1410_run16.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a0))).map Grid.toRows)
private def box17503_12_gram1410_run24 : Option (Grid 11) := box17503_12_gram1410_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1410_run24_eq : (box17503_12_gram1410_run16.bind (run row17503Orientation.signs 8 0x905290a150a195719271a041a980a9404098918797629052725121a0)) = box17503_12_gram1410_run24 := by decide +kernel

private def box17503_12_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1410_run24.bind (run row17503Orientation.signs 6 0x905290a150a195719271a041))).map Grid.toRows)
private def box17503_12_gram1410_run32 : Option (Grid 11) := box17503_12_gram1410_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1410_run32_eq : (box17503_12_gram1410_run24.bind (run row17503Orientation.signs 6 0x905290a150a195719271a041)) = box17503_12_gram1410_run32 := by decide +kernel

private theorem box17503_12_gram1410_run : box17503_12_gram1409_left.bind (run row17503Orientation.signs 38 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a851a850a8a285918484a1a381a08182a0) = box17503_12_gram1410_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a851a850a8a285918484a1a381a08182a0 box17503_12_gram1410_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a8 box17503_12_gram1410_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1 box17503_12_gram1410_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905290a150a195719271a041a980a9404098918797629052725121a0 box17503_12_gram1410_run24_eq (box17503_12_gram1410_run32_eq))))

def box17503_12_gram1410 : Tree 11 := .close 38 0x905290a150a195719271a041a980a9404098918797629052725121a07296a28592859543976275a154a192a1938143814081725182a021a075a853a851a850a8a285918484a1a381a08182a0
private theorem box17503_12_gram1410_checked : box17503_12_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1409_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1410_run (by decide +kernel)

private def box17503_12_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1409_right.bind (run row17503Orientation.signs 8 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a851a8a285918487a184a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1411_run0 : Option (Grid 11) := box17503_12_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1411_run0_eq : (box17503_12_gram1409_right.bind (run row17503Orientation.signs 8 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a851a8a285918487a184a1a381a08182a0)) = box17503_12_gram1411_run0 := by decide +kernel

private def box17503_12_gram1411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1411_run0.bind (run row17503Orientation.signs 8 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a8))).map Grid.toRows)
private def box17503_12_gram1411_run8 : Option (Grid 11) := box17503_12_gram1411_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1411_run8_eq : (box17503_12_gram1411_run0.bind (run row17503Orientation.signs 8 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a8)) = box17503_12_gram1411_run8 := by decide +kernel

private def box17503_12_gram1411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1411_run8.bind (run row17503Orientation.signs 8 0x9251952121a921a7729692769785a28592859543))).map Grid.toRows)
private def box17503_12_gram1411_run16 : Option (Grid 11) := box17503_12_gram1411_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1411_run16_eq : (box17503_12_gram1411_run8.bind (run row17503Orientation.signs 8 0x9251952121a921a7729692769785a28592859543)) = box17503_12_gram1411_run16 := by decide +kernel

private def box17503_12_gram1411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1411_run16.bind (run row17503Orientation.signs 2 0x92519521))).map Grid.toRows)
private def box17503_12_gram1411_run24 : Option (Grid 11) := box17503_12_gram1411_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1411_run24_eq : (box17503_12_gram1411_run16.bind (run row17503Orientation.signs 2 0x92519521)) = box17503_12_gram1411_run24 := by decide +kernel

private theorem box17503_12_gram1411_run : box17503_12_gram1409_right.bind (run row17503Orientation.signs 26 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a851a8a285918487a184a1a381a08182a0) = box17503_12_gram1411_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a851a8a285918487a184a1a381a08182a0 box17503_12_gram1411_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a8 box17503_12_gram1411_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9251952121a921a7729692769785a28592859543 box17503_12_gram1411_run16_eq (box17503_12_gram1411_run24_eq)))

def box17503_12_gram1411 : Tree 11 := .close 26 0x9251952121a921a7729692769785a2859285954375a154a1725182a021a075a893a853a851a8a285918487a184a1a381a08182a0
private theorem box17503_12_gram1411_checked : box17503_12_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1409_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1411_run (by decide +kernel)

def box17503_12_gram1409 : Tree 11 := .split 24 0xa285a94182a0a2859183938182a0a2859183938182a0a2859183938182a04381a25151a89184918387a184a1a0818031 8 10 (-56893837345843) box17503_12_gram1410 box17503_12_gram1411
private theorem box17503_12_gram1409_checked : box17503_12_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1408_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1409_run box17503_12_gram1409_left_eq box17503_12_gram1409_right_eq box17503_12_gram1410_checked box17503_12_gram1411_checked

private def box17503_12_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1408_right.bind (run row17503Orientation.signs 8 0x4381a941903191a89384918484a143818031))).map Grid.toRows)
private def box17503_12_gram1412_run0 : Option (Grid 11) := box17503_12_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1412_run0_eq : (box17503_12_gram1408_right.bind (run row17503Orientation.signs 8 0x4381a941903191a89384918484a143818031)) = box17503_12_gram1412_run0 := by decide +kernel

private def box17503_12_gram1412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1412_run0.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_12_gram1412_run8 : Option (Grid 11) := box17503_12_gram1412_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1412_run8_eq : (box17503_12_gram1412_run0.bind (run row17503Orientation.signs 1 0x4381)) = box17503_12_gram1412_run8 := by decide +kernel

private theorem box17503_12_gram1412_run : box17503_12_gram1408_right.bind (run row17503Orientation.signs 9 0x4381a941903191a89384918484a143818031) = box17503_12_gram1412_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4381a941903191a89384918484a143818031 box17503_12_gram1412_run0_eq (box17503_12_gram1412_run8_eq)

private def box17503_12_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1412_run8 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1412_left : Option (Grid 11) := box17503_12_gram1412_leftRows.map Grid.ofRows
private theorem box17503_12_gram1412_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1412_run8 0 0 8 10 (-56893837345843) false = box17503_12_gram1412_left := by decide +kernel

private def box17503_12_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1412_run8 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1412_right : Option (Grid 11) := box17503_12_gram1412_rightRows.map Grid.ofRows
private theorem box17503_12_gram1412_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1412_run8 0 0 8 10 (-56893837345843) true = box17503_12_gram1412_right := by decide +kernel

private def box17503_12_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1412_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1413_run0 : Option (Grid 11) := box17503_12_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1413_run0_eq : (box17503_12_gram1412_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081)) = box17503_12_gram1413_run0 := by decide +kernel

private def box17503_12_gram1413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1413_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a8))).map Grid.toRows)
private def box17503_12_gram1413_run8 : Option (Grid 11) := box17503_12_gram1413_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1413_run8_eq : (box17503_12_gram1413_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a8)) = box17503_12_gram1413_run8 := by decide +kernel

private def box17503_12_gram1413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1413_run8.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a1))).map Grid.toRows)
private def box17503_12_gram1413_run16 : Option (Grid 11) := box17503_12_gram1413_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1413_run16_eq : (box17503_12_gram1413_run8.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a1)) = box17503_12_gram1413_run16 := by decide +kernel

private def box17503_12_gram1413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1413_run16.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a941))).map Grid.toRows)
private def box17503_12_gram1413_run24 : Option (Grid 11) := box17503_12_gram1413_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1413_run24_eq : (box17503_12_gram1413_run16.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a941)) = box17503_12_gram1413_run24 := by decide +kernel

private def box17503_12_gram1413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1413_run24.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940))).map Grid.toRows)
private def box17503_12_gram1413_run32 : Option (Grid 11) := box17503_12_gram1413_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1413_run32_eq : (box17503_12_gram1413_run24.bind (run row17503Orientation.signs 8 0x908490a2905292a1a041504121a08490a940)) = box17503_12_gram1413_run32 := by decide +kernel

private def box17503_12_gram1413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1413_run32.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_12_gram1413_run40 : Option (Grid 11) := box17503_12_gram1413_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1413_run40_eq : (box17503_12_gram1413_run32.bind (run row17503Orientation.signs 1 0x9084)) = box17503_12_gram1413_run40 := by decide +kernel

private theorem box17503_12_gram1413_run : box17503_12_gram1412_left.bind (run row17503Orientation.signs 41 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081) = box17503_12_gram1413_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081 box17503_12_gram1413_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a8 box17503_12_gram1413_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a1 box17503_12_gram1413_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a941 box17503_12_gram1413_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a2905292a1a041504121a08490a940 box17503_12_gram1413_run32_eq (box17503_12_gram1413_run40_eq)))))

def box17503_12_gram1413 : Tree 11 := .close 41 0x908490a2905292a1a041504121a08490a940409890529276a285928597a17251a94182a021a0a2859183954382a093a875a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081
private theorem box17503_12_gram1413_checked : box17503_12_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1412_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1413_run (by decide +kernel)

private def box17503_12_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1412_right.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a850a893849184908484a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1414_run0 : Option (Grid 11) := box17503_12_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1414_run0_eq : (box17503_12_gram1412_right.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a850a893849184908484a140a1a381a081)) = box17503_12_gram1414_run0 := by decide +kernel

private def box17503_12_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1414_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1414_run8 : Option (Grid 11) := box17503_12_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1414_run8_eq : (box17503_12_gram1414_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a8)) = box17503_12_gram1414_run8 := by decide +kernel

private def box17503_12_gram1414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1414_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0))).map Grid.toRows)
private def box17503_12_gram1414_run16 : Option (Grid 11) := box17503_12_gram1414_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1414_run16_eq : (box17503_12_gram1414_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0)) = box17503_12_gram1414_run16 := by decide +kernel

private def box17503_12_gram1414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1414_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276))).map Grid.toRows)
private def box17503_12_gram1414_run24 : Option (Grid 11) := box17503_12_gram1414_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1414_run24_eq : (box17503_12_gram1414_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276)) = box17503_12_gram1414_run24 := by decide +kernel

private def box17503_12_gram1414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1414_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276))).map Grid.toRows)
private def box17503_12_gram1414_run32 : Option (Grid 11) := box17503_12_gram1414_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1414_run32_eq : (box17503_12_gram1414_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a271a04121a0a980a940409872969276)) = box17503_12_gram1414_run32 := by decide +kernel

private def box17503_12_gram1414_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1414_run32.bind (run row17503Orientation.signs 5 0xa092905292a190a150a1))).map Grid.toRows)
private def box17503_12_gram1414_run40 : Option (Grid 11) := box17503_12_gram1414_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1414_run40_eq : (box17503_12_gram1414_run32.bind (run row17503Orientation.signs 5 0xa092905292a190a150a1)) = box17503_12_gram1414_run40 := by decide +kernel

private theorem box17503_12_gram1414_run : box17503_12_gram1412_right.bind (run row17503Orientation.signs 45 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a850a893849184908484a140a1a381a081) = box17503_12_gram1414_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a850a893849184908484a140a1a381a081 box17503_12_gram1414_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a8 box17503_12_gram1414_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0 box17503_12_gram1414_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276 box17503_12_gram1414_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a190a150a1a271a04121a0a980a940409872969276 box17503_12_gram1414_run32_eq (box17503_12_gram1414_run40_eq)))))

def box17503_12_gram1414 : Tree 11 := .close 45 0xa092905292a190a150a1a271a04121a0a980a940409872969276a28592859052725182a021a095a89276a2859285954397a17251a94182a021a0918375a154a1a251215093a853a851a850a893849184908484a140a1a381a081
private theorem box17503_12_gram1414_checked : box17503_12_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1412_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1414_run (by decide +kernel)

def box17503_12_gram1412 : Tree 11 := .split 9 0x4381a941903191a89384918484a143818031 8 10 (-56893837345843) box17503_12_gram1413 box17503_12_gram1414
private theorem box17503_12_gram1412_checked : box17503_12_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1408_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1412_run box17503_12_gram1412_left_eq box17503_12_gram1412_right_eq box17503_12_gram1413_checked box17503_12_gram1414_checked

def box17503_12_gram1408 : Tree 11 := .split 3 0x87a575a151a8 1 8 (187740317091245) box17503_12_gram1409 box17503_12_gram1412
private theorem box17503_12_gram1408_checked : box17503_12_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1398_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1408_run box17503_12_gram1408_left_eq box17503_12_gram1408_right_eq box17503_12_gram1409_checked box17503_12_gram1412_checked

def box17503_12_gram1398 : Tree 11 := .split 0 0x0 8 10 (-63107408756384) box17503_12_gram1399 box17503_12_gram1408
theorem box17503_12_gram1398_checked : box17503_12_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1397_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1398_run box17503_12_gram1398_left_eq box17503_12_gram1398_right_eq box17503_12_gram1399_checked box17503_12_gram1408_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
