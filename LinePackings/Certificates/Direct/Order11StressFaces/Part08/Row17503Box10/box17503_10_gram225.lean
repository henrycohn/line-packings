module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram145_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram225_run0 : Option (Grid 11) := box17503_10_gram225_run0Rows.map Grid.ofRows
private theorem box17503_10_gram225_run0_eq : (box17503_10_gram145_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram225_run0 := by decide +kernel

private theorem box17503_10_gram225_run : box17503_10_gram145_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram225_run0 :=
  box17503_10_gram225_run0_eq

private def box17503_10_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram225_run0 0 0 1 10 (73693011649733) false).map Grid.toRows)
private def box17503_10_gram225_left : Option (Grid 11) := box17503_10_gram225_leftRows.map Grid.ofRows
private theorem box17503_10_gram225_left_eq : splitChild? row17503Orientation.signs box17503_10_gram225_run0 0 0 1 10 (73693011649733) false = box17503_10_gram225_left := by decide +kernel

private def box17503_10_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram225_run0 0 0 1 10 (73693011649733) true).map Grid.toRows)
private def box17503_10_gram225_right : Option (Grid 11) := box17503_10_gram225_rightRows.map Grid.ofRows
private theorem box17503_10_gram225_right_eq : splitChild? row17503Orientation.signs box17503_10_gram225_run0 0 0 1 10 (73693011649733) true = box17503_10_gram225_right := by decide +kernel

private def box17503_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram225_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_10_gram226_run0 : Option (Grid 11) := box17503_10_gram226_run0Rows.map Grid.ofRows
private theorem box17503_10_gram226_run0_eq : (box17503_10_gram225_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_10_gram226_run0 := by decide +kernel

private theorem box17503_10_gram226_run : box17503_10_gram225_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_10_gram226_run0 :=
  box17503_10_gram226_run0_eq

private def box17503_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram226_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram226_left : Option (Grid 11) := box17503_10_gram226_leftRows.map Grid.ofRows
private theorem box17503_10_gram226_left_eq : splitChild? row17503Orientation.signs box17503_10_gram226_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram226_left := by decide +kernel

private def box17503_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram226_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram226_right : Option (Grid 11) := box17503_10_gram226_rightRows.map Grid.ofRows
private theorem box17503_10_gram226_right_eq : splitChild? row17503Orientation.signs box17503_10_gram226_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram226_right := by decide +kernel

private def box17503_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram226_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_10_gram227_run0 : Option (Grid 11) := box17503_10_gram227_run0Rows.map Grid.ofRows
private theorem box17503_10_gram227_run0_eq : (box17503_10_gram226_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_10_gram227_run0 := by decide +kernel

private theorem box17503_10_gram227_run : box17503_10_gram226_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_10_gram227_run0 :=
  box17503_10_gram227_run0_eq

private def box17503_10_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram227_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram227_left : Option (Grid 11) := box17503_10_gram227_leftRows.map Grid.ofRows
private theorem box17503_10_gram227_left_eq : splitChild? row17503Orientation.signs box17503_10_gram227_run0 0 0 1 8 (174642295447019) false = box17503_10_gram227_left := by decide +kernel

private def box17503_10_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram227_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram227_right : Option (Grid 11) := box17503_10_gram227_rightRows.map Grid.ofRows
private theorem box17503_10_gram227_right_eq : splitChild? row17503Orientation.signs box17503_10_gram227_run0 0 0 1 8 (174642295447019) true = box17503_10_gram227_right := by decide +kernel

private def box17503_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram227_left.bind (run row17503Orientation.signs 8 0x321090a121a0a04140314381718387a184a1a0818031))).map Grid.toRows)
private def box17503_10_gram228_run0 : Option (Grid 11) := box17503_10_gram228_run0Rows.map Grid.ofRows
private theorem box17503_10_gram228_run0_eq : (box17503_10_gram227_left.bind (run row17503Orientation.signs 8 0x321090a121a0a04140314381718387a184a1a0818031)) = box17503_10_gram228_run0 := by decide +kernel

private def box17503_10_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram228_run0.bind (run row17503Orientation.signs 3 0x321090a121a0))).map Grid.toRows)
private def box17503_10_gram228_run8 : Option (Grid 11) := box17503_10_gram228_run8Rows.map Grid.ofRows
private theorem box17503_10_gram228_run8_eq : (box17503_10_gram228_run0.bind (run row17503Orientation.signs 3 0x321090a121a0)) = box17503_10_gram228_run8 := by decide +kernel

private theorem box17503_10_gram228_run : box17503_10_gram227_left.bind (run row17503Orientation.signs 11 0x321090a121a0a04140314381718387a184a1a0818031) = box17503_10_gram228_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321090a121a0a04140314381718387a184a1a0818031 box17503_10_gram228_run0_eq (box17503_10_gram228_run8_eq)

private def box17503_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram228_run8 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram228_left : Option (Grid 11) := box17503_10_gram228_leftRows.map Grid.ofRows
private theorem box17503_10_gram228_left_eq : splitChild? row17503Orientation.signs box17503_10_gram228_run8 0 0 1 10 (61167687849076) false = box17503_10_gram228_left := by decide +kernel

private def box17503_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram228_run8 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram228_right : Option (Grid 11) := box17503_10_gram228_rightRows.map Grid.ofRows
private theorem box17503_10_gram228_right_eq : splitChild? row17503Orientation.signs box17503_10_gram228_run8 0 0 1 10 (61167687849076) true = box17503_10_gram228_right := by decide +kernel

private def box17503_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram228_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a1a04121a0a980))).map Grid.toRows)
private def box17503_10_gram229_run0 : Option (Grid 11) := box17503_10_gram229_run0Rows.map Grid.ofRows
private theorem box17503_10_gram229_run0_eq : (box17503_10_gram228_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a1a04121a0a980)) = box17503_10_gram229_run0 := by decide +kernel

private def box17503_10_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram229_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a980))).map Grid.toRows)
private def box17503_10_gram229_run8 : Option (Grid 11) := box17503_10_gram229_run8Rows.map Grid.ofRows
private theorem box17503_10_gram229_run8_eq : (box17503_10_gram229_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a980)) = box17503_10_gram229_run8 := by decide +kernel

private def box17503_10_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram229_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_10_gram229_run16 : Option (Grid 11) := box17503_10_gram229_run16Rows.map Grid.ofRows
private theorem box17503_10_gram229_run16_eq : (box17503_10_gram229_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_10_gram229_run16 := by decide +kernel

private theorem box17503_10_gram229_run : box17503_10_gram228_left.bind (run row17503Orientation.signs 19 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a1a04121a0a980) = box17503_10_gram229_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a1a04121a0a980 box17503_10_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a14381a27142a021a0a980 box17503_10_gram229_run8_eq (box17503_10_gram229_run16_eq))

def box17503_10_gram229 : Tree 11 := .close 19 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a1a04121a0a980
private theorem box17503_10_gram229_checked : box17503_10_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram228_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram229_run (by decide +kernel)

private def box17503_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram228_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296718397a187a184a192a140a1a081a941))).map Grid.toRows)
private def box17503_10_gram230_run0 : Option (Grid 11) := box17503_10_gram230_run0Rows.map Grid.ofRows
private theorem box17503_10_gram230_run0_eq : (box17503_10_gram228_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296718397a187a184a192a140a1a081a941)) = box17503_10_gram230_run0 := by decide +kernel

private def box17503_10_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram230_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296))).map Grid.toRows)
private def box17503_10_gram230_run8 : Option (Grid 11) := box17503_10_gram230_run8Rows.map Grid.ofRows
private theorem box17503_10_gram230_run8_eq : (box17503_10_gram230_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296)) = box17503_10_gram230_run8 := by decide +kernel

private def box17503_10_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram230_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a1))).map Grid.toRows)
private def box17503_10_gram230_run16 : Option (Grid 11) := box17503_10_gram230_run16Rows.map Grid.ofRows
private theorem box17503_10_gram230_run16_eq : (box17503_10_gram230_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a1)) = box17503_10_gram230_run16 := by decide +kernel

private def box17503_10_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram230_run16.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_10_gram230_run24 : Option (Grid 11) := box17503_10_gram230_run24Rows.map Grid.ofRows
private theorem box17503_10_gram230_run24_eq : (box17503_10_gram230_run16.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_10_gram230_run24 := by decide +kernel

private theorem box17503_10_gram230_run : box17503_10_gram228_right.bind (run row17503Orientation.signs 25 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296718397a187a184a192a140a1a081a941) = box17503_10_gram230_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296718397a187a184a192a140a1a081a941 box17503_10_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296 box17503_10_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a921a772969276a285824397a192a172a1 box17503_10_gram230_run16_eq (box17503_10_gram230_run24_eq)))

def box17503_10_gram230 : Tree 11 := .close 25 0x21a921a772969276a285824397a192a172a142a14381a271a94142a021a091a87296718397a187a184a192a140a1a081a941
private theorem box17503_10_gram230_checked : box17503_10_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram228_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram230_run (by decide +kernel)

def box17503_10_gram228 : Tree 11 := .split 11 0x321090a121a0a04140314381718387a184a1a0818031 1 10 (61167687849076) box17503_10_gram229 box17503_10_gram230
private theorem box17503_10_gram228_checked : box17503_10_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram227_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram228_run box17503_10_gram228_left_eq box17503_10_gram228_right_eq box17503_10_gram229_checked box17503_10_gram230_checked

private def box17503_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram227_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_10_gram231_run0 : Option (Grid 11) := box17503_10_gram231_run0Rows.map Grid.ofRows
private theorem box17503_10_gram231_run0_eq : (box17503_10_gram227_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_10_gram231_run0 := by decide +kernel

private theorem box17503_10_gram231_run : box17503_10_gram227_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_10_gram231_run0 :=
  box17503_10_gram231_run0_eq

def box17503_10_gram231 : Tree 11 := .close 2 0xa0848431
private theorem box17503_10_gram231_checked : box17503_10_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram227_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram231_run (by decide +kernel)

def box17503_10_gram227 : Tree 11 := .split 2 0xa94191a8 1 8 (174642295447019) box17503_10_gram228 box17503_10_gram231
private theorem box17503_10_gram227_checked : box17503_10_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram226_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram227_run box17503_10_gram227_left_eq box17503_10_gram227_right_eq box17503_10_gram228_checked box17503_10_gram231_checked

private theorem box17503_10_gram232_run : box17503_10_gram226_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram226_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram226_right

private def box17503_10_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram226_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram232_left : Option (Grid 11) := box17503_10_gram232_leftRows.map Grid.ofRows
private theorem box17503_10_gram232_left_eq : splitChild? row17503Orientation.signs box17503_10_gram226_right 0 0 1 8 (174642295447019) false = box17503_10_gram232_left := by decide +kernel

private def box17503_10_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram226_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram232_right : Option (Grid 11) := box17503_10_gram232_rightRows.map Grid.ofRows
private theorem box17503_10_gram232_right_eq : splitChild? row17503Orientation.signs box17503_10_gram226_right 0 0 1 8 (174642295447019) true = box17503_10_gram232_right := by decide +kernel

private def box17503_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram232_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_10_gram233_run0 : Option (Grid 11) := box17503_10_gram233_run0Rows.map Grid.ofRows
private theorem box17503_10_gram233_run0_eq : (box17503_10_gram232_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_10_gram233_run0 := by decide +kernel

private theorem box17503_10_gram233_run : box17503_10_gram232_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_10_gram233_run0 :=
  box17503_10_gram233_run0_eq

private def box17503_10_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram233_run0 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram233_left : Option (Grid 11) := box17503_10_gram233_leftRows.map Grid.ofRows
private theorem box17503_10_gram233_left_eq : splitChild? row17503Orientation.signs box17503_10_gram233_run0 0 0 1 10 (61167687849076) false = box17503_10_gram233_left := by decide +kernel

private def box17503_10_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram233_run0 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram233_right : Option (Grid 11) := box17503_10_gram233_rightRows.map Grid.ofRows
private theorem box17503_10_gram233_right_eq : splitChild? row17503Orientation.signs box17503_10_gram233_run0 0 0 1 10 (61167687849076) true = box17503_10_gram233_right := by decide +kernel

private def box17503_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram233_left.bind (run row17503Orientation.signs 5 0xa9419041918484a140a1))).map Grid.toRows)
private def box17503_10_gram234_run0 : Option (Grid 11) := box17503_10_gram234_run0Rows.map Grid.ofRows
private theorem box17503_10_gram234_run0_eq : (box17503_10_gram233_left.bind (run row17503Orientation.signs 5 0xa9419041918484a140a1)) = box17503_10_gram234_run0 := by decide +kernel

private theorem box17503_10_gram234_run : box17503_10_gram233_left.bind (run row17503Orientation.signs 5 0xa9419041918484a140a1) = box17503_10_gram234_run0 :=
  box17503_10_gram234_run0_eq

private def box17503_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram234_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram234_left : Option (Grid 11) := box17503_10_gram234_leftRows.map Grid.ofRows
private theorem box17503_10_gram234_left_eq : splitChild? row17503Orientation.signs box17503_10_gram234_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram234_left := by decide +kernel

private def box17503_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram234_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram234_right : Option (Grid 11) := box17503_10_gram234_rightRows.map Grid.ofRows
private theorem box17503_10_gram234_right_eq : splitChild? row17503Orientation.signs box17503_10_gram234_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram234_right := by decide +kernel

private def box17503_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram234_left.bind (run row17503Orientation.signs 6 0x90a1a04140314381918484a1))).map Grid.toRows)
private def box17503_10_gram235_run0 : Option (Grid 11) := box17503_10_gram235_run0Rows.map Grid.ofRows
private theorem box17503_10_gram235_run0_eq : (box17503_10_gram234_left.bind (run row17503Orientation.signs 6 0x90a1a04140314381918484a1)) = box17503_10_gram235_run0 := by decide +kernel

private theorem box17503_10_gram235_run : box17503_10_gram234_left.bind (run row17503Orientation.signs 6 0x90a1a04140314381918484a1) = box17503_10_gram235_run0 :=
  box17503_10_gram235_run0_eq

private def box17503_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram235_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram235_left : Option (Grid 11) := box17503_10_gram235_leftRows.map Grid.ofRows
private theorem box17503_10_gram235_left_eq : splitChild? row17503Orientation.signs box17503_10_gram235_run0 0 0 1 8 (162490318342379) false = box17503_10_gram235_left := by decide +kernel

private def box17503_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram235_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram235_right : Option (Grid 11) := box17503_10_gram235_rightRows.map Grid.ofRows
private theorem box17503_10_gram235_right_eq : splitChild? row17503Orientation.signs box17503_10_gram235_run0 0 0 1 8 (162490318342379) true = box17503_10_gram235_right := by decide +kernel

private def box17503_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram235_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_10_gram236_run0 : Option (Grid 11) := box17503_10_gram236_run0Rows.map Grid.ofRows
private theorem box17503_10_gram236_run0_eq : (box17503_10_gram235_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0a980512051a850a8a08190818031)) = box17503_10_gram236_run0 := by decide +kernel

private def box17503_10_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram236_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251))).map Grid.toRows)
private def box17503_10_gram236_run8 : Option (Grid 11) := box17503_10_gram236_run8Rows.map Grid.ofRows
private theorem box17503_10_gram236_run8_eq : (box17503_10_gram236_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251)) = box17503_10_gram236_run8 := by decide +kernel

private theorem box17503_10_gram236_run : box17503_10_gram235_left.bind (run row17503Orientation.signs 16 0x21a921a77296927697a192a172a1a25121a0a980512051a850a8a08190818031) = box17503_10_gram236_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a921a77296927697a192a172a1a25121a0a980512051a850a8a08190818031 box17503_10_gram236_run0_eq (box17503_10_gram236_run8_eq)

def box17503_10_gram236 : Tree 11 := .close 16 0x21a921a77296927697a192a172a1a25121a0a980512051a850a8a08190818031
private theorem box17503_10_gram236_checked : box17503_10_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram236_run (by decide +kernel)

private def box17503_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram235_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_10_gram237_run0 : Option (Grid 11) := box17503_10_gram237_run0Rows.map Grid.ofRows
private theorem box17503_10_gram237_run0_eq : (box17503_10_gram235_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8a08190818031)) = box17503_10_gram237_run0 := by decide +kernel

private def box17503_10_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram237_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_10_gram237_run8 : Option (Grid 11) := box17503_10_gram237_run8Rows.map Grid.ofRows
private theorem box17503_10_gram237_run8_eq : (box17503_10_gram237_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_10_gram237_run8 := by decide +kernel

private theorem box17503_10_gram237_run : box17503_10_gram235_right.bind (run row17503Orientation.signs 13 0x927697a192a172a1a25121a0a980512051a850a8a08190818031) = box17503_10_gram237_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a25121a0a980512051a850a8a08190818031 box17503_10_gram237_run0_eq (box17503_10_gram237_run8_eq)

def box17503_10_gram237 : Tree 11 := .close 13 0x927697a192a172a1a25121a0a980512051a850a8a08190818031
private theorem box17503_10_gram237_checked : box17503_10_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram237_run (by decide +kernel)

def box17503_10_gram235 : Tree 11 := .split 6 0x90a1a04140314381918484a1 1 8 (162490318342379) box17503_10_gram236 box17503_10_gram237
private theorem box17503_10_gram235_checked : box17503_10_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram234_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram235_run box17503_10_gram235_left_eq box17503_10_gram235_right_eq box17503_10_gram236_checked box17503_10_gram237_checked

private def box17503_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram234_right.bind (run row17503Orientation.signs 6 0x512050a8a285a04140314381))).map Grid.toRows)
private def box17503_10_gram238_run0 : Option (Grid 11) := box17503_10_gram238_run0Rows.map Grid.ofRows
private theorem box17503_10_gram238_run0_eq : (box17503_10_gram234_right.bind (run row17503Orientation.signs 6 0x512050a8a285a04140314381)) = box17503_10_gram238_run0 := by decide +kernel

private theorem box17503_10_gram238_run : box17503_10_gram234_right.bind (run row17503Orientation.signs 6 0x512050a8a285a04140314381) = box17503_10_gram238_run0 :=
  box17503_10_gram238_run0_eq

private def box17503_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram238_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram238_left : Option (Grid 11) := box17503_10_gram238_leftRows.map Grid.ofRows
private theorem box17503_10_gram238_left_eq : splitChild? row17503Orientation.signs box17503_10_gram238_run0 0 0 1 8 (162490318342379) false = box17503_10_gram238_left := by decide +kernel

private def box17503_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram238_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram238_right : Option (Grid 11) := box17503_10_gram238_rightRows.map Grid.ofRows
private theorem box17503_10_gram238_right_eq : splitChild? row17503Orientation.signs box17503_10_gram238_run0 0 0 1 8 (162490318342379) true = box17503_10_gram238_right := by decide +kernel

private def box17503_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram238_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram239_run0 : Option (Grid 11) := box17503_10_gram239_run0Rows.map Grid.ofRows
private theorem box17503_10_gram239_run0_eq : (box17503_10_gram238_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_10_gram239_run0 := by decide +kernel

private def box17503_10_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram239_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_10_gram239_run8 : Option (Grid 11) := box17503_10_gram239_run8Rows.map Grid.ofRows
private theorem box17503_10_gram239_run8_eq : (box17503_10_gram239_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_10_gram239_run8 := by decide +kernel

private theorem box17503_10_gram239_run : box17503_10_gram238_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_10_gram239_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031 box17503_10_gram239_run0_eq (box17503_10_gram239_run8_eq)

def box17503_10_gram239 : Tree 11 := .close 14 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_10_gram239_checked : box17503_10_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram239_run (by decide +kernel)

private def box17503_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram238_right.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031))).map Grid.toRows)
private def box17503_10_gram240_run0 : Option (Grid 11) := box17503_10_gram240_run0Rows.map Grid.ofRows
private theorem box17503_10_gram240_run0_eq : (box17503_10_gram238_right.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031)) = box17503_10_gram240_run0 := by decide +kernel

private def box17503_10_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram240_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a8))).map Grid.toRows)
private def box17503_10_gram240_run8 : Option (Grid 11) := box17503_10_gram240_run8Rows.map Grid.ofRows
private theorem box17503_10_gram240_run8_eq : (box17503_10_gram240_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a8)) = box17503_10_gram240_run8 := by decide +kernel

private def box17503_10_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram240_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a1))).map Grid.toRows)
private def box17503_10_gram240_run16 : Option (Grid 11) := box17503_10_gram240_run16Rows.map Grid.ofRows
private theorem box17503_10_gram240_run16_eq : (box17503_10_gram240_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a1)) = box17503_10_gram240_run16 := by decide +kernel

private theorem box17503_10_gram240_run : box17503_10_gram238_right.bind (run row17503Orientation.signs 24 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031) = box17503_10_gram240_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031 box17503_10_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a8 box17503_10_gram240_run8_eq (box17503_10_gram240_run16_eq))

def box17503_10_gram240 : Tree 11 := .close 24 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031
private theorem box17503_10_gram240_checked : box17503_10_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram240_run (by decide +kernel)

def box17503_10_gram238 : Tree 11 := .split 6 0x512050a8a285a04140314381 1 8 (162490318342379) box17503_10_gram239 box17503_10_gram240
private theorem box17503_10_gram238_checked : box17503_10_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram234_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram238_run box17503_10_gram238_left_eq box17503_10_gram238_right_eq box17503_10_gram239_checked box17503_10_gram240_checked

def box17503_10_gram234 : Tree 11 := .split 5 0xa9419041918484a140a1 8 10 (-161370278254331) box17503_10_gram235 box17503_10_gram238
private theorem box17503_10_gram234_checked : box17503_10_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram233_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram234_run box17503_10_gram234_left_eq box17503_10_gram234_right_eq box17503_10_gram235_checked box17503_10_gram238_checked

private def box17503_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram233_right.bind (run row17503Orientation.signs 8 0xa341a041403143819041918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram241_run0 : Option (Grid 11) := box17503_10_gram241_run0Rows.map Grid.ofRows
private theorem box17503_10_gram241_run0_eq : (box17503_10_gram233_right.bind (run row17503Orientation.signs 8 0xa341a041403143819041918484a140a1a081)) = box17503_10_gram241_run0 := by decide +kernel

private def box17503_10_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram241_run0.bind (run row17503Orientation.signs 1 0xa341))).map Grid.toRows)
private def box17503_10_gram241_run8 : Option (Grid 11) := box17503_10_gram241_run8Rows.map Grid.ofRows
private theorem box17503_10_gram241_run8_eq : (box17503_10_gram241_run0.bind (run row17503Orientation.signs 1 0xa341)) = box17503_10_gram241_run8 := by decide +kernel

private theorem box17503_10_gram241_run : box17503_10_gram233_right.bind (run row17503Orientation.signs 9 0xa341a041403143819041918484a140a1a081) = box17503_10_gram241_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa341a041403143819041918484a140a1a081 box17503_10_gram241_run0_eq (box17503_10_gram241_run8_eq)

private def box17503_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram241_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram241_left : Option (Grid 11) := box17503_10_gram241_leftRows.map Grid.ofRows
private theorem box17503_10_gram241_left_eq : splitChild? row17503Orientation.signs box17503_10_gram241_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram241_left := by decide +kernel

private def box17503_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram241_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram241_right : Option (Grid 11) := box17503_10_gram241_rightRows.map Grid.ofRows
private theorem box17503_10_gram241_right_eq : splitChild? row17503Orientation.signs box17503_10_gram241_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram241_right := by decide +kernel

private def box17503_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram241_left.bind (run row17503Orientation.signs 6 0xa04140314381a94191a884a1))).map Grid.toRows)
private def box17503_10_gram242_run0 : Option (Grid 11) := box17503_10_gram242_run0Rows.map Grid.ofRows
private theorem box17503_10_gram242_run0_eq : (box17503_10_gram241_left.bind (run row17503Orientation.signs 6 0xa04140314381a94191a884a1)) = box17503_10_gram242_run0 := by decide +kernel

private theorem box17503_10_gram242_run : box17503_10_gram241_left.bind (run row17503Orientation.signs 6 0xa04140314381a94191a884a1) = box17503_10_gram242_run0 :=
  box17503_10_gram242_run0_eq

private def box17503_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram242_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram242_left : Option (Grid 11) := box17503_10_gram242_leftRows.map Grid.ofRows
private theorem box17503_10_gram242_left_eq : splitChild? row17503Orientation.signs box17503_10_gram242_run0 0 0 1 8 (162490318342379) false = box17503_10_gram242_left := by decide +kernel

private def box17503_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram242_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram242_right : Option (Grid 11) := box17503_10_gram242_rightRows.map Grid.ofRows
private theorem box17503_10_gram242_right_eq : splitChild? row17503Orientation.signs box17503_10_gram242_run0 0 0 1 8 (162490318342379) true = box17503_10_gram242_right := by decide +kernel

private def box17503_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram242_left.bind (run row17503Orientation.signs 8 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a980512051a850a8718387a184a190a1a0818031))).map Grid.toRows)
private def box17503_10_gram243_run0 : Option (Grid 11) := box17503_10_gram243_run0Rows.map Grid.ofRows
private theorem box17503_10_gram243_run0_eq : (box17503_10_gram242_left.bind (run row17503Orientation.signs 8 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a980512051a850a8718387a184a190a1a0818031)) = box17503_10_gram243_run0 := by decide +kernel

private def box17503_10_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram243_run0.bind (run row17503Orientation.signs 8 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a9805120))).map Grid.toRows)
private def box17503_10_gram243_run8 : Option (Grid 11) := box17503_10_gram243_run8Rows.map Grid.ofRows
private theorem box17503_10_gram243_run8_eq : (box17503_10_gram243_run0.bind (run row17503Orientation.signs 8 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a9805120)) = box17503_10_gram243_run8 := by decide +kernel

private def box17503_10_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram243_run8.bind (run row17503Orientation.signs 8 0xa08550a2a271a251a041403121807296))).map Grid.toRows)
private def box17503_10_gram243_run16 : Option (Grid 11) := box17503_10_gram243_run16Rows.map Grid.ofRows
private theorem box17503_10_gram243_run16_eq : (box17503_10_gram243_run8.bind (run row17503Orientation.signs 8 0xa08550a2a271a251a041403121807296)) = box17503_10_gram243_run16 := by decide +kernel

private theorem box17503_10_gram243_run : box17503_10_gram242_left.bind (run row17503Orientation.signs 24 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a980512051a850a8718387a184a190a1a0818031) = box17503_10_gram243_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a980512051a850a8718387a184a190a1a0818031 box17503_10_gram243_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a9805120 box17503_10_gram243_run8_eq (box17503_10_gram243_run16_eq))

def box17503_10_gram243 : Tree 11 := .close 24 0xa08550a2a271a251a04140312180729682a597a192a14381a25121a0a980512051a850a8718387a184a190a1a0818031
private theorem box17503_10_gram243_checked : box17503_10_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram242_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram243_run (by decide +kernel)

private def box17503_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram242_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_10_gram244_run0 : Option (Grid 11) := box17503_10_gram244_run0Rows.map Grid.ofRows
private theorem box17503_10_gram244_run0_eq : (box17503_10_gram242_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031)) = box17503_10_gram244_run0 := by decide +kernel

private def box17503_10_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram244_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0))).map Grid.toRows)
private def box17503_10_gram244_run8 : Option (Grid 11) := box17503_10_gram244_run8Rows.map Grid.ofRows
private theorem box17503_10_gram244_run8_eq : (box17503_10_gram244_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0)) = box17503_10_gram244_run8 := by decide +kernel

private theorem box17503_10_gram244_run : box17503_10_gram242_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031) = box17503_10_gram244_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031 box17503_10_gram244_run0_eq (box17503_10_gram244_run8_eq)

def box17503_10_gram244 : Tree 11 := .close 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031
private theorem box17503_10_gram244_checked : box17503_10_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram242_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram244_run (by decide +kernel)

def box17503_10_gram242 : Tree 11 := .split 6 0xa04140314381a94191a884a1 1 8 (162490318342379) box17503_10_gram243 box17503_10_gram244
private theorem box17503_10_gram242_checked : box17503_10_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram241_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram242_run box17503_10_gram242_left_eq box17503_10_gram242_right_eq box17503_10_gram243_checked box17503_10_gram244_checked

private def box17503_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram241_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram245_run0 : Option (Grid 11) := box17503_10_gram245_run0Rows.map Grid.ofRows
private theorem box17503_10_gram245_run0_eq : (box17503_10_gram241_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram245_run0 := by decide +kernel

private theorem box17503_10_gram245_run : box17503_10_gram241_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_10_gram245_run0 :=
  box17503_10_gram245_run0_eq

private def box17503_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram245_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram245_left : Option (Grid 11) := box17503_10_gram245_leftRows.map Grid.ofRows
private theorem box17503_10_gram245_left_eq : splitChild? row17503Orientation.signs box17503_10_gram245_run0 0 0 1 8 (162490318342379) false = box17503_10_gram245_left := by decide +kernel

private def box17503_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram245_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram245_right : Option (Grid 11) := box17503_10_gram245_rightRows.map Grid.ofRows
private theorem box17503_10_gram245_right_eq : splitChild? row17503Orientation.signs box17503_10_gram245_run0 0 0 1 8 (162490318342379) true = box17503_10_gram245_right := by decide +kernel

private def box17503_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram245_left.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram246_run0 : Option (Grid 11) := box17503_10_gram246_run0Rows.map Grid.ofRows
private theorem box17503_10_gram246_run0_eq : (box17503_10_gram245_left.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a381a0818031)) = box17503_10_gram246_run0 := by decide +kernel

private def box17503_10_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram246_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a8))).map Grid.toRows)
private def box17503_10_gram246_run8 : Option (Grid 11) := box17503_10_gram246_run8Rows.map Grid.ofRows
private theorem box17503_10_gram246_run8_eq : (box17503_10_gram246_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a8)) = box17503_10_gram246_run8 := by decide +kernel

private def box17503_10_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram246_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a87296927682a5a28597a1))).map Grid.toRows)
private def box17503_10_gram246_run16 : Option (Grid 11) := box17503_10_gram246_run16Rows.map Grid.ofRows
private theorem box17503_10_gram246_run16_eq : (box17503_10_gram246_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a87296927682a5a28597a1)) = box17503_10_gram246_run16 := by decide +kernel

private def box17503_10_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram246_run16.bind (run row17503Orientation.signs 4 0xa271a25121305120))).map Grid.toRows)
private def box17503_10_gram246_run24 : Option (Grid 11) := box17503_10_gram246_run24Rows.map Grid.ofRows
private theorem box17503_10_gram246_run24_eq : (box17503_10_gram246_run16.bind (run row17503Orientation.signs 4 0xa271a25121305120)) = box17503_10_gram246_run24 := by decide +kernel

private theorem box17503_10_gram246_run : box17503_10_gram245_left.bind (run row17503Orientation.signs 28 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a381a0818031) = box17503_10_gram246_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a381a0818031 box17503_10_gram246_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a8 box17503_10_gram246_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa271a25121305120321021a932a87296927682a5a28597a1 box17503_10_gram246_run16_eq (box17503_10_gram246_run24_eq)))

def box17503_10_gram246 : Tree 11 := .close 28 0xa271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a381a0818031
private theorem box17503_10_gram246_checked : box17503_10_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram246_run (by decide +kernel)

private def box17503_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram245_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a850a890a1a981a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram247_run0 : Option (Grid 11) := box17503_10_gram247_run0Rows.map Grid.ofRows
private theorem box17503_10_gram247_run0_eq : (box17503_10_gram245_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a850a890a1a981a3814381a08184318031)) = box17503_10_gram247_run0 := by decide +kernel

private def box17503_10_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram247_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_10_gram247_run8 : Option (Grid 11) := box17503_10_gram247_run8Rows.map Grid.ofRows
private theorem box17503_10_gram247_run8_eq : (box17503_10_gram247_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a8)) = box17503_10_gram247_run8 := by decide +kernel

private def box17503_10_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram247_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081))).map Grid.toRows)
private def box17503_10_gram247_run16 : Option (Grid 11) := box17503_10_gram247_run16Rows.map Grid.ofRows
private theorem box17503_10_gram247_run16_eq : (box17503_10_gram247_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081)) = box17503_10_gram247_run16 := by decide +kernel

private def box17503_10_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram247_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a851987296))).map Grid.toRows)
private def box17503_10_gram247_run24 : Option (Grid 11) := box17503_10_gram247_run24Rows.map Grid.ofRows
private theorem box17503_10_gram247_run24_eq : (box17503_10_gram247_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a851987296)) = box17503_10_gram247_run24 := by decide +kernel

private def box17503_10_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram247_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271))).map Grid.toRows)
private def box17503_10_gram247_run32 : Option (Grid 11) := box17503_10_gram247_run32Rows.map Grid.ofRows
private theorem box17503_10_gram247_run32_eq : (box17503_10_gram247_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a271)) = box17503_10_gram247_run32 := by decide +kernel

private def box17503_10_gram247_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram247_run32.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_10_gram247_run40 : Option (Grid 11) := box17503_10_gram247_run40Rows.map Grid.ofRows
private theorem box17503_10_gram247_run40_eq : (box17503_10_gram247_run32.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_10_gram247_run40 := by decide +kernel

private theorem box17503_10_gram247_run : box17503_10_gram245_right.bind (run row17503Orientation.signs 42 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a850a890a1a981a3814381a08184318031) = box17503_10_gram247_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a850a890a1a981a3814381a08184318031 box17503_10_gram247_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a8 box17503_10_gram247_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081 box17503_10_gram247_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a851987296 box17503_10_gram247_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285976297a192a172a1a271 box17503_10_gram247_run32_eq (box17503_10_gram247_run40_eq)))))

def box17503_10_gram247 : Tree 11 := .close 42 0x21a7219772969276a285976297a192a172a1a271a251823121a0a980321051a8519872969276954397a154a192a172a193819081a941a041403121a0512053a891a851a850a890a1a981a3814381a08184318031
private theorem box17503_10_gram247_checked : box17503_10_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram245_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram247_run (by decide +kernel)

def box17503_10_gram245 : Tree 11 := .split 1 0xa285 1 8 (162490318342379) box17503_10_gram246 box17503_10_gram247
private theorem box17503_10_gram245_checked : box17503_10_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram241_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram245_run box17503_10_gram245_left_eq box17503_10_gram245_right_eq box17503_10_gram246_checked box17503_10_gram247_checked

def box17503_10_gram241 : Tree 11 := .split 9 0xa341a041403143819041918484a140a1a081 8 10 (-161370278254331) box17503_10_gram242 box17503_10_gram245
private theorem box17503_10_gram241_checked : box17503_10_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram233_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram241_run box17503_10_gram241_left_eq box17503_10_gram241_right_eq box17503_10_gram242_checked box17503_10_gram245_checked

def box17503_10_gram233 : Tree 11 := .split 2 0xa0818031 1 10 (61167687849076) box17503_10_gram234 box17503_10_gram241
private theorem box17503_10_gram233_checked : box17503_10_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram232_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram233_run box17503_10_gram233_left_eq box17503_10_gram233_right_eq box17503_10_gram234_checked box17503_10_gram241_checked

private def box17503_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram232_right.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031))).map Grid.toRows)
private def box17503_10_gram248_run0 : Option (Grid 11) := box17503_10_gram248_run0Rows.map Grid.ofRows
private theorem box17503_10_gram248_run0_eq : (box17503_10_gram232_right.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031)) = box17503_10_gram248_run0 := by decide +kernel

private def box17503_10_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram248_run0.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381))).map Grid.toRows)
private def box17503_10_gram248_run8 : Option (Grid 11) := box17503_10_gram248_run8Rows.map Grid.ofRows
private theorem box17503_10_gram248_run8_eq : (box17503_10_gram248_run0.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381)) = box17503_10_gram248_run8 := by decide +kernel

private theorem box17503_10_gram248_run : box17503_10_gram232_right.bind (run row17503Orientation.signs 16 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031) = box17503_10_gram248_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031 box17503_10_gram248_run0_eq (box17503_10_gram248_run8_eq)

private def box17503_10_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram248_run8 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram248_left : Option (Grid 11) := box17503_10_gram248_leftRows.map Grid.ofRows
private theorem box17503_10_gram248_left_eq : splitChild? row17503Orientation.signs box17503_10_gram248_run8 0 0 1 10 (61167687849076) false = box17503_10_gram248_left := by decide +kernel

private def box17503_10_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram248_run8 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram248_right : Option (Grid 11) := box17503_10_gram248_rightRows.map Grid.ofRows
private theorem box17503_10_gram248_right_eq : splitChild? row17503Orientation.signs box17503_10_gram248_run8 0 0 1 10 (61167687849076) true = box17503_10_gram248_right := by decide +kernel

private def box17503_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram248_left.bind (run row17503Orientation.signs 8 0x823132802130321032a882a5a285a271823121a0a3103210729697a192a1a04121a0))).map Grid.toRows)
private def box17503_10_gram249_run0 : Option (Grid 11) := box17503_10_gram249_run0Rows.map Grid.ofRows
private theorem box17503_10_gram249_run0_eq : (box17503_10_gram248_left.bind (run row17503Orientation.signs 8 0x823132802130321032a882a5a285a271823121a0a3103210729697a192a1a04121a0)) = box17503_10_gram249_run0 := by decide +kernel

private def box17503_10_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram249_run0.bind (run row17503Orientation.signs 8 0x823132802130321032a882a5a285a2718231))).map Grid.toRows)
private def box17503_10_gram249_run8 : Option (Grid 11) := box17503_10_gram249_run8Rows.map Grid.ofRows
private theorem box17503_10_gram249_run8_eq : (box17503_10_gram249_run0.bind (run row17503Orientation.signs 8 0x823132802130321032a882a5a285a2718231)) = box17503_10_gram249_run8 := by decide +kernel

private def box17503_10_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram249_run8.bind (run row17503Orientation.signs 1 0x8231))).map Grid.toRows)
private def box17503_10_gram249_run16 : Option (Grid 11) := box17503_10_gram249_run16Rows.map Grid.ofRows
private theorem box17503_10_gram249_run16_eq : (box17503_10_gram249_run8.bind (run row17503Orientation.signs 1 0x8231)) = box17503_10_gram249_run16 := by decide +kernel

private theorem box17503_10_gram249_run : box17503_10_gram248_left.bind (run row17503Orientation.signs 17 0x823132802130321032a882a5a285a271823121a0a3103210729697a192a1a04121a0) = box17503_10_gram249_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x823132802130321032a882a5a285a271823121a0a3103210729697a192a1a04121a0 box17503_10_gram249_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x823132802130321032a882a5a285a2718231 box17503_10_gram249_run8_eq (box17503_10_gram249_run16_eq))

def box17503_10_gram249 : Tree 11 := .close 17 0x823132802130321032a882a5a285a271823121a0a3103210729697a192a1a04121a0
private theorem box17503_10_gram249_checked : box17503_10_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram248_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram249_run (by decide +kernel)

private def box17503_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram248_right.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a172a1a271a941823121a091a8729697a192a1a081a941))).map Grid.toRows)
private def box17503_10_gram250_run0 : Option (Grid 11) := box17503_10_gram250_run0Rows.map Grid.ofRows
private theorem box17503_10_gram250_run0_eq : (box17503_10_gram248_right.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a172a1a271a941823121a091a8729697a192a1a081a941)) = box17503_10_gram250_run0 := by decide +kernel

private def box17503_10_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram250_run0.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a172a1a271a941))).map Grid.toRows)
private def box17503_10_gram250_run8 : Option (Grid 11) := box17503_10_gram250_run8Rows.map Grid.ofRows
private theorem box17503_10_gram250_run8_eq : (box17503_10_gram250_run0.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a172a1a271a941)) = box17503_10_gram250_run8 := by decide +kernel

private def box17503_10_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram250_run8.bind (run row17503Orientation.signs 4 0xa852a27182313210))).map Grid.toRows)
private def box17503_10_gram250_run16 : Option (Grid 11) := box17503_10_gram250_run16Rows.map Grid.ofRows
private theorem box17503_10_gram250_run16_eq : (box17503_10_gram250_run8.bind (run row17503Orientation.signs 4 0xa852a27182313210)) = box17503_10_gram250_run16 := by decide +kernel

private theorem box17503_10_gram250_run : box17503_10_gram248_right.bind (run row17503Orientation.signs 20 0xa852a2718231321021a7729682a5a28592a172a1a271a941823121a091a8729697a192a1a081a941) = box17503_10_gram250_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa852a2718231321021a7729682a5a28592a172a1a271a941823121a091a8729697a192a1a081a941 box17503_10_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a2718231321021a7729682a5a28592a172a1a271a941 box17503_10_gram250_run8_eq (box17503_10_gram250_run16_eq))

def box17503_10_gram250 : Tree 11 := .close 20 0xa852a2718231321021a7729682a5a28592a172a1a271a941823121a091a8729697a192a1a081a941
private theorem box17503_10_gram250_checked : box17503_10_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram248_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram250_run (by decide +kernel)

def box17503_10_gram248 : Tree 11 := .split 16 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031 1 10 (61167687849076) box17503_10_gram249 box17503_10_gram250
private theorem box17503_10_gram248_checked : box17503_10_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram232_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram248_run box17503_10_gram248_left_eq box17503_10_gram248_right_eq box17503_10_gram249_checked box17503_10_gram250_checked

def box17503_10_gram232 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram233 box17503_10_gram248
private theorem box17503_10_gram232_checked : box17503_10_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram226_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram232_run box17503_10_gram232_left_eq box17503_10_gram232_right_eq box17503_10_gram233_checked box17503_10_gram248_checked

def box17503_10_gram226 : Tree 11 := .split 1 0x9041 8 10 (-173895602054987) box17503_10_gram227 box17503_10_gram232
private theorem box17503_10_gram226_checked : box17503_10_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram225_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram226_run box17503_10_gram226_left_eq box17503_10_gram226_right_eq box17503_10_gram227_checked box17503_10_gram232_checked

private theorem box17503_10_gram251_run : box17503_10_gram225_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram225_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram225_right

private def box17503_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram225_right 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram251_left : Option (Grid 11) := box17503_10_gram251_leftRows.map Grid.ofRows
private theorem box17503_10_gram251_left_eq : splitChild? row17503Orientation.signs box17503_10_gram225_right 0 0 8 10 (-173895602054987) false = box17503_10_gram251_left := by decide +kernel

private def box17503_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram225_right 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram251_right : Option (Grid 11) := box17503_10_gram251_rightRows.map Grid.ofRows
private theorem box17503_10_gram251_right_eq : splitChild? row17503Orientation.signs box17503_10_gram225_right 0 0 8 10 (-173895602054987) true = box17503_10_gram251_right := by decide +kernel

private def box17503_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram251_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a964a981a961a9a69797a1a941934191a8))).map Grid.toRows)
private def box17503_10_gram252_run0 : Option (Grid 11) := box17503_10_gram252_run0Rows.map Grid.ofRows
private theorem box17503_10_gram252_run0_eq : (box17503_10_gram251_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a964a981a961a9a69797a1a941934191a8)) = box17503_10_gram252_run0 := by decide +kernel

private def box17503_10_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram252_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a9))).map Grid.toRows)
private def box17503_10_gram252_run8 : Option (Grid 11) := box17503_10_gram252_run8Rows.map Grid.ofRows
private theorem box17503_10_gram252_run8_eq : (box17503_10_gram252_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a9)) = box17503_10_gram252_run8 := by decide +kernel

private def box17503_10_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram252_run8.bind (run row17503Orientation.signs 7 0x61a9a67161a9a67161a9a67161a9))).map Grid.toRows)
private def box17503_10_gram252_run16 : Option (Grid 11) := box17503_10_gram252_run16Rows.map Grid.ofRows
private theorem box17503_10_gram252_run16_eq : (box17503_10_gram252_run8.bind (run row17503Orientation.signs 7 0x61a9a67161a9a67161a9a67161a9)) = box17503_10_gram252_run16 := by decide +kernel

private theorem box17503_10_gram252_run : box17503_10_gram251_left.bind (run row17503Orientation.signs 23 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a964a981a961a9a69797a1a941934191a8) = box17503_10_gram252_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a964a981a961a9a69797a1a941934191a8 box17503_10_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a9 box17503_10_gram252_run8_eq (box17503_10_gram252_run16_eq))

private def box17503_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram252_run16 0 0 1 8 (169807577372071) false).map Grid.toRows)
private def box17503_10_gram252_left : Option (Grid 11) := box17503_10_gram252_leftRows.map Grid.ofRows
private theorem box17503_10_gram252_left_eq : splitChild? row17503Orientation.signs box17503_10_gram252_run16 0 0 1 8 (169807577372071) false = box17503_10_gram252_left := by decide +kernel

private def box17503_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram252_run16 0 0 1 8 (169807577372071) true).map Grid.toRows)
private def box17503_10_gram252_right : Option (Grid 11) := box17503_10_gram252_rightRows.map Grid.ofRows
private theorem box17503_10_gram252_right_eq : splitChild? row17503Orientation.signs box17503_10_gram252_run16 0 0 1 8 (169807577372071) true = box17503_10_gram252_right := by decide +kernel

private def box17503_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram252_left.bind (run row17503Orientation.signs 8 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a061a9a084718384a14381a081a6718031))).map Grid.toRows)
private def box17503_10_gram253_run0 : Option (Grid 11) := box17503_10_gram253_run0Rows.map Grid.ofRows
private theorem box17503_10_gram253_run0_eq : (box17503_10_gram252_left.bind (run row17503Orientation.signs 8 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a061a9a084718384a14381a081a6718031)) = box17503_10_gram253_run0 := by decide +kernel

private def box17503_10_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram253_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a0))).map Grid.toRows)
private def box17503_10_gram253_run8 : Option (Grid 11) := box17503_10_gram253_run8Rows.map Grid.ofRows
private theorem box17503_10_gram253_run8_eq : (box17503_10_gram253_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a0)) = box17503_10_gram253_run8 := by decide +kernel

private def box17503_10_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram253_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a271726142a021a03210))).map Grid.toRows)
private def box17503_10_gram253_run16 : Option (Grid 11) := box17503_10_gram253_run16Rows.map Grid.ofRows
private theorem box17503_10_gram253_run16_eq : (box17503_10_gram253_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a271726142a021a03210)) = box17503_10_gram253_run16 := by decide +kernel

private theorem box17503_10_gram253_run : box17503_10_gram252_left.bind (run row17503Orientation.signs 24 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a061a9a084718384a14381a081a6718031) = box17503_10_gram253_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a061a9a084718384a14381a081a6718031 box17503_10_gram253_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a0 box17503_10_gram253_run8_eq (box17503_10_gram253_run16_eq))

def box17503_10_gram253 : Tree 11 := .close 24 0xa285824342a1a271726142a021a0321061a9a29692a14381a671a041403121a061a9a084718384a14381a081a6718031
private theorem box17503_10_gram253_checked : box17503_10_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram252_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram253_run (by decide +kernel)

private def box17503_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram252_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram254_run0 : Option (Grid 11) := box17503_10_gram254_run0Rows.map Grid.ofRows
private theorem box17503_10_gram254_run0_eq : (box17503_10_gram252_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram254_run0 := by decide +kernel

private theorem box17503_10_gram254_run : box17503_10_gram252_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram254_run0 :=
  box17503_10_gram254_run0_eq

def box17503_10_gram254 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram254_checked : box17503_10_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram252_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram254_run (by decide +kernel)

def box17503_10_gram252 : Tree 11 := .split 23 0x61a9a67161a9a67161a9a67161a9a67140316194718387a14391938184a964a981a961a9a69797a1a941934191a8 1 8 (169807577372071) box17503_10_gram253 box17503_10_gram254
private theorem box17503_10_gram252_checked : box17503_10_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram252_run box17503_10_gram252_left_eq box17503_10_gram252_right_eq box17503_10_gram253_checked box17503_10_gram254_checked

private def box17503_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram251_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5))).map Grid.toRows)
private def box17503_10_gram255_run0 : Option (Grid 11) := box17503_10_gram255_run0Rows.map Grid.ofRows
private theorem box17503_10_gram255_run0_eq : (box17503_10_gram251_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5)) = box17503_10_gram255_run0 := by decide +kernel

private theorem box17503_10_gram255_run : box17503_10_gram251_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5) = box17503_10_gram255_run0 :=
  box17503_10_gram255_run0_eq

private def box17503_10_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram255_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram255_left : Option (Grid 11) := box17503_10_gram255_leftRows.map Grid.ofRows
private theorem box17503_10_gram255_left_eq : splitChild? row17503Orientation.signs box17503_10_gram255_run0 0 0 1 8 (174642295447019) false = box17503_10_gram255_left := by decide +kernel

private def box17503_10_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram255_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram255_right : Option (Grid 11) := box17503_10_gram255_rightRows.map Grid.ofRows
private theorem box17503_10_gram255_right_eq : splitChild? row17503Orientation.signs box17503_10_gram255_run0 0 0 1 8 (174642295447019) true = box17503_10_gram255_right := by decide +kernel

private def box17503_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram255_left.bind (run row17503Orientation.signs 3 0x438184a18031))).map Grid.toRows)
private def box17503_10_gram256_run0 : Option (Grid 11) := box17503_10_gram256_run0Rows.map Grid.ofRows
private theorem box17503_10_gram256_run0_eq : (box17503_10_gram255_left.bind (run row17503Orientation.signs 3 0x438184a18031)) = box17503_10_gram256_run0 := by decide +kernel

private theorem box17503_10_gram256_run : box17503_10_gram255_left.bind (run row17503Orientation.signs 3 0x438184a18031) = box17503_10_gram256_run0 :=
  box17503_10_gram256_run0_eq

private def box17503_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram256_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram256_left : Option (Grid 11) := box17503_10_gram256_leftRows.map Grid.ofRows
private theorem box17503_10_gram256_left_eq : splitChild? row17503Orientation.signs box17503_10_gram256_run0 0 0 1 10 (86218335450390) false = box17503_10_gram256_left := by decide +kernel

private def box17503_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram256_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram256_right : Option (Grid 11) := box17503_10_gram256_rightRows.map Grid.ofRows
private theorem box17503_10_gram256_right_eq : splitChild? row17503Orientation.signs box17503_10_gram256_run0 0 0 1 10 (86218335450390) true = box17503_10_gram256_right := by decide +kernel

private def box17503_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram256_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_10_gram257_run0 : Option (Grid 11) := box17503_10_gram257_run0Rows.map Grid.ofRows
private theorem box17503_10_gram257_run0_eq : (box17503_10_gram256_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_10_gram257_run0 := by decide +kernel

private theorem box17503_10_gram257_run : box17503_10_gram256_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_10_gram257_run0 :=
  box17503_10_gram257_run0_eq

private def box17503_10_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram257_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram257_left : Option (Grid 11) := box17503_10_gram257_leftRows.map Grid.ofRows
private theorem box17503_10_gram257_left_eq : splitChild? row17503Orientation.signs box17503_10_gram257_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram257_left := by decide +kernel

private def box17503_10_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram257_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram257_right : Option (Grid 11) := box17503_10_gram257_rightRows.map Grid.ofRows
private theorem box17503_10_gram257_right_eq : splitChild? row17503Orientation.signs box17503_10_gram257_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram257_right := by decide +kernel

private def box17503_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram257_left.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a053a891a87483718387a184a140a1a081))).map Grid.toRows)
private def box17503_10_gram258_run0 : Option (Grid 11) := box17503_10_gram258_run0Rows.map Grid.ofRows
private theorem box17503_10_gram258_run0_eq : (box17503_10_gram257_left.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a053a891a87483718387a184a140a1a081)) = box17503_10_gram258_run0 := by decide +kernel

private def box17503_10_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram258_run0.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a0))).map Grid.toRows)
private def box17503_10_gram258_run8 : Option (Grid 11) := box17503_10_gram258_run8Rows.map Grid.ofRows
private theorem box17503_10_gram258_run8_eq : (box17503_10_gram258_run0.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a0)) = box17503_10_gram258_run8 := by decide +kernel

private def box17503_10_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram258_run8.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a385))).map Grid.toRows)
private def box17503_10_gram258_run16 : Option (Grid 11) := box17503_10_gram258_run16Rows.map Grid.ofRows
private theorem box17503_10_gram258_run16_eq : (box17503_10_gram258_run8.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a385)) = box17503_10_gram258_run16 := by decide +kernel

private def box17503_10_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram258_run16.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a1))).map Grid.toRows)
private def box17503_10_gram258_run24 : Option (Grid 11) := box17503_10_gram258_run24Rows.map Grid.ofRows
private theorem box17503_10_gram258_run24_eq : (box17503_10_gram258_run16.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a1)) = box17503_10_gram258_run24 := by decide +kernel

private def box17503_10_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram258_run24.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a24182318721))).map Grid.toRows)
private def box17503_10_gram258_run32 : Option (Grid 11) := box17503_10_gram258_run32Rows.map Grid.ofRows
private theorem box17503_10_gram258_run32_eq : (box17503_10_gram258_run24.bind (run row17503Orientation.signs 8 0xa28582738762864272a13281a271a24182318721)) = box17503_10_gram258_run32 := by decide +kernel

private def box17503_10_gram258_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram258_run32.bind (run row17503Orientation.signs 2 0xa2858273))).map Grid.toRows)
private def box17503_10_gram258_run40 : Option (Grid 11) := box17503_10_gram258_run40Rows.map Grid.ofRows
private theorem box17503_10_gram258_run40_eq : (box17503_10_gram258_run32.bind (run row17503Orientation.signs 2 0xa2858273)) = box17503_10_gram258_run40 := by decide +kernel

private theorem box17503_10_gram258_run : box17503_10_gram257_left.bind (run row17503Orientation.signs 42 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a053a891a87483718387a184a140a1a081) = box17503_10_gram258_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a053a891a87483718387a184a140a1a081 box17503_10_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a0 box17503_10_gram258_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a385 box17503_10_gram258_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a1 box17503_10_gram258_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582738762864272a13281a271a24182318721 box17503_10_gram258_run32_eq (box17503_10_gram258_run40_eq)))))

def box17503_10_gram258 : Tree 11 := .close 42 0xa28582738762864272a13281a271a241823187214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a053a891a87483718387a184a140a1a081
private theorem box17503_10_gram258_checked : box17503_10_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram257_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram258_run (by decide +kernel)

private def box17503_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram257_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_10_gram259_run0 : Option (Grid 11) := box17503_10_gram259_run0Rows.map Grid.ofRows
private theorem box17503_10_gram259_run0_eq : (box17503_10_gram257_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_10_gram259_run0 := by decide +kernel

private theorem box17503_10_gram259_run : box17503_10_gram257_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_10_gram259_run0 :=
  box17503_10_gram259_run0_eq

private def box17503_10_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram259_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram259_left : Option (Grid 11) := box17503_10_gram259_leftRows.map Grid.ofRows
private theorem box17503_10_gram259_left_eq : splitChild? row17503Orientation.signs box17503_10_gram259_run0 0 0 1 8 (162490318342379) false = box17503_10_gram259_left := by decide +kernel

private def box17503_10_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram259_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram259_right : Option (Grid 11) := box17503_10_gram259_rightRows.map Grid.ofRows
private theorem box17503_10_gram259_right_eq : splitChild? row17503Orientation.signs box17503_10_gram259_run0 0 0 1 8 (162490318342379) true = box17503_10_gram259_right := by decide +kernel

private def box17503_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram259_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a897a1a081a0414031718387a143818031))).map Grid.toRows)
private def box17503_10_gram260_run0 : Option (Grid 11) := box17503_10_gram260_run0Rows.map Grid.ofRows
private theorem box17503_10_gram260_run0_eq : (box17503_10_gram259_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a897a1a081a0414031718387a143818031)) = box17503_10_gram260_run0 := by decide +kernel

private def box17503_10_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram260_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a8))).map Grid.toRows)
private def box17503_10_gram260_run8 : Option (Grid 11) := box17503_10_gram260_run8Rows.map Grid.ofRows
private theorem box17503_10_gram260_run8_eq : (box17503_10_gram260_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a8)) = box17503_10_gram260_run8 := by decide +kernel

private def box17503_10_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram260_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592a172a1))).map Grid.toRows)
private def box17503_10_gram260_run16 : Option (Grid 11) := box17503_10_gram260_run16Rows.map Grid.ofRows
private theorem box17503_10_gram260_run16_eq : (box17503_10_gram260_run8.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592a172a1)) = box17503_10_gram260_run16 := by decide +kernel

private theorem box17503_10_gram260_run : box17503_10_gram259_left.bind (run row17503Orientation.signs 23 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a897a1a081a0414031718387a143818031) = box17503_10_gram260_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a897a1a081a0414031718387a143818031 box17503_10_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a8 box17503_10_gram260_run8_eq (box17503_10_gram260_run16_eq))

def box17503_10_gram260 : Tree 11 := .close 23 0x21a921a772969276a28592a172a1a25182312180321051a821a0512050a897a1a081a0414031718387a143818031
private theorem box17503_10_gram260_checked : box17503_10_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram259_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram260_run (by decide +kernel)

private def box17503_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram259_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8718387a184a140a14381a08184318031))).map Grid.toRows)
private def box17503_10_gram261_run0 : Option (Grid 11) := box17503_10_gram261_run0Rows.map Grid.ofRows
private theorem box17503_10_gram261_run0_eq : (box17503_10_gram259_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8718387a184a140a14381a08184318031)) = box17503_10_gram261_run0 := by decide +kernel

private def box17503_10_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram261_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8))).map Grid.toRows)
private def box17503_10_gram261_run8 : Option (Grid 11) := box17503_10_gram261_run8Rows.map Grid.ofRows
private theorem box17503_10_gram261_run8_eq : (box17503_10_gram261_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8)) = box17503_10_gram261_run8 := by decide +kernel

private def box17503_10_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram261_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041))).map Grid.toRows)
private def box17503_10_gram261_run16 : Option (Grid 11) := box17503_10_gram261_run16Rows.map Grid.ofRows
private theorem box17503_10_gram261_run16_eq : (box17503_10_gram261_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041)) = box17503_10_gram261_run16 := by decide +kernel

private def box17503_10_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram261_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296))).map Grid.toRows)
private def box17503_10_gram261_run24 : Option (Grid 11) := box17503_10_gram261_run24Rows.map Grid.ofRows
private theorem box17503_10_gram261_run24_eq : (box17503_10_gram261_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25121a0321051987296)) = box17503_10_gram261_run24 := by decide +kernel

private def box17503_10_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram261_run24.bind (run row17503Orientation.signs 4 0x21a77296a2858243))).map Grid.toRows)
private def box17503_10_gram261_run32 : Option (Grid 11) := box17503_10_gram261_run32Rows.map Grid.ofRows
private theorem box17503_10_gram261_run32_eq : (box17503_10_gram261_run24.bind (run row17503Orientation.signs 4 0x21a77296a2858243)) = box17503_10_gram261_run32 := by decide +kernel

private theorem box17503_10_gram261_run : box17503_10_gram259_right.bind (run row17503Orientation.signs 36 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8718387a184a140a14381a08184318031) = box17503_10_gram261_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8718387a184a140a14381a08184318031 box17503_10_gram261_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8 box17503_10_gram261_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041 box17503_10_gram261_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a285824392a142a1a271a25121a0321051987296 box17503_10_gram261_run24_eq (box17503_10_gram261_run32_eq))))

def box17503_10_gram261 : Tree 11 := .close 36 0x21a77296a285824392a142a1a271a25121a0321051987296954397a154a192a193814381a941a041403142a021a0512053a891a851a850a8718387a184a140a14381a08184318031
private theorem box17503_10_gram261_checked : box17503_10_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram259_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram261_run (by decide +kernel)

def box17503_10_gram259 : Tree 11 := .split 2 0xa94191a8 1 8 (162490318342379) box17503_10_gram260 box17503_10_gram261
private theorem box17503_10_gram259_checked : box17503_10_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram257_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram259_run box17503_10_gram259_left_eq box17503_10_gram259_right_eq box17503_10_gram260_checked box17503_10_gram261_checked

def box17503_10_gram257 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-161370278254331) box17503_10_gram258 box17503_10_gram259
private theorem box17503_10_gram257_checked : box17503_10_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram257_run box17503_10_gram257_left_eq box17503_10_gram257_right_eq box17503_10_gram258_checked box17503_10_gram259_checked

private def box17503_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram256_right.bind (run row17503Orientation.signs 8 0x53a8a04140314381a94191a891a451a4748387a184a1))).map Grid.toRows)
private def box17503_10_gram262_run0 : Option (Grid 11) := box17503_10_gram262_run0Rows.map Grid.ofRows
private theorem box17503_10_gram262_run0_eq : (box17503_10_gram256_right.bind (run row17503Orientation.signs 8 0x53a8a04140314381a94191a891a451a4748387a184a1)) = box17503_10_gram262_run0 := by decide +kernel

private def box17503_10_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram262_run0.bind (run row17503Orientation.signs 3 0x53a8a0414031))).map Grid.toRows)
private def box17503_10_gram262_run8 : Option (Grid 11) := box17503_10_gram262_run8Rows.map Grid.ofRows
private theorem box17503_10_gram262_run8_eq : (box17503_10_gram262_run0.bind (run row17503Orientation.signs 3 0x53a8a0414031)) = box17503_10_gram262_run8 := by decide +kernel

private theorem box17503_10_gram262_run : box17503_10_gram256_right.bind (run row17503Orientation.signs 11 0x53a8a04140314381a94191a891a451a4748387a184a1) = box17503_10_gram262_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a04140314381a94191a891a451a4748387a184a1 box17503_10_gram262_run0_eq (box17503_10_gram262_run8_eq)

private def box17503_10_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram262_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram262_left : Option (Grid 11) := box17503_10_gram262_leftRows.map Grid.ofRows
private theorem box17503_10_gram262_left_eq : splitChild? row17503Orientation.signs box17503_10_gram262_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram262_left := by decide +kernel

private def box17503_10_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram262_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram262_right : Option (Grid 11) := box17503_10_gram262_rightRows.map Grid.ofRows
private theorem box17503_10_gram262_right_eq : splitChild? row17503Orientation.signs box17503_10_gram262_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram262_right := by decide +kernel

private def box17503_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram262_left.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a851a8a385718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram263_run0 : Option (Grid 11) := box17503_10_gram263_run0Rows.map Grid.ofRows
private theorem box17503_10_gram263_run0_eq : (box17503_10_gram262_left.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a851a8a385718387a184a140a1a381a081)) = box17503_10_gram263_run0 := by decide +kernel

private def box17503_10_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run0.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a8))).map Grid.toRows)
private def box17503_10_gram263_run8 : Option (Grid 11) := box17503_10_gram263_run8Rows.map Grid.ofRows
private theorem box17503_10_gram263_run8_eq : (box17503_10_gram263_run0.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a8)) = box17503_10_gram263_run8 := by decide +kernel

private def box17503_10_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run8.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a1))).map Grid.toRows)
private def box17503_10_gram263_run16 : Option (Grid 11) := box17503_10_gram263_run16Rows.map Grid.ofRows
private theorem box17503_10_gram263_run16_eq : (box17503_10_gram263_run8.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a1)) = box17503_10_gram263_run16 := by decide +kernel

private def box17503_10_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run16.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a9))).map Grid.toRows)
private def box17503_10_gram263_run24 : Option (Grid 11) := box17503_10_gram263_run24Rows.map Grid.ofRows
private theorem box17503_10_gram263_run24_eq : (box17503_10_gram263_run16.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a9)) = box17503_10_gram263_run24 := by decide +kernel

private def box17503_10_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run24.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a3856194))).map Grid.toRows)
private def box17503_10_gram263_run32 : Option (Grid 11) := box17503_10_gram263_run32Rows.map Grid.ofRows
private theorem box17503_10_gram263_run32_eq : (box17503_10_gram263_run24.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a3856194)) = box17503_10_gram263_run32 := by decide +kernel

private def box17503_10_gram263_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run32.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0))).map Grid.toRows)
private def box17503_10_gram263_run40 : Option (Grid 11) := box17503_10_gram263_run40Rows.map Grid.ofRows
private theorem box17503_10_gram263_run40_eq : (box17503_10_gram263_run32.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0)) = box17503_10_gram263_run40 := by decide +kernel

private def box17503_10_gram263_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run40.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5))).map Grid.toRows)
private def box17503_10_gram263_run48 : Option (Grid 11) := box17503_10_gram263_run48Rows.map Grid.ofRows
private theorem box17503_10_gram263_run48_eq : (box17503_10_gram263_run40.bind (run row17503Orientation.signs 8 0x82312130321032a821a7a2967296927682a5)) = box17503_10_gram263_run48 := by decide +kernel

private def box17503_10_gram263_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram263_run48.bind (run row17503Orientation.signs 1 0x8231))).map Grid.toRows)
private def box17503_10_gram263_run56 : Option (Grid 11) := box17503_10_gram263_run56Rows.map Grid.ofRows
private theorem box17503_10_gram263_run56_eq : (box17503_10_gram263_run48.bind (run row17503Orientation.signs 1 0x8231)) = box17503_10_gram263_run56 := by decide +kernel

private theorem box17503_10_gram263_run : box17503_10_gram262_left.bind (run row17503Orientation.signs 57 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a851a8a385718387a184a140a1a381a081) = box17503_10_gram263_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a851a8a385718387a184a140a1a381a081 box17503_10_gram263_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a8 box17503_10_gram263_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a1 box17503_10_gram263_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a9 box17503_10_gram263_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a3856194 box17503_10_gram263_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0 box17503_10_gram263_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x82312130321032a821a7a2967296927682a5 box17503_10_gram263_run48_eq (box17503_10_gram263_run56_eq)))))))

def box17503_10_gram263 : Tree 11 := .close 57 0x82312130321032a821a7a2967296927682a5a385a285824392a1a671a271725142a0218053a851987296427682a5a385619495a192a172a1a271a0414031321064a95198a6977296954397a174a154a192a193814381a94121a095a875a853a891a851a8a385718387a184a140a1a381a081
private theorem box17503_10_gram263_checked : box17503_10_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram262_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram263_run (by decide +kernel)

private theorem box17503_10_gram264_run : box17503_10_gram262_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram262_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram262_right

private def box17503_10_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram262_right 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram264_left : Option (Grid 11) := box17503_10_gram264_leftRows.map Grid.ofRows
private theorem box17503_10_gram264_left_eq : splitChild? row17503Orientation.signs box17503_10_gram262_right 0 0 1 8 (162490318342379) false = box17503_10_gram264_left := by decide +kernel

private def box17503_10_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram262_right 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram264_right : Option (Grid 11) := box17503_10_gram264_rightRows.map Grid.ofRows
private theorem box17503_10_gram264_right_eq : splitChild? row17503Orientation.signs box17503_10_gram262_right 0 0 1 8 (162490318342379) true = box17503_10_gram264_right := by decide +kernel

private def box17503_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram264_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271729692a121a097a1a041403171834381a0818031))).map Grid.toRows)
private def box17503_10_gram265_run0 : Option (Grid 11) := box17503_10_gram265_run0Rows.map Grid.ofRows
private theorem box17503_10_gram265_run0_eq : (box17503_10_gram264_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271729692a121a097a1a041403171834381a0818031)) = box17503_10_gram265_run0 := by decide +kernel

private def box17503_10_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram265_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271729692a1))).map Grid.toRows)
private def box17503_10_gram265_run8 : Option (Grid 11) := box17503_10_gram265_run8Rows.map Grid.ofRows
private theorem box17503_10_gram265_run8_eq : (box17503_10_gram265_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271729692a1)) = box17503_10_gram265_run8 := by decide +kernel

private def box17503_10_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram265_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_10_gram265_run16 : Option (Grid 11) := box17503_10_gram265_run16Rows.map Grid.ofRows
private theorem box17503_10_gram265_run16_eq : (box17503_10_gram265_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_10_gram265_run16 := by decide +kernel

private theorem box17503_10_gram265_run : box17503_10_gram264_left.bind (run row17503Orientation.signs 19 0x21a77296a28592a182312180321082a5a271729692a121a097a1a041403171834381a0818031) = box17503_10_gram265_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a182312180321082a5a271729692a121a097a1a041403171834381a0818031 box17503_10_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a182312180321082a5a271729692a1 box17503_10_gram265_run8_eq (box17503_10_gram265_run16_eq))

def box17503_10_gram265 : Tree 11 := .close 19 0x21a77296a28592a182312180321082a5a271729692a121a097a1a041403171834381a0818031
private theorem box17503_10_gram265_checked : box17503_10_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram264_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram265_run (by decide +kernel)

private def box17503_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram264_right.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a8718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram266_run0 : Option (Grid 11) := box17503_10_gram266_run0Rows.map Grid.ofRows
private theorem box17503_10_gram266_run0_eq : (box17503_10_gram264_right.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a8718387a184a140a1a3814381a08184318031)) = box17503_10_gram266_run0 := by decide +kernel

private def box17503_10_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram266_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a87183))).map Grid.toRows)
private def box17503_10_gram266_run8 : Option (Grid 11) := box17503_10_gram266_run8Rows.map Grid.ofRows
private theorem box17503_10_gram266_run8_eq : (box17503_10_gram266_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a87183)) = box17503_10_gram266_run8 := by decide +kernel

private def box17503_10_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram266_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27142802130321032a8729682a597a192a1))).map Grid.toRows)
private def box17503_10_gram266_run16 : Option (Grid 11) := box17503_10_gram266_run16Rows.map Grid.ofRows
private theorem box17503_10_gram266_run16_eq : (box17503_10_gram266_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27142802130321032a8729682a597a192a1)) = box17503_10_gram266_run16 := by decide +kernel

private def box17503_10_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram266_run16.bind (run row17503Orientation.signs 5 0x82a5a285824342a1a271))).map Grid.toRows)
private def box17503_10_gram266_run24 : Option (Grid 11) := box17503_10_gram266_run24Rows.map Grid.ofRows
private theorem box17503_10_gram266_run24_eq : (box17503_10_gram266_run16.bind (run row17503Orientation.signs 5 0x82a5a285824342a1a271)) = box17503_10_gram266_run24 := by decide +kernel

private theorem box17503_10_gram266_run : box17503_10_gram264_right.bind (run row17503Orientation.signs 29 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a8718387a184a140a1a3814381a08184318031) = box17503_10_gram266_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a8718387a184a140a1a3814381a08184318031 box17503_10_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a87183 box17503_10_gram266_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x82a5a285824342a1a27142802130321032a8729682a597a192a1 box17503_10_gram266_run16_eq (box17503_10_gram266_run24_eq)))

def box17503_10_gram266 : Tree 11 := .close 29 0x82a5a285824342a1a27142802130321032a8729682a597a192a14381a941a34142a021a0a21091a8718387a184a140a1a3814381a08184318031
private theorem box17503_10_gram266_checked : box17503_10_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram264_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram266_run (by decide +kernel)

def box17503_10_gram264 : Tree 11 := .split 0 0x0 1 8 (162490318342379) box17503_10_gram265 box17503_10_gram266
private theorem box17503_10_gram264_checked : box17503_10_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram262_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram264_run box17503_10_gram264_left_eq box17503_10_gram264_right_eq box17503_10_gram265_checked box17503_10_gram266_checked

def box17503_10_gram262 : Tree 11 := .split 11 0x53a8a04140314381a94191a891a451a4748387a184a1 8 10 (-161370278254331) box17503_10_gram263 box17503_10_gram264
private theorem box17503_10_gram262_checked : box17503_10_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram256_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram262_run box17503_10_gram262_left_eq box17503_10_gram262_right_eq box17503_10_gram263_checked box17503_10_gram264_checked

def box17503_10_gram256 : Tree 11 := .split 3 0x438184a18031 1 10 (86218335450390) box17503_10_gram257 box17503_10_gram262
private theorem box17503_10_gram256_checked : box17503_10_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram255_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram256_run box17503_10_gram256_left_eq box17503_10_gram256_right_eq box17503_10_gram257_checked box17503_10_gram262_checked

private def box17503_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram255_right.bind (run row17503Orientation.signs 7 0xa0414031438191a884a1a0818431))).map Grid.toRows)
private def box17503_10_gram267_run0 : Option (Grid 11) := box17503_10_gram267_run0Rows.map Grid.ofRows
private theorem box17503_10_gram267_run0_eq : (box17503_10_gram255_right.bind (run row17503Orientation.signs 7 0xa0414031438191a884a1a0818431)) = box17503_10_gram267_run0 := by decide +kernel

private theorem box17503_10_gram267_run : box17503_10_gram255_right.bind (run row17503Orientation.signs 7 0xa0414031438191a884a1a0818431) = box17503_10_gram267_run0 :=
  box17503_10_gram267_run0_eq

private def box17503_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram267_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram267_left : Option (Grid 11) := box17503_10_gram267_leftRows.map Grid.ofRows
private theorem box17503_10_gram267_left_eq : splitChild? row17503Orientation.signs box17503_10_gram267_run0 0 0 1 10 (86218335450390) false = box17503_10_gram267_left := by decide +kernel

private def box17503_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram267_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram267_right : Option (Grid 11) := box17503_10_gram267_rightRows.map Grid.ofRows
private theorem box17503_10_gram267_right_eq : splitChild? row17503Orientation.signs box17503_10_gram267_run0 0 0 1 10 (86218335450390) true = box17503_10_gram267_right := by decide +kernel

private def box17503_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram267_left.bind (run row17503Orientation.signs 8 0x21a77296a2859284824392a121a042804210321082a597a184a140a1a941a04142a021a0a210))).map Grid.toRows)
private def box17503_10_gram268_run0 : Option (Grid 11) := box17503_10_gram268_run0Rows.map Grid.ofRows
private theorem box17503_10_gram268_run0_eq : (box17503_10_gram267_left.bind (run row17503Orientation.signs 8 0x21a77296a2859284824392a121a042804210321082a597a184a140a1a941a04142a021a0a210)) = box17503_10_gram268_run0 := by decide +kernel

private def box17503_10_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram268_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859284824392a121a042804210321082a5))).map Grid.toRows)
private def box17503_10_gram268_run8 : Option (Grid 11) := box17503_10_gram268_run8Rows.map Grid.ofRows
private theorem box17503_10_gram268_run8_eq : (box17503_10_gram268_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859284824392a121a042804210321082a5)) = box17503_10_gram268_run8 := by decide +kernel

private def box17503_10_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram268_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_10_gram268_run16 : Option (Grid 11) := box17503_10_gram268_run16Rows.map Grid.ofRows
private theorem box17503_10_gram268_run16_eq : (box17503_10_gram268_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_10_gram268_run16 := by decide +kernel

private theorem box17503_10_gram268_run : box17503_10_gram267_left.bind (run row17503Orientation.signs 19 0x21a77296a2859284824392a121a042804210321082a597a184a140a1a941a04142a021a0a210) = box17503_10_gram268_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a2859284824392a121a042804210321082a597a184a140a1a941a04142a021a0a210 box17503_10_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a2859284824392a121a042804210321082a5 box17503_10_gram268_run8_eq (box17503_10_gram268_run16_eq))

def box17503_10_gram268 : Tree 11 := .close 19 0x21a77296a2859284824392a121a042804210321082a597a184a140a1a941a04142a021a0a210
private theorem box17503_10_gram268_checked : box17503_10_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram268_run (by decide +kernel)

private def box17503_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram267_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_10_gram269_run0 : Option (Grid 11) := box17503_10_gram269_run0Rows.map Grid.ofRows
private theorem box17503_10_gram269_run0_eq : (box17503_10_gram267_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_10_gram269_run0 := by decide +kernel

private theorem box17503_10_gram269_run : box17503_10_gram267_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_10_gram269_run0 :=
  box17503_10_gram269_run0_eq

def box17503_10_gram269 : Tree 11 := .close 1 0x41a8
private theorem box17503_10_gram269_checked : box17503_10_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram267_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram269_run (by decide +kernel)

def box17503_10_gram267 : Tree 11 := .split 7 0xa0414031438191a884a1a0818431 1 10 (86218335450390) box17503_10_gram268 box17503_10_gram269
private theorem box17503_10_gram267_checked : box17503_10_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram255_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram267_run box17503_10_gram267_left_eq box17503_10_gram267_right_eq box17503_10_gram268_checked box17503_10_gram269_checked

def box17503_10_gram255 : Tree 11 := .split 4 0xa28582a5a28582a5 1 8 (174642295447019) box17503_10_gram256 box17503_10_gram267
private theorem box17503_10_gram255_checked : box17503_10_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram251_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram255_run box17503_10_gram255_left_eq box17503_10_gram255_right_eq box17503_10_gram256_checked box17503_10_gram267_checked

def box17503_10_gram251 : Tree 11 := .split 0 0x0 8 10 (-173895602054987) box17503_10_gram252 box17503_10_gram255
private theorem box17503_10_gram251_checked : box17503_10_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram225_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram251_run box17503_10_gram251_left_eq box17503_10_gram251_right_eq box17503_10_gram252_checked box17503_10_gram255_checked

def box17503_10_gram225 : Tree 11 := .split 1 0x8431 1 10 (73693011649733) box17503_10_gram226 box17503_10_gram251
theorem box17503_10_gram225_checked : box17503_10_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram145_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram225_run box17503_10_gram225_left_eq box17503_10_gram225_right_eq box17503_10_gram226_checked box17503_10_gram251_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
