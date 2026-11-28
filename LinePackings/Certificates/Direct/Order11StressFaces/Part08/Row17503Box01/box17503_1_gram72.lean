module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram71_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram72_run0 : Option (Grid 11) := box17503_1_gram72_run0Rows.map Grid.ofRows
private theorem box17503_1_gram72_run0_eq : (box17503_1_gram71_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram72_run0 := by decide +kernel

private theorem box17503_1_gram72_run : box17503_1_gram71_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram72_run0 :=
  box17503_1_gram72_run0_eq

private def box17503_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram72_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram72_left : Option (Grid 11) := box17503_1_gram72_leftRows.map Grid.ofRows
private theorem box17503_1_gram72_left_eq : splitChild? row17503Orientation.signs box17503_1_gram72_run0 0 0 1 10 (65487321938682) false = box17503_1_gram72_left := by decide +kernel

private def box17503_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram72_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram72_right : Option (Grid 11) := box17503_1_gram72_rightRows.map Grid.ofRows
private theorem box17503_1_gram72_right_eq : splitChild? row17503Orientation.signs box17503_1_gram72_run0 0 0 1 10 (65487321938682) true = box17503_1_gram72_right := by decide +kernel

private def box17503_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram72_left.bind (run row17503Orientation.signs 2 0x84a172a1))).map Grid.toRows)
private def box17503_1_gram73_run0 : Option (Grid 11) := box17503_1_gram73_run0Rows.map Grid.ofRows
private theorem box17503_1_gram73_run0_eq : (box17503_1_gram72_left.bind (run row17503Orientation.signs 2 0x84a172a1)) = box17503_1_gram73_run0 := by decide +kernel

private theorem box17503_1_gram73_run : box17503_1_gram72_left.bind (run row17503Orientation.signs 2 0x84a172a1) = box17503_1_gram73_run0 :=
  box17503_1_gram73_run0_eq

private def box17503_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram73_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram73_left : Option (Grid 11) := box17503_1_gram73_leftRows.map Grid.ofRows
private theorem box17503_1_gram73_left_eq : splitChild? row17503Orientation.signs box17503_1_gram73_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram73_left := by decide +kernel

private def box17503_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram73_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram73_right : Option (Grid 11) := box17503_1_gram73_rightRows.map Grid.ofRows
private theorem box17503_1_gram73_right_eq : splitChild? row17503Orientation.signs box17503_1_gram73_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram73_right := by decide +kernel

private def box17503_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram73_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_1_gram74_run0 : Option (Grid 11) := box17503_1_gram74_run0Rows.map Grid.ofRows
private theorem box17503_1_gram74_run0_eq : (box17503_1_gram73_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_1_gram74_run0 := by decide +kernel

private theorem box17503_1_gram74_run : box17503_1_gram73_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_1_gram74_run0 :=
  box17503_1_gram74_run0_eq

private def box17503_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram74_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram74_left : Option (Grid 11) := box17503_1_gram74_leftRows.map Grid.ofRows
private theorem box17503_1_gram74_left_eq : splitChild? row17503Orientation.signs box17503_1_gram74_run0 0 0 1 8 (119903842321146) false = box17503_1_gram74_left := by decide +kernel

private def box17503_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram74_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram74_right : Option (Grid 11) := box17503_1_gram74_rightRows.map Grid.ofRows
private theorem box17503_1_gram74_right_eq : splitChild? row17503Orientation.signs box17503_1_gram74_run0 0 0 1 8 (119903842321146) true = box17503_1_gram74_right := by decide +kernel

private def box17503_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram74_left.bind (run row17503Orientation.signs 8 0xa852a2718240421072964296927697a184a192a172a1a981408180312180))).map Grid.toRows)
private def box17503_1_gram75_run0 : Option (Grid 11) := box17503_1_gram75_run0Rows.map Grid.ofRows
private theorem box17503_1_gram75_run0_eq : (box17503_1_gram74_left.bind (run row17503Orientation.signs 8 0xa852a2718240421072964296927697a184a192a172a1a981408180312180)) = box17503_1_gram75_run0 := by decide +kernel

private def box17503_1_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram75_run0.bind (run row17503Orientation.signs 7 0xa852a27182404210729642969276))).map Grid.toRows)
private def box17503_1_gram75_run8 : Option (Grid 11) := box17503_1_gram75_run8Rows.map Grid.ofRows
private theorem box17503_1_gram75_run8_eq : (box17503_1_gram75_run0.bind (run row17503Orientation.signs 7 0xa852a27182404210729642969276)) = box17503_1_gram75_run8 := by decide +kernel

private theorem box17503_1_gram75_run : box17503_1_gram74_left.bind (run row17503Orientation.signs 15 0xa852a2718240421072964296927697a184a192a172a1a981408180312180) = box17503_1_gram75_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa852a2718240421072964296927697a184a192a172a1a981408180312180 box17503_1_gram75_run0_eq (box17503_1_gram75_run8_eq)

def box17503_1_gram75 : Tree 11 := .close 15 0xa852a2718240421072964296927697a184a192a172a1a981408180312180
private theorem box17503_1_gram75_checked : box17503_1_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram75_run (by decide +kernel)

private def box17503_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram74_right.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a04140319184908397a184a1a98193814381a0818031))).map Grid.toRows)
private def box17503_1_gram76_run0 : Option (Grid 11) := box17503_1_gram76_run0Rows.map Grid.ofRows
private theorem box17503_1_gram76_run0_eq : (box17503_1_gram74_right.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a04140319184908397a184a1a98193814381a0818031)) = box17503_1_gram76_run0 := by decide +kernel

private def box17503_1_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram76_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a04140319184))).map Grid.toRows)
private def box17503_1_gram76_run8 : Option (Grid 11) := box17503_1_gram76_run8Rows.map Grid.ofRows
private theorem box17503_1_gram76_run8_eq : (box17503_1_gram76_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a04140319184)) = box17503_1_gram76_run8 := by decide +kernel

private def box17503_1_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram76_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram76_run16 : Option (Grid 11) := box17503_1_gram76_run16Rows.map Grid.ofRows
private theorem box17503_1_gram76_run16_eq : (box17503_1_gram76_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram76_run16 := by decide +kernel

private theorem box17503_1_gram76_run : box17503_1_gram74_right.bind (run row17503Orientation.signs 17 0x9052a041403150a892764381a04140319184908397a184a1a98193814381a0818031) = box17503_1_gram76_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052a041403150a892764381a04140319184908397a184a1a98193814381a0818031 box17503_1_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052a041403150a892764381a04140319184 box17503_1_gram76_run8_eq (box17503_1_gram76_run16_eq))

private def box17503_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram76_run16 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram76_left : Option (Grid 11) := box17503_1_gram76_leftRows.map Grid.ofRows
private theorem box17503_1_gram76_left_eq : splitChild? row17503Orientation.signs box17503_1_gram76_run16 0 0 1 10 (52528307726316) false = box17503_1_gram76_left := by decide +kernel

private def box17503_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram76_run16 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram76_right : Option (Grid 11) := box17503_1_gram76_rightRows.map Grid.ofRows
private theorem box17503_1_gram76_right_eq : splitChild? row17503Orientation.signs box17503_1_gram76_run16 0 0 1 10 (52528307726316) true = box17503_1_gram76_right := by decide +kernel

private def box17503_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram76_left.bind (run row17503Orientation.signs 8 0xa852a2918231a98021802130321021a9927697a172a190a1a981a041))).map Grid.toRows)
private def box17503_1_gram77_run0 : Option (Grid 11) := box17503_1_gram77_run0Rows.map Grid.ofRows
private theorem box17503_1_gram77_run0_eq : (box17503_1_gram76_left.bind (run row17503Orientation.signs 8 0xa852a2918231a98021802130321021a9927697a172a190a1a981a041)) = box17503_1_gram77_run0 := by decide +kernel

private def box17503_1_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram77_run0.bind (run row17503Orientation.signs 6 0xa852a2918231a98021802130))).map Grid.toRows)
private def box17503_1_gram77_run8 : Option (Grid 11) := box17503_1_gram77_run8Rows.map Grid.ofRows
private theorem box17503_1_gram77_run8_eq : (box17503_1_gram77_run0.bind (run row17503Orientation.signs 6 0xa852a2918231a98021802130)) = box17503_1_gram77_run8 := by decide +kernel

private theorem box17503_1_gram77_run : box17503_1_gram76_left.bind (run row17503Orientation.signs 14 0xa852a2918231a98021802130321021a9927697a172a190a1a981a041) = box17503_1_gram77_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa852a2918231a98021802130321021a9927697a172a190a1a981a041 box17503_1_gram77_run0_eq (box17503_1_gram77_run8_eq)

def box17503_1_gram77 : Tree 11 := .close 14 0xa852a2918231a98021802130321021a9927697a172a190a1a981a041
private theorem box17503_1_gram77_checked : box17503_1_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram77_run (by decide +kernel)

private def box17503_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram76_right.bind (run row17503Orientation.signs 8 0xa852a2718231218082302130321021a97296927697a192a1a980918484a172a190a1a981a081))).map Grid.toRows)
private def box17503_1_gram78_run0 : Option (Grid 11) := box17503_1_gram78_run0Rows.map Grid.ofRows
private theorem box17503_1_gram78_run0_eq : (box17503_1_gram76_right.bind (run row17503Orientation.signs 8 0xa852a2718231218082302130321021a97296927697a192a1a980918484a172a190a1a981a081)) = box17503_1_gram78_run0 := by decide +kernel

private def box17503_1_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram78_run0.bind (run row17503Orientation.signs 8 0xa852a2718231218082302130321021a97296927697a1))).map Grid.toRows)
private def box17503_1_gram78_run8 : Option (Grid 11) := box17503_1_gram78_run8Rows.map Grid.ofRows
private theorem box17503_1_gram78_run8_eq : (box17503_1_gram78_run0.bind (run row17503Orientation.signs 8 0xa852a2718231218082302130321021a97296927697a1)) = box17503_1_gram78_run8 := by decide +kernel

private def box17503_1_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram78_run8.bind (run row17503Orientation.signs 3 0xa852a2718231))).map Grid.toRows)
private def box17503_1_gram78_run16 : Option (Grid 11) := box17503_1_gram78_run16Rows.map Grid.ofRows
private theorem box17503_1_gram78_run16_eq : (box17503_1_gram78_run8.bind (run row17503Orientation.signs 3 0xa852a2718231)) = box17503_1_gram78_run16 := by decide +kernel

private theorem box17503_1_gram78_run : box17503_1_gram76_right.bind (run row17503Orientation.signs 19 0xa852a2718231218082302130321021a97296927697a192a1a980918484a172a190a1a981a081) = box17503_1_gram78_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a2718231218082302130321021a97296927697a192a1a980918484a172a190a1a981a081 box17503_1_gram78_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a2718231218082302130321021a97296927697a1 box17503_1_gram78_run8_eq (box17503_1_gram78_run16_eq))

def box17503_1_gram78 : Tree 11 := .close 19 0xa852a2718231218082302130321021a97296927697a192a1a980918484a172a190a1a981a081
private theorem box17503_1_gram78_checked : box17503_1_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram78_run (by decide +kernel)

def box17503_1_gram76 : Tree 11 := .split 17 0x9052a041403150a892764381a04140319184908397a184a1a98193814381a0818031 1 10 (52528307726316) box17503_1_gram77 box17503_1_gram78
private theorem box17503_1_gram76_checked : box17503_1_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram74_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram76_run box17503_1_gram76_left_eq box17503_1_gram76_right_eq box17503_1_gram77_checked box17503_1_gram78_checked

def box17503_1_gram74 : Tree 11 := .split 2 0x918484a1 1 8 (119903842321146) box17503_1_gram75 box17503_1_gram76
private theorem box17503_1_gram74_checked : box17503_1_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram73_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram74_run box17503_1_gram74_left_eq box17503_1_gram74_right_eq box17503_1_gram75_checked box17503_1_gram76_checked

private def box17503_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram73_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_1_gram79_run0 : Option (Grid 11) := box17503_1_gram79_run0Rows.map Grid.ofRows
private theorem box17503_1_gram79_run0_eq : (box17503_1_gram73_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_1_gram79_run0 := by decide +kernel

private theorem box17503_1_gram79_run : box17503_1_gram73_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_1_gram79_run0 :=
  box17503_1_gram79_run0_eq

private def box17503_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram79_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram79_left : Option (Grid 11) := box17503_1_gram79_leftRows.map Grid.ofRows
private theorem box17503_1_gram79_left_eq : splitChild? row17503Orientation.signs box17503_1_gram79_run0 0 0 1 8 (119903842321146) false = box17503_1_gram79_left := by decide +kernel

private def box17503_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram79_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram79_right : Option (Grid 11) := box17503_1_gram79_rightRows.map Grid.ofRows
private theorem box17503_1_gram79_right_eq : splitChild? row17503Orientation.signs box17503_1_gram79_run0 0 0 1 8 (119903842321146) true = box17503_1_gram79_right := by decide +kernel

private def box17503_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram79_left.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a12180))).map Grid.toRows)
private def box17503_1_gram80_run0 : Option (Grid 11) := box17503_1_gram80_run0Rows.map Grid.ofRows
private theorem box17503_1_gram80_run0_eq : (box17503_1_gram79_left.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a12180)) = box17503_1_gram80_run0 := by decide +kernel

private def box17503_1_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram80_run0.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_1_gram80_run8 : Option (Grid 11) := box17503_1_gram80_run8Rows.map Grid.ofRows
private theorem box17503_1_gram80_run8_eq : (box17503_1_gram80_run0.bind (run row17503Orientation.signs 1 0x3120)) = box17503_1_gram80_run8 := by decide +kernel

private theorem box17503_1_gram80_run : box17503_1_gram79_left.bind (run row17503Orientation.signs 9 0x312032a821a8a38782a5a28587a182a12180) = box17503_1_gram80_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x312032a821a8a38782a5a28587a182a12180 box17503_1_gram80_run0_eq (box17503_1_gram80_run8_eq)

def box17503_1_gram80 : Tree 11 := .close 9 0x312032a821a8a38782a5a28587a182a12180
private theorem box17503_1_gram80_checked : box17503_1_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram80_run (by decide +kernel)

private def box17503_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram79_right.bind (run row17503Orientation.signs 8 0x875375a151a8518353a8a0839083a3819381a34143818031))).map Grid.toRows)
private def box17503_1_gram81_run0 : Option (Grid 11) := box17503_1_gram81_run0Rows.map Grid.ofRows
private theorem box17503_1_gram81_run0_eq : (box17503_1_gram79_right.bind (run row17503Orientation.signs 8 0x875375a151a8518353a8a0839083a3819381a34143818031)) = box17503_1_gram81_run0 := by decide +kernel

private def box17503_1_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram81_run0.bind (run row17503Orientation.signs 4 0x875375a151a85183))).map Grid.toRows)
private def box17503_1_gram81_run8 : Option (Grid 11) := box17503_1_gram81_run8Rows.map Grid.ofRows
private theorem box17503_1_gram81_run8_eq : (box17503_1_gram81_run0.bind (run row17503Orientation.signs 4 0x875375a151a85183)) = box17503_1_gram81_run8 := by decide +kernel

private theorem box17503_1_gram81_run : box17503_1_gram79_right.bind (run row17503Orientation.signs 12 0x875375a151a8518353a8a0839083a3819381a34143818031) = box17503_1_gram81_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x875375a151a8518353a8a0839083a3819381a34143818031 box17503_1_gram81_run0_eq (box17503_1_gram81_run8_eq)

private def box17503_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram81_run8 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram81_left : Option (Grid 11) := box17503_1_gram81_leftRows.map Grid.ofRows
private theorem box17503_1_gram81_left_eq : splitChild? row17503Orientation.signs box17503_1_gram81_run8 0 0 1 10 (52528307726316) false = box17503_1_gram81_left := by decide +kernel

private def box17503_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram81_run8 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram81_right : Option (Grid 11) := box17503_1_gram81_rightRows.map Grid.ofRows
private theorem box17503_1_gram81_right_eq : splitChild? row17503Orientation.signs box17503_1_gram81_run8 0 0 1 10 (52528307726316) true = box17503_1_gram81_right := by decide +kernel

private def box17503_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram81_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a97474a182a172a197817481a2515187918487a1a081))).map Grid.toRows)
private def box17503_1_gram82_run0 : Option (Grid 11) := box17503_1_gram82_run0Rows.map Grid.ofRows
private theorem box17503_1_gram82_run0_eq : (box17503_1_gram81_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a97474a182a172a197817481a2515187918487a1a081)) = box17503_1_gram82_run0 := by decide +kernel

private def box17503_1_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram82_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a285a97474a182a1))).map Grid.toRows)
private def box17503_1_gram82_run8 : Option (Grid 11) := box17503_1_gram82_run8Rows.map Grid.ofRows
private theorem box17503_1_gram82_run8_eq : (box17503_1_gram82_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a285a97474a182a1)) = box17503_1_gram82_run8 := by decide +kernel

private theorem box17503_1_gram82_run : box17503_1_gram81_left.bind (run row17503Orientation.signs 15 0xa21021a99276a285a97474a182a172a197817481a2515187918487a1a081) = box17503_1_gram82_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a285a97474a182a172a197817481a2515187918487a1a081 box17503_1_gram82_run0_eq (box17503_1_gram82_run8_eq)

def box17503_1_gram82 : Tree 11 := .close 15 0xa21021a99276a285a97474a182a172a197817481a2515187918487a1a081
private theorem box17503_1_gram82_checked : box17503_1_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram81_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram82_run (by decide +kernel)

private def box17503_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram81_right.bind (run row17503Orientation.signs 8 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a17481875375a1a98051a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram83_run0 : Option (Grid 11) := box17503_1_gram83_run0Rows.map Grid.ofRows
private theorem box17503_1_gram83_run0_eq : (box17503_1_gram81_right.bind (run row17503Orientation.signs 8 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a17481875375a1a98051a8918484a1a081)) = box17503_1_gram83_run0 := by decide +kernel

private def box17503_1_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram83_run0.bind (run row17503Orientation.signs 8 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a1))).map Grid.toRows)
private def box17503_1_gram83_run8 : Option (Grid 11) := box17503_1_gram83_run8Rows.map Grid.ofRows
private theorem box17503_1_gram83_run8_eq : (box17503_1_gram83_run0.bind (run row17503Orientation.signs 8 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a1)) = box17503_1_gram83_run8 := by decide +kernel

private def box17503_1_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram83_run8.bind (run row17503Orientation.signs 8 0x218082302130321021a9927682a5a97497a1))).map Grid.toRows)
private def box17503_1_gram83_run16 : Option (Grid 11) := box17503_1_gram83_run16Rows.map Grid.ofRows
private theorem box17503_1_gram83_run16_eq : (box17503_1_gram83_run8.bind (run row17503Orientation.signs 8 0x218082302130321021a9927682a5a97497a1)) = box17503_1_gram83_run16 := by decide +kernel

private def box17503_1_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram83_run16.bind (run row17503Orientation.signs 1 0x2180))).map Grid.toRows)
private def box17503_1_gram83_run24 : Option (Grid 11) := box17503_1_gram83_run24Rows.map Grid.ofRows
private theorem box17503_1_gram83_run24_eq : (box17503_1_gram83_run16.bind (run row17503Orientation.signs 1 0x2180)) = box17503_1_gram83_run24 := by decide +kernel

private theorem box17503_1_gram83_run : box17503_1_gram81_right.bind (run row17503Orientation.signs 25 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a17481875375a1a98051a8918484a1a081) = box17503_1_gram83_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a17481875375a1a98051a8918484a1a081 box17503_1_gram83_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a1 box17503_1_gram83_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x218082302130321021a9927682a5a97497a1 box17503_1_gram83_run16_eq (box17503_1_gram83_run24_eq)))

def box17503_1_gram83 : Tree 11 := .close 25 0x218082302130321021a9927682a5a97497a174a172a19781a251518771a487a174a17481875375a1a98051a8918484a1a081
private theorem box17503_1_gram83_checked : box17503_1_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram81_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram83_run (by decide +kernel)

def box17503_1_gram81 : Tree 11 := .split 12 0x875375a151a8518353a8a0839083a3819381a34143818031 1 10 (52528307726316) box17503_1_gram82 box17503_1_gram83
private theorem box17503_1_gram81_checked : box17503_1_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram81_run box17503_1_gram81_left_eq box17503_1_gram81_right_eq box17503_1_gram82_checked box17503_1_gram83_checked

def box17503_1_gram79 : Tree 11 := .split 1 0x75a8 1 8 (119903842321146) box17503_1_gram80 box17503_1_gram81
private theorem box17503_1_gram79_checked : box17503_1_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram79_run box17503_1_gram79_left_eq box17503_1_gram79_right_eq box17503_1_gram80_checked box17503_1_gram81_checked

def box17503_1_gram73 : Tree 11 := .split 2 0x84a172a1 8 10 (-169159435637610) box17503_1_gram74 box17503_1_gram79
private theorem box17503_1_gram73_checked : box17503_1_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram73_run box17503_1_gram73_left_eq box17503_1_gram73_right_eq box17503_1_gram74_checked box17503_1_gram79_checked

private theorem box17503_1_gram84_run : box17503_1_gram72_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram72_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram72_right

private def box17503_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram72_right 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram84_left : Option (Grid 11) := box17503_1_gram84_leftRows.map Grid.ofRows
private theorem box17503_1_gram84_left_eq : splitChild? row17503Orientation.signs box17503_1_gram72_right 0 0 8 10 (-169159435637610) false = box17503_1_gram84_left := by decide +kernel

private def box17503_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram72_right 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram84_right : Option (Grid 11) := box17503_1_gram84_rightRows.map Grid.ofRows
private theorem box17503_1_gram84_right_eq : splitChild? row17503Orientation.signs box17503_1_gram72_right 0 0 8 10 (-169159435637610) true = box17503_1_gram84_right := by decide +kernel

private theorem box17503_1_gram85_run : box17503_1_gram84_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram84_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram84_left

private def box17503_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram84_left 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram85_left : Option (Grid 11) := box17503_1_gram85_leftRows.map Grid.ofRows
private theorem box17503_1_gram85_left_eq : splitChild? row17503Orientation.signs box17503_1_gram84_left 0 0 1 8 (119903842321146) false = box17503_1_gram85_left := by decide +kernel

private def box17503_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram84_left 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram85_right : Option (Grid 11) := box17503_1_gram85_rightRows.map Grid.ofRows
private theorem box17503_1_gram85_right_eq : splitChild? row17503Orientation.signs box17503_1_gram84_left 0 0 1 8 (119903842321146) true = box17503_1_gram85_right := by decide +kernel

private def box17503_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram85_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a9802180a28597a471a474a17481a041904182313210918484a1a081408180312180))).map Grid.toRows)
private def box17503_1_gram86_run0 : Option (Grid 11) := box17503_1_gram86_run0Rows.map Grid.ofRows
private theorem box17503_1_gram86_run0_eq : (box17503_1_gram85_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a9802180a28597a471a474a17481a041904182313210918484a1a081408180312180)) = box17503_1_gram86_run0 := by decide +kernel

private def box17503_1_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram86_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a9802180a28597a471a474a17481a0419041))).map Grid.toRows)
private def box17503_1_gram86_run8 : Option (Grid 11) := box17503_1_gram86_run8Rows.map Grid.ofRows
private theorem box17503_1_gram86_run8_eq : (box17503_1_gram86_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a9802180a28597a471a474a17481a0419041)) = box17503_1_gram86_run8 := by decide +kernel

private def box17503_1_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram86_run8.bind (run row17503Orientation.signs 6 0x9276976297a192a172a1a980))).map Grid.toRows)
private def box17503_1_gram86_run16 : Option (Grid 11) := box17503_1_gram86_run16Rows.map Grid.ofRows
private theorem box17503_1_gram86_run16_eq : (box17503_1_gram86_run8.bind (run row17503Orientation.signs 6 0x9276976297a192a172a1a980)) = box17503_1_gram86_run16 := by decide +kernel

private theorem box17503_1_gram86_run : box17503_1_gram85_left.bind (run row17503Orientation.signs 22 0x9276976297a192a172a1a9802180a28597a471a474a17481a041904182313210918484a1a081408180312180) = box17503_1_gram86_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276976297a192a172a1a9802180a28597a471a474a17481a041904182313210918484a1a081408180312180 box17503_1_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276976297a192a172a1a9802180a28597a471a474a17481a0419041 box17503_1_gram86_run8_eq (box17503_1_gram86_run16_eq))

def box17503_1_gram86 : Tree 11 := .close 22 0x9276976297a192a172a1a9802180a28597a471a474a17481a041904182313210918484a1a081408180312180
private theorem box17503_1_gram86_checked : box17503_1_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram86_run (by decide +kernel)

private def box17503_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram85_right.bind (run row17503Orientation.signs 8 0x7481a0414031748390839381438191a887a184a1a0818031))).map Grid.toRows)
private def box17503_1_gram87_run0 : Option (Grid 11) := box17503_1_gram87_run0Rows.map Grid.ofRows
private theorem box17503_1_gram87_run0_eq : (box17503_1_gram85_right.bind (run row17503Orientation.signs 8 0x7481a0414031748390839381438191a887a184a1a0818031)) = box17503_1_gram87_run0 := by decide +kernel

private def box17503_1_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram87_run0.bind (run row17503Orientation.signs 4 0x7481a04140317483))).map Grid.toRows)
private def box17503_1_gram87_run8 : Option (Grid 11) := box17503_1_gram87_run8Rows.map Grid.ofRows
private theorem box17503_1_gram87_run8_eq : (box17503_1_gram87_run0.bind (run row17503Orientation.signs 4 0x7481a04140317483)) = box17503_1_gram87_run8 := by decide +kernel

private theorem box17503_1_gram87_run : box17503_1_gram85_right.bind (run row17503Orientation.signs 12 0x7481a0414031748390839381438191a887a184a1a0818031) = box17503_1_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x7481a0414031748390839381438191a887a184a1a0818031 box17503_1_gram87_run0_eq (box17503_1_gram87_run8_eq)

private def box17503_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram87_run8 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram87_left : Option (Grid 11) := box17503_1_gram87_leftRows.map Grid.ofRows
private theorem box17503_1_gram87_left_eq : splitChild? row17503Orientation.signs box17503_1_gram87_run8 0 0 1 10 (78446336151048) false = box17503_1_gram87_left := by decide +kernel

private def box17503_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram87_run8 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram87_right : Option (Grid 11) := box17503_1_gram87_rightRows.map Grid.ofRows
private theorem box17503_1_gram87_right_eq : splitChild? row17503Orientation.signs box17503_1_gram87_run8 0 0 1 10 (78446336151048) true = box17503_1_gram87_right := by decide +kernel

private def box17503_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram87_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031718387a14381a98071a4918484a174a1))).map Grid.toRows)
private def box17503_1_gram88_run0 : Option (Grid 11) := box17503_1_gram88_run0Rows.map Grid.ofRows
private theorem box17503_1_gram88_run0_eq : (box17503_1_gram87_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031718387a14381a98071a4918484a174a1)) = box17503_1_gram88_run0 := by decide +kernel

private def box17503_1_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram88_run0.bind (run row17503Orientation.signs 8 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031))).map Grid.toRows)
private def box17503_1_gram88_run8 : Option (Grid 11) := box17503_1_gram88_run8Rows.map Grid.ofRows
private theorem box17503_1_gram88_run8_eq : (box17503_1_gram88_run0.bind (run row17503Orientation.signs 8 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031)) = box17503_1_gram88_run8 := by decide +kernel

private def box17503_1_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram88_run8.bind (run row17503Orientation.signs 8 0x90a1a98090a1a671a9806194a67490a142a0))).map Grid.toRows)
private def box17503_1_gram88_run16 : Option (Grid 11) := box17503_1_gram88_run16Rows.map Grid.ofRows
private theorem box17503_1_gram88_run16_eq : (box17503_1_gram88_run8.bind (run row17503Orientation.signs 8 0x90a1a98090a1a671a9806194a67490a142a0)) = box17503_1_gram88_run16 := by decide +kernel

private def box17503_1_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram88_run16.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_1_gram88_run24 : Option (Grid 11) := box17503_1_gram88_run24Rows.map Grid.ofRows
private theorem box17503_1_gram88_run24_eq : (box17503_1_gram88_run16.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_1_gram88_run24 := by decide +kernel

private theorem box17503_1_gram88_run : box17503_1_gram87_left.bind (run row17503Orientation.signs 25 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031718387a14381a98071a4918484a174a1) = box17503_1_gram88_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031718387a14381a98071a4918484a174a1 box17503_1_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031 box17503_1_gram88_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90a1a98090a1a671a9806194a67490a142a0 box17503_1_gram88_run16_eq (box17503_1_gram88_run24_eq)))

private def box17503_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram88_run24 0 0 8 10 (-182118449849976) false).map Grid.toRows)
private def box17503_1_gram88_left : Option (Grid 11) := box17503_1_gram88_leftRows.map Grid.ofRows
private theorem box17503_1_gram88_left_eq : splitChild? row17503Orientation.signs box17503_1_gram88_run24 0 0 8 10 (-182118449849976) false = box17503_1_gram88_left := by decide +kernel

private def box17503_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram88_run24 0 0 8 10 (-182118449849976) true).map Grid.toRows)
private def box17503_1_gram88_right : Option (Grid 11) := box17503_1_gram88_rightRows.map Grid.ofRows
private theorem box17503_1_gram88_right_eq : splitChild? row17503Orientation.signs box17503_1_gram88_run24 0 0 8 10 (-182118449849976) true = box17503_1_gram88_right := by decide +kernel

private def box17503_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram88_left.bind (run row17503Orientation.signs 8 0xa296a28592a1a671a27121a0a980824061a991a8729642969276718397a187a184a192a190a140a1a081a980))).map Grid.toRows)
private def box17503_1_gram89_run0 : Option (Grid 11) := box17503_1_gram89_run0Rows.map Grid.ofRows
private theorem box17503_1_gram89_run0_eq : (box17503_1_gram88_left.bind (run row17503Orientation.signs 8 0xa296a28592a1a671a27121a0a980824061a991a8729642969276718397a187a184a192a190a140a1a081a980)) = box17503_1_gram89_run0 := by decide +kernel

private def box17503_1_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram89_run0.bind (run row17503Orientation.signs 8 0xa296a28592a1a671a27121a0a980824061a991a87296429692767183))).map Grid.toRows)
private def box17503_1_gram89_run8 : Option (Grid 11) := box17503_1_gram89_run8Rows.map Grid.ofRows
private theorem box17503_1_gram89_run8_eq : (box17503_1_gram89_run0.bind (run row17503Orientation.signs 8 0xa296a28592a1a671a27121a0a980824061a991a87296429692767183)) = box17503_1_gram89_run8 := by decide +kernel

private def box17503_1_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram89_run8.bind (run row17503Orientation.signs 6 0xa296a28592a1a671a27121a0))).map Grid.toRows)
private def box17503_1_gram89_run16 : Option (Grid 11) := box17503_1_gram89_run16Rows.map Grid.ofRows
private theorem box17503_1_gram89_run16_eq : (box17503_1_gram89_run8.bind (run row17503Orientation.signs 6 0xa296a28592a1a671a27121a0)) = box17503_1_gram89_run16 := by decide +kernel

private theorem box17503_1_gram89_run : box17503_1_gram88_left.bind (run row17503Orientation.signs 22 0xa296a28592a1a671a27121a0a980824061a991a8729642969276718397a187a184a192a190a140a1a081a980) = box17503_1_gram89_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa296a28592a1a671a27121a0a980824061a991a8729642969276718397a187a184a192a190a140a1a081a980 box17503_1_gram89_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa296a28592a1a671a27121a0a980824061a991a87296429692767183 box17503_1_gram89_run8_eq (box17503_1_gram89_run16_eq))

def box17503_1_gram89 : Tree 11 := .close 22 0xa296a28592a1a671a27121a0a980824061a991a8729642969276718397a187a184a192a190a140a1a081a980
private theorem box17503_1_gram89_checked : box17503_1_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram88_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram89_run (by decide +kernel)

private def box17503_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram88_right.bind (run row17503Orientation.signs 8 0x75a190a15183a98053a8a38553a851a8))).map Grid.toRows)
private def box17503_1_gram90_run0 : Option (Grid 11) := box17503_1_gram90_run0Rows.map Grid.ofRows
private theorem box17503_1_gram90_run0_eq : (box17503_1_gram88_right.bind (run row17503Orientation.signs 8 0x75a190a15183a98053a8a38553a851a8)) = box17503_1_gram90_run0 := by decide +kernel

private theorem box17503_1_gram90_run : box17503_1_gram88_right.bind (run row17503Orientation.signs 8 0x75a190a15183a98053a8a38553a851a8) = box17503_1_gram90_run0 :=
  box17503_1_gram90_run0_eq

private def box17503_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram90_run0 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram90_left : Option (Grid 11) := box17503_1_gram90_leftRows.map Grid.ofRows
private theorem box17503_1_gram90_left_eq : splitChild? row17503Orientation.signs box17503_1_gram90_run0 0 0 1 8 (132432779278012) false = box17503_1_gram90_left := by decide +kernel

private def box17503_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram90_run0 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram90_right : Option (Grid 11) := box17503_1_gram90_rightRows.map Grid.ofRows
private theorem box17503_1_gram90_right_eq : splitChild? row17503Orientation.signs box17503_1_gram90_run0 0 0 1 8 (132432779278012) true = box17503_1_gram90_right := by decide +kernel

private def box17503_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram90_left.bind (run row17503Orientation.signs 8 0x8271726187312180824061a97296429692766194918497a187a184a192a140a1a0818031a980))).map Grid.toRows)
private def box17503_1_gram91_run0 : Option (Grid 11) := box17503_1_gram91_run0Rows.map Grid.ofRows
private theorem box17503_1_gram91_run0_eq : (box17503_1_gram90_left.bind (run row17503Orientation.signs 8 0x8271726187312180824061a97296429692766194918497a187a184a192a140a1a0818031a980)) = box17503_1_gram91_run0 := by decide +kernel

private def box17503_1_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram91_run0.bind (run row17503Orientation.signs 8 0x8271726187312180824061a972964296927661949184))).map Grid.toRows)
private def box17503_1_gram91_run8 : Option (Grid 11) := box17503_1_gram91_run8Rows.map Grid.ofRows
private theorem box17503_1_gram91_run8_eq : (box17503_1_gram91_run0.bind (run row17503Orientation.signs 8 0x8271726187312180824061a972964296927661949184)) = box17503_1_gram91_run8 := by decide +kernel

private def box17503_1_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram91_run8.bind (run row17503Orientation.signs 3 0x827172618731))).map Grid.toRows)
private def box17503_1_gram91_run16 : Option (Grid 11) := box17503_1_gram91_run16Rows.map Grid.ofRows
private theorem box17503_1_gram91_run16_eq : (box17503_1_gram91_run8.bind (run row17503Orientation.signs 3 0x827172618731)) = box17503_1_gram91_run16 := by decide +kernel

private theorem box17503_1_gram91_run : box17503_1_gram90_left.bind (run row17503Orientation.signs 19 0x8271726187312180824061a97296429692766194918497a187a184a192a140a1a0818031a980) = box17503_1_gram91_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8271726187312180824061a97296429692766194918497a187a184a192a140a1a0818031a980 box17503_1_gram91_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8271726187312180824061a972964296927661949184 box17503_1_gram91_run8_eq (box17503_1_gram91_run16_eq))

def box17503_1_gram91 : Tree 11 := .close 19 0x8271726187312180824061a97296429692766194918497a187a184a192a140a1a0818031a980
private theorem box17503_1_gram91_checked : box17503_1_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram90_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram91_run (by decide +kernel)

private def box17503_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram90_right.bind (run row17503Orientation.signs 8 0x605260a1a6716571a071703161a951a850a861949184718370a1a981a0818031))).map Grid.toRows)
private def box17503_1_gram92_run0 : Option (Grid 11) := box17503_1_gram92_run0Rows.map Grid.ofRows
private theorem box17503_1_gram92_run0_eq : (box17503_1_gram90_right.bind (run row17503Orientation.signs 8 0x605260a1a6716571a071703161a951a850a861949184718370a1a981a0818031)) = box17503_1_gram92_run0 := by decide +kernel

private def box17503_1_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram92_run0.bind (run row17503Orientation.signs 8 0x605260a1a6716571a071703161a951a8))).map Grid.toRows)
private def box17503_1_gram92_run8 : Option (Grid 11) := box17503_1_gram92_run8Rows.map Grid.ofRows
private theorem box17503_1_gram92_run8_eq : (box17503_1_gram92_run0.bind (run row17503Orientation.signs 8 0x605260a1a6716571a071703161a951a8)) = box17503_1_gram92_run8 := by decide +kernel

private theorem box17503_1_gram92_run : box17503_1_gram90_right.bind (run row17503Orientation.signs 16 0x605260a1a6716571a071703161a951a850a861949184718370a1a981a0818031) = box17503_1_gram92_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x605260a1a6716571a071703161a951a850a861949184718370a1a981a0818031 box17503_1_gram92_run0_eq (box17503_1_gram92_run8_eq)

def box17503_1_gram92 : Tree 11 := .close 16 0x605260a1a6716571a071703161a951a850a861949184718370a1a981a0818031
private theorem box17503_1_gram92_checked : box17503_1_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram90_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram92_run (by decide +kernel)

def box17503_1_gram90 : Tree 11 := .split 8 0x75a190a15183a98053a8a38553a851a8 1 8 (132432779278012) box17503_1_gram91 box17503_1_gram92
private theorem box17503_1_gram90_checked : box17503_1_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram90_run box17503_1_gram90_left_eq box17503_1_gram90_right_eq box17503_1_gram91_checked box17503_1_gram92_checked

def box17503_1_gram88 : Tree 11 := .split 25 0x90a1a98090a1a671a9806194a67490a142a0a98064a774a172a190a1a371a0414031718387a14381a98071a4918484a174a1 8 10 (-182118449849976) box17503_1_gram89 box17503_1_gram90
private theorem box17503_1_gram88_checked : box17503_1_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram87_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram88_run box17503_1_gram88_left_eq box17503_1_gram88_right_eq box17503_1_gram89_checked box17503_1_gram90_checked

private def box17503_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram87_right.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081))).map Grid.toRows)
private def box17503_1_gram93_run0 : Option (Grid 11) := box17503_1_gram93_run0Rows.map Grid.ofRows
private theorem box17503_1_gram93_run0_eq : (box17503_1_gram87_right.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081)) = box17503_1_gram93_run0 := by decide +kernel

private def box17503_1_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram93_run0.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a941))).map Grid.toRows)
private def box17503_1_gram93_run8 : Option (Grid 11) := box17503_1_gram93_run8Rows.map Grid.ofRows
private theorem box17503_1_gram93_run8_eq : (box17503_1_gram93_run0.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a941)) = box17503_1_gram93_run8 := by decide +kernel

private def box17503_1_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram93_run8.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a1))).map Grid.toRows)
private def box17503_1_gram93_run16 : Option (Grid 11) := box17503_1_gram93_run16Rows.map Grid.ofRows
private theorem box17503_1_gram93_run16_eq : (box17503_1_gram93_run8.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a1)) = box17503_1_gram93_run16 := by decide +kernel

private def box17503_1_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram93_run16.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a0))).map Grid.toRows)
private def box17503_1_gram93_run24 : Option (Grid 11) := box17503_1_gram93_run24Rows.map Grid.ofRows
private theorem box17503_1_gram93_run24_eq : (box17503_1_gram93_run16.bind (run row17503Orientation.signs 8 0x8321218082408230321021a94296927682a572a1a27142a0)) = box17503_1_gram93_run24 := by decide +kernel

private def box17503_1_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram93_run24.bind (run row17503Orientation.signs 4 0x8321218082408230))).map Grid.toRows)
private def box17503_1_gram93_run32 : Option (Grid 11) := box17503_1_gram93_run32Rows.map Grid.ofRows
private theorem box17503_1_gram93_run32_eq : (box17503_1_gram93_run24.bind (run row17503Orientation.signs 4 0x8321218082408230)) = box17503_1_gram93_run32 := by decide +kernel

private theorem box17503_1_gram93_run : box17503_1_gram87_right.bind (run row17503Orientation.signs 36 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081) = box17503_1_gram93_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081 box17503_1_gram93_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a941 box17503_1_gram93_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a1 box17503_1_gram93_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8321218082408230321021a94296927682a572a1a27142a0 box17503_1_gram93_run24_eq (box17503_1_gram93_run32_eq))))

def box17503_1_gram93 : Tree 11 := .close 36 0x8321218082408230321021a94296927682a572a1a27142a02130321021a964a77296927697a174a172a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081
private theorem box17503_1_gram93_checked : box17503_1_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram87_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram93_run (by decide +kernel)

def box17503_1_gram87 : Tree 11 := .split 12 0x7481a0414031748390839381438191a887a184a1a0818031 1 10 (78446336151048) box17503_1_gram88 box17503_1_gram93
private theorem box17503_1_gram87_checked : box17503_1_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram85_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram87_run box17503_1_gram87_left_eq box17503_1_gram87_right_eq box17503_1_gram88_checked box17503_1_gram93_checked

def box17503_1_gram85 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram86 box17503_1_gram87
private theorem box17503_1_gram85_checked : box17503_1_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram84_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram85_run box17503_1_gram85_left_eq box17503_1_gram85_right_eq box17503_1_gram86_checked box17503_1_gram87_checked

private def box17503_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram84_right.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_1_gram94_run0 : Option (Grid 11) := box17503_1_gram94_run0Rows.map Grid.ofRows
private theorem box17503_1_gram94_run0_eq : (box17503_1_gram84_right.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_1_gram94_run0 := by decide +kernel

private theorem box17503_1_gram94_run : box17503_1_gram84_right.bind (run row17503Orientation.signs 1 0x82a5) = box17503_1_gram94_run0 :=
  box17503_1_gram94_run0_eq

private def box17503_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram94_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram94_left : Option (Grid 11) := box17503_1_gram94_leftRows.map Grid.ofRows
private theorem box17503_1_gram94_left_eq : splitChild? row17503Orientation.signs box17503_1_gram94_run0 0 0 1 8 (119903842321146) false = box17503_1_gram94_left := by decide +kernel

private def box17503_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram94_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram94_right : Option (Grid 11) := box17503_1_gram94_rightRows.map Grid.ofRows
private theorem box17503_1_gram94_right_eq : splitChild? row17503Orientation.signs box17503_1_gram94_run0 0 0 1 8 (119903842321146) true = box17503_1_gram94_right := by decide +kernel

private def box17503_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram94_left.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081a0418231a32121803210408180312180))).map Grid.toRows)
private def box17503_1_gram95_run0 : Option (Grid 11) := box17503_1_gram95_run0Rows.map Grid.ofRows
private theorem box17503_1_gram95_run0_eq : (box17503_1_gram94_left.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081a0418231a32121803210408180312180)) = box17503_1_gram95_run0 := by decide +kernel

private def box17503_1_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram95_run0.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081))).map Grid.toRows)
private def box17503_1_gram95_run8 : Option (Grid 11) := box17503_1_gram95_run8Rows.map Grid.ofRows
private theorem box17503_1_gram95_run8_eq : (box17503_1_gram95_run0.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081)) = box17503_1_gram95_run8 := by decide +kernel

private def box17503_1_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram95_run8.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976292a172a142a14381328184a082a042a0))).map Grid.toRows)
private def box17503_1_gram95_run16 : Option (Grid 11) := box17503_1_gram95_run16Rows.map Grid.ofRows
private theorem box17503_1_gram95_run16_eq : (box17503_1_gram95_run8.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976292a172a142a14381328184a082a042a0)) = box17503_1_gram95_run16 := by decide +kernel

private def box17503_1_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram95_run16.bind (run row17503Orientation.signs 7 0x42969276645354a2658263729762))).map Grid.toRows)
private def box17503_1_gram95_run24 : Option (Grid 11) := box17503_1_gram95_run24Rows.map Grid.ofRows
private theorem box17503_1_gram95_run24_eq : (box17503_1_gram95_run16.bind (run row17503Orientation.signs 7 0x42969276645354a2658263729762)) = box17503_1_gram95_run24 := by decide +kernel

private theorem box17503_1_gram95_run : box17503_1_gram94_left.bind (run row17503Orientation.signs 31 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081a0418231a32121803210408180312180) = box17503_1_gram95_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081a0418231a32121803210408180312180 box17503_1_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081 box17503_1_gram95_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x42969276645354a265826372976292a172a142a14381328184a082a042a0 box17503_1_gram95_run16_eq (box17503_1_gram95_run24_eq)))

def box17503_1_gram95 : Tree 11 := .close 31 0x42969276645354a265826372976292a172a142a14381328184a082a042a0a980a280218053a882a5a28582a1a081a0418231a32121803210408180312180
private theorem box17503_1_gram95_checked : box17503_1_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram94_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram95_run (by decide +kernel)

private def box17503_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram94_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram96_run0 : Option (Grid 11) := box17503_1_gram96_run0Rows.map Grid.ofRows
private theorem box17503_1_gram96_run0_eq : (box17503_1_gram94_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram96_run0 := by decide +kernel

private theorem box17503_1_gram96_run : box17503_1_gram94_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram96_run0 :=
  box17503_1_gram96_run0_eq

private def box17503_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram96_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram96_left : Option (Grid 11) := box17503_1_gram96_leftRows.map Grid.ofRows
private theorem box17503_1_gram96_left_eq : splitChild? row17503Orientation.signs box17503_1_gram96_run0 0 0 1 10 (78446336151048) false = box17503_1_gram96_left := by decide +kernel

private def box17503_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram96_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram96_right : Option (Grid 11) := box17503_1_gram96_rightRows.map Grid.ofRows
private theorem box17503_1_gram96_right_eq : splitChild? row17503Orientation.signs box17503_1_gram96_run0 0 0 1 10 (78446336151048) true = box17503_1_gram96_right := by decide +kernel

private def box17503_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram96_left.bind (run row17503Orientation.signs 8 0x512050a8a081a041908393814081918484a1))).map Grid.toRows)
private def box17503_1_gram97_run0 : Option (Grid 11) := box17503_1_gram97_run0Rows.map Grid.ofRows
private theorem box17503_1_gram97_run0_eq : (box17503_1_gram96_left.bind (run row17503Orientation.signs 8 0x512050a8a081a041908393814081918484a1)) = box17503_1_gram97_run0 := by decide +kernel

private def box17503_1_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram97_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_1_gram97_run8 : Option (Grid 11) := box17503_1_gram97_run8Rows.map Grid.ofRows
private theorem box17503_1_gram97_run8_eq : (box17503_1_gram97_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_1_gram97_run8 := by decide +kernel

private theorem box17503_1_gram97_run : box17503_1_gram96_left.bind (run row17503Orientation.signs 9 0x512050a8a081a041908393814081918484a1) = box17503_1_gram97_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512050a8a081a041908393814081918484a1 box17503_1_gram97_run0_eq (box17503_1_gram97_run8_eq)

private def box17503_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram97_run8 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram97_left : Option (Grid 11) := box17503_1_gram97_leftRows.map Grid.ofRows
private theorem box17503_1_gram97_left_eq : splitChild? row17503Orientation.signs box17503_1_gram97_run8 0 0 8 10 (-156200421425244) false = box17503_1_gram97_left := by decide +kernel

private def box17503_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram97_run8 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram97_right : Option (Grid 11) := box17503_1_gram97_rightRows.map Grid.ofRows
private theorem box17503_1_gram97_right_eq : splitChild? row17503Orientation.signs box17503_1_gram97_run8 0 0 8 10 (-156200421425244) true = box17503_1_gram97_right := by decide +kernel

private def box17503_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram97_left.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a19381a25121a051a8918484a1a081a980))).map Grid.toRows)
private def box17503_1_gram98_run0 : Option (Grid 11) := box17503_1_gram98_run0Rows.map Grid.ofRows
private theorem box17503_1_gram98_run0_eq : (box17503_1_gram97_left.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a19381a25121a051a8918484a1a081a980)) = box17503_1_gram98_run0 := by decide +kernel

private def box17503_1_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram98_run0.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a1))).map Grid.toRows)
private def box17503_1_gram98_run8 : Option (Grid 11) := box17503_1_gram98_run8Rows.map Grid.ofRows
private theorem box17503_1_gram98_run8_eq : (box17503_1_gram98_run0.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a1)) = box17503_1_gram98_run8 := by decide +kernel

private def box17503_1_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram98_run8.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a2518231a980))).map Grid.toRows)
private def box17503_1_gram98_run16 : Option (Grid 11) := box17503_1_gram98_run16Rows.map Grid.ofRows
private theorem box17503_1_gram98_run16_eq : (box17503_1_gram98_run8.bind (run row17503Orientation.signs 8 0x80929082905292a190a1a2518231a980)) = box17503_1_gram98_run16 := by decide +kernel

private theorem box17503_1_gram98_run : box17503_1_gram97_left.bind (run row17503Orientation.signs 24 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a19381a25121a051a8918484a1a081a980) = box17503_1_gram98_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a19381a25121a051a8918484a1a081a980 box17503_1_gram98_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a1 box17503_1_gram98_run8_eq (box17503_1_gram98_run16_eq))

def box17503_1_gram98 : Tree 11 := .close 24 0x80929082905292a190a1a2518231a98021802130321021a99276908397a172a19381a25121a051a8918484a1a081a980
private theorem box17503_1_gram98_checked : box17503_1_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram97_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram98_run (by decide +kernel)

private def box17503_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram97_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980215051a850a887a184a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram99_run0 : Option (Grid 11) := box17503_1_gram99_run0Rows.map Grid.ofRows
private theorem box17503_1_gram99_run0_eq : (box17503_1_gram97_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980215051a850a887a184a140a1a381a081)) = box17503_1_gram99_run0 := by decide +kernel

private def box17503_1_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram99_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980))).map Grid.toRows)
private def box17503_1_gram99_run8 : Option (Grid 11) := box17503_1_gram99_run8Rows.map Grid.ofRows
private theorem box17503_1_gram99_run8_eq : (box17503_1_gram99_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980)) = box17503_1_gram99_run8 := by decide +kernel

private def box17503_1_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram99_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285))).map Grid.toRows)
private def box17503_1_gram99_run16 : Option (Grid 11) := box17503_1_gram99_run16Rows.map Grid.ofRows
private theorem box17503_1_gram99_run16_eq : (box17503_1_gram99_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285)) = box17503_1_gram99_run16 := by decide +kernel

private theorem box17503_1_gram99_run : box17503_1_gram97_right.bind (run row17503Orientation.signs 22 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980215051a850a887a184a140a1a381a081) = box17503_1_gram99_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980215051a850a887a184a140a1a381a081 box17503_1_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980 box17503_1_gram99_run8_eq (box17503_1_gram99_run16_eq))

def box17503_1_gram99 : Tree 11 := .close 22 0x312021a932a8927682a5a285918497a182a172a19781a25184a0a980215051a850a887a184a140a1a381a081
private theorem box17503_1_gram99_checked : box17503_1_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram97_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram99_run (by decide +kernel)

def box17503_1_gram97 : Tree 11 := .split 9 0x512050a8a081a041908393814081918484a1 8 10 (-156200421425244) box17503_1_gram98 box17503_1_gram99
private theorem box17503_1_gram97_checked : box17503_1_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram97_run box17503_1_gram97_left_eq box17503_1_gram97_right_eq box17503_1_gram98_checked box17503_1_gram99_checked

private def box17503_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram96_right.bind (run row17503Orientation.signs 6 0xa041a3854381408191a484a1))).map Grid.toRows)
private def box17503_1_gram100_run0 : Option (Grid 11) := box17503_1_gram100_run0Rows.map Grid.ofRows
private theorem box17503_1_gram100_run0_eq : (box17503_1_gram96_right.bind (run row17503Orientation.signs 6 0xa041a3854381408191a484a1)) = box17503_1_gram100_run0 := by decide +kernel

private theorem box17503_1_gram100_run : box17503_1_gram96_right.bind (run row17503Orientation.signs 6 0xa041a3854381408191a484a1) = box17503_1_gram100_run0 :=
  box17503_1_gram100_run0_eq

private def box17503_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram100_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram100_left : Option (Grid 11) := box17503_1_gram100_leftRows.map Grid.ofRows
private theorem box17503_1_gram100_left_eq : splitChild? row17503Orientation.signs box17503_1_gram100_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram100_left := by decide +kernel

private def box17503_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram100_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram100_right : Option (Grid 11) := box17503_1_gram100_rightRows.map Grid.ofRows
private theorem box17503_1_gram100_right_eq : splitChild? row17503Orientation.signs box17503_1_gram100_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram100_right := by decide +kernel

private def box17503_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram100_left.bind (run row17503Orientation.signs 8 0x64a774a1a38571a4908374a17481938153a89184748387a184a1))).map Grid.toRows)
private def box17503_1_gram101_run0 : Option (Grid 11) := box17503_1_gram101_run0Rows.map Grid.ofRows
private theorem box17503_1_gram101_run0_eq : (box17503_1_gram100_left.bind (run row17503Orientation.signs 8 0x64a774a1a38571a4908374a17481938153a89184748387a184a1)) = box17503_1_gram101_run0 := by decide +kernel

private def box17503_1_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram101_run0.bind (run row17503Orientation.signs 5 0x64a774a1a38571a49083))).map Grid.toRows)
private def box17503_1_gram101_run8 : Option (Grid 11) := box17503_1_gram101_run8Rows.map Grid.ofRows
private theorem box17503_1_gram101_run8_eq : (box17503_1_gram101_run0.bind (run row17503Orientation.signs 5 0x64a774a1a38571a49083)) = box17503_1_gram101_run8 := by decide +kernel

private theorem box17503_1_gram101_run : box17503_1_gram100_left.bind (run row17503Orientation.signs 13 0x64a774a1a38571a4908374a17481938153a89184748387a184a1) = box17503_1_gram101_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a774a1a38571a4908374a17481938153a89184748387a184a1 box17503_1_gram101_run0_eq (box17503_1_gram101_run8_eq)

private def box17503_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram101_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram101_left : Option (Grid 11) := box17503_1_gram101_leftRows.map Grid.ofRows
private theorem box17503_1_gram101_left_eq : splitChild? row17503Orientation.signs box17503_1_gram101_run8 0 0 1 8 (132432779278012) false = box17503_1_gram101_left := by decide +kernel

private def box17503_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram101_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram101_right : Option (Grid 11) := box17503_1_gram101_rightRows.map Grid.ofRows
private theorem box17503_1_gram101_right_eq : splitChild? row17503Orientation.signs box17503_1_gram101_run8 0 0 1 8 (132432779278012) true = box17503_1_gram101_right := by decide +kernel

private def box17503_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram101_left.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184518387a184a190a170a1a981a0818031))).map Grid.toRows)
private def box17503_1_gram102_run0 : Option (Grid 11) := box17503_1_gram102_run0Rows.map Grid.ofRows
private theorem box17503_1_gram102_run0_eq : (box17503_1_gram101_left.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184518387a184a190a170a1a981a0818031)) = box17503_1_gram102_run0 := by decide +kernel

private def box17503_1_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram102_run0.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184))).map Grid.toRows)
private def box17503_1_gram102_run8 : Option (Grid 11) := box17503_1_gram102_run8Rows.map Grid.ofRows
private theorem box17503_1_gram102_run8_eq : (box17503_1_gram102_run0.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184)) = box17503_1_gram102_run8 := by decide +kernel

private def box17503_1_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram102_run8.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a197817281408165718271a2518731))).map Grid.toRows)
private def box17503_1_gram102_run16 : Option (Grid 11) := box17503_1_gram102_run16Rows.map Grid.ofRows
private theorem box17503_1_gram102_run16_eq : (box17503_1_gram102_run8.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a197817281408165718271a2518731)) = box17503_1_gram102_run16 := by decide +kernel

private def box17503_1_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram102_run16.bind (run row17503Orientation.signs 6 0x907690846084869297626052))).map Grid.toRows)
private def box17503_1_gram102_run24 : Option (Grid 11) := box17503_1_gram102_run24Rows.map Grid.ofRows
private theorem box17503_1_gram102_run24_eq : (box17503_1_gram102_run16.bind (run row17503Orientation.signs 6 0x907690846084869297626052)) = box17503_1_gram102_run24 := by decide +kernel

private theorem box17503_1_gram102_run : box17503_1_gram101_left.bind (run row17503Orientation.signs 30 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184518387a184a190a170a1a981a0818031) = box17503_1_gram102_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184518387a184a190a170a1a981a0818031 box17503_1_gram102_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184 box17503_1_gram102_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90769084608486929762605292a197817281408165718271a2518731 box17503_1_gram102_run16_eq (box17503_1_gram102_run24_eq)))

def box17503_1_gram102 : Tree 11 := .close 30 0x90769084608486929762605292a197817281408165718271a25187317031a980218075a851a850a861949184518387a184a190a170a1a981a0818031
private theorem box17503_1_gram102_checked : box17503_1_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram101_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram102_run (by decide +kernel)

private def box17503_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram101_right.bind (run row17503Orientation.signs 8 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183a08387a184a140a1a381a08140818031))).map Grid.toRows)
private def box17503_1_gram103_run0 : Option (Grid 11) := box17503_1_gram103_run0Rows.map Grid.ofRows
private theorem box17503_1_gram103_run0_eq : (box17503_1_gram101_right.bind (run row17503Orientation.signs 8 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183a08387a184a140a1a381a08140818031)) = box17503_1_gram103_run0 := by decide +kernel

private def box17503_1_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram103_run0.bind (run row17503Orientation.signs 8 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183))).map Grid.toRows)
private def box17503_1_gram103_run8 : Option (Grid 11) := box17503_1_gram103_run8Rows.map Grid.ofRows
private theorem box17503_1_gram103_run8_eq : (box17503_1_gram103_run0.bind (run row17503Orientation.signs 8 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183)) = box17503_1_gram103_run8 := by decide +kernel

private def box17503_1_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram103_run8.bind (run row17503Orientation.signs 8 0x42a04280824084204296927697a192a172a1))).map Grid.toRows)
private def box17503_1_gram103_run16 : Option (Grid 11) := box17503_1_gram103_run16Rows.map Grid.ofRows
private theorem box17503_1_gram103_run16_eq : (box17503_1_gram103_run8.bind (run row17503Orientation.signs 8 0x42a04280824084204296927697a192a172a1)) = box17503_1_gram103_run16 := by decide +kernel

private def box17503_1_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram103_run16.bind (run row17503Orientation.signs 1 0x42a0))).map Grid.toRows)
private def box17503_1_gram103_run24 : Option (Grid 11) := box17503_1_gram103_run24Rows.map Grid.ofRows
private theorem box17503_1_gram103_run24_eq : (box17503_1_gram103_run16.bind (run row17503Orientation.signs 1 0x42a0)) = box17503_1_gram103_run24 := by decide +kernel

private theorem box17503_1_gram103_run : box17503_1_gram101_right.bind (run row17503Orientation.signs 25 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183a08387a184a140a1a381a08140818031) = box17503_1_gram103_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183a08387a184a140a1a381a08140818031 box17503_1_gram103_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183 box17503_1_gram103_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x42a04280824084204296927697a192a172a1 box17503_1_gram103_run16_eq (box17503_1_gram103_run24_eq)))

def box17503_1_gram103 : Tree 11 := .close 25 0x42a04280824084204296927697a192a172a140a1a0814081a94142a021a091847183a08387a184a140a1a381a08140818031
private theorem box17503_1_gram103_checked : box17503_1_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram101_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram103_run (by decide +kernel)

def box17503_1_gram101 : Tree 11 := .split 13 0x64a774a1a38571a4908374a17481938153a89184748387a184a1 1 8 (132432779278012) box17503_1_gram102 box17503_1_gram103
private theorem box17503_1_gram101_checked : box17503_1_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram100_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram101_run box17503_1_gram101_left_eq box17503_1_gram101_right_eq box17503_1_gram102_checked box17503_1_gram103_checked

private def box17503_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram100_right.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4518374a17481a081a03153a884a1a381))).map Grid.toRows)
private def box17503_1_gram104_run0 : Option (Grid 11) := box17503_1_gram104_run0Rows.map Grid.ofRows
private theorem box17503_1_gram104_run0_eq : (box17503_1_gram100_right.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4518374a17481a081a03153a884a1a381)) = box17503_1_gram104_run0 := by decide +kernel

private def box17503_1_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram104_run0.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4))).map Grid.toRows)
private def box17503_1_gram104_run8 : Option (Grid 11) := box17503_1_gram104_run8Rows.map Grid.ofRows
private theorem box17503_1_gram104_run8_eq : (box17503_1_gram104_run0.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4)) = box17503_1_gram104_run8 := by decide +kernel

private def box17503_1_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram104_run8.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a1))).map Grid.toRows)
private def box17503_1_gram104_run16 : Option (Grid 11) := box17503_1_gram104_run16Rows.map Grid.ofRows
private theorem box17503_1_gram104_run16_eq : (box17503_1_gram104_run8.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a1)) = box17503_1_gram104_run16 := by decide +kernel

private def box17503_1_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram104_run16.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a8))).map Grid.toRows)
private def box17503_1_gram104_run24 : Option (Grid 11) := box17503_1_gram104_run24Rows.map Grid.ofRows
private theorem box17503_1_gram104_run24_eq : (box17503_1_gram104_run16.bind (run row17503Orientation.signs 8 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a8)) = box17503_1_gram104_run24 := by decide +kernel

private def box17503_1_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram104_run24.bind (run row17503Orientation.signs 7 0x21a77296217672a5a285619491a2))).map Grid.toRows)
private def box17503_1_gram104_run32 : Option (Grid 11) := box17503_1_gram104_run32Rows.map Grid.ofRows
private theorem box17503_1_gram104_run32_eq : (box17503_1_gram104_run24.bind (run row17503Orientation.signs 7 0x21a77296217672a5a285619491a2)) = box17503_1_gram104_run32 := by decide +kernel

private theorem box17503_1_gram104_run : box17503_1_gram100_right.bind (run row17503Orientation.signs 39 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4518374a17481a081a03153a884a1a381) = box17503_1_gram104_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4518374a17481a081a03153a884a1a381 box17503_1_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4 box17503_1_gram104_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a1 box17503_1_gram104_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a8 box17503_1_gram104_run24_eq (box17503_1_gram104_run32_eq))))

def box17503_1_gram104 : Tree 11 := .close 39 0x21a77296217672a5a285619491a292a1a25182a0648021802130612032a864a7927697a4a974605275a174a172a140a1a371a251215051a850a897a471a4518374a17481a081a03153a884a1a381
private theorem box17503_1_gram104_checked : box17503_1_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram100_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram104_run (by decide +kernel)

def box17503_1_gram100 : Tree 11 := .split 6 0xa041a3854381408191a484a1 8 10 (-156200421425244) box17503_1_gram101 box17503_1_gram104
private theorem box17503_1_gram100_checked : box17503_1_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram96_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram100_run box17503_1_gram100_left_eq box17503_1_gram100_right_eq box17503_1_gram101_checked box17503_1_gram104_checked

def box17503_1_gram96 : Tree 11 := .split 1 0x8031 1 10 (78446336151048) box17503_1_gram97 box17503_1_gram100
private theorem box17503_1_gram96_checked : box17503_1_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram94_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram96_run box17503_1_gram96_left_eq box17503_1_gram96_right_eq box17503_1_gram97_checked box17503_1_gram100_checked

def box17503_1_gram94 : Tree 11 := .split 1 0x82a5 1 8 (119903842321146) box17503_1_gram95 box17503_1_gram96
private theorem box17503_1_gram94_checked : box17503_1_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram84_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram94_run box17503_1_gram94_left_eq box17503_1_gram94_right_eq box17503_1_gram95_checked box17503_1_gram96_checked

def box17503_1_gram84 : Tree 11 := .split 0 0x0 8 10 (-169159435637610) box17503_1_gram85 box17503_1_gram94
private theorem box17503_1_gram84_checked : box17503_1_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram84_run box17503_1_gram84_left_eq box17503_1_gram84_right_eq box17503_1_gram85_checked box17503_1_gram94_checked

def box17503_1_gram72 : Tree 11 := .split 1 0x8031 1 10 (65487321938682) box17503_1_gram73 box17503_1_gram84
theorem box17503_1_gram72_checked : box17503_1_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram71_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram72_run box17503_1_gram72_left_eq box17503_1_gram72_right_eq box17503_1_gram73_checked box17503_1_gram84_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
