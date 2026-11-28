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
private def box17503_15_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram960_right.bind (run row17503Orientation.signs 3 0x84a1a041a031))).map Grid.toRows)
private def box17503_15_gram998_run0 : Option (Grid 11) := box17503_15_gram998_run0Rows.map Grid.ofRows
private theorem box17503_15_gram998_run0_eq : (box17503_15_gram960_right.bind (run row17503Orientation.signs 3 0x84a1a041a031)) = box17503_15_gram998_run0 := by decide +kernel

private theorem box17503_15_gram998_run : box17503_15_gram960_right.bind (run row17503Orientation.signs 3 0x84a1a041a031) = box17503_15_gram998_run0 :=
  box17503_15_gram998_run0_eq

private def box17503_15_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram998_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram998_left : Option (Grid 11) := box17503_15_gram998_leftRows.map Grid.ofRows
private theorem box17503_15_gram998_left_eq : splitChild? row17503Orientation.signs box17503_15_gram998_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram998_left := by decide +kernel

private def box17503_15_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram998_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram998_right : Option (Grid 11) := box17503_15_gram998_rightRows.map Grid.ofRows
private theorem box17503_15_gram998_right_eq : splitChild? row17503Orientation.signs box17503_15_gram998_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram998_right := by decide +kernel

private def box17503_15_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram998_left.bind (run row17503Orientation.signs 7 0x91a8a28591a490a487a1a9814081))).map Grid.toRows)
private def box17503_15_gram999_run0 : Option (Grid 11) := box17503_15_gram999_run0Rows.map Grid.ofRows
private theorem box17503_15_gram999_run0_eq : (box17503_15_gram998_left.bind (run row17503Orientation.signs 7 0x91a8a28591a490a487a1a9814081)) = box17503_15_gram999_run0 := by decide +kernel

private theorem box17503_15_gram999_run : box17503_15_gram998_left.bind (run row17503Orientation.signs 7 0x91a8a28591a490a487a1a9814081) = box17503_15_gram999_run0 :=
  box17503_15_gram999_run0_eq

private def box17503_15_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram999_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram999_left : Option (Grid 11) := box17503_15_gram999_leftRows.map Grid.ofRows
private theorem box17503_15_gram999_left_eq : splitChild? row17503Orientation.signs box17503_15_gram999_run0 0 0 1 8 (81750876334516) false = box17503_15_gram999_left := by decide +kernel

private def box17503_15_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram999_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram999_right : Option (Grid 11) := box17503_15_gram999_rightRows.map Grid.ofRows
private theorem box17503_15_gram999_right_eq : splitChild? row17503Orientation.signs box17503_15_gram999_run0 0 0 1 8 (81750876334516) true = box17503_15_gram999_right := by decide +kernel

private def box17503_15_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram999_left.bind (run row17503Orientation.signs 8 0x867191a46194a980648097819081867191a461944081a98084a190818031))).map Grid.toRows)
private def box17503_15_gram1000_run0 : Option (Grid 11) := box17503_15_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1000_run0_eq : (box17503_15_gram999_left.bind (run row17503Orientation.signs 8 0x867191a46194a980648097819081867191a461944081a98084a190818031)) = box17503_15_gram1000_run0 := by decide +kernel

private def box17503_15_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1000_run0.bind (run row17503Orientation.signs 7 0x867191a46194a980648097819081))).map Grid.toRows)
private def box17503_15_gram1000_run8 : Option (Grid 11) := box17503_15_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1000_run8_eq : (box17503_15_gram1000_run0.bind (run row17503Orientation.signs 7 0x867191a46194a980648097819081)) = box17503_15_gram1000_run8 := by decide +kernel

private theorem box17503_15_gram1000_run : box17503_15_gram999_left.bind (run row17503Orientation.signs 15 0x867191a46194a980648097819081867191a461944081a98084a190818031) = box17503_15_gram1000_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x867191a46194a980648097819081867191a461944081a98084a190818031 box17503_15_gram1000_run0_eq (box17503_15_gram1000_run8_eq)

private def box17503_15_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1000_run8 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram1000_left : Option (Grid 11) := box17503_15_gram1000_leftRows.map Grid.ofRows
private theorem box17503_15_gram1000_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1000_run8 0 0 1 10 (188816934543098) false = box17503_15_gram1000_left := by decide +kernel

private def box17503_15_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1000_run8 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram1000_right : Option (Grid 11) := box17503_15_gram1000_rightRows.map Grid.ofRows
private theorem box17503_15_gram1000_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1000_run8 0 0 1 10 (188816934543098) true = box17503_15_gram1000_right := by decide +kernel

private def box17503_15_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1000_left.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194608484a1a381938190819271a0316480))).map Grid.toRows)
private def box17503_15_gram1001_run0 : Option (Grid 11) := box17503_15_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1001_run0_eq : (box17503_15_gram1000_left.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194608484a1a381938190819271a0316480)) = box17503_15_gram1001_run0 := by decide +kernel

private def box17503_15_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1001_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194))).map Grid.toRows)
private def box17503_15_gram1001_run8 : Option (Grid 11) := box17503_15_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1001_run8_eq : (box17503_15_gram1001_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194)) = box17503_15_gram1001_run8 := by decide +kernel

private def box17503_15_gram1001_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1001_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a06480824061204310429661946052))).map Grid.toRows)
private def box17503_15_gram1001_run16 : Option (Grid 11) := box17503_15_gram1001_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1001_run16_eq : (box17503_15_gram1001_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a06480824061204310429661946052)) = box17503_15_gram1001_run16 := by decide +kernel

private def box17503_15_gram1001_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1001_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a2858671))).map Grid.toRows)
private def box17503_15_gram1001_run24 : Option (Grid 11) := box17503_15_gram1001_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1001_run24_eq : (box17503_15_gram1001_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a2858671)) = box17503_15_gram1001_run24 := by decide +kernel

private def box17503_15_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1001_run24.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296))).map Grid.toRows)
private def box17503_15_gram1001_run32 : Option (Grid 11) := box17503_15_gram1001_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1001_run32_eq : (box17503_15_gram1001_run24.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042824032404296)) = box17503_15_gram1001_run32 := by decide +kernel

private theorem box17503_15_gram1001_run : box17503_15_gram1000_left.bind (run row17503Orientation.signs 40 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194608484a1a381938190819271a0316480) = box17503_15_gram1001_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194608484a1a381938190819271a0316480 box17503_15_gram1001_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194 box17503_15_gram1001_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a06480824061204310429661946052 box17503_15_gram1001_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a2858671 box17503_15_gram1001_run24_eq (box17503_15_gram1001_run32_eq))))

def box17503_15_gram1001 : Tree 11 := .close 40 0xa2404296a28592a3a042824032404296a28592a142a0648082404296a285867142a064808240612043104296619460524081867142a084906480612050a86194608484a1a381938190819271a0316480
private theorem box17503_15_gram1001_checked : box17503_15_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1000_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1001_run (by decide +kernel)

private def box17503_15_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1000_right.bind (run row17503Orientation.signs 8 0xa085506260526081618050a886a761946084867387a1a041a0316480))).map Grid.toRows)
private def box17503_15_gram1002_run0 : Option (Grid 11) := box17503_15_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1002_run0_eq : (box17503_15_gram1000_right.bind (run row17503Orientation.signs 8 0xa085506260526081618050a886a761946084867387a1a041a0316480)) = box17503_15_gram1002_run0 := by decide +kernel

private def box17503_15_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1002_run0.bind (run row17503Orientation.signs 6 0xa085506260526081618050a8))).map Grid.toRows)
private def box17503_15_gram1002_run8 : Option (Grid 11) := box17503_15_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1002_run8_eq : (box17503_15_gram1002_run0.bind (run row17503Orientation.signs 6 0xa085506260526081618050a8)) = box17503_15_gram1002_run8 := by decide +kernel

private theorem box17503_15_gram1002_run : box17503_15_gram1000_right.bind (run row17503Orientation.signs 14 0xa085506260526081618050a886a761946084867387a1a041a0316480) = box17503_15_gram1002_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa085506260526081618050a886a761946084867387a1a041a0316480 box17503_15_gram1002_run0_eq (box17503_15_gram1002_run8_eq)

def box17503_15_gram1002 : Tree 11 := .close 14 0xa085506260526081618050a886a761946084867387a1a041a0316480
private theorem box17503_15_gram1002_checked : box17503_15_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1000_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1002_run (by decide +kernel)

def box17503_15_gram1000 : Tree 11 := .split 15 0x867191a46194a980648097819081867191a461944081a98084a190818031 1 10 (188816934543098) box17503_15_gram1001 box17503_15_gram1002
private theorem box17503_15_gram1000_checked : box17503_15_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram999_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1000_run box17503_15_gram1000_left_eq box17503_15_gram1000_right_eq box17503_15_gram1001_checked box17503_15_gram1002_checked

private def box17503_15_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram999_right.bind (run row17503Orientation.signs 8 0xa085506260818671618065206194608460524081648091a861a850a886a791a4718387a184a1a981a08140818031))).map Grid.toRows)
private def box17503_15_gram1003_run0 : Option (Grid 11) := box17503_15_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1003_run0_eq : (box17503_15_gram999_right.bind (run row17503Orientation.signs 8 0xa085506260818671618065206194608460524081648091a861a850a886a791a4718387a184a1a981a08140818031)) = box17503_15_gram1003_run0 := by decide +kernel

private def box17503_15_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1003_run0.bind (run row17503Orientation.signs 8 0xa085506260818671618065206194608460524081648091a861a850a886a7))).map Grid.toRows)
private def box17503_15_gram1003_run8 : Option (Grid 11) := box17503_15_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1003_run8_eq : (box17503_15_gram1003_run0.bind (run row17503Orientation.signs 8 0xa085506260818671618065206194608460524081648091a861a850a886a7)) = box17503_15_gram1003_run8 := by decide +kernel

private def box17503_15_gram1003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1003_run8.bind (run row17503Orientation.signs 7 0xa085506260818671618065206194))).map Grid.toRows)
private def box17503_15_gram1003_run16 : Option (Grid 11) := box17503_15_gram1003_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1003_run16_eq : (box17503_15_gram1003_run8.bind (run row17503Orientation.signs 7 0xa085506260818671618065206194)) = box17503_15_gram1003_run16 := by decide +kernel

private theorem box17503_15_gram1003_run : box17503_15_gram999_right.bind (run row17503Orientation.signs 23 0xa085506260818671618065206194608460524081648091a861a850a886a791a4718387a184a1a981a08140818031) = box17503_15_gram1003_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa085506260818671618065206194608460524081648091a861a850a886a791a4718387a184a1a981a08140818031 box17503_15_gram1003_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa085506260818671618065206194608460524081648091a861a850a886a7 box17503_15_gram1003_run8_eq (box17503_15_gram1003_run16_eq))

def box17503_15_gram1003 : Tree 11 := .close 23 0xa085506260818671618065206194608460524081648091a861a850a886a791a4718387a184a1a981a08140818031
private theorem box17503_15_gram1003_checked : box17503_15_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram999_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1003_run (by decide +kernel)

def box17503_15_gram999 : Tree 11 := .split 7 0x91a8a28591a490a487a1a9814081 1 8 (81750876334516) box17503_15_gram1000 box17503_15_gram1003
private theorem box17503_15_gram999_checked : box17503_15_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram998_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram999_run box17503_15_gram999_left_eq box17503_15_gram999_right_eq box17503_15_gram1000_checked box17503_15_gram1003_checked

private def box17503_15_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram998_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram1004_run0 : Option (Grid 11) := box17503_15_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1004_run0_eq : (box17503_15_gram998_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram1004_run0 := by decide +kernel

private theorem box17503_15_gram1004_run : box17503_15_gram998_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_15_gram1004_run0 :=
  box17503_15_gram1004_run0_eq

private def box17503_15_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1004_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1004_left : Option (Grid 11) := box17503_15_gram1004_leftRows.map Grid.ofRows
private theorem box17503_15_gram1004_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1004_run0 0 0 1 8 (81750876334516) false = box17503_15_gram1004_left := by decide +kernel

private def box17503_15_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1004_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1004_right : Option (Grid 11) := box17503_15_gram1004_rightRows.map Grid.ofRows
private theorem box17503_15_gram1004_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1004_run0 0 0 1 8 (81750876334516) true = box17503_15_gram1004_right := by decide +kernel

private def box17503_15_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1004_left.bind (run row17503Orientation.signs 5 0x904191a4a98140818031))).map Grid.toRows)
private def box17503_15_gram1005_run0 : Option (Grid 11) := box17503_15_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1005_run0_eq : (box17503_15_gram1004_left.bind (run row17503Orientation.signs 5 0x904191a4a98140818031)) = box17503_15_gram1005_run0 := by decide +kernel

private theorem box17503_15_gram1005_run : box17503_15_gram1004_left.bind (run row17503Orientation.signs 5 0x904191a4a98140818031) = box17503_15_gram1005_run0 :=
  box17503_15_gram1005_run0_eq

private def box17503_15_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1005_run0 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram1005_left : Option (Grid 11) := box17503_15_gram1005_leftRows.map Grid.ofRows
private theorem box17503_15_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1005_run0 0 0 1 10 (188816934543098) false = box17503_15_gram1005_left := by decide +kernel

private def box17503_15_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1005_run0 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram1005_right : Option (Grid 11) := box17503_15_gram1005_rightRows.map Grid.ofRows
private theorem box17503_15_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1005_run0 0 0 1 10 (188816934543098) true = box17503_15_gram1005_right := by decide +kernel

private def box17503_15_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1005_left.bind (run row17503Orientation.signs 8 0x408184a092a121a0a28591a482a0a980a285605282a050a8a0819081))).map Grid.toRows)
private def box17503_15_gram1006_run0 : Option (Grid 11) := box17503_15_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1006_run0_eq : (box17503_15_gram1005_left.bind (run row17503Orientation.signs 8 0x408184a092a121a0a28591a482a0a980a285605282a050a8a0819081)) = box17503_15_gram1006_run0 := by decide +kernel

private def box17503_15_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1006_run0.bind (run row17503Orientation.signs 6 0x408184a092a121a0a28591a4))).map Grid.toRows)
private def box17503_15_gram1006_run8 : Option (Grid 11) := box17503_15_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1006_run8_eq : (box17503_15_gram1006_run0.bind (run row17503Orientation.signs 6 0x408184a092a121a0a28591a4)) = box17503_15_gram1006_run8 := by decide +kernel

private theorem box17503_15_gram1006_run : box17503_15_gram1005_left.bind (run row17503Orientation.signs 14 0x408184a092a121a0a28591a482a0a980a285605282a050a8a0819081) = box17503_15_gram1006_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x408184a092a121a0a28591a482a0a980a285605282a050a8a0819081 box17503_15_gram1006_run0_eq (box17503_15_gram1006_run8_eq)

private def box17503_15_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1006_run8 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1006_left : Option (Grid 11) := box17503_15_gram1006_leftRows.map Grid.ofRows
private theorem box17503_15_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1006_run8 0 0 8 10 (-115145091884018) false = box17503_15_gram1006_left := by decide +kernel

private def box17503_15_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1006_run8 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1006_right : Option (Grid 11) := box17503_15_gram1006_rightRows.map Grid.ofRows
private theorem box17503_15_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1006_run8 0 0 8 10 (-115145091884018) true = box17503_15_gram1006_right := by decide +kernel

private def box17503_15_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1006_left.bind (run row17503Orientation.signs 8 0xa042429692a142a021a0648086a7a28587a1))).map Grid.toRows)
private def box17503_15_gram1007_run0 : Option (Grid 11) := box17503_15_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1007_run0_eq : (box17503_15_gram1006_left.bind (run row17503Orientation.signs 8 0xa042429692a142a021a0648086a7a28587a1)) = box17503_15_gram1007_run0 := by decide +kernel

private def box17503_15_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1007_run0.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_15_gram1007_run8 : Option (Grid 11) := box17503_15_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1007_run8_eq : (box17503_15_gram1007_run0.bind (run row17503Orientation.signs 1 0xa042)) = box17503_15_gram1007_run8 := by decide +kernel

private theorem box17503_15_gram1007_run : box17503_15_gram1006_left.bind (run row17503Orientation.signs 9 0xa042429692a142a021a0648086a7a28587a1) = box17503_15_gram1007_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa042429692a142a021a0648086a7a28587a1 box17503_15_gram1007_run0_eq (box17503_15_gram1007_run8_eq)

def box17503_15_gram1007 : Tree 11 := .close 9 0xa042429692a142a021a0648086a7a28587a1
private theorem box17503_15_gram1007_checked : box17503_15_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1006_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1007_run (by decide +kernel)

private def box17503_15_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1006_right.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a021a0648086a7a28587a3a381a081408184a082a0))).map Grid.toRows)
private def box17503_15_gram1008_run0 : Option (Grid 11) := box17503_15_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1008_run0_eq : (box17503_15_gram1006_right.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a021a0648086a7a28587a3a381a081408184a082a0)) = box17503_15_gram1008_run0 := by decide +kernel

private def box17503_15_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1008_run0.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a021a06480))).map Grid.toRows)
private def box17503_15_gram1008_run8 : Option (Grid 11) := box17503_15_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1008_run8_eq : (box17503_15_gram1008_run0.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a021a06480)) = box17503_15_gram1008_run8 := by decide +kernel

private def box17503_15_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1008_run8.bind (run row17503Orientation.signs 1 0xa240))).map Grid.toRows)
private def box17503_15_gram1008_run16 : Option (Grid 11) := box17503_15_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1008_run16_eq : (box17503_15_gram1008_run8.bind (run row17503Orientation.signs 1 0xa240)) = box17503_15_gram1008_run16 := by decide +kernel

private theorem box17503_15_gram1008_run : box17503_15_gram1006_right.bind (run row17503Orientation.signs 17 0xa2404296a2859281408184a082a021a0648086a7a28587a3a381a081408184a082a0) = box17503_15_gram1008_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa2404296a2859281408184a082a021a0648086a7a28587a3a381a081408184a082a0 box17503_15_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa2404296a2859281408184a082a021a06480 box17503_15_gram1008_run8_eq (box17503_15_gram1008_run16_eq))

def box17503_15_gram1008 : Tree 11 := .close 17 0xa2404296a2859281408184a082a021a0648086a7a28587a3a381a081408184a082a0
private theorem box17503_15_gram1008_checked : box17503_15_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1006_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1008_run (by decide +kernel)

def box17503_15_gram1006 : Tree 11 := .split 14 0x408184a092a121a0a28591a482a0a980a285605282a050a8a0819081 8 10 (-115145091884018) box17503_15_gram1007 box17503_15_gram1008
private theorem box17503_15_gram1006_checked : box17503_15_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1006_run box17503_15_gram1006_left_eq box17503_15_gram1006_right_eq box17503_15_gram1007_checked box17503_15_gram1008_checked

private def box17503_15_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1005_right.bind (run row17503Orientation.signs 8 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980a31050a886a787a19081a271a041a031))).map Grid.toRows)
private def box17503_15_gram1009_run0 : Option (Grid 11) := box17503_15_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1009_run0_eq : (box17503_15_gram1005_right.bind (run row17503Orientation.signs 8 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980a31050a886a787a19081a271a041a031)) = box17503_15_gram1009_run0 := by decide +kernel

private def box17503_15_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1009_run0.bind (run row17503Orientation.signs 8 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980))).map Grid.toRows)
private def box17503_15_gram1009_run8 : Option (Grid 11) := box17503_15_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1009_run8_eq : (box17503_15_gram1009_run0.bind (run row17503Orientation.signs 8 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980)) = box17503_15_gram1009_run8 := by decide +kernel

private def box17503_15_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1009_run8.bind (run row17503Orientation.signs 8 0xa042408142a084904296a2859062927182a021a06480a28591a4))).map Grid.toRows)
private def box17503_15_gram1009_run16 : Option (Grid 11) := box17503_15_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1009_run16_eq : (box17503_15_gram1009_run8.bind (run row17503Orientation.signs 8 0xa042408142a084904296a2859062927182a021a06480a28591a4)) = box17503_15_gram1009_run16 := by decide +kernel

private def box17503_15_gram1009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1009_run16.bind (run row17503Orientation.signs 5 0xa042408142a084904296))).map Grid.toRows)
private def box17503_15_gram1009_run24 : Option (Grid 11) := box17503_15_gram1009_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1009_run24_eq : (box17503_15_gram1009_run16.bind (run row17503Orientation.signs 5 0xa042408142a084904296)) = box17503_15_gram1009_run24 := by decide +kernel

private theorem box17503_15_gram1009_run : box17503_15_gram1005_right.bind (run row17503Orientation.signs 29 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980a31050a886a787a19081a271a041a031) = box17503_15_gram1009_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980a31050a886a787a19081a271a041a031 box17503_15_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980 box17503_15_gram1009_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa042408142a084904296a2859062927182a021a06480a28591a4 box17503_15_gram1009_run16_eq (box17503_15_gram1009_run24_eq)))

def box17503_15_gram1009 : Tree 11 := .close 29 0xa042408142a084904296a2859062927182a021a06480a28591a4608471a360529781408184a082a0a980a31050a886a787a19081a271a041a031
private theorem box17503_15_gram1009_checked : box17503_15_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1005_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1009_run (by decide +kernel)

def box17503_15_gram1005 : Tree 11 := .split 5 0x904191a4a98140818031 1 10 (188816934543098) box17503_15_gram1006 box17503_15_gram1009
private theorem box17503_15_gram1005_checked : box17503_15_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1004_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1005_run box17503_15_gram1005_left_eq box17503_15_gram1005_right_eq box17503_15_gram1006_checked box17503_15_gram1009_checked

private def box17503_15_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1004_right.bind (run row17503Orientation.signs 7 0x91a890a4718387a1a98140818031))).map Grid.toRows)
private def box17503_15_gram1010_run0 : Option (Grid 11) := box17503_15_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1010_run0_eq : (box17503_15_gram1004_right.bind (run row17503Orientation.signs 7 0x91a890a4718387a1a98140818031)) = box17503_15_gram1010_run0 := by decide +kernel

private theorem box17503_15_gram1010_run : box17503_15_gram1004_right.bind (run row17503Orientation.signs 7 0x91a890a4718387a1a98140818031) = box17503_15_gram1010_run0 :=
  box17503_15_gram1010_run0_eq

private def box17503_15_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1010_run0 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram1010_left : Option (Grid 11) := box17503_15_gram1010_leftRows.map Grid.ofRows
private theorem box17503_15_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1010_run0 0 0 1 10 (188816934543098) false = box17503_15_gram1010_left := by decide +kernel

private def box17503_15_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1010_run0 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram1010_right : Option (Grid 11) := box17503_15_gram1010_rightRows.map Grid.ofRows
private theorem box17503_15_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1010_run0 0 0 1 10 (188816934543098) true = box17503_15_gram1010_right := by decide +kernel

private def box17503_15_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1010_left.bind (run row17503Orientation.signs 8 0x91a48490a98054a1908191a451a4a031))).map Grid.toRows)
private def box17503_15_gram1011_run0 : Option (Grid 11) := box17503_15_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1011_run0_eq : (box17503_15_gram1010_left.bind (run row17503Orientation.signs 8 0x91a48490a98054a1908191a451a4a031)) = box17503_15_gram1011_run0 := by decide +kernel

private theorem box17503_15_gram1011_run : box17503_15_gram1010_left.bind (run row17503Orientation.signs 8 0x91a48490a98054a1908191a451a4a031) = box17503_15_gram1011_run0 :=
  box17503_15_gram1011_run0_eq

private def box17503_15_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1011_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1011_left : Option (Grid 11) := box17503_15_gram1011_leftRows.map Grid.ofRows
private theorem box17503_15_gram1011_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1011_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1011_left := by decide +kernel

private def box17503_15_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1011_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1011_right : Option (Grid 11) := box17503_15_gram1011_rightRows.map Grid.ofRows
private theorem box17503_15_gram1011_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1011_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1011_right := by decide +kernel

private def box17503_15_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1011_left.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a371648091a851a850a886a7718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram1012_run0 : Option (Grid 11) := box17503_15_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1012_run0_eq : (box17503_15_gram1011_left.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a371648091a851a850a886a7718387a184a1a081)) = box17503_15_gram1012_run0 := by decide +kernel

private def box17503_15_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1012_run0.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a3716480))).map Grid.toRows)
private def box17503_15_gram1012_run8 : Option (Grid 11) := box17503_15_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1012_run8_eq : (box17503_15_gram1012_run0.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a3716480)) = box17503_15_gram1012_run8 := by decide +kernel

private def box17503_15_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1012_run8.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4))).map Grid.toRows)
private def box17503_15_gram1012_run16 : Option (Grid 11) := box17503_15_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1012_run16_eq : (box17503_15_gram1012_run8.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4)) = box17503_15_gram1012_run16 := by decide +kernel

private def box17503_15_gram1012_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1012_run16.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a9419180826021506194906250626081))).map Grid.toRows)
private def box17503_15_gram1012_run24 : Option (Grid 11) := box17503_15_gram1012_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1012_run24_eq : (box17503_15_gram1012_run16.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261a9419180826021506194906250626081)) = box17503_15_gram1012_run24 := by decide +kernel

private def box17503_15_gram1012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1012_run24.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261))).map Grid.toRows)
private def box17503_15_gram1012_run32 : Option (Grid 11) := box17503_15_gram1012_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1012_run32_eq : (box17503_15_gram1012_run24.bind (run row17503Orientation.signs 8 0x312032a92196a28591a46194938192717261)) = box17503_15_gram1012_run32 := by decide +kernel

private def box17503_15_gram1012_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1012_run32.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_15_gram1012_run40 : Option (Grid 11) := box17503_15_gram1012_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1012_run40_eq : (box17503_15_gram1012_run32.bind (run row17503Orientation.signs 1 0x3120)) = box17503_15_gram1012_run40 := by decide +kernel

private theorem box17503_15_gram1012_run : box17503_15_gram1011_left.bind (run row17503Orientation.signs 41 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a371648091a851a850a886a7718387a184a1a081) = box17503_15_gram1012_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a371648091a851a850a886a7718387a184a1a081 box17503_15_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a3716480 box17503_15_gram1012_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4 box17503_15_gram1012_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a92196a28591a46194938192717261a9419180826021506194906250626081 box17503_15_gram1012_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a92196a28591a46194938192717261 box17503_15_gram1012_run32_eq (box17503_15_gram1012_run40_eq)))))

def box17503_15_gram1012 : Tree 11 := .close 41 0x312032a92196a28591a46194938192717261a941918082602150619490625062608186719271976164806180612091a451a4619460846052a98197814081a371648091a851a850a886a7718387a184a1a081
private theorem box17503_15_gram1012_checked : box17503_15_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1011_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1012_run (by decide +kernel)

private def box17503_15_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1011_right.bind (run row17503Orientation.signs 2 0x86a784a1))).map Grid.toRows)
private def box17503_15_gram1013_run0 : Option (Grid 11) := box17503_15_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1013_run0_eq : (box17503_15_gram1011_right.bind (run row17503Orientation.signs 2 0x86a784a1)) = box17503_15_gram1013_run0 := by decide +kernel

private theorem box17503_15_gram1013_run : box17503_15_gram1011_right.bind (run row17503Orientation.signs 2 0x86a784a1) = box17503_15_gram1013_run0 :=
  box17503_15_gram1013_run0_eq

private def box17503_15_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1013_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram1013_left : Option (Grid 11) := box17503_15_gram1013_leftRows.map Grid.ofRows
private theorem box17503_15_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1013_run0 0 0 1 8 (93685346199692) false = box17503_15_gram1013_left := by decide +kernel

private def box17503_15_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1013_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram1013_right : Option (Grid 11) := box17503_15_gram1013_rightRows.map Grid.ofRows
private theorem box17503_15_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1013_run0 0 0 1 8 (93685346199692) true = box17503_15_gram1013_right := by decide +kernel

private def box17503_15_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1013_left.bind (run row17503Orientation.signs 8 0x841040966094906260524081927164802150652051a850a851a4608484a19781a081908140818031))).map Grid.toRows)
private def box17503_15_gram1014_run0 : Option (Grid 11) := box17503_15_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1014_run0_eq : (box17503_15_gram1013_left.bind (run row17503Orientation.signs 8 0x841040966094906260524081927164802150652051a850a851a4608484a19781a081908140818031)) = box17503_15_gram1014_run0 := by decide +kernel

private def box17503_15_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1014_run0.bind (run row17503Orientation.signs 8 0x841040966094906260524081927164802150652051a850a8))).map Grid.toRows)
private def box17503_15_gram1014_run8 : Option (Grid 11) := box17503_15_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1014_run8_eq : (box17503_15_gram1014_run0.bind (run row17503Orientation.signs 8 0x841040966094906260524081927164802150652051a850a8)) = box17503_15_gram1014_run8 := by decide +kernel

private def box17503_15_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1014_run8.bind (run row17503Orientation.signs 4 0x8410409660949062))).map Grid.toRows)
private def box17503_15_gram1014_run16 : Option (Grid 11) := box17503_15_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1014_run16_eq : (box17503_15_gram1014_run8.bind (run row17503Orientation.signs 4 0x8410409660949062)) = box17503_15_gram1014_run16 := by decide +kernel

private theorem box17503_15_gram1014_run : box17503_15_gram1013_left.bind (run row17503Orientation.signs 20 0x841040966094906260524081927164802150652051a850a851a4608484a19781a081908140818031) = box17503_15_gram1014_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x841040966094906260524081927164802150652051a850a851a4608484a19781a081908140818031 box17503_15_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x841040966094906260524081927164802150652051a850a8 box17503_15_gram1014_run8_eq (box17503_15_gram1014_run16_eq))

def box17503_15_gram1014 : Tree 11 := .close 20 0x841040966094906260524081927164802150652051a850a851a4608484a19781a081908140818031
private theorem box17503_15_gram1014_checked : box17503_15_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1013_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1014_run (by decide +kernel)

private def box17503_15_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1013_right.bind (run row17503Orientation.signs 8 0x906292719761726161807260619460846052908140816480652091a870a850a886a76084718387a184a1a081708140818031))).map Grid.toRows)
private def box17503_15_gram1015_run0 : Option (Grid 11) := box17503_15_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1015_run0_eq : (box17503_15_gram1013_right.bind (run row17503Orientation.signs 8 0x906292719761726161807260619460846052908140816480652091a870a850a886a76084718387a184a1a081708140818031)) = box17503_15_gram1015_run0 := by decide +kernel

private def box17503_15_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1015_run0.bind (run row17503Orientation.signs 8 0x906292719761726161807260619460846052908140816480652091a870a850a886a7))).map Grid.toRows)
private def box17503_15_gram1015_run8 : Option (Grid 11) := box17503_15_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1015_run8_eq : (box17503_15_gram1015_run0.bind (run row17503Orientation.signs 8 0x906292719761726161807260619460846052908140816480652091a870a850a886a7)) = box17503_15_gram1015_run8 := by decide +kernel

private def box17503_15_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1015_run8.bind (run row17503Orientation.signs 8 0x906292719761726161807260619460846052))).map Grid.toRows)
private def box17503_15_gram1015_run16 : Option (Grid 11) := box17503_15_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1015_run16_eq : (box17503_15_gram1015_run8.bind (run row17503Orientation.signs 8 0x906292719761726161807260619460846052)) = box17503_15_gram1015_run16 := by decide +kernel

private def box17503_15_gram1015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1015_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_15_gram1015_run24 : Option (Grid 11) := box17503_15_gram1015_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1015_run24_eq : (box17503_15_gram1015_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_15_gram1015_run24 := by decide +kernel

private theorem box17503_15_gram1015_run : box17503_15_gram1013_right.bind (run row17503Orientation.signs 25 0x906292719761726161807260619460846052908140816480652091a870a850a886a76084718387a184a1a081708140818031) = box17503_15_gram1015_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x906292719761726161807260619460846052908140816480652091a870a850a886a76084718387a184a1a081708140818031 box17503_15_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x906292719761726161807260619460846052908140816480652091a870a850a886a7 box17503_15_gram1015_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x906292719761726161807260619460846052 box17503_15_gram1015_run16_eq (box17503_15_gram1015_run24_eq)))

def box17503_15_gram1015 : Tree 11 := .close 25 0x906292719761726161807260619460846052908140816480652091a870a850a886a76084718387a184a1a081708140818031
private theorem box17503_15_gram1015_checked : box17503_15_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1013_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1015_run (by decide +kernel)

def box17503_15_gram1013 : Tree 11 := .split 2 0x86a784a1 1 8 (93685346199692) box17503_15_gram1014 box17503_15_gram1015
private theorem box17503_15_gram1013_checked : box17503_15_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1011_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1013_run box17503_15_gram1013_left_eq box17503_15_gram1013_right_eq box17503_15_gram1014_checked box17503_15_gram1015_checked

def box17503_15_gram1011 : Tree 11 := .split 8 0x91a48490a98054a1908191a451a4a031 8 10 (-115145091884018) box17503_15_gram1012 box17503_15_gram1013
private theorem box17503_15_gram1011_checked : box17503_15_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1010_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1011_run box17503_15_gram1011_left_eq box17503_15_gram1011_right_eq box17503_15_gram1012_checked box17503_15_gram1013_checked

private def box17503_15_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1010_right.bind (run row17503Orientation.signs 8 0x50424296928654a343814081a37184a082a042a0648053a850a886a7718387a184a140a1a271a341a041a031))).map Grid.toRows)
private def box17503_15_gram1016_run0 : Option (Grid 11) := box17503_15_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1016_run0_eq : (box17503_15_gram1010_right.bind (run row17503Orientation.signs 8 0x50424296928654a343814081a37184a082a042a0648053a850a886a7718387a184a140a1a271a341a041a031)) = box17503_15_gram1016_run0 := by decide +kernel

private def box17503_15_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1016_run0.bind (run row17503Orientation.signs 8 0x50424296928654a343814081a37184a082a042a0648053a850a886a7))).map Grid.toRows)
private def box17503_15_gram1016_run8 : Option (Grid 11) := box17503_15_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1016_run8_eq : (box17503_15_gram1016_run0.bind (run row17503Orientation.signs 8 0x50424296928654a343814081a37184a082a042a0648053a850a886a7)) = box17503_15_gram1016_run8 := by decide +kernel

private def box17503_15_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1016_run8.bind (run row17503Orientation.signs 6 0x50424296928654a343814081))).map Grid.toRows)
private def box17503_15_gram1016_run16 : Option (Grid 11) := box17503_15_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1016_run16_eq : (box17503_15_gram1016_run8.bind (run row17503Orientation.signs 6 0x50424296928654a343814081)) = box17503_15_gram1016_run16 := by decide +kernel

private theorem box17503_15_gram1016_run : box17503_15_gram1010_right.bind (run row17503Orientation.signs 22 0x50424296928654a343814081a37184a082a042a0648053a850a886a7718387a184a140a1a271a341a041a031) = box17503_15_gram1016_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x50424296928654a343814081a37184a082a042a0648053a850a886a7718387a184a140a1a271a341a041a031 box17503_15_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x50424296928654a343814081a37184a082a042a0648053a850a886a7 box17503_15_gram1016_run8_eq (box17503_15_gram1016_run16_eq))

def box17503_15_gram1016 : Tree 11 := .close 22 0x50424296928654a343814081a37184a082a042a0648053a850a886a7718387a184a140a1a271a341a041a031
private theorem box17503_15_gram1016_checked : box17503_15_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1010_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1016_run (by decide +kernel)

def box17503_15_gram1010 : Tree 11 := .split 7 0x91a890a4718387a1a98140818031 1 10 (188816934543098) box17503_15_gram1011 box17503_15_gram1016
private theorem box17503_15_gram1010_checked : box17503_15_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1004_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1010_run box17503_15_gram1010_left_eq box17503_15_gram1010_right_eq box17503_15_gram1011_checked box17503_15_gram1016_checked

def box17503_15_gram1004 : Tree 11 := .split 1 0x91a4 1 8 (81750876334516) box17503_15_gram1005 box17503_15_gram1010
private theorem box17503_15_gram1004_checked : box17503_15_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram998_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1004_run box17503_15_gram1004_left_eq box17503_15_gram1004_right_eq box17503_15_gram1005_checked box17503_15_gram1010_checked

def box17503_15_gram998 : Tree 11 := .split 3 0x84a1a041a031 8 10 (-127423732327198) box17503_15_gram999 box17503_15_gram1004
theorem box17503_15_gram998_checked : box17503_15_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram960_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram998_run box17503_15_gram998_left_eq box17503_15_gram998_right_eq box17503_15_gram999_checked box17503_15_gram1004_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
