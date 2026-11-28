module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram218_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
private def box19941_30_gram219_run0 : Option (Grid 12) := box19941_30_gram219_run0Rows.map Grid.ofRows
private theorem box19941_30_gram219_run0_eq : (box19941_30_gram218_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_30_gram219_run0 := by decide +kernel

private theorem box19941_30_gram219_run : box19941_30_gram218_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_30_gram219_run0 :=
  box19941_30_gram219_run0_eq

private def box19941_30_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram219_run0 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram219_left : Option (Grid 12) := box19941_30_gram219_leftRows.map Grid.ofRows
private theorem box19941_30_gram219_left_eq : splitChild? row19941Orientation.signs box19941_30_gram219_run0 0 0 1 11 (52331092921398) false = box19941_30_gram219_left := by decide +kernel

private def box19941_30_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram219_run0 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram219_right : Option (Grid 12) := box19941_30_gram219_rightRows.map Grid.ofRows
private theorem box19941_30_gram219_right_eq : splitChild? row19941Orientation.signs box19941_30_gram219_run0 0 0 1 11 (52331092921398) true = box19941_30_gram219_right := by decide +kernel

private def box19941_30_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram219_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_30_gram220_run0 : Option (Grid 12) := box19941_30_gram220_run0Rows.map Grid.ofRows
private theorem box19941_30_gram220_run0_eq : (box19941_30_gram219_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram220_run0 := by decide +kernel

private theorem box19941_30_gram220_run : box19941_30_gram219_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram220_run0 :=
  box19941_30_gram220_run0_eq

private def box19941_30_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram220_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram220_left : Option (Grid 12) := box19941_30_gram220_leftRows.map Grid.ofRows
private theorem box19941_30_gram220_left_eq : splitChild? row19941Orientation.signs box19941_30_gram220_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram220_left := by decide +kernel

private def box19941_30_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram220_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram220_right : Option (Grid 12) := box19941_30_gram220_rightRows.map Grid.ofRows
private theorem box19941_30_gram220_right_eq : splitChild? row19941Orientation.signs box19941_30_gram220_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram220_right := by decide +kernel

private theorem box19941_30_gram221_run : box19941_30_gram220_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram220_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram220_left

private def box19941_30_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram220_left 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram221_left : Option (Grid 12) := box19941_30_gram221_leftRows.map Grid.ofRows
private theorem box19941_30_gram221_left_eq : splitChild? row19941Orientation.signs box19941_30_gram220_left 0 0 4 11 (52331092921398) false = box19941_30_gram221_left := by decide +kernel

private def box19941_30_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram220_left 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram221_right : Option (Grid 12) := box19941_30_gram221_rightRows.map Grid.ofRows
private theorem box19941_30_gram221_right_eq : splitChild? row19941Orientation.signs box19941_30_gram220_left 0 0 4 11 (52331092921398) true = box19941_30_gram221_right := by decide +kernel

private def box19941_30_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram221_left.bind (run row19941Orientation.signs 2 0x84b343b1))).map Grid.toRows)
private def box19941_30_gram222_run0 : Option (Grid 12) := box19941_30_gram222_run0Rows.map Grid.ofRows
private theorem box19941_30_gram222_run0_eq : (box19941_30_gram221_left.bind (run row19941Orientation.signs 2 0x84b343b1)) = box19941_30_gram222_run0 := by decide +kernel

private theorem box19941_30_gram222_run : box19941_30_gram221_left.bind (run row19941Orientation.signs 2 0x84b343b1) = box19941_30_gram222_run0 :=
  box19941_30_gram222_run0_eq

private def box19941_30_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram222_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram222_left : Option (Grid 12) := box19941_30_gram222_leftRows.map Grid.ofRows
private theorem box19941_30_gram222_left_eq : splitChild? row19941Orientation.signs box19941_30_gram222_run0 0 0 1 11 (41103732437500) false = box19941_30_gram222_left := by decide +kernel

private def box19941_30_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram222_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram222_right : Option (Grid 12) := box19941_30_gram222_rightRows.map Grid.ofRows
private theorem box19941_30_gram222_right_eq : splitChild? row19941Orientation.signs box19941_30_gram222_run0 0 0 1 11 (41103732437500) true = box19941_30_gram222_right := by decide +kernel

private def box19941_30_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram222_left.bind (run row19941Orientation.signs 10 0xb7a165716120a1b48143605254b150b1b251b031))).map Grid.toRows)
private def box19941_30_gram223_run0 : Option (Grid 12) := box19941_30_gram223_run0Rows.map Grid.ofRows
private theorem box19941_30_gram223_run0_eq : (box19941_30_gram222_left.bind (run row19941Orientation.signs 10 0xb7a165716120a1b48143605254b150b1b251b031)) = box19941_30_gram223_run0 := by decide +kernel

private theorem box19941_30_gram223_run : box19941_30_gram222_left.bind (run row19941Orientation.signs 10 0xb7a165716120a1b48143605254b150b1b251b031) = box19941_30_gram223_run0 :=
  box19941_30_gram223_run0_eq

private def box19941_30_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram223_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram223_left : Option (Grid 12) := box19941_30_gram223_leftRows.map Grid.ofRows
private theorem box19941_30_gram223_left_eq : splitChild? row19941Orientation.signs box19941_30_gram223_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram223_left := by decide +kernel

private def box19941_30_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram223_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram223_right : Option (Grid 12) := box19941_30_gram223_rightRows.map Grid.ofRows
private theorem box19941_30_gram223_right_eq : splitChild? row19941Orientation.signs box19941_30_gram223_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram223_right := by decide +kernel

private def box19941_30_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram223_left.bind (run row19941Orientation.signs 29 0x21b0b210321021536532603242b1b67161b021b06320b2103210425321533210b671534161b021b0b210938484b381b3b652605243b1b671b031))).map Grid.toRows)
private def box19941_30_gram224_run0 : Option (Grid 12) := box19941_30_gram224_run0Rows.map Grid.ofRows
private theorem box19941_30_gram224_run0_eq : (box19941_30_gram223_left.bind (run row19941Orientation.signs 29 0x21b0b210321021536532603242b1b67161b021b06320b2103210425321533210b671534161b021b0b210938484b381b3b652605243b1b671b031)) = box19941_30_gram224_run0 := by decide +kernel

private theorem box19941_30_gram224_run : box19941_30_gram223_left.bind (run row19941Orientation.signs 29 0x21b0b210321021536532603242b1b67161b021b06320b2103210425321533210b671534161b021b0b210938484b381b3b652605243b1b671b031) = box19941_30_gram224_run0 :=
  box19941_30_gram224_run0_eq

private def box19941_30_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram224_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram224_left : Option (Grid 12) := box19941_30_gram224_leftRows.map Grid.ofRows
private theorem box19941_30_gram224_left_eq : splitChild? row19941Orientation.signs box19941_30_gram224_run0 0 0 4 11 (41103732437500) false = box19941_30_gram224_left := by decide +kernel

private def box19941_30_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram224_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram224_right : Option (Grid 12) := box19941_30_gram224_rightRows.map Grid.ofRows
private theorem box19941_30_gram224_right_eq : splitChild? row19941Orientation.signs box19941_30_gram224_run0 0 0 4 11 (41103732437500) true = box19941_30_gram224_right := by decide +kernel

private def box19941_30_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram224_left.bind (run row19941Orientation.signs 32 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1b67143519031503161b06320321054ba93b8a5b4918484b361532153b94392436052b7a143515341543154ba93b8a5b4a1b450b44253b94354b143b142b140b1))).map Grid.toRows)
private def box19941_30_gram225_run0 : Option (Grid 12) := box19941_30_gram225_run0Rows.map Grid.ofRows
private theorem box19941_30_gram225_run0_eq : (box19941_30_gram224_left.bind (run row19941Orientation.signs 32 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1b67143519031503161b06320321054ba93b8a5b4918484b361532153b94392436052b7a143515341543154ba93b8a5b4a1b450b44253b94354b143b142b140b1)) = box19941_30_gram225_run0 := by decide +kernel

private def box19941_30_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram225_run0.bind (run row19941Orientation.signs 20 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1))).map Grid.toRows)
private def box19941_30_gram225_run32 : Option (Grid 12) := box19941_30_gram225_run32Rows.map Grid.ofRows
private theorem box19941_30_gram225_run32_eq : (box19941_30_gram225_run0.bind (run row19941Orientation.signs 20 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1)) = box19941_30_gram225_run32 := by decide +kernel

private theorem box19941_30_gram225_run : box19941_30_gram224_left.bind (run row19941Orientation.signs 52 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1b67143519031503161b06320321054ba93b8a5b4918484b361532153b94392436052b7a143515341543154ba93b8a5b4a1b450b44253b94354b143b142b140b1) = box19941_30_gram225_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1b67143519031503161b06320321054ba93b8a5b4918484b361532153b94392436052b7a143515341543154ba93b8a5b4a1b450b44253b94354b143b142b140b1 box19941_30_gram225_run0_eq (box19941_30_gram225_run32_eq)

def box19941_30_gram225 : Tree 12 := .close 52 0x536265326351534161b0b69063904390321093b860942153b94390439062b65260526532603264b1b67143519031503161b06320321054ba93b8a5b4918484b361532153b94392436052b7a143515341543154ba93b8a5b4a1b450b44253b94354b143b142b140b1
private theorem box19941_30_gram225_checked : box19941_30_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram224_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram225_run (by decide +kernel)

private def box19941_30_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram224_right.bind (run row19941Orientation.signs 32 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b9439243904390626052603242b1b671903164b061b021b0b210321093b850b442532153b94392436052b7a153415431a1b450b49384918484b3425354b143b140b1))).map Grid.toRows)
private def box19941_30_gram226_run0 : Option (Grid 12) := box19941_30_gram226_run0Rows.map Grid.ofRows
private theorem box19941_30_gram226_run0_eq : (box19941_30_gram224_right.bind (run row19941Orientation.signs 32 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b9439243904390626052603242b1b671903164b061b021b0b210321093b850b442532153b94392436052b7a153415431a1b450b49384918484b3425354b143b140b1)) = box19941_30_gram226_run0 := by decide +kernel

private def box19941_30_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram226_run0.bind (run row19941Orientation.signs 24 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b943))).map Grid.toRows)
private def box19941_30_gram226_run32 : Option (Grid 12) := box19941_30_gram226_run32Rows.map Grid.ofRows
private theorem box19941_30_gram226_run32_eq : (box19941_30_gram226_run0.bind (run row19941Orientation.signs 24 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b943)) = box19941_30_gram226_run32 := by decide +kernel

private theorem box19941_30_gram226_run : box19941_30_gram224_right.bind (run row19941Orientation.signs 56 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b9439243904390626052603242b1b671903164b061b021b0b210321093b850b442532153b94392436052b7a153415431a1b450b49384918484b3425354b143b140b1) = box19941_30_gram226_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b9439243904390626052603242b1b671903164b061b021b0b210321093b850b442532153b94392436052b7a153415431a1b450b49384918484b3425354b143b140b1 box19941_30_gram226_run0_eq (box19941_30_gram226_run32_eq)

def box19941_30_gram226 : Tree 12 := .close 56 0x8130809440938043906284909260934093b86094b94392439043906242b164b021b0b210321093b8609442532153b9439243904390626052603242b1b671903164b061b021b0b210321093b850b442532153b94392436052b7a153415431a1b450b49384918484b3425354b143b140b1
private theorem box19941_30_gram226_checked : box19941_30_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram224_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram226_run (by decide +kernel)

def box19941_30_gram224 : Tree 12 := .split 29 0x21b0b210321021536532603242b1b67161b021b06320b2103210425321533210b671534161b021b0b210938484b381b3b652605243b1b671b031 4 11 (41103732437500) box19941_30_gram225 box19941_30_gram226
private theorem box19941_30_gram224_checked : box19941_30_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram224_run box19941_30_gram224_left_eq box19941_30_gram224_right_eq box19941_30_gram225_checked box19941_30_gram226_checked

private def box19941_30_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram223_right.bind (run row19941Orientation.signs 12 0x52b3b253536265323251532121b06320b052b253b031b210))).map Grid.toRows)
private def box19941_30_gram227_run0 : Option (Grid 12) := box19941_30_gram227_run0Rows.map Grid.ofRows
private theorem box19941_30_gram227_run0_eq : (box19941_30_gram223_right.bind (run row19941Orientation.signs 12 0x52b3b253536265323251532121b06320b052b253b031b210)) = box19941_30_gram227_run0 := by decide +kernel

private theorem box19941_30_gram227_run : box19941_30_gram223_right.bind (run row19941Orientation.signs 12 0x52b3b253536265323251532121b06320b052b253b031b210) = box19941_30_gram227_run0 :=
  box19941_30_gram227_run0_eq

def box19941_30_gram227 : Tree 12 := .close 12 0x52b3b253536265323251532121b06320b052b253b031b210
private theorem box19941_30_gram227_checked : box19941_30_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram227_run (by decide +kernel)

def box19941_30_gram223 : Tree 12 := .split 10 0xb7a165716120a1b48143605254b150b1b251b031 3 11 (-108467895340889) box19941_30_gram224 box19941_30_gram227
private theorem box19941_30_gram223_checked : box19941_30_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram223_run box19941_30_gram223_left_eq box19941_30_gram223_right_eq box19941_30_gram224_checked box19941_30_gram227_checked

private def box19941_30_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram222_right.bind (run row19941Orientation.signs 14 0x43b5536265326320321021532150531050b1435150b454b1b051b031))).map Grid.toRows)
private def box19941_30_gram228_run0 : Option (Grid 12) := box19941_30_gram228_run0Rows.map Grid.ofRows
private theorem box19941_30_gram228_run0_eq : (box19941_30_gram222_right.bind (run row19941Orientation.signs 14 0x43b5536265326320321021532150531050b1435150b454b1b051b031)) = box19941_30_gram228_run0 := by decide +kernel

private theorem box19941_30_gram228_run : box19941_30_gram222_right.bind (run row19941Orientation.signs 14 0x43b5536265326320321021532150531050b1435150b454b1b051b031) = box19941_30_gram228_run0 :=
  box19941_30_gram228_run0_eq

def box19941_30_gram228 : Tree 12 := .close 14 0x43b5536265326320321021532150531050b1435150b454b1b051b031
private theorem box19941_30_gram228_checked : box19941_30_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram222_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram228_run (by decide +kernel)

def box19941_30_gram222 : Tree 12 := .split 2 0x84b343b1 1 11 (41103732437500) box19941_30_gram223 box19941_30_gram228
private theorem box19941_30_gram222_checked : box19941_30_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram221_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram222_run box19941_30_gram222_left_eq box19941_30_gram222_right_eq box19941_30_gram223_checked box19941_30_gram228_checked

private def box19941_30_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram221_right.bind (run row19941Orientation.signs 3 0xa04143baa1b4))).map Grid.toRows)
private def box19941_30_gram229_run0 : Option (Grid 12) := box19941_30_gram229_run0Rows.map Grid.ofRows
private theorem box19941_30_gram229_run0_eq : (box19941_30_gram221_right.bind (run row19941Orientation.signs 3 0xa04143baa1b4)) = box19941_30_gram229_run0 := by decide +kernel

private theorem box19941_30_gram229_run : box19941_30_gram221_right.bind (run row19941Orientation.signs 3 0xa04143baa1b4) = box19941_30_gram229_run0 :=
  box19941_30_gram229_run0_eq

private def box19941_30_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram229_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram229_left : Option (Grid 12) := box19941_30_gram229_leftRows.map Grid.ofRows
private theorem box19941_30_gram229_left_eq : splitChild? row19941Orientation.signs box19941_30_gram229_run0 0 0 1 11 (41103732437500) false = box19941_30_gram229_left := by decide +kernel

private def box19941_30_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram229_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram229_right : Option (Grid 12) := box19941_30_gram229_rightRows.map Grid.ofRows
private theorem box19941_30_gram229_right_eq : splitChild? row19941Orientation.signs box19941_30_gram229_run0 0 0 1 11 (41103732437500) true = box19941_30_gram229_right := by decide +kernel

private def box19941_30_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram229_left.bind (run row19941Orientation.signs 4 0x814343b1b251b031))).map Grid.toRows)
private def box19941_30_gram230_run0 : Option (Grid 12) := box19941_30_gram230_run0Rows.map Grid.ofRows
private theorem box19941_30_gram230_run0_eq : (box19941_30_gram229_left.bind (run row19941Orientation.signs 4 0x814343b1b251b031)) = box19941_30_gram230_run0 := by decide +kernel

private theorem box19941_30_gram230_run : box19941_30_gram229_left.bind (run row19941Orientation.signs 4 0x814343b1b251b031) = box19941_30_gram230_run0 :=
  box19941_30_gram230_run0_eq

private def box19941_30_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram230_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram230_left : Option (Grid 12) := box19941_30_gram230_leftRows.map Grid.ofRows
private theorem box19941_30_gram230_left_eq : splitChild? row19941Orientation.signs box19941_30_gram230_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram230_left := by decide +kernel

private def box19941_30_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram230_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram230_right : Option (Grid 12) := box19941_30_gram230_rightRows.map Grid.ofRows
private theorem box19941_30_gram230_right_eq : splitChild? row19941Orientation.signs box19941_30_gram230_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram230_right := by decide +kernel

private def box19941_30_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram230_left.bind (run row19941Orientation.signs 8 0x6571803121b0b21081b36153a0b1b031))).map Grid.toRows)
private def box19941_30_gram231_run0 : Option (Grid 12) := box19941_30_gram231_run0Rows.map Grid.ofRows
private theorem box19941_30_gram231_run0_eq : (box19941_30_gram230_left.bind (run row19941Orientation.signs 8 0x6571803121b0b21081b36153a0b1b031)) = box19941_30_gram231_run0 := by decide +kernel

private theorem box19941_30_gram231_run : box19941_30_gram230_left.bind (run row19941Orientation.signs 8 0x6571803121b0b21081b36153a0b1b031) = box19941_30_gram231_run0 :=
  box19941_30_gram231_run0_eq

private def box19941_30_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram231_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram231_left : Option (Grid 12) := box19941_30_gram231_leftRows.map Grid.ofRows
private theorem box19941_30_gram231_left_eq : splitChild? row19941Orientation.signs box19941_30_gram231_run0 0 0 4 11 (63558453405296) false = box19941_30_gram231_left := by decide +kernel

private def box19941_30_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram231_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram231_right : Option (Grid 12) := box19941_30_gram231_rightRows.map Grid.ofRows
private theorem box19941_30_gram231_right_eq : splitChild? row19941Orientation.signs box19941_30_gram231_run0 0 0 4 11 (63558453405296) true = box19941_30_gram231_right := by decide +kernel

private def box19941_30_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram231_left.bind (run row19941Orientation.signs 32 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b0324093b890834253b943b65260526532b67163206120b21093b850b42153b94360526032a3b1b7a1534154313240a1b4a0b450b4938484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_30_gram232_run0 : Option (Grid 12) := box19941_30_gram232_run0Rows.map Grid.ofRows
private theorem box19941_30_gram232_run0_eq : (box19941_30_gram231_left.bind (run row19941Orientation.signs 32 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b0324093b890834253b943b65260526532b67163206120b21093b850b42153b94360526032a3b1b7a1534154313240a1b4a0b450b4938484b3425354b143b142b140b1)) = box19941_30_gram232_run0 := by decide +kernel

private def box19941_30_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram232_run0.bind (run row19941Orientation.signs 32 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b03240))).map Grid.toRows)
private def box19941_30_gram232_run32 : Option (Grid 12) := box19941_30_gram232_run32Rows.map Grid.ofRows
private theorem box19941_30_gram232_run32_eq : (box19941_30_gram232_run0.bind (run row19941Orientation.signs 32 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b03240)) = box19941_30_gram232_run32 := by decide +kernel

private def box19941_30_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram232_run32.bind (run row19941Orientation.signs 32 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b8609492439043))).map Grid.toRows)
private def box19941_30_gram232_run64 : Option (Grid 12) := box19941_30_gram232_run64Rows.map Grid.ofRows
private theorem box19941_30_gram232_run64_eq : (box19941_30_gram232_run32.bind (run row19941Orientation.signs 32 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b8609492439043)) = box19941_30_gram232_run64 := by decide +kernel

private def box19941_30_gram232_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram232_run64.bind (run row19941Orientation.signs 6 0x20966085926550b495b385b3))).map Grid.toRows)
private def box19941_30_gram232_run96 : Option (Grid 12) := box19941_30_gram232_run96Rows.map Grid.ofRows
private theorem box19941_30_gram232_run96_eq : (box19941_30_gram232_run64.bind (run row19941Orientation.signs 6 0x20966085926550b495b385b3)) = box19941_30_gram232_run96 := by decide +kernel

private theorem box19941_30_gram232_run : box19941_30_gram231_left.bind (run row19941Orientation.signs 102 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b0324093b890834253b943b65260526532b67163206120b21093b850b42153b94360526032a3b1b7a1534154313240a1b4a0b450b4938484b3425354b143b142b140b1) = box19941_30_gram232_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b0324093b890834253b943b65260526532b67163206120b21093b850b42153b94360526032a3b1b7a1534154313240a1b4a0b450b4938484b3425354b143b142b140b1 box19941_30_gram232_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b03240 box19941_30_gram232_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b8609492439043 box19941_30_gram232_run64_eq (box19941_30_gram232_run96_eq)))

def box19941_30_gram232 : Tree 12 := .close 102 0x20966085926550b495b385b354b3b98392539543904380435362506265325341869084904390b940934093b863a786946394609490439062a6906490b940a9409340643093b860949243904390628541b9406430632093b86094b94392439043906264b093b86094b9439243904390626032b67164b061b0324093b84253b9439243603242b1b67161b0324093b890834253b943b65260526532b67163206120b21093b850b42153b94360526032a3b1b7a1534154313240a1b4a0b450b4938484b3425354b143b142b140b1
private theorem box19941_30_gram232_checked : box19941_30_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram231_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram232_run (by decide +kernel)

private def box19941_30_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram231_right.bind (run row19941Orientation.signs 3 0x605250b454b1))).map Grid.toRows)
private def box19941_30_gram233_run0 : Option (Grid 12) := box19941_30_gram233_run0Rows.map Grid.ofRows
private theorem box19941_30_gram233_run0_eq : (box19941_30_gram231_right.bind (run row19941Orientation.signs 3 0x605250b454b1)) = box19941_30_gram233_run0 := by decide +kernel

private theorem box19941_30_gram233_run : box19941_30_gram231_right.bind (run row19941Orientation.signs 3 0x605250b454b1) = box19941_30_gram233_run0 :=
  box19941_30_gram233_run0_eq

private def box19941_30_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram233_run0 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram233_left : Option (Grid 12) := box19941_30_gram233_leftRows.map Grid.ofRows
private theorem box19941_30_gram233_left_eq : splitChild? row19941Orientation.signs box19941_30_gram233_run0 0 0 1 11 (35490052195551) false = box19941_30_gram233_left := by decide +kernel

private def box19941_30_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram233_run0 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram233_right : Option (Grid 12) := box19941_30_gram233_rightRows.map Grid.ofRows
private theorem box19941_30_gram233_right_eq : splitChild? row19941Orientation.signs box19941_30_gram233_run0 0 0 1 11 (35490052195551) true = box19941_30_gram233_right := by decide +kernel

private def box19941_30_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram233_left.bind (run row19941Orientation.signs 13 0x312032b521535362653232406320425354b153b143b140b1b031))).map Grid.toRows)
private def box19941_30_gram234_run0 : Option (Grid 12) := box19941_30_gram234_run0Rows.map Grid.ofRows
private theorem box19941_30_gram234_run0_eq : (box19941_30_gram233_left.bind (run row19941Orientation.signs 13 0x312032b521535362653232406320425354b153b143b140b1b031)) = box19941_30_gram234_run0 := by decide +kernel

private theorem box19941_30_gram234_run : box19941_30_gram233_left.bind (run row19941Orientation.signs 13 0x312032b521535362653232406320425354b153b143b140b1b031) = box19941_30_gram234_run0 :=
  box19941_30_gram234_run0_eq

def box19941_30_gram234 : Tree 12 := .close 13 0x312032b521535362653232406320425354b153b143b140b1b031
private theorem box19941_30_gram234_checked : box19941_30_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram233_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram234_run (by decide +kernel)

private def box19941_30_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram233_right.bind (run row19941Orientation.signs 18 0x10535362653250b163515341504161b032404253b65254b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_30_gram235_run0 : Option (Grid 12) := box19941_30_gram235_run0Rows.map Grid.ofRows
private theorem box19941_30_gram235_run0_eq : (box19941_30_gram233_right.bind (run row19941Orientation.signs 18 0x10535362653250b163515341504161b032404253b65254b143b140b1b671b051b731b031)) = box19941_30_gram235_run0 := by decide +kernel

private theorem box19941_30_gram235_run : box19941_30_gram233_right.bind (run row19941Orientation.signs 18 0x10535362653250b163515341504161b032404253b65254b143b140b1b671b051b731b031) = box19941_30_gram235_run0 :=
  box19941_30_gram235_run0_eq

def box19941_30_gram235 : Tree 12 := .close 18 0x10535362653250b163515341504161b032404253b65254b143b140b1b671b051b731b031
private theorem box19941_30_gram235_checked : box19941_30_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram233_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram235_run (by decide +kernel)

def box19941_30_gram233 : Tree 12 := .split 3 0x605250b454b1 1 11 (35490052195551) box19941_30_gram234 box19941_30_gram235
private theorem box19941_30_gram233_checked : box19941_30_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram231_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram233_run box19941_30_gram233_left_eq box19941_30_gram233_right_eq box19941_30_gram234_checked box19941_30_gram235_checked

def box19941_30_gram231 : Tree 12 := .split 8 0x6571803121b0b21081b36153a0b1b031 4 11 (63558453405296) box19941_30_gram232 box19941_30_gram233
private theorem box19941_30_gram231_checked : box19941_30_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram230_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram231_run box19941_30_gram231_left_eq box19941_30_gram231_right_eq box19941_30_gram232_checked box19941_30_gram233_checked

private def box19941_30_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram230_right.bind (run row19941Orientation.signs 15 0x52b3b253536265323251532121b06320b052b253605250b16571b031b210))).map Grid.toRows)
private def box19941_30_gram236_run0 : Option (Grid 12) := box19941_30_gram236_run0Rows.map Grid.ofRows
private theorem box19941_30_gram236_run0_eq : (box19941_30_gram230_right.bind (run row19941Orientation.signs 15 0x52b3b253536265323251532121b06320b052b253605250b16571b031b210)) = box19941_30_gram236_run0 := by decide +kernel

private theorem box19941_30_gram236_run : box19941_30_gram230_right.bind (run row19941Orientation.signs 15 0x52b3b253536265323251532121b06320b052b253605250b16571b031b210) = box19941_30_gram236_run0 :=
  box19941_30_gram236_run0_eq

def box19941_30_gram236 : Tree 12 := .close 15 0x52b3b253536265323251532121b06320b052b253605250b16571b031b210
private theorem box19941_30_gram236_checked : box19941_30_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram236_run (by decide +kernel)

def box19941_30_gram230 : Tree 12 := .split 4 0x814343b1b251b031 3 11 (-108467895340889) box19941_30_gram231 box19941_30_gram236
private theorem box19941_30_gram230_checked : box19941_30_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram230_run box19941_30_gram230_left_eq box19941_30_gram230_right_eq box19941_30_gram231_checked box19941_30_gram236_checked

private def box19941_30_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram229_right.bind (run row19941Orientation.signs 17 0x43b5536265326320321021532150531043b150b14351431050b454b140b1b051b031))).map Grid.toRows)
private def box19941_30_gram237_run0 : Option (Grid 12) := box19941_30_gram237_run0Rows.map Grid.ofRows
private theorem box19941_30_gram237_run0_eq : (box19941_30_gram229_right.bind (run row19941Orientation.signs 17 0x43b5536265326320321021532150531043b150b14351431050b454b140b1b051b031)) = box19941_30_gram237_run0 := by decide +kernel

private theorem box19941_30_gram237_run : box19941_30_gram229_right.bind (run row19941Orientation.signs 17 0x43b5536265326320321021532150531043b150b14351431050b454b140b1b051b031) = box19941_30_gram237_run0 :=
  box19941_30_gram237_run0_eq

def box19941_30_gram237 : Tree 12 := .close 17 0x43b5536265326320321021532150531043b150b14351431050b454b140b1b051b031
private theorem box19941_30_gram237_checked : box19941_30_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram237_run (by decide +kernel)

def box19941_30_gram229 : Tree 12 := .split 3 0xa04143baa1b4 1 11 (41103732437500) box19941_30_gram230 box19941_30_gram237
private theorem box19941_30_gram229_checked : box19941_30_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram221_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram229_run box19941_30_gram229_left_eq box19941_30_gram229_right_eq box19941_30_gram230_checked box19941_30_gram237_checked

def box19941_30_gram221 : Tree 12 := .split 0 0x0 4 11 (52331092921398) box19941_30_gram222 box19941_30_gram229
private theorem box19941_30_gram221_checked : box19941_30_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram220_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram221_run box19941_30_gram221_left_eq box19941_30_gram221_right_eq box19941_30_gram222_checked box19941_30_gram229_checked

private def box19941_30_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram220_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_30_gram238_run0 : Option (Grid 12) := box19941_30_gram238_run0Rows.map Grid.ofRows
private theorem box19941_30_gram238_run0_eq : (box19941_30_gram220_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_30_gram238_run0 := by decide +kernel

private theorem box19941_30_gram238_run : box19941_30_gram220_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_30_gram238_run0 :=
  box19941_30_gram238_run0_eq

def box19941_30_gram238 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_30_gram238_checked : box19941_30_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram238_run (by decide +kernel)

def box19941_30_gram220 : Tree 12 := .split 1 0xb051 3 11 (-97240534856991) box19941_30_gram221 box19941_30_gram238
private theorem box19941_30_gram220_checked : box19941_30_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram220_run box19941_30_gram220_left_eq box19941_30_gram220_right_eq box19941_30_gram221_checked box19941_30_gram238_checked

private def box19941_30_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram219_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_30_gram239_run0 : Option (Grid 12) := box19941_30_gram239_run0Rows.map Grid.ofRows
private theorem box19941_30_gram239_run0_eq : (box19941_30_gram219_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram239_run0 := by decide +kernel

private theorem box19941_30_gram239_run : box19941_30_gram219_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram239_run0 :=
  box19941_30_gram239_run0_eq

private def box19941_30_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram239_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram239_left : Option (Grid 12) := box19941_30_gram239_leftRows.map Grid.ofRows
private theorem box19941_30_gram239_left_eq : splitChild? row19941Orientation.signs box19941_30_gram239_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram239_left := by decide +kernel

private def box19941_30_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram239_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram239_right : Option (Grid 12) := box19941_30_gram239_rightRows.map Grid.ofRows
private theorem box19941_30_gram239_right_eq : splitChild? row19941Orientation.signs box19941_30_gram239_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram239_right := by decide +kernel

private theorem box19941_30_gram240_run : box19941_30_gram239_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram239_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram239_left

private def box19941_30_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram239_left 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram240_left : Option (Grid 12) := box19941_30_gram240_leftRows.map Grid.ofRows
private theorem box19941_30_gram240_left_eq : splitChild? row19941Orientation.signs box19941_30_gram239_left 0 0 4 11 (52331092921398) false = box19941_30_gram240_left := by decide +kernel

private def box19941_30_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram239_left 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram240_right : Option (Grid 12) := box19941_30_gram240_rightRows.map Grid.ofRows
private theorem box19941_30_gram240_right_eq : splitChild? row19941Orientation.signs box19941_30_gram239_left 0 0 4 11 (52331092921398) true = box19941_30_gram240_right := by decide +kernel

private def box19941_30_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram240_left.bind (run row19941Orientation.signs 28 0x615260526532213063203210215360526532652063203210b7a450b174302130321050b4215370b140b15341b031b04343b1435143ba54b1))).map Grid.toRows)
private def box19941_30_gram241_run0 : Option (Grid 12) := box19941_30_gram241_run0Rows.map Grid.ofRows
private theorem box19941_30_gram241_run0_eq : (box19941_30_gram240_left.bind (run row19941Orientation.signs 28 0x615260526532213063203210215360526532652063203210b7a450b174302130321050b4215370b140b15341b031b04343b1435143ba54b1)) = box19941_30_gram241_run0 := by decide +kernel

private theorem box19941_30_gram241_run : box19941_30_gram240_left.bind (run row19941Orientation.signs 28 0x615260526532213063203210215360526532652063203210b7a450b174302130321050b4215370b140b15341b031b04343b1435143ba54b1) = box19941_30_gram241_run0 :=
  box19941_30_gram241_run0_eq

private def box19941_30_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram241_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram241_left : Option (Grid 12) := box19941_30_gram241_leftRows.map Grid.ofRows
private theorem box19941_30_gram241_left_eq : splitChild? row19941Orientation.signs box19941_30_gram241_run0 0 0 1 11 (63558453405296) false = box19941_30_gram241_left := by decide +kernel

private def box19941_30_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram241_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram241_right : Option (Grid 12) := box19941_30_gram241_rightRows.map Grid.ofRows
private theorem box19941_30_gram241_right_eq : splitChild? row19941Orientation.signs box19941_30_gram241_run0 0 0 1 11 (63558453405296) true = box19941_30_gram241_right := by decide +kernel

private def box19941_30_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram241_left.bind (run row19941Orientation.signs 31 0x65406530643054b3b453605360526532603253b163514351543161b0b310531032102153b65260526532603254b143b150b1b671b251b051b03163203210))).map Grid.toRows)
private def box19941_30_gram242_run0 : Option (Grid 12) := box19941_30_gram242_run0Rows.map Grid.ofRows
private theorem box19941_30_gram242_run0_eq : (box19941_30_gram241_left.bind (run row19941Orientation.signs 31 0x65406530643054b3b453605360526532603253b163514351543161b0b310531032102153b65260526532603254b143b150b1b671b251b051b03163203210)) = box19941_30_gram242_run0 := by decide +kernel

private theorem box19941_30_gram242_run : box19941_30_gram241_left.bind (run row19941Orientation.signs 31 0x65406530643054b3b453605360526532603253b163514351543161b0b310531032102153b65260526532603254b143b150b1b671b251b051b03163203210) = box19941_30_gram242_run0 :=
  box19941_30_gram242_run0_eq

def box19941_30_gram242 : Tree 12 := .close 31 0x65406530643054b3b453605360526532603253b163514351543161b0b310531032102153b65260526532603254b143b150b1b671b251b051b03163203210
private theorem box19941_30_gram242_checked : box19941_30_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram241_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram242_run (by decide +kernel)

private def box19941_30_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram241_right.bind (run row19941Orientation.signs 32 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b65260526532b671b25164b0b730213063203210b7a4215360526532b67161b07430632084b043b05310321080b3b652605270b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_30_gram243_run0 : Option (Grid 12) := box19941_30_gram243_run0Rows.map Grid.ofRows
private theorem box19941_30_gram243_run0_eq : (box19941_30_gram241_right.bind (run row19941Orientation.signs 32 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b65260526532b671b25164b0b730213063203210b7a4215360526532b67161b07430632084b043b05310321080b3b652605270b150b140b1b671b251b051b731b031)) = box19941_30_gram243_run0 := by decide +kernel

private def box19941_30_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram243_run0.bind (run row19941Orientation.signs 32 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b652))).map Grid.toRows)
private def box19941_30_gram243_run32 : Option (Grid 12) := box19941_30_gram243_run32Rows.map Grid.ofRows
private theorem box19941_30_gram243_run32_eq : (box19941_30_gram243_run0.bind (run row19941Orientation.signs 32 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b652)) = box19941_30_gram243_run32 := by decide +kernel

private def box19941_30_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram243_run32.bind (run row19941Orientation.signs 1 0xb210))).map Grid.toRows)
private def box19941_30_gram243_run64 : Option (Grid 12) := box19941_30_gram243_run64Rows.map Grid.ofRows
private theorem box19941_30_gram243_run64_eq : (box19941_30_gram243_run32.bind (run row19941Orientation.signs 1 0xb210)) = box19941_30_gram243_run64 := by decide +kernel

private theorem box19941_30_gram243_run : box19941_30_gram241_right.bind (run row19941Orientation.signs 65 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b65260526532b671b25164b0b730213063203210b7a4215360526532b67161b07430632084b043b05310321080b3b652605270b150b140b1b671b251b051b731b031) = box19941_30_gram243_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b65260526532b671b25164b0b730213063203210b7a4215360526532b67161b07430632084b043b05310321080b3b652605270b150b140b1b671b251b051b731b031 box19941_30_gram243_run0_eq (run_from_eq row19941Orientation.signs 32 1 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b652 box19941_30_gram243_run32_eq (box19941_30_gram243_run64_eq))

def box19941_30_gram243 : Tree 12 := .close 65 0xb21021b5b265b640b63060b46351b680613060b4869460526532635164b061b0b68060b48694b652605265326351b25164b061b0b6802130321060b486942153b65260526532b671b25164b0b730213063203210b7a4215360526532b67161b07430632084b043b05310321080b3b652605270b150b140b1b671b251b051b731b031
private theorem box19941_30_gram243_checked : box19941_30_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram243_run (by decide +kernel)

def box19941_30_gram241 : Tree 12 := .split 28 0x615260526532213063203210215360526532652063203210b7a450b174302130321050b4215370b140b15341b031b04343b1435143ba54b1 1 11 (63558453405296) box19941_30_gram242 box19941_30_gram243
private theorem box19941_30_gram241_checked : box19941_30_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram240_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram241_run box19941_30_gram241_left_eq box19941_30_gram241_right_eq box19941_30_gram242_checked box19941_30_gram243_checked

private theorem box19941_30_gram244_run : box19941_30_gram240_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram240_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram240_right

private def box19941_30_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram240_right 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram244_left : Option (Grid 12) := box19941_30_gram244_leftRows.map Grid.ofRows
private theorem box19941_30_gram244_left_eq : splitChild? row19941Orientation.signs box19941_30_gram240_right 0 0 1 11 (63558453405296) false = box19941_30_gram244_left := by decide +kernel

private def box19941_30_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram240_right 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram244_right : Option (Grid 12) := box19941_30_gram244_rightRows.map Grid.ofRows
private theorem box19941_30_gram244_right_eq : splitChild? row19941Orientation.signs box19941_30_gram240_right 0 0 1 11 (63558453405296) true = box19941_30_gram244_right := by decide +kernel

private def box19941_30_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram244_left.bind (run row19941Orientation.signs 3 0xa1b454b1b051))).map Grid.toRows)
private def box19941_30_gram245_run0 : Option (Grid 12) := box19941_30_gram245_run0Rows.map Grid.ofRows
private theorem box19941_30_gram245_run0_eq : (box19941_30_gram244_left.bind (run row19941Orientation.signs 3 0xa1b454b1b051)) = box19941_30_gram245_run0 := by decide +kernel

private theorem box19941_30_gram245_run : box19941_30_gram244_left.bind (run row19941Orientation.signs 3 0xa1b454b1b051) = box19941_30_gram245_run0 :=
  box19941_30_gram245_run0_eq

private def box19941_30_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram245_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram245_left : Option (Grid 12) := box19941_30_gram245_leftRows.map Grid.ofRows
private theorem box19941_30_gram245_left_eq : splitChild? row19941Orientation.signs box19941_30_gram245_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram245_left := by decide +kernel

private def box19941_30_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram245_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram245_right : Option (Grid 12) := box19941_30_gram245_rightRows.map Grid.ofRows
private theorem box19941_30_gram245_right_eq : splitChild? row19941Orientation.signs box19941_30_gram245_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram245_right := by decide +kernel

private def box19941_30_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram245_left.bind (run row19941Orientation.signs 11 0xb1535362653263203210215353b1534143b143baa3b1))).map Grid.toRows)
private def box19941_30_gram246_run0 : Option (Grid 12) := box19941_30_gram246_run0Rows.map Grid.ofRows
private theorem box19941_30_gram246_run0_eq : (box19941_30_gram245_left.bind (run row19941Orientation.signs 11 0xb1535362653263203210215353b1534143b143baa3b1)) = box19941_30_gram246_run0 := by decide +kernel

private theorem box19941_30_gram246_run : box19941_30_gram245_left.bind (run row19941Orientation.signs 11 0xb1535362653263203210215353b1534143b143baa3b1) = box19941_30_gram246_run0 :=
  box19941_30_gram246_run0_eq

def box19941_30_gram246 : Tree 12 := .close 11 0xb1535362653263203210215353b1534143b143baa3b1
private theorem box19941_30_gram246_checked : box19941_30_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram245_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram246_run (by decide +kernel)

private def box19941_30_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram245_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram247_run0 : Option (Grid 12) := box19941_30_gram247_run0Rows.map Grid.ofRows
private theorem box19941_30_gram247_run0_eq : (box19941_30_gram245_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram247_run0 := by decide +kernel

private theorem box19941_30_gram247_run : box19941_30_gram245_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram247_run0 :=
  box19941_30_gram247_run0_eq

def box19941_30_gram247 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram247_checked : box19941_30_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram247_run (by decide +kernel)

def box19941_30_gram245 : Tree 12 := .split 3 0xa1b454b1b051 3 11 (-108467895340889) box19941_30_gram246 box19941_30_gram247
private theorem box19941_30_gram245_checked : box19941_30_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram245_run box19941_30_gram245_left_eq box19941_30_gram245_right_eq box19941_30_gram246_checked box19941_30_gram247_checked

private def box19941_30_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram244_right.bind (run row19941Orientation.signs 7 0x4351a5b4a1b4b65254b1b251b051))).map Grid.toRows)
private def box19941_30_gram248_run0 : Option (Grid 12) := box19941_30_gram248_run0Rows.map Grid.ofRows
private theorem box19941_30_gram248_run0_eq : (box19941_30_gram244_right.bind (run row19941Orientation.signs 7 0x4351a5b4a1b4b65254b1b251b051)) = box19941_30_gram248_run0 := by decide +kernel

private theorem box19941_30_gram248_run : box19941_30_gram244_right.bind (run row19941Orientation.signs 7 0x4351a5b4a1b4b65254b1b251b051) = box19941_30_gram248_run0 :=
  box19941_30_gram248_run0_eq

private def box19941_30_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram248_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram248_left : Option (Grid 12) := box19941_30_gram248_leftRows.map Grid.ofRows
private theorem box19941_30_gram248_left_eq : splitChild? row19941Orientation.signs box19941_30_gram248_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram248_left := by decide +kernel

private def box19941_30_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram248_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram248_right : Option (Grid 12) := box19941_30_gram248_rightRows.map Grid.ofRows
private theorem box19941_30_gram248_right_eq : splitChild? row19941Orientation.signs box19941_30_gram248_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram248_right := by decide +kernel

private def box19941_30_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram248_left.bind (run row19941Orientation.signs 10 0x63206120605250b1b0737081817387b381b3b731))).map Grid.toRows)
private def box19941_30_gram249_run0 : Option (Grid 12) := box19941_30_gram249_run0Rows.map Grid.ofRows
private theorem box19941_30_gram249_run0_eq : (box19941_30_gram248_left.bind (run row19941Orientation.signs 10 0x63206120605250b1b0737081817387b381b3b731)) = box19941_30_gram249_run0 := by decide +kernel

private theorem box19941_30_gram249_run : box19941_30_gram248_left.bind (run row19941Orientation.signs 10 0x63206120605250b1b0737081817387b381b3b731) = box19941_30_gram249_run0 :=
  box19941_30_gram249_run0_eq

private def box19941_30_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram249_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram249_left : Option (Grid 12) := box19941_30_gram249_leftRows.map Grid.ofRows
private theorem box19941_30_gram249_left_eq : splitChild? row19941Orientation.signs box19941_30_gram249_run0 0 0 4 11 (63558453405296) false = box19941_30_gram249_left := by decide +kernel

private def box19941_30_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram249_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram249_right : Option (Grid 12) := box19941_30_gram249_rightRows.map Grid.ofRows
private theorem box19941_30_gram249_right_eq : splitChild? row19941Orientation.signs box19941_30_gram249_run0 0 0 4 11 (63558453405296) true = box19941_30_gram249_right := by decide +kernel

private def box19941_30_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram249_left.bind (run row19941Orientation.signs 5 0x65716153435143ba54b1))).map Grid.toRows)
private def box19941_30_gram250_run0 : Option (Grid 12) := box19941_30_gram250_run0Rows.map Grid.ofRows
private theorem box19941_30_gram250_run0_eq : (box19941_30_gram249_left.bind (run row19941Orientation.signs 5 0x65716153435143ba54b1)) = box19941_30_gram250_run0 := by decide +kernel

private theorem box19941_30_gram250_run : box19941_30_gram249_left.bind (run row19941Orientation.signs 5 0x65716153435143ba54b1) = box19941_30_gram250_run0 :=
  box19941_30_gram250_run0_eq

private def box19941_30_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram250_run0 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram250_left : Option (Grid 12) := box19941_30_gram250_leftRows.map Grid.ofRows
private theorem box19941_30_gram250_left_eq : splitChild? row19941Orientation.signs box19941_30_gram250_run0 0 0 1 11 (69172133647245) false = box19941_30_gram250_left := by decide +kernel

private def box19941_30_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram250_run0 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram250_right : Option (Grid 12) := box19941_30_gram250_rightRows.map Grid.ofRows
private theorem box19941_30_gram250_right_eq : splitChild? row19941Orientation.signs box19941_30_gram250_run0 0 0 1 11 (69172133647245) true = box19941_30_gram250_right := by decide +kernel

private def box19941_30_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram250_left.bind (run row19941Orientation.signs 7 0x5362653253b13250531050b1b031))).map Grid.toRows)
private def box19941_30_gram251_run0 : Option (Grid 12) := box19941_30_gram251_run0Rows.map Grid.ofRows
private theorem box19941_30_gram251_run0_eq : (box19941_30_gram250_left.bind (run row19941Orientation.signs 7 0x5362653253b13250531050b1b031)) = box19941_30_gram251_run0 := by decide +kernel

private theorem box19941_30_gram251_run : box19941_30_gram250_left.bind (run row19941Orientation.signs 7 0x5362653253b13250531050b1b031) = box19941_30_gram251_run0 :=
  box19941_30_gram251_run0_eq

def box19941_30_gram251 : Tree 12 := .close 7 0x5362653253b13250531050b1b031
private theorem box19941_30_gram251_checked : box19941_30_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram250_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram251_run (by decide +kernel)

private def box19941_30_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram250_right.bind (run row19941Orientation.signs 32 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3615321536052653264b153b170b150b140b1b6714351a0515341b03184b081b061b0632071baa1b480b3b043b652605254b143b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_30_gram252_run0 : Option (Grid 12) := box19941_30_gram252_run0Rows.map Grid.ofRows
private theorem box19941_30_gram252_run0_eq : (box19941_30_gram250_right.bind (run row19941Orientation.signs 32 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3615321536052653264b153b170b150b140b1b6714351a0515341b03184b081b061b0632071baa1b480b3b043b652605254b143b150b140b1b671b251b051b731)) = box19941_30_gram252_run0 := by decide +kernel

private def box19941_30_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram252_run0.bind (run row19941Orientation.signs 29 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3))).map Grid.toRows)
private def box19941_30_gram252_run32 : Option (Grid 12) := box19941_30_gram252_run32Rows.map Grid.ofRows
private theorem box19941_30_gram252_run32_eq : (box19941_30_gram252_run0.bind (run row19941Orientation.signs 29 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3)) = box19941_30_gram252_run32 := by decide +kernel

private theorem box19941_30_gram252_run : box19941_30_gram250_right.bind (run row19941Orientation.signs 61 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3615321536052653264b153b170b150b140b1b6714351a0515341b03184b081b061b0632071baa1b480b3b043b652605254b143b150b140b1b671b251b051b731) = box19941_30_gram252_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3615321536052653264b153b170b150b140b1b6714351a0515341b03184b081b061b0632071baa1b480b3b043b652605254b143b150b140b1b671b251b051b731 box19941_30_gram252_run0_eq (box19941_30_gram252_run32_eq)

def box19941_30_gram252 : Tree 12 := .close 61 0x431040966094908490626052653260b1b671635190419231503184b064b061b0b6a02150b730a63063203210a3b4a0b460b49384918481b380b3615321536052653264b153b170b150b140b1b6714351a0515341b03184b081b061b0632071baa1b480b3b043b652605254b143b150b140b1b671b251b051b731
private theorem box19941_30_gram252_checked : box19941_30_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram250_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram252_run (by decide +kernel)

def box19941_30_gram250 : Tree 12 := .split 5 0x65716153435143ba54b1 1 11 (69172133647245) box19941_30_gram251 box19941_30_gram252
private theorem box19941_30_gram250_checked : box19941_30_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram249_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram250_run box19941_30_gram250_left_eq box19941_30_gram250_right_eq box19941_30_gram251_checked box19941_30_gram252_checked

private def box19941_30_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram249_right.bind (run row19941Orientation.signs 32 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184b6526052653243b1b67184b064b04250b240b730a63063204310a0b480b3605250b140b1b0316175b0736532a3b1b6716571a051703175ba71ba42b5a1b454b1))).map Grid.toRows)
private def box19941_30_gram253_run0 : Option (Grid 12) := box19941_30_gram253_run0Rows.map Grid.ofRows
private theorem box19941_30_gram253_run0_eq : (box19941_30_gram249_right.bind (run row19941Orientation.signs 32 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184b6526052653243b1b67184b064b04250b240b730a63063204310a0b480b3605250b140b1b0316175b0736532a3b1b6716571a051703175ba71ba42b5a1b454b1)) = box19941_30_gram253_run0 := by decide +kernel

private def box19941_30_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram253_run0.bind (run row19941Orientation.signs 32 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184))).map Grid.toRows)
private def box19941_30_gram253_run32 : Option (Grid 12) := box19941_30_gram253_run32Rows.map Grid.ofRows
private theorem box19941_30_gram253_run32_eq : (box19941_30_gram253_run0.bind (run row19941Orientation.signs 32 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184)) = box19941_30_gram253_run32 := by decide +kernel

private def box19941_30_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram253_run32.bind (run row19941Orientation.signs 2 0x90649062))).map Grid.toRows)
private def box19941_30_gram253_run64 : Option (Grid 12) := box19941_30_gram253_run64Rows.map Grid.ofRows
private theorem box19941_30_gram253_run64_eq : (box19941_30_gram253_run32.bind (run row19941Orientation.signs 2 0x90649062)) = box19941_30_gram253_run64 := by decide +kernel

private theorem box19941_30_gram253_run : box19941_30_gram249_right.bind (run row19941Orientation.signs 66 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184b6526052653243b1b67184b064b04250b240b730a63063204310a0b480b3605250b140b1b0316175b0736532a3b1b6716571a051703175ba71ba42b5a1b454b1) = box19941_30_gram253_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184b6526052653243b1b67184b064b04250b240b730a63063204310a0b480b3605250b140b1b0316175b0736532a3b1b6716571a051703175ba71ba42b5a1b454b1 box19941_30_gram253_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184 box19941_30_gram253_run32_eq (box19941_30_gram253_run64_eq))

def box19941_30_gram253 : Tree 12 := .close 66 0x906490626052653264b160b1b6a163b061b063a0b6803240a630429661b460b486949084924360526532a3b1b6a1b6716351904164b061b0b68071baa3b4869493849184b6526052653243b1b67184b064b04250b240b730a63063204310a0b480b3605250b140b1b0316175b0736532a3b1b6716571a051703175ba71ba42b5a1b454b1
private theorem box19941_30_gram253_checked : box19941_30_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram253_run (by decide +kernel)

def box19941_30_gram249 : Tree 12 := .split 10 0x63206120605250b1b0737081817387b381b3b731 4 11 (63558453405296) box19941_30_gram250 box19941_30_gram253
private theorem box19941_30_gram249_checked : box19941_30_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram249_run box19941_30_gram249_left_eq box19941_30_gram249_right_eq box19941_30_gram250_checked box19941_30_gram253_checked

private def box19941_30_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram248_right.bind (run row19941Orientation.signs 4 0xa1b5a5b3a3b153b1))).map Grid.toRows)
private def box19941_30_gram254_run0 : Option (Grid 12) := box19941_30_gram254_run0Rows.map Grid.ofRows
private theorem box19941_30_gram254_run0_eq : (box19941_30_gram248_right.bind (run row19941Orientation.signs 4 0xa1b5a5b3a3b153b1)) = box19941_30_gram254_run0 := by decide +kernel

private theorem box19941_30_gram254_run : box19941_30_gram248_right.bind (run row19941Orientation.signs 4 0xa1b5a5b3a3b153b1) = box19941_30_gram254_run0 :=
  box19941_30_gram254_run0_eq

def box19941_30_gram254 : Tree 12 := .close 4 0xa1b5a5b3a3b153b1
private theorem box19941_30_gram254_checked : box19941_30_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram254_run (by decide +kernel)

def box19941_30_gram248 : Tree 12 := .split 7 0x4351a5b4a1b4b65254b1b251b051 3 11 (-108467895340889) box19941_30_gram249 box19941_30_gram254
private theorem box19941_30_gram248_checked : box19941_30_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram248_run box19941_30_gram248_left_eq box19941_30_gram248_right_eq box19941_30_gram249_checked box19941_30_gram254_checked

def box19941_30_gram244 : Tree 12 := .split 0 0x0 1 11 (63558453405296) box19941_30_gram245 box19941_30_gram248
private theorem box19941_30_gram244_checked : box19941_30_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram240_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram244_run box19941_30_gram244_left_eq box19941_30_gram244_right_eq box19941_30_gram245_checked box19941_30_gram248_checked

def box19941_30_gram240 : Tree 12 := .split 0 0x0 4 11 (52331092921398) box19941_30_gram241 box19941_30_gram244
private theorem box19941_30_gram240_checked : box19941_30_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram239_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram240_run box19941_30_gram240_left_eq box19941_30_gram240_right_eq box19941_30_gram241_checked box19941_30_gram244_checked

private def box19941_30_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram239_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1))).map Grid.toRows)
private def box19941_30_gram255_run0 : Option (Grid 12) := box19941_30_gram255_run0Rows.map Grid.ofRows
private theorem box19941_30_gram255_run0_eq : (box19941_30_gram239_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1)) = box19941_30_gram255_run0 := by decide +kernel

private theorem box19941_30_gram255_run : box19941_30_gram239_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1) = box19941_30_gram255_run0 :=
  box19941_30_gram255_run0_eq

def box19941_30_gram255 : Tree 12 := .close 5 0xb051b0315031b08353b1
private theorem box19941_30_gram255_checked : box19941_30_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram255_run (by decide +kernel)

def box19941_30_gram239 : Tree 12 := .split 1 0xb051 3 11 (-97240534856991) box19941_30_gram240 box19941_30_gram255
private theorem box19941_30_gram239_checked : box19941_30_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram239_run box19941_30_gram239_left_eq box19941_30_gram239_right_eq box19941_30_gram240_checked box19941_30_gram255_checked

def box19941_30_gram219 : Tree 12 := .split 1 0x4251 1 11 (52331092921398) box19941_30_gram220 box19941_30_gram239
theorem box19941_30_gram219_checked : box19941_30_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram219_run box19941_30_gram219_left_eq box19941_30_gram219_right_eq box19941_30_gram220_checked box19941_30_gram239_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
