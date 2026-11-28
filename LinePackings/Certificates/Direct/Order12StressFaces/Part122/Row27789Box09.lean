module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27789_9_start : Option (Grid 12) := box27789_9_startRows.map Grid.ofRows
private theorem box27789_9_start_eq : (some (angleStart row27789Pattern row27789Cuts (207112806300908, 207482242207841))) = box27789_9_start := by decide +kernel

private def box27789_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_start.bind (run row27789Orientation.signs 9 0xb29692b6a69361b8a395a175b184a093a653))).map Grid.toRows)
private def box27789_9_gram0_run0 : Option (Grid 12) := box27789_9_gram0_run0Rows.map Grid.ofRows
private theorem box27789_9_gram0_run0_eq : (box27789_9_start.bind (run row27789Orientation.signs 9 0xb29692b6a69361b8a395a175b184a093a653)) = box27789_9_gram0_run0 := by decide +kernel

private theorem box27789_9_gram0_run : box27789_9_start.bind (run row27789Orientation.signs 9 0xb29692b6a69361b8a395a175b184a093a653) = box27789_9_gram0_run0 :=
  box27789_9_gram0_run0_eq

private def box27789_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram0_run0 0 0 1 10 (129475738619135) false).map Grid.toRows)
private def box27789_9_gram0_left : Option (Grid 12) := box27789_9_gram0_leftRows.map Grid.ofRows
private theorem box27789_9_gram0_left_eq : splitChild? row27789Orientation.signs box27789_9_gram0_run0 0 0 1 10 (129475738619135) false = box27789_9_gram0_left := by decide +kernel

private def box27789_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram0_run0 0 0 1 10 (129475738619135) true).map Grid.toRows)
private def box27789_9_gram0_right : Option (Grid 12) := box27789_9_gram0_rightRows.map Grid.ofRows
private theorem box27789_9_gram0_right_eq : splitChild? row27789Orientation.signs box27789_9_gram0_run0 0 0 1 10 (129475738619135) true = box27789_9_gram0_right := by decide +kernel

private def box27789_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram0_left.bind (run row27789Orientation.signs 2 0x91a591a4))).map Grid.toRows)
private def box27789_9_gram1_run0 : Option (Grid 12) := box27789_9_gram1_run0Rows.map Grid.ofRows
private theorem box27789_9_gram1_run0_eq : (box27789_9_gram0_left.bind (run row27789Orientation.signs 2 0x91a591a4)) = box27789_9_gram1_run0 := by decide +kernel

private theorem box27789_9_gram1_run : box27789_9_gram0_left.bind (run row27789Orientation.signs 2 0x91a591a4) = box27789_9_gram1_run0 :=
  box27789_9_gram1_run0_eq

private def box27789_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram1_run0 0 0 1 10 (90999953987706) false).map Grid.toRows)
private def box27789_9_gram1_left : Option (Grid 12) := box27789_9_gram1_leftRows.map Grid.ofRows
private theorem box27789_9_gram1_left_eq : splitChild? row27789Orientation.signs box27789_9_gram1_run0 0 0 1 10 (90999953987706) false = box27789_9_gram1_left := by decide +kernel

private def box27789_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram1_run0 0 0 1 10 (90999953987706) true).map Grid.toRows)
private def box27789_9_gram1_right : Option (Grid 12) := box27789_9_gram1_rightRows.map Grid.ofRows
private theorem box27789_9_gram1_right_eq : splitChild? row27789Orientation.signs box27789_9_gram1_run0 0 0 1 10 (90999953987706) true = box27789_9_gram1_right := by decide +kernel

private def box27789_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram1_left.bind (run row27789Orientation.signs 26 0x50636053607276b1b7a1539170915091ba519541903165b961a961b8b1a591a5a19595a491a471a47694a974b754975454a1ba41))).map Grid.toRows)
private def box27789_9_gram2_run0 : Option (Grid 12) := box27789_9_gram2_run0Rows.map Grid.ofRows
private theorem box27789_9_gram2_run0_eq : (box27789_9_gram1_left.bind (run row27789Orientation.signs 26 0x50636053607276b1b7a1539170915091ba519541903165b961a961b8b1a591a5a19595a491a471a47694a974b754975454a1ba41)) = box27789_9_gram2_run0 := by decide +kernel

private theorem box27789_9_gram2_run : box27789_9_gram1_left.bind (run row27789Orientation.signs 26 0x50636053607276b1b7a1539170915091ba519541903165b961a961b8b1a591a5a19595a491a471a47694a974b754975454a1ba41) = box27789_9_gram2_run0 :=
  box27789_9_gram2_run0_eq

def box27789_9_gram2 : Tree 12 := .close 26 0x50636053607276b1b7a1539170915091ba519541903165b961a961b8b1a591a5a19595a491a471a47694a974b754975454a1ba41
private theorem box27789_9_gram2_checked : box27789_9_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_9_gram2_run (by decide +kernel)

private def box27789_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram1_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091))).map Grid.toRows)
private def box27789_9_gram3_run0 : Option (Grid 12) := box27789_9_gram3_run0Rows.map Grid.ofRows
private theorem box27789_9_gram3_run0_eq : (box27789_9_gram1_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091)) = box27789_9_gram3_run0 := by decide +kernel

private theorem box27789_9_gram3_run : box27789_9_gram1_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091) = box27789_9_gram3_run0 :=
  box27789_9_gram3_run0_eq

private def box27789_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram3_run0 0 0 3 10 (-52344338010383) false).map Grid.toRows)
private def box27789_9_gram3_left : Option (Grid 12) := box27789_9_gram3_leftRows.map Grid.ofRows
private theorem box27789_9_gram3_left_eq : splitChild? row27789Orientation.signs box27789_9_gram3_run0 0 0 3 10 (-52344338010383) false = box27789_9_gram3_left := by decide +kernel

private def box27789_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram3_run0 0 0 3 10 (-52344338010383) true).map Grid.toRows)
private def box27789_9_gram3_right : Option (Grid 12) := box27789_9_gram3_rightRows.map Grid.ofRows
private theorem box27789_9_gram3_right_eq : splitChild? row27789Orientation.signs box27789_9_gram3_run0 0 0 3 10 (-52344338010383) true = box27789_9_gram3_right := by decide +kernel

private def box27789_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram3_left.bind (run row27789Orientation.signs 12 0x739597a491a4a95397a1403153a943a9a39595a3a953a653))).map Grid.toRows)
private def box27789_9_gram4_run0 : Option (Grid 12) := box27789_9_gram4_run0Rows.map Grid.ofRows
private theorem box27789_9_gram4_run0_eq : (box27789_9_gram3_left.bind (run row27789Orientation.signs 12 0x739597a491a4a95397a1403153a943a9a39595a3a953a653)) = box27789_9_gram4_run0 := by decide +kernel

private theorem box27789_9_gram4_run : box27789_9_gram3_left.bind (run row27789Orientation.signs 12 0x739597a491a4a95397a1403153a943a9a39595a3a953a653) = box27789_9_gram4_run0 :=
  box27789_9_gram4_run0_eq

private def box27789_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram4_run0 0 0 1 10 (110237846303420) false).map Grid.toRows)
private def box27789_9_gram4_left : Option (Grid 12) := box27789_9_gram4_leftRows.map Grid.ofRows
private theorem box27789_9_gram4_left_eq : splitChild? row27789Orientation.signs box27789_9_gram4_run0 0 0 1 10 (110237846303420) false = box27789_9_gram4_left := by decide +kernel

private def box27789_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram4_run0 0 0 1 10 (110237846303420) true).map Grid.toRows)
private def box27789_9_gram4_right : Option (Grid 12) := box27789_9_gram4_rightRows.map Grid.ofRows
private theorem box27789_9_gram4_right_eq : splitChild? row27789Orientation.signs box27789_9_gram4_run0 0 0 1 10 (110237846303420) true = box27789_9_gram4_right := by decide +kernel

private def box27789_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram4_left.bind (run row27789Orientation.signs 18 0x40838063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031))).map Grid.toRows)
private def box27789_9_gram5_run0 : Option (Grid 12) := box27789_9_gram5_run0Rows.map Grid.ofRows
private theorem box27789_9_gram5_run0_eq : (box27789_9_gram4_left.bind (run row27789Orientation.signs 18 0x40838063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031)) = box27789_9_gram5_run0 := by decide +kernel

private theorem box27789_9_gram5_run : box27789_9_gram4_left.bind (run row27789Orientation.signs 18 0x40838063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031) = box27789_9_gram5_run0 :=
  box27789_9_gram5_run0_eq

def box27789_9_gram5 : Tree 12 := .close 18 0x40838063607270627681403161b991a5439591a471a4709460a397a187a154a143a1a031
private theorem box27789_9_gram5_checked : box27789_9_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27789_9_gram5_run (by decide +kernel)

private def box27789_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram4_right.bind (run row27789Orientation.signs 22 0x8610619464b3806360727681703163b961b9b3a9b3a8739571a4709487a391a380a397a173a143a1ba81a031))).map Grid.toRows)
private def box27789_9_gram6_run0 : Option (Grid 12) := box27789_9_gram6_run0Rows.map Grid.ofRows
private theorem box27789_9_gram6_run0_eq : (box27789_9_gram4_right.bind (run row27789Orientation.signs 22 0x8610619464b3806360727681703163b961b9b3a9b3a8739571a4709487a391a380a397a173a143a1ba81a031)) = box27789_9_gram6_run0 := by decide +kernel

private theorem box27789_9_gram6_run : box27789_9_gram4_right.bind (run row27789Orientation.signs 22 0x8610619464b3806360727681703163b961b9b3a9b3a8739571a4709487a391a380a397a173a143a1ba81a031) = box27789_9_gram6_run0 :=
  box27789_9_gram6_run0_eq

def box27789_9_gram6 : Tree 12 := .close 22 0x8610619464b3806360727681703163b961b9b3a9b3a8739571a4709487a391a380a397a173a143a1ba81a031
private theorem box27789_9_gram6_checked : box27789_9_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27789_9_gram6_run (by decide +kernel)

def box27789_9_gram4 : Tree 12 := .split 12 0x739597a491a4a95397a1403153a943a9a39595a3a953a653 1 10 (110237846303420) box27789_9_gram5 box27789_9_gram6
private theorem box27789_9_gram4_checked : box27789_9_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27789_9_gram4_run box27789_9_gram4_left_eq box27789_9_gram4_right_eq box27789_9_gram5_checked box27789_9_gram6_checked

private theorem box27789_9_gram7_run : box27789_9_gram3_right.bind (run row27789Orientation.signs 0 0x0) = box27789_9_gram3_right :=
  run_from_zero row27789Orientation.signs 0 box27789_9_gram3_right

private def box27789_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram3_right 0 0 1 10 (110237846303420) false).map Grid.toRows)
private def box27789_9_gram7_left : Option (Grid 12) := box27789_9_gram7_leftRows.map Grid.ofRows
private theorem box27789_9_gram7_left_eq : splitChild? row27789Orientation.signs box27789_9_gram3_right 0 0 1 10 (110237846303420) false = box27789_9_gram7_left := by decide +kernel

private def box27789_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram3_right 0 0 1 10 (110237846303420) true).map Grid.toRows)
private def box27789_9_gram7_right : Option (Grid 12) := box27789_9_gram7_rightRows.map Grid.ofRows
private theorem box27789_9_gram7_right_eq : splitChild? row27789Orientation.signs box27789_9_gram3_right 0 0 1 10 (110237846303420) true = box27789_9_gram7_right := by decide +kernel

private def box27789_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram7_left.bind (run row27789Orientation.signs 27 0x90b6b096b08490a3a0836083806360727681b0417031403163b961b9b3a591a591a471a47394b38480a397a187a173a143a1ba41a031))).map Grid.toRows)
private def box27789_9_gram8_run0 : Option (Grid 12) := box27789_9_gram8_run0Rows.map Grid.ofRows
private theorem box27789_9_gram8_run0_eq : (box27789_9_gram7_left.bind (run row27789Orientation.signs 27 0x90b6b096b08490a3a0836083806360727681b0417031403163b961b9b3a591a591a471a47394b38480a397a187a173a143a1ba41a031)) = box27789_9_gram8_run0 := by decide +kernel

private theorem box27789_9_gram8_run : box27789_9_gram7_left.bind (run row27789Orientation.signs 27 0x90b6b096b08490a3a0836083806360727681b0417031403163b961b9b3a591a591a471a47394b38480a397a187a173a143a1ba41a031) = box27789_9_gram8_run0 :=
  box27789_9_gram8_run0_eq

def box27789_9_gram8 : Tree 12 := .close 27 0x90b6b096b08490a3a0836083806360727681b0417031403163b961b9b3a591a591a471a47394b38480a397a187a173a143a1ba41a031
private theorem box27789_9_gram8_checked : box27789_9_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27789_9_gram8_run (by decide +kernel)

private def box27789_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram7_right.bind (run row27789Orientation.signs 14 0x6083806360727031765373a17341534175a471a480a354a143a1a031))).map Grid.toRows)
private def box27789_9_gram9_run0 : Option (Grid 12) := box27789_9_gram9_run0Rows.map Grid.ofRows
private theorem box27789_9_gram9_run0_eq : (box27789_9_gram7_right.bind (run row27789Orientation.signs 14 0x6083806360727031765373a17341534175a471a480a354a143a1a031)) = box27789_9_gram9_run0 := by decide +kernel

private theorem box27789_9_gram9_run : box27789_9_gram7_right.bind (run row27789Orientation.signs 14 0x6083806360727031765373a17341534175a471a480a354a143a1a031) = box27789_9_gram9_run0 :=
  box27789_9_gram9_run0_eq

def box27789_9_gram9 : Tree 12 := .close 14 0x6083806360727031765373a17341534175a471a480a354a143a1a031
private theorem box27789_9_gram9_checked : box27789_9_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_9_gram9_run (by decide +kernel)

def box27789_9_gram7 : Tree 12 := .split 0 0x0 1 10 (110237846303420) box27789_9_gram8 box27789_9_gram9
private theorem box27789_9_gram7_checked : box27789_9_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27789_9_gram7_run box27789_9_gram7_left_eq box27789_9_gram7_right_eq box27789_9_gram8_checked box27789_9_gram9_checked

def box27789_9_gram3 : Tree 12 := .split 4 0x439571a454a1a091 3 10 (-52344338010383) box27789_9_gram4 box27789_9_gram7
private theorem box27789_9_gram3_checked : box27789_9_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_9_gram3_run box27789_9_gram3_left_eq box27789_9_gram3_right_eq box27789_9_gram4_checked box27789_9_gram7_checked

def box27789_9_gram1 : Tree 12 := .split 2 0x91a591a4 1 10 (90999953987706) box27789_9_gram2 box27789_9_gram3
private theorem box27789_9_gram1_checked : box27789_9_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_9_gram1_run box27789_9_gram1_left_eq box27789_9_gram1_right_eq box27789_9_gram2_checked box27789_9_gram3_checked

private def box27789_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram0_right.bind (run row27789Orientation.signs 1 0xba81))).map Grid.toRows)
private def box27789_9_gram10_run0 : Option (Grid 12) := box27789_9_gram10_run0Rows.map Grid.ofRows
private theorem box27789_9_gram10_run0_eq : (box27789_9_gram0_right.bind (run row27789Orientation.signs 1 0xba81)) = box27789_9_gram10_run0 := by decide +kernel

private theorem box27789_9_gram10_run : box27789_9_gram0_right.bind (run row27789Orientation.signs 1 0xba81) = box27789_9_gram10_run0 :=
  box27789_9_gram10_run0_eq

private def box27789_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram10_run0 0 0 1 10 (167951523250564) false).map Grid.toRows)
private def box27789_9_gram10_left : Option (Grid 12) := box27789_9_gram10_leftRows.map Grid.ofRows
private theorem box27789_9_gram10_left_eq : splitChild? row27789Orientation.signs box27789_9_gram10_run0 0 0 1 10 (167951523250564) false = box27789_9_gram10_left := by decide +kernel

private def box27789_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram10_run0 0 0 1 10 (167951523250564) true).map Grid.toRows)
private def box27789_9_gram10_right : Option (Grid 12) := box27789_9_gram10_rightRows.map Grid.ofRows
private theorem box27789_9_gram10_right_eq : splitChild? row27789Orientation.signs box27789_9_gram10_run0 0 0 1 10 (167951523250564) true = box27789_9_gram10_right := by decide +kernel

private def box27789_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram10_left.bind (run row27789Orientation.signs 2 0xb1a591a5))).map Grid.toRows)
private def box27789_9_gram11_run0 : Option (Grid 12) := box27789_9_gram11_run0Rows.map Grid.ofRows
private theorem box27789_9_gram11_run0_eq : (box27789_9_gram10_left.bind (run row27789Orientation.signs 2 0xb1a591a5)) = box27789_9_gram11_run0 := by decide +kernel

private theorem box27789_9_gram11_run : box27789_9_gram10_left.bind (run row27789Orientation.signs 2 0xb1a591a5) = box27789_9_gram11_run0 :=
  box27789_9_gram11_run0_eq

private def box27789_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram11_run0 0 0 3 10 (-52344338010383) false).map Grid.toRows)
private def box27789_9_gram11_left : Option (Grid 12) := box27789_9_gram11_leftRows.map Grid.ofRows
private theorem box27789_9_gram11_left_eq : splitChild? row27789Orientation.signs box27789_9_gram11_run0 0 0 3 10 (-52344338010383) false = box27789_9_gram11_left := by decide +kernel

private def box27789_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram11_run0 0 0 3 10 (-52344338010383) true).map Grid.toRows)
private def box27789_9_gram11_right : Option (Grid 12) := box27789_9_gram11_rightRows.map Grid.ofRows
private theorem box27789_9_gram11_right_eq : splitChild? row27789Orientation.signs box27789_9_gram11_run0 0 0 3 10 (-52344338010383) true = box27789_9_gram11_right := by decide +kernel

private def box27789_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram11_left.bind (run row27789Orientation.signs 32 0x70626031613060a9619464b376a361a3a683a653607273a143a176817351a05170515031a6b965b963b961b9b3a953a950a9b3a871a495a391a3a093a953a031))).map Grid.toRows)
private def box27789_9_gram12_run0 : Option (Grid 12) := box27789_9_gram12_run0Rows.map Grid.ofRows
private theorem box27789_9_gram12_run0_eq : (box27789_9_gram11_left.bind (run row27789Orientation.signs 32 0x70626031613060a9619464b376a361a3a683a653607273a143a176817351a05170515031a6b965b963b961b9b3a953a950a9b3a871a495a391a3a093a953a031)) = box27789_9_gram12_run0 := by decide +kernel

private theorem box27789_9_gram12_run : box27789_9_gram11_left.bind (run row27789Orientation.signs 32 0x70626031613060a9619464b376a361a3a683a653607273a143a176817351a05170515031a6b965b963b961b9b3a953a950a9b3a871a495a391a3a093a953a031) = box27789_9_gram12_run0 :=
  box27789_9_gram12_run0_eq

def box27789_9_gram12 : Tree 12 := .close 32 0x70626031613060a9619464b376a361a3a683a653607273a143a176817351a05170515031a6b965b963b961b9b3a953a950a9b3a871a495a391a3a093a953a031
private theorem box27789_9_gram12_checked : box27789_9_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27789_9_gram12_run (by decide +kernel)

private def box27789_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram11_right.bind (run row27789Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box27789_9_gram13_run0 : Option (Grid 12) := box27789_9_gram13_run0Rows.map Grid.ofRows
private theorem box27789_9_gram13_run0_eq : (box27789_9_gram11_right.bind (run row27789Orientation.signs 1 0x91a3)) = box27789_9_gram13_run0 := by decide +kernel

private theorem box27789_9_gram13_run : box27789_9_gram11_right.bind (run row27789Orientation.signs 1 0x91a3) = box27789_9_gram13_run0 :=
  box27789_9_gram13_run0_eq

private def box27789_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram13_run0 0 0 1 10 (148713630934849) false).map Grid.toRows)
private def box27789_9_gram13_left : Option (Grid 12) := box27789_9_gram13_leftRows.map Grid.ofRows
private theorem box27789_9_gram13_left_eq : splitChild? row27789Orientation.signs box27789_9_gram13_run0 0 0 1 10 (148713630934849) false = box27789_9_gram13_left := by decide +kernel

private def box27789_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram13_run0 0 0 1 10 (148713630934849) true).map Grid.toRows)
private def box27789_9_gram13_right : Option (Grid 12) := box27789_9_gram13_rightRows.map Grid.ofRows
private theorem box27789_9_gram13_right_eq : splitChild? row27789Orientation.signs box27789_9_gram13_run0 0 0 1 10 (148713630934849) true = box27789_9_gram13_right := by decide +kernel

private def box27789_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram13_left.bind (run row27789Orientation.signs 11 0xb781439575a487a1a0915471b741504191a571a454a1))).map Grid.toRows)
private def box27789_9_gram14_run0 : Option (Grid 12) := box27789_9_gram14_run0Rows.map Grid.ofRows
private theorem box27789_9_gram14_run0_eq : (box27789_9_gram13_left.bind (run row27789Orientation.signs 11 0xb781439575a487a1a0915471b741504191a571a454a1)) = box27789_9_gram14_run0 := by decide +kernel

private theorem box27789_9_gram14_run : box27789_9_gram13_left.bind (run row27789Orientation.signs 11 0xb781439575a487a1a0915471b741504191a571a454a1) = box27789_9_gram14_run0 :=
  box27789_9_gram14_run0_eq

private def box27789_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram14_run0 0 0 3 10 (-37830872436149) false).map Grid.toRows)
private def box27789_9_gram14_left : Option (Grid 12) := box27789_9_gram14_leftRows.map Grid.ofRows
private theorem box27789_9_gram14_left_eq : splitChild? row27789Orientation.signs box27789_9_gram14_run0 0 0 3 10 (-37830872436149) false = box27789_9_gram14_left := by decide +kernel

private def box27789_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_9_gram14_run0 0 0 3 10 (-37830872436149) true).map Grid.toRows)
private def box27789_9_gram14_right : Option (Grid 12) := box27789_9_gram14_rightRows.map Grid.ofRows
private theorem box27789_9_gram14_right_eq : splitChild? row27789Orientation.signs box27789_9_gram14_run0 0 0 3 10 (-37830872436149) true = box27789_9_gram14_right := by decide +kernel

private def box27789_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram14_left.bind (run row27789Orientation.signs 32 0x93719761736176416490648061807620619460948063607276b170516480619464b350a38063607276b1a0917051974190315031403163b961b9b3a953a9b3a891a380a350a3a95373a143a1a031))).map Grid.toRows)
private def box27789_9_gram15_run0 : Option (Grid 12) := box27789_9_gram15_run0Rows.map Grid.ofRows
private theorem box27789_9_gram15_run0_eq : (box27789_9_gram14_left.bind (run row27789Orientation.signs 32 0x93719761736176416490648061807620619460948063607276b170516480619464b350a38063607276b1a0917051974190315031403163b961b9b3a953a9b3a891a380a350a3a95373a143a1a031)) = box27789_9_gram15_run0 := by decide +kernel

private def box27789_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram15_run0.bind (run row27789Orientation.signs 7 0x9371976173617641649064806180))).map Grid.toRows)
private def box27789_9_gram15_run32 : Option (Grid 12) := box27789_9_gram15_run32Rows.map Grid.ofRows
private theorem box27789_9_gram15_run32_eq : (box27789_9_gram15_run0.bind (run row27789Orientation.signs 7 0x9371976173617641649064806180)) = box27789_9_gram15_run32 := by decide +kernel

private theorem box27789_9_gram15_run : box27789_9_gram14_left.bind (run row27789Orientation.signs 39 0x93719761736176416490648061807620619460948063607276b170516480619464b350a38063607276b1a0917051974190315031403163b961b9b3a953a9b3a891a380a350a3a95373a143a1a031) = box27789_9_gram15_run32 :=
  run_from_eq row27789Orientation.signs 32 7 0x93719761736176416490648061807620619460948063607276b170516480619464b350a38063607276b1a0917051974190315031403163b961b9b3a953a9b3a891a380a350a3a95373a143a1a031 box27789_9_gram15_run0_eq (box27789_9_gram15_run32_eq)

def box27789_9_gram15 : Tree 12 := .close 39 0x93719761736176416490648061807620619460948063607276b170516480619464b350a38063607276b1a0917051974190315031403163b961b9b3a953a9b3a891a380a350a3a95373a143a1a031
private theorem box27789_9_gram15_checked : box27789_9_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27789_9_gram15_run (by decide +kernel)

private def box27789_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram14_right.bind (run row27789Orientation.signs 14 0x7310706276b173a170517341612061b960a350a3a693a68343a1a031))).map Grid.toRows)
private def box27789_9_gram16_run0 : Option (Grid 12) := box27789_9_gram16_run0Rows.map Grid.ofRows
private theorem box27789_9_gram16_run0_eq : (box27789_9_gram14_right.bind (run row27789Orientation.signs 14 0x7310706276b173a170517341612061b960a350a3a693a68343a1a031)) = box27789_9_gram16_run0 := by decide +kernel

private theorem box27789_9_gram16_run : box27789_9_gram14_right.bind (run row27789Orientation.signs 14 0x7310706276b173a170517341612061b960a350a3a693a68343a1a031) = box27789_9_gram16_run0 :=
  box27789_9_gram16_run0_eq

def box27789_9_gram16 : Tree 12 := .close 14 0x7310706276b173a170517341612061b960a350a3a693a68343a1a031
private theorem box27789_9_gram16_checked : box27789_9_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_9_gram16_run (by decide +kernel)

def box27789_9_gram14 : Tree 12 := .split 11 0xb781439575a487a1a0915471b741504191a571a454a1 3 10 (-37830872436149) box27789_9_gram15 box27789_9_gram16
private theorem box27789_9_gram14_checked : box27789_9_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27789_9_gram14_run box27789_9_gram14_left_eq box27789_9_gram14_right_eq box27789_9_gram15_checked box27789_9_gram16_checked

private def box27789_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram13_right.bind (run row27789Orientation.signs 32 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063a072607276b1b7a1ba517051b741b03163b961b9b1a575a450a35471ba51a0518541b3415041a6b9b3a9b7a8b1a571a491a380a387a154a143a1ba81ba51a031))).map Grid.toRows)
private def box27789_9_gram17_run0 : Option (Grid 12) := box27789_9_gram17_run0Rows.map Grid.ofRows
private theorem box27789_9_gram17_run0_eq : (box27789_9_gram13_right.bind (run row27789Orientation.signs 32 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063a072607276b1b7a1ba517051b741b03163b961b9b1a575a450a35471ba51a0518541b3415041a6b9b3a9b7a8b1a571a491a380a387a154a143a1ba81ba51a031)) = box27789_9_gram17_run0 := by decide +kernel

private def box27789_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram17_run0.bind (run row27789Orientation.signs 18 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063))).map Grid.toRows)
private def box27789_9_gram17_run32 : Option (Grid 12) := box27789_9_gram17_run32Rows.map Grid.ofRows
private theorem box27789_9_gram17_run32_eq : (box27789_9_gram17_run0.bind (run row27789Orientation.signs 18 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063)) = box27789_9_gram17_run32 := by decide +kernel

private theorem box27789_9_gram17_run : box27789_9_gram13_right.bind (run row27789Orientation.signs 50 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063a072607276b1b7a1ba517051b741b03163b961b9b1a575a450a35471ba51a0518541b3415041a6b9b3a9b7a8b1a571a491a380a387a154a143a1ba81ba51a031) = box27789_9_gram17_run32 :=
  run_from_eq row27789Orientation.signs 32 18 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063a072607276b1b7a1ba517051b741b03163b961b9b1a575a450a35471ba51a0518541b3415041a6b9b3a9b7a8b1a571a491a380a387a154a143a1ba81ba51a031 box27789_9_gram17_run0_eq (box27789_9_gram17_run32_eq)

def box27789_9_gram17 : Tree 12 := .close 50 0x609490a3a063607276b164b140b17051b72121b064806180b096b084508460a3b0838063a072607276b1b7a1ba517051b741b03163b961b9b1a575a450a35471ba51a0518541b3415041a6b9b3a9b7a8b1a571a491a380a387a154a143a1ba81ba51a031
private theorem box27789_9_gram17_checked : box27789_9_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27789_9_gram17_run (by decide +kernel)

def box27789_9_gram13 : Tree 12 := .split 1 0x91a3 1 10 (148713630934849) box27789_9_gram14 box27789_9_gram17
private theorem box27789_9_gram13_checked : box27789_9_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27789_9_gram13_run box27789_9_gram13_left_eq box27789_9_gram13_right_eq box27789_9_gram14_checked box27789_9_gram17_checked

def box27789_9_gram11 : Tree 12 := .split 2 0xb1a591a5 3 10 (-52344338010383) box27789_9_gram12 box27789_9_gram13
private theorem box27789_9_gram11_checked : box27789_9_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27789_9_gram11_run box27789_9_gram11_left_eq box27789_9_gram11_right_eq box27789_9_gram12_checked box27789_9_gram13_checked

private def box27789_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_9_gram10_right.bind (run row27789Orientation.signs 2 0xa1b5ba81))).map Grid.toRows)
private def box27789_9_gram18_run0 : Option (Grid 12) := box27789_9_gram18_run0Rows.map Grid.ofRows
private theorem box27789_9_gram18_run0_eq : (box27789_9_gram10_right.bind (run row27789Orientation.signs 2 0xa1b5ba81)) = box27789_9_gram18_run0 := by decide +kernel

private theorem box27789_9_gram18_run : box27789_9_gram10_right.bind (run row27789Orientation.signs 2 0xa1b5ba81) = box27789_9_gram18_run0 :=
  box27789_9_gram18_run0_eq

def box27789_9_gram18 : Tree 12 := .close 2 0xa1b5ba81
private theorem box27789_9_gram18_checked : box27789_9_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27789_9_gram18_run (by decide +kernel)

def box27789_9_gram10 : Tree 12 := .split 1 0xba81 1 10 (167951523250564) box27789_9_gram11 box27789_9_gram18
private theorem box27789_9_gram10_checked : box27789_9_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_9_gram10_run box27789_9_gram10_left_eq box27789_9_gram10_right_eq box27789_9_gram11_checked box27789_9_gram18_checked

def box27789_9_gram0 : Tree 12 := .split 9 0xb29692b6a69361b8a395a175b184a093a653 1 10 (129475738619135) box27789_9_gram1 box27789_9_gram10
private theorem box27789_9_gram0_checked : box27789_9_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_9_start = true :=
  Tree.checkToFrom_split_eq box27789_9_gram0_run box27789_9_gram0_left_eq box27789_9_gram0_right_eq box27789_9_gram1_checked box27789_9_gram10_checked

def box27789_9 : CoherenceTree 12 := .box box27789_9_gram0

theorem box27789_9_checked : box27789_9.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27789_9_gram0)
    box27789_9_start_eq box27789_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
