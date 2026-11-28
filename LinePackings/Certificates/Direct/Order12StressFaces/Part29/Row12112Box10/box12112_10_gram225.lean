module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram224_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_10_gram225_run0 : Option (Grid 12) := box12112_10_gram225_run0Rows.map Grid.ofRows
private theorem box12112_10_gram225_run0_eq : (box12112_10_gram224_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_10_gram225_run0 := by decide +kernel

private theorem box12112_10_gram225_run : box12112_10_gram224_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_10_gram225_run0 :=
  box12112_10_gram225_run0_eq

private def box12112_10_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram225_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram225_left : Option (Grid 12) := box12112_10_gram225_leftRows.map Grid.ofRows
private theorem box12112_10_gram225_left_eq : splitChild? row12112Orientation.signs box12112_10_gram225_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram225_left := by decide +kernel

private def box12112_10_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram225_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram225_right : Option (Grid 12) := box12112_10_gram225_rightRows.map Grid.ofRows
private theorem box12112_10_gram225_right_eq : splitChild? row12112Orientation.signs box12112_10_gram225_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram225_right := by decide +kernel

private theorem box12112_10_gram226_run : box12112_10_gram225_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram225_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram225_left

private def box12112_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram225_left 0 0 2 3 (51828701687662) false).map Grid.toRows)
private def box12112_10_gram226_left : Option (Grid 12) := box12112_10_gram226_leftRows.map Grid.ofRows
private theorem box12112_10_gram226_left_eq : splitChild? row12112Orientation.signs box12112_10_gram225_left 0 0 2 3 (51828701687662) false = box12112_10_gram226_left := by decide +kernel

private def box12112_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram225_left 0 0 2 3 (51828701687662) true).map Grid.toRows)
private def box12112_10_gram226_right : Option (Grid 12) := box12112_10_gram226_rightRows.map Grid.ofRows
private theorem box12112_10_gram226_right_eq : splitChild? row12112Orientation.signs box12112_10_gram225_left 0 0 2 3 (51828701687662) true = box12112_10_gram226_right := by decide +kernel

private def box12112_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram226_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_10_gram227_run0 : Option (Grid 12) := box12112_10_gram227_run0Rows.map Grid.ofRows
private theorem box12112_10_gram227_run0_eq : (box12112_10_gram226_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_10_gram227_run0 := by decide +kernel

private theorem box12112_10_gram227_run : box12112_10_gram226_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_10_gram227_run0 :=
  box12112_10_gram227_run0_eq

private def box12112_10_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram227_run0 0 0 3 6 (-58657111847735) false).map Grid.toRows)
private def box12112_10_gram227_left : Option (Grid 12) := box12112_10_gram227_leftRows.map Grid.ofRows
private theorem box12112_10_gram227_left_eq : splitChild? row12112Orientation.signs box12112_10_gram227_run0 0 0 3 6 (-58657111847735) false = box12112_10_gram227_left := by decide +kernel

private def box12112_10_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram227_run0 0 0 3 6 (-58657111847735) true).map Grid.toRows)
private def box12112_10_gram227_right : Option (Grid 12) := box12112_10_gram227_rightRows.map Grid.ofRows
private theorem box12112_10_gram227_right_eq : splitChild? row12112Orientation.signs box12112_10_gram227_run0 0 0 3 6 (-58657111847735) true = box12112_10_gram227_right := by decide +kernel

private def box12112_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram227_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_10_gram228_run0 : Option (Grid 12) := box12112_10_gram228_run0Rows.map Grid.ofRows
private theorem box12112_10_gram228_run0_eq : (box12112_10_gram227_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_10_gram228_run0 := by decide +kernel

private theorem box12112_10_gram228_run : box12112_10_gram227_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_10_gram228_run0 :=
  box12112_10_gram228_run0_eq

private def box12112_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram228_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram228_left : Option (Grid 12) := box12112_10_gram228_leftRows.map Grid.ofRows
private theorem box12112_10_gram228_left_eq : splitChild? row12112Orientation.signs box12112_10_gram228_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram228_left := by decide +kernel

private def box12112_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram228_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram228_right : Option (Grid 12) := box12112_10_gram228_rightRows.map Grid.ofRows
private theorem box12112_10_gram228_right_eq : splitChild? row12112Orientation.signs box12112_10_gram228_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram228_right := by decide +kernel

private theorem box12112_10_gram229_run : box12112_10_gram228_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram228_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram228_left

private def box12112_10_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram228_left 0 0 2 3 (35406127962674) false).map Grid.toRows)
private def box12112_10_gram229_left : Option (Grid 12) := box12112_10_gram229_leftRows.map Grid.ofRows
private theorem box12112_10_gram229_left_eq : splitChild? row12112Orientation.signs box12112_10_gram228_left 0 0 2 3 (35406127962674) false = box12112_10_gram229_left := by decide +kernel

private def box12112_10_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram228_left 0 0 2 3 (35406127962674) true).map Grid.toRows)
private def box12112_10_gram229_right : Option (Grid 12) := box12112_10_gram229_rightRows.map Grid.ofRows
private theorem box12112_10_gram229_right_eq : splitChild? row12112Orientation.signs box12112_10_gram228_left 0 0 2 3 (35406127962674) true = box12112_10_gram229_right := by decide +kernel

private def box12112_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram229_left.bind (run row12112Orientation.signs 18 0x864184314396648384314310403143104031438193829362813292868163863261322130))).map Grid.toRows)
private def box12112_10_gram230_run0 : Option (Grid 12) := box12112_10_gram230_run0Rows.map Grid.ofRows
private theorem box12112_10_gram230_run0_eq : (box12112_10_gram229_left.bind (run row12112Orientation.signs 18 0x864184314396648384314310403143104031438193829362813292868163863261322130)) = box12112_10_gram230_run0 := by decide +kernel

private theorem box12112_10_gram230_run : box12112_10_gram229_left.bind (run row12112Orientation.signs 18 0x864184314396648384314310403143104031438193829362813292868163863261322130) = box12112_10_gram230_run0 :=
  box12112_10_gram230_run0_eq

def box12112_10_gram230 : Tree 12 := .close 18 0x864184314396648384314310403143104031438193829362813292868163863261322130
private theorem box12112_10_gram230_checked : box12112_10_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram230_run (by decide +kernel)

private def box12112_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram229_right.bind (run row12112Orientation.signs 12 0x632161946480403143819182863281326132803260322130))).map Grid.toRows)
private def box12112_10_gram231_run0 : Option (Grid 12) := box12112_10_gram231_run0Rows.map Grid.ofRows
private theorem box12112_10_gram231_run0_eq : (box12112_10_gram229_right.bind (run row12112Orientation.signs 12 0x632161946480403143819182863281326132803260322130)) = box12112_10_gram231_run0 := by decide +kernel

private theorem box12112_10_gram231_run : box12112_10_gram229_right.bind (run row12112Orientation.signs 12 0x632161946480403143819182863281326132803260322130) = box12112_10_gram231_run0 :=
  box12112_10_gram231_run0_eq

def box12112_10_gram231 : Tree 12 := .close 12 0x632161946480403143819182863281326132803260322130
private theorem box12112_10_gram231_checked : box12112_10_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram231_run (by decide +kernel)

def box12112_10_gram229 : Tree 12 := .split 0 0x0 2 3 (35406127962674) box12112_10_gram230 box12112_10_gram231
private theorem box12112_10_gram229_checked : box12112_10_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram229_run box12112_10_gram229_left_eq box12112_10_gram229_right_eq box12112_10_gram230_checked box12112_10_gram231_checked

private def box12112_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram228_right.bind (run row12112Orientation.signs 2 0x42858632))).map Grid.toRows)
private def box12112_10_gram232_run0 : Option (Grid 12) := box12112_10_gram232_run0Rows.map Grid.ofRows
private theorem box12112_10_gram232_run0_eq : (box12112_10_gram228_right.bind (run row12112Orientation.signs 2 0x42858632)) = box12112_10_gram232_run0 := by decide +kernel

private theorem box12112_10_gram232_run : box12112_10_gram228_right.bind (run row12112Orientation.signs 2 0x42858632) = box12112_10_gram232_run0 :=
  box12112_10_gram232_run0_eq

private def box12112_10_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram232_run0 0 0 2 3 (35406127962674) false).map Grid.toRows)
private def box12112_10_gram232_left : Option (Grid 12) := box12112_10_gram232_leftRows.map Grid.ofRows
private theorem box12112_10_gram232_left_eq : splitChild? row12112Orientation.signs box12112_10_gram232_run0 0 0 2 3 (35406127962674) false = box12112_10_gram232_left := by decide +kernel

private def box12112_10_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram232_run0 0 0 2 3 (35406127962674) true).map Grid.toRows)
private def box12112_10_gram232_right : Option (Grid 12) := box12112_10_gram232_rightRows.map Grid.ofRows
private theorem box12112_10_gram232_right_eq : splitChild? row12112Orientation.signs box12112_10_gram232_run0 0 0 2 3 (35406127962674) true = box12112_10_gram232_right := by decide +kernel

private def box12112_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram232_left.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_10_gram233_run0 : Option (Grid 12) := box12112_10_gram233_run0Rows.map Grid.ofRows
private theorem box12112_10_gram233_run0_eq : (box12112_10_gram232_left.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_10_gram233_run0 := by decide +kernel

private theorem box12112_10_gram233_run : box12112_10_gram232_left.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_10_gram233_run0 :=
  box12112_10_gram233_run0_eq

def box12112_10_gram233 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_10_gram233_checked : box12112_10_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram233_run (by decide +kernel)

private def box12112_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram232_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130))).map Grid.toRows)
private def box12112_10_gram234_run0 : Option (Grid 12) := box12112_10_gram234_run0Rows.map Grid.ofRows
private theorem box12112_10_gram234_run0_eq : (box12112_10_gram232_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130)) = box12112_10_gram234_run0 := by decide +kernel

private theorem box12112_10_gram234_run : box12112_10_gram232_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130) = box12112_10_gram234_run0 :=
  box12112_10_gram234_run0_eq

def box12112_10_gram234 : Tree 12 := .close 10 0x8431432184604310421040314381813260322130
private theorem box12112_10_gram234_checked : box12112_10_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram234_run (by decide +kernel)

def box12112_10_gram232 : Tree 12 := .split 2 0x42858632 2 3 (35406127962674) box12112_10_gram233 box12112_10_gram234
private theorem box12112_10_gram232_checked : box12112_10_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram228_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram232_run box12112_10_gram232_left_eq box12112_10_gram232_right_eq box12112_10_gram233_checked box12112_10_gram234_checked

def box12112_10_gram228 : Tree 12 := .split 2 0x61306032 2 8 (-89047139133546) box12112_10_gram229 box12112_10_gram232
private theorem box12112_10_gram228_checked : box12112_10_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram228_run box12112_10_gram228_left_eq box12112_10_gram228_right_eq box12112_10_gram229_checked box12112_10_gram232_checked

private def box12112_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram227_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_10_gram235_run0 : Option (Grid 12) := box12112_10_gram235_run0Rows.map Grid.ofRows
private theorem box12112_10_gram235_run0_eq : (box12112_10_gram227_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_10_gram235_run0 := by decide +kernel

private theorem box12112_10_gram235_run : box12112_10_gram227_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_10_gram235_run0 :=
  box12112_10_gram235_run0_eq

private def box12112_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram235_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram235_left : Option (Grid 12) := box12112_10_gram235_leftRows.map Grid.ofRows
private theorem box12112_10_gram235_left_eq : splitChild? row12112Orientation.signs box12112_10_gram235_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram235_left := by decide +kernel

private def box12112_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram235_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram235_right : Option (Grid 12) := box12112_10_gram235_rightRows.map Grid.ofRows
private theorem box12112_10_gram235_right_eq : splitChild? row12112Orientation.signs box12112_10_gram235_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram235_right := by decide +kernel

private def box12112_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram235_left.bind (run row12112Orientation.signs 3 0x928393629286))).map Grid.toRows)
private def box12112_10_gram236_run0 : Option (Grid 12) := box12112_10_gram236_run0Rows.map Grid.ofRows
private theorem box12112_10_gram236_run0_eq : (box12112_10_gram235_left.bind (run row12112Orientation.signs 3 0x928393629286)) = box12112_10_gram236_run0 := by decide +kernel

private theorem box12112_10_gram236_run : box12112_10_gram235_left.bind (run row12112Orientation.signs 3 0x928393629286) = box12112_10_gram236_run0 :=
  box12112_10_gram236_run0_eq

private def box12112_10_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram236_run0 0 0 2 3 (35406127962674) false).map Grid.toRows)
private def box12112_10_gram236_left : Option (Grid 12) := box12112_10_gram236_leftRows.map Grid.ofRows
private theorem box12112_10_gram236_left_eq : splitChild? row12112Orientation.signs box12112_10_gram236_run0 0 0 2 3 (35406127962674) false = box12112_10_gram236_left := by decide +kernel

private def box12112_10_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram236_run0 0 0 2 3 (35406127962674) true).map Grid.toRows)
private def box12112_10_gram236_right : Option (Grid 12) := box12112_10_gram236_rightRows.map Grid.ofRows
private theorem box12112_10_gram236_right_eq : splitChild? row12112Orientation.signs box12112_10_gram236_run0 0 0 2 3 (35406127962674) true = box12112_10_gram236_right := by decide +kernel

private def box12112_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram236_left.bind (run row12112Orientation.signs 15 0xb273b263b36263b7b3877683b873b273b863b37263b7b276768372838632))).map Grid.toRows)
private def box12112_10_gram237_run0 : Option (Grid 12) := box12112_10_gram237_run0Rows.map Grid.ofRows
private theorem box12112_10_gram237_run0_eq : (box12112_10_gram236_left.bind (run row12112Orientation.signs 15 0xb273b263b36263b7b3877683b873b273b863b37263b7b276768372838632)) = box12112_10_gram237_run0 := by decide +kernel

private theorem box12112_10_gram237_run : box12112_10_gram236_left.bind (run row12112Orientation.signs 15 0xb273b263b36263b7b3877683b873b273b863b37263b7b276768372838632) = box12112_10_gram237_run0 :=
  box12112_10_gram237_run0_eq

def box12112_10_gram237 : Tree 12 := .close 15 0xb273b263b36263b7b3877683b873b273b863b37263b7b276768372838632
private theorem box12112_10_gram237_checked : box12112_10_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram237_run (by decide +kernel)

private def box12112_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram236_right.bind (run row12112Orientation.signs 14 0x86418431432143104296619464804031438191828132613260322130))).map Grid.toRows)
private def box12112_10_gram238_run0 : Option (Grid 12) := box12112_10_gram238_run0Rows.map Grid.ofRows
private theorem box12112_10_gram238_run0_eq : (box12112_10_gram236_right.bind (run row12112Orientation.signs 14 0x86418431432143104296619464804031438191828132613260322130)) = box12112_10_gram238_run0 := by decide +kernel

private theorem box12112_10_gram238_run : box12112_10_gram236_right.bind (run row12112Orientation.signs 14 0x86418431432143104296619464804031438191828132613260322130) = box12112_10_gram238_run0 :=
  box12112_10_gram238_run0_eq

def box12112_10_gram238 : Tree 12 := .close 14 0x86418431432143104296619464804031438191828132613260322130
private theorem box12112_10_gram238_checked : box12112_10_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram238_run (by decide +kernel)

def box12112_10_gram236 : Tree 12 := .split 3 0x928393629286 2 3 (35406127962674) box12112_10_gram237 box12112_10_gram238
private theorem box12112_10_gram236_checked : box12112_10_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram235_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram236_run box12112_10_gram236_left_eq box12112_10_gram236_right_eq box12112_10_gram237_checked box12112_10_gram238_checked

private def box12112_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram235_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_10_gram239_run0 : Option (Grid 12) := box12112_10_gram239_run0Rows.map Grid.ofRows
private theorem box12112_10_gram239_run0_eq : (box12112_10_gram235_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_10_gram239_run0 := by decide +kernel

private theorem box12112_10_gram239_run : box12112_10_gram235_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_10_gram239_run0 :=
  box12112_10_gram239_run0_eq

def box12112_10_gram239 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_10_gram239_checked : box12112_10_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram239_run (by decide +kernel)

def box12112_10_gram235 : Tree 12 := .split 4 0x8632865265326130 2 8 (-89047139133546) box12112_10_gram236 box12112_10_gram239
private theorem box12112_10_gram235_checked : box12112_10_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram235_run box12112_10_gram235_left_eq box12112_10_gram235_right_eq box12112_10_gram236_checked box12112_10_gram239_checked

def box12112_10_gram227 : Tree 12 := .split 3 0x865265326032 3 6 (-58657111847735) box12112_10_gram228 box12112_10_gram235
private theorem box12112_10_gram227_checked : box12112_10_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram227_run box12112_10_gram227_left_eq box12112_10_gram227_right_eq box12112_10_gram228_checked box12112_10_gram235_checked

private theorem box12112_10_gram240_run : box12112_10_gram226_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram226_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram226_right

private def box12112_10_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram226_right 0 0 3 6 (-58657111847735) false).map Grid.toRows)
private def box12112_10_gram240_left : Option (Grid 12) := box12112_10_gram240_leftRows.map Grid.ofRows
private theorem box12112_10_gram240_left_eq : splitChild? row12112Orientation.signs box12112_10_gram226_right 0 0 3 6 (-58657111847735) false = box12112_10_gram240_left := by decide +kernel

private def box12112_10_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram226_right 0 0 3 6 (-58657111847735) true).map Grid.toRows)
private def box12112_10_gram240_right : Option (Grid 12) := box12112_10_gram240_rightRows.map Grid.ofRows
private theorem box12112_10_gram240_right_eq : splitChild? row12112Orientation.signs box12112_10_gram226_right 0 0 3 6 (-58657111847735) true = box12112_10_gram240_right := by decide +kernel

private def box12112_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram240_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_10_gram241_run0 : Option (Grid 12) := box12112_10_gram241_run0Rows.map Grid.ofRows
private theorem box12112_10_gram241_run0_eq : (box12112_10_gram240_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_10_gram241_run0 := by decide +kernel

private theorem box12112_10_gram241_run : box12112_10_gram240_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_10_gram241_run0 :=
  box12112_10_gram241_run0_eq

private def box12112_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram241_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram241_left : Option (Grid 12) := box12112_10_gram241_leftRows.map Grid.ofRows
private theorem box12112_10_gram241_left_eq : splitChild? row12112Orientation.signs box12112_10_gram241_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram241_left := by decide +kernel

private def box12112_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram241_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram241_right : Option (Grid 12) := box12112_10_gram241_rightRows.map Grid.ofRows
private theorem box12112_10_gram241_right_eq : splitChild? row12112Orientation.signs box12112_10_gram241_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram241_right := by decide +kernel

private def box12112_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram241_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_10_gram242_run0 : Option (Grid 12) := box12112_10_gram242_run0Rows.map Grid.ofRows
private theorem box12112_10_gram242_run0_eq : (box12112_10_gram241_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_10_gram242_run0 := by decide +kernel

private theorem box12112_10_gram242_run : box12112_10_gram241_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_10_gram242_run0 :=
  box12112_10_gram242_run0_eq

private def box12112_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram242_run0 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram242_left : Option (Grid 12) := box12112_10_gram242_leftRows.map Grid.ofRows
private theorem box12112_10_gram242_left_eq : splitChild? row12112Orientation.signs box12112_10_gram242_run0 0 0 2 3 (68251275412650) false = box12112_10_gram242_left := by decide +kernel

private def box12112_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram242_run0 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram242_right : Option (Grid 12) := box12112_10_gram242_rightRows.map Grid.ofRows
private theorem box12112_10_gram242_right_eq : splitChild? row12112Orientation.signs box12112_10_gram242_run0 0 0 2 3 (68251275412650) true = box12112_10_gram242_right := by decide +kernel

private def box12112_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram242_left.bind (run row12112Orientation.signs 14 0x82968652659882969285956395629362653292717283538286322130))).map Grid.toRows)
private def box12112_10_gram243_run0 : Option (Grid 12) := box12112_10_gram243_run0Rows.map Grid.ofRows
private theorem box12112_10_gram243_run0_eq : (box12112_10_gram242_left.bind (run row12112Orientation.signs 14 0x82968652659882969285956395629362653292717283538286322130)) = box12112_10_gram243_run0 := by decide +kernel

private theorem box12112_10_gram243_run : box12112_10_gram242_left.bind (run row12112Orientation.signs 14 0x82968652659882969285956395629362653292717283538286322130) = box12112_10_gram243_run0 :=
  box12112_10_gram243_run0_eq

def box12112_10_gram243 : Tree 12 := .close 14 0x82968652659882969285956395629362653292717283538286322130
private theorem box12112_10_gram243_checked : box12112_10_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram242_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram243_run (by decide +kernel)

private def box12112_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram242_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_10_gram244_run0 : Option (Grid 12) := box12112_10_gram244_run0Rows.map Grid.ofRows
private theorem box12112_10_gram244_run0_eq : (box12112_10_gram242_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_10_gram244_run0 := by decide +kernel

private theorem box12112_10_gram244_run : box12112_10_gram242_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_10_gram244_run0 :=
  box12112_10_gram244_run0_eq

def box12112_10_gram244 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_10_gram244_checked : box12112_10_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram242_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram244_run (by decide +kernel)

def box12112_10_gram242 : Tree 12 := .split 1 0x7283 2 3 (68251275412650) box12112_10_gram243 box12112_10_gram244
private theorem box12112_10_gram242_checked : box12112_10_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram242_run box12112_10_gram242_left_eq box12112_10_gram242_right_eq box12112_10_gram243_checked box12112_10_gram244_checked

private def box12112_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram241_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_10_gram245_run0 : Option (Grid 12) := box12112_10_gram245_run0Rows.map Grid.ofRows
private theorem box12112_10_gram245_run0_eq : (box12112_10_gram241_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_10_gram245_run0 := by decide +kernel

private theorem box12112_10_gram245_run : box12112_10_gram241_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_10_gram245_run0 :=
  box12112_10_gram245_run0_eq

private def box12112_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram245_run0 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram245_left : Option (Grid 12) := box12112_10_gram245_leftRows.map Grid.ofRows
private theorem box12112_10_gram245_left_eq : splitChild? row12112Orientation.signs box12112_10_gram245_run0 0 0 2 3 (68251275412650) false = box12112_10_gram245_left := by decide +kernel

private def box12112_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram245_run0 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram245_right : Option (Grid 12) := box12112_10_gram245_rightRows.map Grid.ofRows
private theorem box12112_10_gram245_right_eq : splitChild? row12112Orientation.signs box12112_10_gram245_run0 0 0 2 3 (68251275412650) true = box12112_10_gram245_right := by decide +kernel

private def box12112_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram245_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_10_gram246_run0 : Option (Grid 12) := box12112_10_gram246_run0Rows.map Grid.ofRows
private theorem box12112_10_gram246_run0_eq : (box12112_10_gram245_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130)) = box12112_10_gram246_run0 := by decide +kernel

private theorem box12112_10_gram246_run : box12112_10_gram245_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130) = box12112_10_gram246_run0 :=
  box12112_10_gram246_run0_eq

def box12112_10_gram246 : Tree 12 := .close 14 0x86428432428184314321431042104031863243818652653281322130
private theorem box12112_10_gram246_checked : box12112_10_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram246_run (by decide +kernel)

private def box12112_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram245_right.bind (run row12112Orientation.signs 10 0x9562927172837183538291828632653281322130))).map Grid.toRows)
private def box12112_10_gram247_run0 : Option (Grid 12) := box12112_10_gram247_run0Rows.map Grid.ofRows
private theorem box12112_10_gram247_run0_eq : (box12112_10_gram245_right.bind (run row12112Orientation.signs 10 0x9562927172837183538291828632653281322130)) = box12112_10_gram247_run0 := by decide +kernel

private theorem box12112_10_gram247_run : box12112_10_gram245_right.bind (run row12112Orientation.signs 10 0x9562927172837183538291828632653281322130) = box12112_10_gram247_run0 :=
  box12112_10_gram247_run0_eq

private def box12112_10_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram247_run0 0 0 3 6 (-70678788778389) false).map Grid.toRows)
private def box12112_10_gram247_left : Option (Grid 12) := box12112_10_gram247_leftRows.map Grid.ofRows
private theorem box12112_10_gram247_left_eq : splitChild? row12112Orientation.signs box12112_10_gram247_run0 0 0 3 6 (-70678788778389) false = box12112_10_gram247_left := by decide +kernel

private def box12112_10_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram247_run0 0 0 3 6 (-70678788778389) true).map Grid.toRows)
private def box12112_10_gram247_right : Option (Grid 12) := box12112_10_gram247_rightRows.map Grid.ofRows
private theorem box12112_10_gram247_right_eq : splitChild? row12112Orientation.signs box12112_10_gram247_run0 0 0 3 6 (-70678788778389) true = box12112_10_gram247_right := by decide +kernel

private def box12112_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram247_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_10_gram248_run0 : Option (Grid 12) := box12112_10_gram248_run0Rows.map Grid.ofRows
private theorem box12112_10_gram248_run0_eq : (box12112_10_gram247_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_10_gram248_run0 := by decide +kernel

private theorem box12112_10_gram248_run : box12112_10_gram247_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_10_gram248_run0 :=
  box12112_10_gram248_run0_eq

def box12112_10_gram248 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_10_gram248_checked : box12112_10_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram248_run (by decide +kernel)

private def box12112_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram247_right.bind (run row12112Orientation.signs 22 0x9276768372838692865265988296928692859563538293628632659882969286867395639263936276326532))).map Grid.toRows)
private def box12112_10_gram249_run0 : Option (Grid 12) := box12112_10_gram249_run0Rows.map Grid.ofRows
private theorem box12112_10_gram249_run0_eq : (box12112_10_gram247_right.bind (run row12112Orientation.signs 22 0x9276768372838692865265988296928692859563538293628632659882969286867395639263936276326532)) = box12112_10_gram249_run0 := by decide +kernel

private theorem box12112_10_gram249_run : box12112_10_gram247_right.bind (run row12112Orientation.signs 22 0x9276768372838692865265988296928692859563538293628632659882969286867395639263936276326532) = box12112_10_gram249_run0 :=
  box12112_10_gram249_run0_eq

def box12112_10_gram249 : Tree 12 := .close 22 0x9276768372838692865265988296928692859563538293628632659882969286867395639263936276326532
private theorem box12112_10_gram249_checked : box12112_10_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram249_run (by decide +kernel)

def box12112_10_gram247 : Tree 12 := .split 10 0x9562927172837183538291828632653281322130 3 6 (-70678788778389) box12112_10_gram248 box12112_10_gram249
private theorem box12112_10_gram247_checked : box12112_10_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram247_run box12112_10_gram247_left_eq box12112_10_gram247_right_eq box12112_10_gram248_checked box12112_10_gram249_checked

def box12112_10_gram245 : Tree 12 := .split 1 0x4285 2 3 (68251275412650) box12112_10_gram246 box12112_10_gram247
private theorem box12112_10_gram245_checked : box12112_10_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram241_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram245_run box12112_10_gram245_left_eq box12112_10_gram245_right_eq box12112_10_gram246_checked box12112_10_gram247_checked

def box12112_10_gram241 : Tree 12 := .split 1 0x7263 2 8 (-89047139133546) box12112_10_gram242 box12112_10_gram245
private theorem box12112_10_gram241_checked : box12112_10_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram240_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram241_run box12112_10_gram241_left_eq box12112_10_gram241_right_eq box12112_10_gram242_checked box12112_10_gram245_checked

private def box12112_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram240_right.bind (run row12112Orientation.signs 4 0x6130506365326032))).map Grid.toRows)
private def box12112_10_gram250_run0 : Option (Grid 12) := box12112_10_gram250_run0Rows.map Grid.ofRows
private theorem box12112_10_gram250_run0_eq : (box12112_10_gram240_right.bind (run row12112Orientation.signs 4 0x6130506365326032)) = box12112_10_gram250_run0 := by decide +kernel

private theorem box12112_10_gram250_run : box12112_10_gram240_right.bind (run row12112Orientation.signs 4 0x6130506365326032) = box12112_10_gram250_run0 :=
  box12112_10_gram250_run0_eq

private def box12112_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram250_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram250_left : Option (Grid 12) := box12112_10_gram250_leftRows.map Grid.ofRows
private theorem box12112_10_gram250_left_eq : splitChild? row12112Orientation.signs box12112_10_gram250_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram250_left := by decide +kernel

private def box12112_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram250_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram250_right : Option (Grid 12) := box12112_10_gram250_rightRows.map Grid.ofRows
private theorem box12112_10_gram250_right_eq : splitChild? row12112Orientation.signs box12112_10_gram250_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram250_right := by decide +kernel

private def box12112_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram250_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_10_gram251_run0 : Option (Grid 12) := box12112_10_gram251_run0Rows.map Grid.ofRows
private theorem box12112_10_gram251_run0_eq : (box12112_10_gram250_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_10_gram251_run0 := by decide +kernel

private theorem box12112_10_gram251_run : box12112_10_gram250_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_10_gram251_run0 :=
  box12112_10_gram251_run0_eq

private def box12112_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram251_run0 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram251_left : Option (Grid 12) := box12112_10_gram251_leftRows.map Grid.ofRows
private theorem box12112_10_gram251_left_eq : splitChild? row12112Orientation.signs box12112_10_gram251_run0 0 0 2 3 (68251275412650) false = box12112_10_gram251_left := by decide +kernel

private def box12112_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram251_run0 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram251_right : Option (Grid 12) := box12112_10_gram251_rightRows.map Grid.ofRows
private theorem box12112_10_gram251_right_eq : splitChild? row12112Orientation.signs box12112_10_gram251_run0 0 0 2 3 (68251275412650) true = box12112_10_gram251_right := by decide +kernel

private def box12112_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram251_left.bind (run row12112Orientation.signs 7 0x9271728386526532813251322130))).map Grid.toRows)
private def box12112_10_gram252_run0 : Option (Grid 12) := box12112_10_gram252_run0Rows.map Grid.ofRows
private theorem box12112_10_gram252_run0_eq : (box12112_10_gram251_left.bind (run row12112Orientation.signs 7 0x9271728386526532813251322130)) = box12112_10_gram252_run0 := by decide +kernel

private theorem box12112_10_gram252_run : box12112_10_gram251_left.bind (run row12112Orientation.signs 7 0x9271728386526532813251322130) = box12112_10_gram252_run0 :=
  box12112_10_gram252_run0_eq

private def box12112_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram252_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram252_left : Option (Grid 12) := box12112_10_gram252_leftRows.map Grid.ofRows
private theorem box12112_10_gram252_left_eq : splitChild? row12112Orientation.signs box12112_10_gram252_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram252_left := by decide +kernel

private def box12112_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram252_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram252_right : Option (Grid 12) := box12112_10_gram252_rightRows.map Grid.ofRows
private theorem box12112_10_gram252_right_eq : splitChild? row12112Orientation.signs box12112_10_gram252_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram252_right := by decide +kernel

private def box12112_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram252_left.bind (run row12112Orientation.signs 3 0xb16593626532))).map Grid.toRows)
private def box12112_10_gram253_run0 : Option (Grid 12) := box12112_10_gram253_run0Rows.map Grid.ofRows
private theorem box12112_10_gram253_run0_eq : (box12112_10_gram252_left.bind (run row12112Orientation.signs 3 0xb16593626532)) = box12112_10_gram253_run0 := by decide +kernel

private theorem box12112_10_gram253_run : box12112_10_gram252_left.bind (run row12112Orientation.signs 3 0xb16593626532) = box12112_10_gram253_run0 :=
  box12112_10_gram253_run0_eq

private def box12112_10_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram253_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram253_left : Option (Grid 12) := box12112_10_gram253_leftRows.map Grid.ofRows
private theorem box12112_10_gram253_left_eq : splitChild? row12112Orientation.signs box12112_10_gram253_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram253_left := by decide +kernel

private def box12112_10_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram253_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram253_right : Option (Grid 12) := box12112_10_gram253_rightRows.map Grid.ofRows
private theorem box12112_10_gram253_right_eq : splitChild? row12112Orientation.signs box12112_10_gram253_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram253_right := by decide +kernel

private def box12112_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram253_left.bind (run row12112Orientation.signs 11 0x72969286927692857683728395639582658253828632))).map Grid.toRows)
private def box12112_10_gram254_run0 : Option (Grid 12) := box12112_10_gram254_run0Rows.map Grid.ofRows
private theorem box12112_10_gram254_run0_eq : (box12112_10_gram253_left.bind (run row12112Orientation.signs 11 0x72969286927692857683728395639582658253828632)) = box12112_10_gram254_run0 := by decide +kernel

private theorem box12112_10_gram254_run : box12112_10_gram253_left.bind (run row12112Orientation.signs 11 0x72969286927692857683728395639582658253828632) = box12112_10_gram254_run0 :=
  box12112_10_gram254_run0_eq

def box12112_10_gram254 : Tree 12 := .close 11 0x72969286927692857683728395639582658253828632
private theorem box12112_10_gram254_checked : box12112_10_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram254_run (by decide +kernel)

private def box12112_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram253_right.bind (run row12112Orientation.signs 28 0x21b77296b1a59285a19476b3b5639563b2639182b372936295869286b276a9859285768372839563b2639582658253825182863281327132))).map Grid.toRows)
private def box12112_10_gram255_run0 : Option (Grid 12) := box12112_10_gram255_run0Rows.map Grid.ofRows
private theorem box12112_10_gram255_run0_eq : (box12112_10_gram253_right.bind (run row12112Orientation.signs 28 0x21b77296b1a59285a19476b3b5639563b2639182b372936295869286b276a9859285768372839563b2639582658253825182863281327132)) = box12112_10_gram255_run0 := by decide +kernel

private theorem box12112_10_gram255_run : box12112_10_gram253_right.bind (run row12112Orientation.signs 28 0x21b77296b1a59285a19476b3b5639563b2639182b372936295869286b276a9859285768372839563b2639582658253825182863281327132) = box12112_10_gram255_run0 :=
  box12112_10_gram255_run0_eq

def box12112_10_gram255 : Tree 12 := .close 28 0x21b77296b1a59285a19476b3b5639563b2639182b372936295869286b276a9859285768372839563b2639582658253825182863281327132
private theorem box12112_10_gram255_checked : box12112_10_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram255_run (by decide +kernel)

def box12112_10_gram253 : Tree 12 := .split 3 0xb16593626532 2 8 (-100724403282856) box12112_10_gram254 box12112_10_gram255
private theorem box12112_10_gram253_checked : box12112_10_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram253_run box12112_10_gram253_left_eq box12112_10_gram253_right_eq box12112_10_gram254_checked box12112_10_gram255_checked

private def box12112_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram252_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_10_gram256_run0 : Option (Grid 12) := box12112_10_gram256_run0Rows.map Grid.ofRows
private theorem box12112_10_gram256_run0_eq : (box12112_10_gram252_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b276b16576838632)) = box12112_10_gram256_run0 := by decide +kernel

private theorem box12112_10_gram256_run : box12112_10_gram252_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b276b16576838632) = box12112_10_gram256_run0 :=
  box12112_10_gram256_run0_eq

private def box12112_10_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram256_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram256_left : Option (Grid 12) := box12112_10_gram256_leftRows.map Grid.ofRows
private theorem box12112_10_gram256_left_eq : splitChild? row12112Orientation.signs box12112_10_gram256_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram256_left := by decide +kernel

private def box12112_10_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram256_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram256_right : Option (Grid 12) := box12112_10_gram256_rightRows.map Grid.ofRows
private theorem box12112_10_gram256_right_eq : splitChild? row12112Orientation.signs box12112_10_gram256_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram256_right := by decide +kernel

private def box12112_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram256_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2639182b3729286728371836582538251828632))).map Grid.toRows)
private def box12112_10_gram257_run0 : Option (Grid 12) := box12112_10_gram257_run0Rows.map Grid.ofRows
private theorem box12112_10_gram257_run0_eq : (box12112_10_gram256_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2639182b3729286728371836582538251828632)) = box12112_10_gram257_run0 := by decide +kernel

private theorem box12112_10_gram257_run : box12112_10_gram256_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2639182b3729286728371836582538251828632) = box12112_10_gram257_run0 :=
  box12112_10_gram257_run0_eq

def box12112_10_gram257 : Tree 12 := .close 14 0x21b7b1a5a194b563b2639182b3729286728371836582538251828632
private theorem box12112_10_gram257_checked : box12112_10_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram257_run (by decide +kernel)

private def box12112_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram256_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563a1829182b132a251b3879286a8b5a194b873b863b563b2636582538291825182b372863281327281))).map Grid.toRows)
private def box12112_10_gram258_run0 : Option (Grid 12) := box12112_10_gram258_run0Rows.map Grid.ofRows
private theorem box12112_10_gram258_run0_eq : (box12112_10_gram256_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563a1829182b132a251b3879286a8b5a194b873b863b563b2636582538291825182b372863281327281)) = box12112_10_gram258_run0 := by decide +kernel

private theorem box12112_10_gram258_run : box12112_10_gram256_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563a1829182b132a251b3879286a8b5a194b873b863b563b2636582538291825182b372863281327281) = box12112_10_gram258_run0 :=
  box12112_10_gram258_run0_eq

def box12112_10_gram258 : Tree 12 := .close 23 0xb1a5a194b563a1829182b132a251b3879286a8b5a194b873b863b563b2636582538291825182b372863281327281
private theorem box12112_10_gram258_checked : box12112_10_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram258_run (by decide +kernel)

def box12112_10_gram256 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b276b16576838632 2 8 (-100724403282856) box12112_10_gram257 box12112_10_gram258
private theorem box12112_10_gram256_checked : box12112_10_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram252_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram256_run box12112_10_gram256_left_eq box12112_10_gram256_right_eq box12112_10_gram257_checked box12112_10_gram258_checked

def box12112_10_gram252 : Tree 12 := .split 7 0x9271728386526532813251322130 3 6 (-46635434917082) box12112_10_gram253 box12112_10_gram256
private theorem box12112_10_gram252_checked : box12112_10_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram252_run box12112_10_gram252_left_eq box12112_10_gram252_right_eq box12112_10_gram253_checked box12112_10_gram256_checked

private def box12112_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram251_right.bind (run row12112Orientation.signs 6 0x958292717132728372632130))).map Grid.toRows)
private def box12112_10_gram259_run0 : Option (Grid 12) := box12112_10_gram259_run0Rows.map Grid.ofRows
private theorem box12112_10_gram259_run0_eq : (box12112_10_gram251_right.bind (run row12112Orientation.signs 6 0x958292717132728372632130)) = box12112_10_gram259_run0 := by decide +kernel

private theorem box12112_10_gram259_run : box12112_10_gram251_right.bind (run row12112Orientation.signs 6 0x958292717132728372632130) = box12112_10_gram259_run0 :=
  box12112_10_gram259_run0_eq

private def box12112_10_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram259_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram259_left : Option (Grid 12) := box12112_10_gram259_leftRows.map Grid.ofRows
private theorem box12112_10_gram259_left_eq : splitChild? row12112Orientation.signs box12112_10_gram259_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram259_left := by decide +kernel

private def box12112_10_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram259_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram259_right : Option (Grid 12) := box12112_10_gram259_rightRows.map Grid.ofRows
private theorem box12112_10_gram259_right_eq : splitChild? row12112Orientation.signs box12112_10_gram259_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram259_right := by decide +kernel

private def box12112_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram259_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_10_gram260_run0 : Option (Grid 12) := box12112_10_gram260_run0Rows.map Grid.ofRows
private theorem box12112_10_gram260_run0_eq : (box12112_10_gram259_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_10_gram260_run0 := by decide +kernel

private theorem box12112_10_gram260_run : box12112_10_gram259_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_10_gram260_run0 :=
  box12112_10_gram260_run0_eq

def box12112_10_gram260 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_10_gram260_checked : box12112_10_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram260_run (by decide +kernel)

private def box12112_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram259_right.bind (run row12112Orientation.signs 2 0x86737632))).map Grid.toRows)
private def box12112_10_gram261_run0 : Option (Grid 12) := box12112_10_gram261_run0Rows.map Grid.ofRows
private theorem box12112_10_gram261_run0_eq : (box12112_10_gram259_right.bind (run row12112Orientation.signs 2 0x86737632)) = box12112_10_gram261_run0 := by decide +kernel

private theorem box12112_10_gram261_run : box12112_10_gram259_right.bind (run row12112Orientation.signs 2 0x86737632) = box12112_10_gram261_run0 :=
  box12112_10_gram261_run0_eq

private def box12112_10_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram261_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram261_left : Option (Grid 12) := box12112_10_gram261_leftRows.map Grid.ofRows
private theorem box12112_10_gram261_left_eq : splitChild? row12112Orientation.signs box12112_10_gram261_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram261_left := by decide +kernel

private def box12112_10_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram261_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram261_right : Option (Grid 12) := box12112_10_gram261_rightRows.map Grid.ofRows
private theorem box12112_10_gram261_right_eq : splitChild? row12112Orientation.signs box12112_10_gram261_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram261_right := by decide +kernel

private def box12112_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram261_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_10_gram262_run0 : Option (Grid 12) := box12112_10_gram262_run0Rows.map Grid.ofRows
private theorem box12112_10_gram262_run0_eq : (box12112_10_gram261_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_10_gram262_run0 := by decide +kernel

private theorem box12112_10_gram262_run : box12112_10_gram261_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_10_gram262_run0 :=
  box12112_10_gram262_run0_eq

def box12112_10_gram262 : Tree 12 := .close 3 0x829692868632
private theorem box12112_10_gram262_checked : box12112_10_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram262_run (by decide +kernel)

private def box12112_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram261_right.bind (run row12112Orientation.signs 10 0x6321619881638692927161989286918286328132))).map Grid.toRows)
private def box12112_10_gram263_run0 : Option (Grid 12) := box12112_10_gram263_run0Rows.map Grid.ofRows
private theorem box12112_10_gram263_run0_eq : (box12112_10_gram261_right.bind (run row12112Orientation.signs 10 0x6321619881638692927161989286918286328132)) = box12112_10_gram263_run0 := by decide +kernel

private theorem box12112_10_gram263_run : box12112_10_gram261_right.bind (run row12112Orientation.signs 10 0x6321619881638692927161989286918286328132) = box12112_10_gram263_run0 :=
  box12112_10_gram263_run0_eq

def box12112_10_gram263 : Tree 12 := .close 10 0x6321619881638692927161989286918286328132
private theorem box12112_10_gram263_checked : box12112_10_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram263_run (by decide +kernel)

def box12112_10_gram261 : Tree 12 := .split 2 0x86737632 2 8 (-100724403282856) box12112_10_gram262 box12112_10_gram263
private theorem box12112_10_gram261_checked : box12112_10_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram261_run box12112_10_gram261_left_eq box12112_10_gram261_right_eq box12112_10_gram262_checked box12112_10_gram263_checked

def box12112_10_gram259 : Tree 12 := .split 6 0x958292717132728372632130 3 6 (-46635434917082) box12112_10_gram260 box12112_10_gram261
private theorem box12112_10_gram259_checked : box12112_10_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram251_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram259_run box12112_10_gram259_left_eq box12112_10_gram259_right_eq box12112_10_gram260_checked box12112_10_gram261_checked

def box12112_10_gram251 : Tree 12 := .split 1 0x5120 2 3 (68251275412650) box12112_10_gram252 box12112_10_gram259
private theorem box12112_10_gram251_checked : box12112_10_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram251_run box12112_10_gram251_left_eq box12112_10_gram251_right_eq box12112_10_gram252_checked box12112_10_gram259_checked

private def box12112_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram250_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_10_gram264_run0 : Option (Grid 12) := box12112_10_gram264_run0Rows.map Grid.ofRows
private theorem box12112_10_gram264_run0_eq : (box12112_10_gram250_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_10_gram264_run0 := by decide +kernel

private theorem box12112_10_gram264_run : box12112_10_gram250_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_10_gram264_run0 :=
  box12112_10_gram264_run0_eq

private def box12112_10_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram264_run0 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram264_left : Option (Grid 12) := box12112_10_gram264_leftRows.map Grid.ofRows
private theorem box12112_10_gram264_left_eq : splitChild? row12112Orientation.signs box12112_10_gram264_run0 0 0 2 3 (68251275412650) false = box12112_10_gram264_left := by decide +kernel

private def box12112_10_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram264_run0 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram264_right : Option (Grid 12) := box12112_10_gram264_rightRows.map Grid.ofRows
private theorem box12112_10_gram264_right_eq : splitChild? row12112Orientation.signs box12112_10_gram264_run0 0 0 2 3 (68251275412650) true = box12112_10_gram264_right := by decide +kernel

private def box12112_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram264_left.bind (run row12112Orientation.signs 12 0x864284324281843143214310421040314381863281322130))).map Grid.toRows)
private def box12112_10_gram265_run0 : Option (Grid 12) := box12112_10_gram265_run0Rows.map Grid.ofRows
private theorem box12112_10_gram265_run0_eq : (box12112_10_gram264_left.bind (run row12112Orientation.signs 12 0x864284324281843143214310421040314381863281322130)) = box12112_10_gram265_run0 := by decide +kernel

private theorem box12112_10_gram265_run : box12112_10_gram264_left.bind (run row12112Orientation.signs 12 0x864284324281843143214310421040314381863281322130) = box12112_10_gram265_run0 :=
  box12112_10_gram265_run0_eq

def box12112_10_gram265 : Tree 12 := .close 12 0x864284324281843143214310421040314381863281322130
private theorem box12112_10_gram265_checked : box12112_10_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram264_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram265_run (by decide +kernel)

private def box12112_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram264_right.bind (run row12112Orientation.signs 7 0x9271421072837183918281322130))).map Grid.toRows)
private def box12112_10_gram266_run0 : Option (Grid 12) := box12112_10_gram266_run0Rows.map Grid.ofRows
private theorem box12112_10_gram266_run0_eq : (box12112_10_gram264_right.bind (run row12112Orientation.signs 7 0x9271421072837183918281322130)) = box12112_10_gram266_run0 := by decide +kernel

private theorem box12112_10_gram266_run : box12112_10_gram264_right.bind (run row12112Orientation.signs 7 0x9271421072837183918281322130) = box12112_10_gram266_run0 :=
  box12112_10_gram266_run0_eq

private def box12112_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram266_run0 0 0 3 6 (-46635434917082) false).map Grid.toRows)
private def box12112_10_gram266_left : Option (Grid 12) := box12112_10_gram266_leftRows.map Grid.ofRows
private theorem box12112_10_gram266_left_eq : splitChild? row12112Orientation.signs box12112_10_gram266_run0 0 0 3 6 (-46635434917082) false = box12112_10_gram266_left := by decide +kernel

private def box12112_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram266_run0 0 0 3 6 (-46635434917082) true).map Grid.toRows)
private def box12112_10_gram266_right : Option (Grid 12) := box12112_10_gram266_rightRows.map Grid.ofRows
private theorem box12112_10_gram266_right_eq : splitChild? row12112Orientation.signs box12112_10_gram266_run0 0 0 3 6 (-46635434917082) true = box12112_10_gram266_right := by decide +kernel

private def box12112_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram266_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532))).map Grid.toRows)
private def box12112_10_gram267_run0 : Option (Grid 12) := box12112_10_gram267_run0Rows.map Grid.ofRows
private theorem box12112_10_gram267_run0_eq : (box12112_10_gram266_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532)) = box12112_10_gram267_run0 := by decide +kernel

private theorem box12112_10_gram267_run : box12112_10_gram266_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532) = box12112_10_gram267_run0 :=
  box12112_10_gram267_run0_eq

private def box12112_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram267_run0 0 0 2 8 (-77369874984236) false).map Grid.toRows)
private def box12112_10_gram267_left : Option (Grid 12) := box12112_10_gram267_leftRows.map Grid.ofRows
private theorem box12112_10_gram267_left_eq : splitChild? row12112Orientation.signs box12112_10_gram267_run0 0 0 2 8 (-77369874984236) false = box12112_10_gram267_left := by decide +kernel

private def box12112_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram267_run0 0 0 2 8 (-77369874984236) true).map Grid.toRows)
private def box12112_10_gram267_right : Option (Grid 12) := box12112_10_gram267_rightRows.map Grid.ofRows
private theorem box12112_10_gram267_right_eq : splitChild? row12112Orientation.signs box12112_10_gram267_run0 0 0 2 8 (-77369874984236) true = box12112_10_gram267_right := by decide +kernel

private def box12112_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram267_left.bind (run row12112Orientation.signs 17 0x96856593956386929582936286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_10_gram268_run0 : Option (Grid 12) := box12112_10_gram268_run0Rows.map Grid.ofRows
private theorem box12112_10_gram268_run0_eq : (box12112_10_gram267_left.bind (run row12112Orientation.signs 17 0x96856593956386929582936286526598829695869286928595639582658253828632)) = box12112_10_gram268_run0 := by decide +kernel

private theorem box12112_10_gram268_run : box12112_10_gram267_left.bind (run row12112Orientation.signs 17 0x96856593956386929582936286526598829695869286928595639582658253828632) = box12112_10_gram268_run0 :=
  box12112_10_gram268_run0_eq

def box12112_10_gram268 : Tree 12 := .close 17 0x96856593956386929582936286526598829695869286928595639582658253828632
private theorem box12112_10_gram268_checked : box12112_10_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram268_run (by decide +kernel)

private def box12112_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram267_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_10_gram269_run0 : Option (Grid 12) := box12112_10_gram269_run0Rows.map Grid.ofRows
private theorem box12112_10_gram269_run0_eq : (box12112_10_gram267_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_10_gram269_run0 := by decide +kernel

private theorem box12112_10_gram269_run : box12112_10_gram267_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_10_gram269_run0 :=
  box12112_10_gram269_run0_eq

def box12112_10_gram269 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_10_gram269_checked : box12112_10_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram269_run (by decide +kernel)

def box12112_10_gram267 : Tree 12 := .split 6 0x936292869263936286326532 2 8 (-77369874984236) box12112_10_gram268 box12112_10_gram269
private theorem box12112_10_gram267_checked : box12112_10_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram267_run box12112_10_gram267_left_eq box12112_10_gram267_right_eq box12112_10_gram268_checked box12112_10_gram269_checked

private def box12112_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram266_right.bind (run row12112Orientation.signs 5 0x64808063863261326032))).map Grid.toRows)
private def box12112_10_gram270_run0 : Option (Grid 12) := box12112_10_gram270_run0Rows.map Grid.ofRows
private theorem box12112_10_gram270_run0_eq : (box12112_10_gram266_right.bind (run row12112Orientation.signs 5 0x64808063863261326032)) = box12112_10_gram270_run0 := by decide +kernel

private theorem box12112_10_gram270_run : box12112_10_gram266_right.bind (run row12112Orientation.signs 5 0x64808063863261326032) = box12112_10_gram270_run0 :=
  box12112_10_gram270_run0_eq

private def box12112_10_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram270_run0 0 0 2 8 (-77369874984236) false).map Grid.toRows)
private def box12112_10_gram270_left : Option (Grid 12) := box12112_10_gram270_leftRows.map Grid.ofRows
private theorem box12112_10_gram270_left_eq : splitChild? row12112Orientation.signs box12112_10_gram270_run0 0 0 2 8 (-77369874984236) false = box12112_10_gram270_left := by decide +kernel

private def box12112_10_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram270_run0 0 0 2 8 (-77369874984236) true).map Grid.toRows)
private def box12112_10_gram270_right : Option (Grid 12) := box12112_10_gram270_rightRows.map Grid.ofRows
private theorem box12112_10_gram270_right_eq : splitChild? row12112Orientation.signs box12112_10_gram270_run0 0 0 2 8 (-77369874984236) true = box12112_10_gram270_right := by decide +kernel

private def box12112_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram270_left.bind (run row12112Orientation.signs 6 0x619491848461619491828132))).map Grid.toRows)
private def box12112_10_gram271_run0 : Option (Grid 12) := box12112_10_gram271_run0Rows.map Grid.ofRows
private theorem box12112_10_gram271_run0_eq : (box12112_10_gram270_left.bind (run row12112Orientation.signs 6 0x619491848461619491828132)) = box12112_10_gram271_run0 := by decide +kernel

private theorem box12112_10_gram271_run : box12112_10_gram270_left.bind (run row12112Orientation.signs 6 0x619491848461619491828132) = box12112_10_gram271_run0 :=
  box12112_10_gram271_run0_eq

def box12112_10_gram271 : Tree 12 := .close 6 0x619491848461619491828132
private theorem box12112_10_gram271_checked : box12112_10_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram271_run (by decide +kernel)

private def box12112_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram270_right.bind (run row12112Orientation.signs 5 0x61949184842142858132))).map Grid.toRows)
private def box12112_10_gram272_run0 : Option (Grid 12) := box12112_10_gram272_run0Rows.map Grid.ofRows
private theorem box12112_10_gram272_run0_eq : (box12112_10_gram270_right.bind (run row12112Orientation.signs 5 0x61949184842142858132)) = box12112_10_gram272_run0 := by decide +kernel

private theorem box12112_10_gram272_run : box12112_10_gram270_right.bind (run row12112Orientation.signs 5 0x61949184842142858132) = box12112_10_gram272_run0 :=
  box12112_10_gram272_run0_eq

def box12112_10_gram272 : Tree 12 := .close 5 0x61949184842142858132
private theorem box12112_10_gram272_checked : box12112_10_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram272_run (by decide +kernel)

def box12112_10_gram270 : Tree 12 := .split 5 0x64808063863261326032 2 8 (-77369874984236) box12112_10_gram271 box12112_10_gram272
private theorem box12112_10_gram270_checked : box12112_10_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram270_run box12112_10_gram270_left_eq box12112_10_gram270_right_eq box12112_10_gram271_checked box12112_10_gram272_checked

def box12112_10_gram266 : Tree 12 := .split 7 0x9271421072837183918281322130 3 6 (-46635434917082) box12112_10_gram267 box12112_10_gram270
private theorem box12112_10_gram266_checked : box12112_10_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram266_run box12112_10_gram266_left_eq box12112_10_gram266_right_eq box12112_10_gram267_checked box12112_10_gram270_checked

def box12112_10_gram264 : Tree 12 := .split 2 0x42858652 2 3 (68251275412650) box12112_10_gram265 box12112_10_gram266
private theorem box12112_10_gram264_checked : box12112_10_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram264_run box12112_10_gram264_left_eq box12112_10_gram264_right_eq box12112_10_gram265_checked box12112_10_gram266_checked

def box12112_10_gram250 : Tree 12 := .split 4 0x6130506365326032 2 8 (-89047139133546) box12112_10_gram251 box12112_10_gram264
private theorem box12112_10_gram250_checked : box12112_10_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram240_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram250_run box12112_10_gram250_left_eq box12112_10_gram250_right_eq box12112_10_gram251_checked box12112_10_gram264_checked

def box12112_10_gram240 : Tree 12 := .split 0 0x0 3 6 (-58657111847735) box12112_10_gram241 box12112_10_gram250
private theorem box12112_10_gram240_checked : box12112_10_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram240_run box12112_10_gram240_left_eq box12112_10_gram240_right_eq box12112_10_gram241_checked box12112_10_gram250_checked

def box12112_10_gram226 : Tree 12 := .split 0 0x0 2 3 (51828701687662) box12112_10_gram227 box12112_10_gram240
private theorem box12112_10_gram226_checked : box12112_10_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram226_run box12112_10_gram226_left_eq box12112_10_gram226_right_eq box12112_10_gram227_checked box12112_10_gram240_checked

private def box12112_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram225_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_10_gram273_run0 : Option (Grid 12) := box12112_10_gram273_run0Rows.map Grid.ofRows
private theorem box12112_10_gram273_run0_eq : (box12112_10_gram225_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_10_gram273_run0 := by decide +kernel

private theorem box12112_10_gram273_run : box12112_10_gram225_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_10_gram273_run0 :=
  box12112_10_gram273_run0_eq

private def box12112_10_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram273_run0 0 0 2 3 (51828701687662) false).map Grid.toRows)
private def box12112_10_gram273_left : Option (Grid 12) := box12112_10_gram273_leftRows.map Grid.ofRows
private theorem box12112_10_gram273_left_eq : splitChild? row12112Orientation.signs box12112_10_gram273_run0 0 0 2 3 (51828701687662) false = box12112_10_gram273_left := by decide +kernel

private def box12112_10_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram273_run0 0 0 2 3 (51828701687662) true).map Grid.toRows)
private def box12112_10_gram273_right : Option (Grid 12) := box12112_10_gram273_rightRows.map Grid.ofRows
private theorem box12112_10_gram273_right_eq : splitChild? row12112Orientation.signs box12112_10_gram273_run0 0 0 2 3 (51828701687662) true = box12112_10_gram273_right := by decide +kernel

private def box12112_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram273_left.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b776836382863286526532))).map Grid.toRows)
private def box12112_10_gram274_run0 : Option (Grid 12) := box12112_10_gram274_run0Rows.map Grid.ofRows
private theorem box12112_10_gram274_run0_eq : (box12112_10_gram273_left.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b776836382863286526532)) = box12112_10_gram274_run0 := by decide +kernel

private theorem box12112_10_gram274_run : box12112_10_gram273_left.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b776836382863286526532) = box12112_10_gram274_run0 :=
  box12112_10_gram274_run0_eq

def box12112_10_gram274 : Tree 12 := .close 12 0x63b77683863263b77683863263b776836382863286526532
private theorem box12112_10_gram274_checked : box12112_10_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram274_run (by decide +kernel)

private def box12112_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram273_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_10_gram275_run0 : Option (Grid 12) := box12112_10_gram275_run0Rows.map Grid.ofRows
private theorem box12112_10_gram275_run0_eq : (box12112_10_gram273_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_10_gram275_run0 := by decide +kernel

private theorem box12112_10_gram275_run : box12112_10_gram273_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_10_gram275_run0 :=
  box12112_10_gram275_run0_eq

def box12112_10_gram275 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_10_gram275_checked : box12112_10_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram275_run (by decide +kernel)

def box12112_10_gram273 : Tree 12 := .split 1 0x4285 2 3 (51828701687662) box12112_10_gram274 box12112_10_gram275
private theorem box12112_10_gram273_checked : box12112_10_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram273_run box12112_10_gram273_left_eq box12112_10_gram273_right_eq box12112_10_gram274_checked box12112_10_gram275_checked

def box12112_10_gram225 : Tree 12 := .split 1 0x7263 2 8 (-65692610834926) box12112_10_gram226 box12112_10_gram273
theorem box12112_10_gram225_checked : box12112_10_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram225_run box12112_10_gram225_left_eq box12112_10_gram225_right_eq box12112_10_gram226_checked box12112_10_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
