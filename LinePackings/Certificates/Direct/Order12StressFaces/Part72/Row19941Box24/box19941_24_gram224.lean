module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram224_run : box19941_24_gram223_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram223_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram223_left

private def box19941_24_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram223_left 0 0 4 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram224_left : Option (Grid 12) := box19941_24_gram224_leftRows.map Grid.ofRows
private theorem box19941_24_gram224_left_eq : splitChild? row19941Orientation.signs box19941_24_gram223_left 0 0 4 11 (72042579107136) false = box19941_24_gram224_left := by decide +kernel

private def box19941_24_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram223_left 0 0 4 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram224_right : Option (Grid 12) := box19941_24_gram224_rightRows.map Grid.ofRows
private theorem box19941_24_gram224_right_eq : splitChild? row19941Orientation.signs box19941_24_gram223_left 0 0 4 11 (72042579107136) true = box19941_24_gram224_right := by decide +kernel

private theorem box19941_24_gram225_run : box19941_24_gram224_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram224_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram224_left

private def box19941_24_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram224_left 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram225_left : Option (Grid 12) := box19941_24_gram225_leftRows.map Grid.ofRows
private theorem box19941_24_gram225_left_eq : splitChild? row19941Orientation.signs box19941_24_gram224_left 0 0 3 11 (-94769787918477) false = box19941_24_gram225_left := by decide +kernel

private def box19941_24_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram224_left 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram225_right : Option (Grid 12) := box19941_24_gram225_rightRows.map Grid.ofRows
private theorem box19941_24_gram225_right_eq : splitChild? row19941Orientation.signs box19941_24_gram224_left 0 0 3 11 (-94769787918477) true = box19941_24_gram225_right := by decide +kernel

private theorem box19941_24_gram226_run : box19941_24_gram225_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram225_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram225_left

private def box19941_24_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram225_left 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram226_left : Option (Grid 12) := box19941_24_gram226_leftRows.map Grid.ofRows
private theorem box19941_24_gram226_left_eq : splitChild? row19941Orientation.signs box19941_24_gram225_left 0 0 1 11 (49315370295797) false = box19941_24_gram226_left := by decide +kernel

private def box19941_24_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram225_left 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram226_right : Option (Grid 12) := box19941_24_gram226_rightRows.map Grid.ofRows
private theorem box19941_24_gram226_right_eq : splitChild? row19941Orientation.signs box19941_24_gram225_left 0 0 1 11 (49315370295797) true = box19941_24_gram226_right := by decide +kernel

private def box19941_24_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram226_left.bind (run row19941Orientation.signs 4 0x40b1b251b051b031))).map Grid.toRows)
private def box19941_24_gram227_run0 : Option (Grid 12) := box19941_24_gram227_run0Rows.map Grid.ofRows
private theorem box19941_24_gram227_run0_eq : (box19941_24_gram226_left.bind (run row19941Orientation.signs 4 0x40b1b251b051b031)) = box19941_24_gram227_run0 := by decide +kernel

private theorem box19941_24_gram227_run : box19941_24_gram226_left.bind (run row19941Orientation.signs 4 0x40b1b251b051b031) = box19941_24_gram227_run0 :=
  box19941_24_gram227_run0_eq

private def box19941_24_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram227_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram227_left : Option (Grid 12) := box19941_24_gram227_leftRows.map Grid.ofRows
private theorem box19941_24_gram227_left_eq : splitChild? row19941Orientation.signs box19941_24_gram227_run0 0 0 4 11 (49315370295797) false = box19941_24_gram227_left := by decide +kernel

private def box19941_24_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram227_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram227_right : Option (Grid 12) := box19941_24_gram227_rightRows.map Grid.ofRows
private theorem box19941_24_gram227_right_eq : splitChild? row19941Orientation.signs box19941_24_gram227_run0 0 0 4 11 (49315370295797) true = box19941_24_gram227_right := by decide +kernel

private theorem box19941_24_gram228_run : box19941_24_gram227_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram227_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram227_left

private def box19941_24_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram227_left 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram228_left : Option (Grid 12) := box19941_24_gram228_leftRows.map Grid.ofRows
private theorem box19941_24_gram228_left_eq : splitChild? row19941Orientation.signs box19941_24_gram227_left 0 0 1 11 (37951765890127) false = box19941_24_gram228_left := by decide +kernel

private def box19941_24_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram227_left 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram228_right : Option (Grid 12) := box19941_24_gram228_rightRows.map Grid.ofRows
private theorem box19941_24_gram228_right_eq : splitChild? row19941Orientation.signs box19941_24_gram227_left 0 0 1 11 (37951765890127) true = box19941_24_gram228_right := by decide +kernel

private def box19941_24_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram228_left.bind (run row19941Orientation.signs 21 0x312032b521535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210))).map Grid.toRows)
private def box19941_24_gram229_run0 : Option (Grid 12) := box19941_24_gram229_run0Rows.map Grid.ofRows
private theorem box19941_24_gram229_run0_eq : (box19941_24_gram228_left.bind (run row19941Orientation.signs 21 0x312032b521535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210)) = box19941_24_gram229_run0 := by decide +kernel

private theorem box19941_24_gram229_run : box19941_24_gram228_left.bind (run row19941Orientation.signs 21 0x312032b521535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210) = box19941_24_gram229_run0 :=
  box19941_24_gram229_run0_eq

def box19941_24_gram229 : Tree 12 := .close 21 0x312032b521535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210
private theorem box19941_24_gram229_checked : box19941_24_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram228_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram229_run (by decide +kernel)

private def box19941_24_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram228_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051))).map Grid.toRows)
private def box19941_24_gram230_run0 : Option (Grid 12) := box19941_24_gram230_run0Rows.map Grid.ofRows
private theorem box19941_24_gram230_run0_eq : (box19941_24_gram228_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051)) = box19941_24_gram230_run0 := by decide +kernel

private theorem box19941_24_gram230_run : box19941_24_gram228_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051) = box19941_24_gram230_run0 :=
  box19941_24_gram230_run0_eq

def box19941_24_gram230 : Tree 12 := .close 5 0xb43043b554b143b1b051
private theorem box19941_24_gram230_checked : box19941_24_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram230_run (by decide +kernel)

def box19941_24_gram228 : Tree 12 := .split 0 0x0 1 11 (37951765890127) box19941_24_gram229 box19941_24_gram230
private theorem box19941_24_gram228_checked : box19941_24_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram227_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram228_run box19941_24_gram228_left_eq box19941_24_gram228_right_eq box19941_24_gram229_checked box19941_24_gram230_checked

private def box19941_24_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram227_right.bind (run row19941Orientation.signs 1 0x43b0))).map Grid.toRows)
private def box19941_24_gram231_run0 : Option (Grid 12) := box19941_24_gram231_run0Rows.map Grid.ofRows
private theorem box19941_24_gram231_run0_eq : (box19941_24_gram227_right.bind (run row19941Orientation.signs 1 0x43b0)) = box19941_24_gram231_run0 := by decide +kernel

private theorem box19941_24_gram231_run : box19941_24_gram227_right.bind (run row19941Orientation.signs 1 0x43b0) = box19941_24_gram231_run0 :=
  box19941_24_gram231_run0_eq

private def box19941_24_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram231_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram231_left : Option (Grid 12) := box19941_24_gram231_leftRows.map Grid.ofRows
private theorem box19941_24_gram231_left_eq : splitChild? row19941Orientation.signs box19941_24_gram231_run0 0 0 1 11 (37951765890127) false = box19941_24_gram231_left := by decide +kernel

private def box19941_24_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram231_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram231_right : Option (Grid 12) := box19941_24_gram231_rightRows.map Grid.ofRows
private theorem box19941_24_gram231_right_eq : splitChild? row19941Orientation.signs box19941_24_gram231_run0 0 0 1 11 (37951765890127) true = box19941_24_gram231_right := by decide +kernel

private def box19941_24_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram231_left.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210))).map Grid.toRows)
private def box19941_24_gram232_run0 : Option (Grid 12) := box19941_24_gram232_run0Rows.map Grid.ofRows
private theorem box19941_24_gram232_run0_eq : (box19941_24_gram231_left.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210)) = box19941_24_gram232_run0 := by decide +kernel

private theorem box19941_24_gram232_run : box19941_24_gram231_left.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210) = box19941_24_gram232_run0 :=
  box19941_24_gram232_run0_eq

def box19941_24_gram232 : Tree 12 := .close 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210
private theorem box19941_24_gram232_checked : box19941_24_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram231_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram232_run (by decide +kernel)

private def box19941_24_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram231_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1))).map Grid.toRows)
private def box19941_24_gram233_run0 : Option (Grid 12) := box19941_24_gram233_run0Rows.map Grid.ofRows
private theorem box19941_24_gram233_run0_eq : (box19941_24_gram231_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1)) = box19941_24_gram233_run0 := by decide +kernel

private theorem box19941_24_gram233_run : box19941_24_gram231_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1) = box19941_24_gram233_run0 :=
  box19941_24_gram233_run0_eq

def box19941_24_gram233 : Tree 12 := .close 4 0x543143b554b143b1
private theorem box19941_24_gram233_checked : box19941_24_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram231_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram233_run (by decide +kernel)

def box19941_24_gram231 : Tree 12 := .split 1 0x43b0 1 11 (37951765890127) box19941_24_gram232 box19941_24_gram233
private theorem box19941_24_gram231_checked : box19941_24_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram227_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram231_run box19941_24_gram231_left_eq box19941_24_gram231_right_eq box19941_24_gram232_checked box19941_24_gram233_checked

def box19941_24_gram227 : Tree 12 := .split 4 0x40b1b251b051b031 4 11 (49315370295797) box19941_24_gram228 box19941_24_gram231
private theorem box19941_24_gram227_checked : box19941_24_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram226_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram227_run box19941_24_gram227_left_eq box19941_24_gram227_right_eq box19941_24_gram228_checked box19941_24_gram231_checked

private theorem box19941_24_gram234_run : box19941_24_gram226_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram226_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram226_right

private def box19941_24_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram226_right 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram234_left : Option (Grid 12) := box19941_24_gram234_leftRows.map Grid.ofRows
private theorem box19941_24_gram234_left_eq : splitChild? row19941Orientation.signs box19941_24_gram226_right 0 0 4 11 (49315370295797) false = box19941_24_gram234_left := by decide +kernel

private def box19941_24_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram226_right 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram234_right : Option (Grid 12) := box19941_24_gram234_rightRows.map Grid.ofRows
private theorem box19941_24_gram234_right_eq : splitChild? row19941Orientation.signs box19941_24_gram226_right 0 0 4 11 (49315370295797) true = box19941_24_gram234_right := by decide +kernel

private def box19941_24_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram234_left.bind (run row19941Orientation.signs 24 0x51b3b1535341b310b05454b3b45354b143b140b15341543143b5b45343b1b45353415431b03143b5b04343b143ba54b1))).map Grid.toRows)
private def box19941_24_gram235_run0 : Option (Grid 12) := box19941_24_gram235_run0Rows.map Grid.ofRows
private theorem box19941_24_gram235_run0_eq : (box19941_24_gram234_left.bind (run row19941Orientation.signs 24 0x51b3b1535341b310b05454b3b45354b143b140b15341543143b5b45343b1b45353415431b03143b5b04343b143ba54b1)) = box19941_24_gram235_run0 := by decide +kernel

private theorem box19941_24_gram235_run : box19941_24_gram234_left.bind (run row19941Orientation.signs 24 0x51b3b1535341b310b05454b3b45354b143b140b15341543143b5b45343b1b45353415431b03143b5b04343b143ba54b1) = box19941_24_gram235_run0 :=
  box19941_24_gram235_run0_eq

def box19941_24_gram235 : Tree 12 := .close 24 0x51b3b1535341b310b05454b3b45354b143b140b15341543143b5b45343b1b45353415431b03143b5b04343b143ba54b1
private theorem box19941_24_gram235_checked : box19941_24_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram234_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram235_run (by decide +kernel)

private theorem box19941_24_gram236_run : box19941_24_gram234_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram234_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram234_right

private def box19941_24_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram234_right 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram236_left : Option (Grid 12) := box19941_24_gram236_leftRows.map Grid.ofRows
private theorem box19941_24_gram236_left_eq : splitChild? row19941Orientation.signs box19941_24_gram234_right 0 0 1 11 (60678974701466) false = box19941_24_gram236_left := by decide +kernel

private def box19941_24_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram234_right 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram236_right : Option (Grid 12) := box19941_24_gram236_rightRows.map Grid.ofRows
private theorem box19941_24_gram236_right_eq : splitChild? row19941Orientation.signs box19941_24_gram234_right 0 0 1 11 (60678974701466) true = box19941_24_gram236_right := by decide +kernel

private def box19941_24_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram236_left.bind (run row19941Orientation.signs 3 0x10b3b031b051))).map Grid.toRows)
private def box19941_24_gram237_run0 : Option (Grid 12) := box19941_24_gram237_run0Rows.map Grid.ofRows
private theorem box19941_24_gram237_run0_eq : (box19941_24_gram236_left.bind (run row19941Orientation.signs 3 0x10b3b031b051)) = box19941_24_gram237_run0 := by decide +kernel

private theorem box19941_24_gram237_run : box19941_24_gram236_left.bind (run row19941Orientation.signs 3 0x10b3b031b051) = box19941_24_gram237_run0 :=
  box19941_24_gram237_run0_eq

def box19941_24_gram237 : Tree 12 := .close 3 0x10b3b031b051
private theorem box19941_24_gram237_checked : box19941_24_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram236_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram237_run (by decide +kernel)

private def box19941_24_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram236_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_24_gram238_run0 : Option (Grid 12) := box19941_24_gram238_run0Rows.map Grid.ofRows
private theorem box19941_24_gram238_run0_eq : (box19941_24_gram236_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_24_gram238_run0 := by decide +kernel

private theorem box19941_24_gram238_run : box19941_24_gram236_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_24_gram238_run0 :=
  box19941_24_gram238_run0_eq

private def box19941_24_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram238_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram238_left : Option (Grid 12) := box19941_24_gram238_leftRows.map Grid.ofRows
private theorem box19941_24_gram238_left_eq : splitChild? row19941Orientation.signs box19941_24_gram238_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram238_left := by decide +kernel

private def box19941_24_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram238_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram238_right : Option (Grid 12) := box19941_24_gram238_rightRows.map Grid.ofRows
private theorem box19941_24_gram238_right_eq : splitChild? row19941Orientation.signs box19941_24_gram238_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram238_right := by decide +kernel

private def box19941_24_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram238_left.bind (run row19941Orientation.signs 12 0xb153536253b132506520531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_24_gram239_run0 : Option (Grid 12) := box19941_24_gram239_run0Rows.map Grid.ofRows
private theorem box19941_24_gram239_run0_eq : (box19941_24_gram238_left.bind (run row19941Orientation.signs 12 0xb153536253b132506520531050b1b031b073708187b381b3)) = box19941_24_gram239_run0 := by decide +kernel

private theorem box19941_24_gram239_run : box19941_24_gram238_left.bind (run row19941Orientation.signs 12 0xb153536253b132506520531050b1b031b073708187b381b3) = box19941_24_gram239_run0 :=
  box19941_24_gram239_run0_eq

def box19941_24_gram239 : Tree 12 := .close 12 0xb153536253b132506520531050b1b031b073708187b381b3
private theorem box19941_24_gram239_checked : box19941_24_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram239_run (by decide +kernel)

private def box19941_24_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram238_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_24_gram240_run0 : Option (Grid 12) := box19941_24_gram240_run0Rows.map Grid.ofRows
private theorem box19941_24_gram240_run0_eq : (box19941_24_gram238_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_24_gram240_run0 := by decide +kernel

private theorem box19941_24_gram240_run : box19941_24_gram238_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_24_gram240_run0 :=
  box19941_24_gram240_run0_eq

def box19941_24_gram240 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_24_gram240_checked : box19941_24_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram240_run (by decide +kernel)

def box19941_24_gram238 : Tree 12 := .split 1 0xb051 3 11 (-106133392324147) box19941_24_gram239 box19941_24_gram240
private theorem box19941_24_gram238_checked : box19941_24_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram236_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram238_run box19941_24_gram238_left_eq box19941_24_gram238_right_eq box19941_24_gram239_checked box19941_24_gram240_checked

def box19941_24_gram236 : Tree 12 := .split 0 0x0 1 11 (60678974701466) box19941_24_gram237 box19941_24_gram238
private theorem box19941_24_gram236_checked : box19941_24_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram236_run box19941_24_gram236_left_eq box19941_24_gram236_right_eq box19941_24_gram237_checked box19941_24_gram238_checked

def box19941_24_gram234 : Tree 12 := .split 0 0x0 4 11 (49315370295797) box19941_24_gram235 box19941_24_gram236
private theorem box19941_24_gram234_checked : box19941_24_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram226_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram234_run box19941_24_gram234_left_eq box19941_24_gram234_right_eq box19941_24_gram235_checked box19941_24_gram236_checked

def box19941_24_gram226 : Tree 12 := .split 0 0x0 1 11 (49315370295797) box19941_24_gram227 box19941_24_gram234
private theorem box19941_24_gram226_checked : box19941_24_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram226_run box19941_24_gram226_left_eq box19941_24_gram226_right_eq box19941_24_gram227_checked box19941_24_gram234_checked

private def box19941_24_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram225_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231))).map Grid.toRows)
private def box19941_24_gram241_run0 : Option (Grid 12) := box19941_24_gram241_run0Rows.map Grid.ofRows
private theorem box19941_24_gram241_run0_eq : (box19941_24_gram225_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231)) = box19941_24_gram241_run0 := by decide +kernel

private theorem box19941_24_gram241_run : box19941_24_gram225_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231) = box19941_24_gram241_run0 :=
  box19941_24_gram241_run0_eq

def box19941_24_gram241 : Tree 12 := .close 7 0x312032b5b210b031b083b052b231
private theorem box19941_24_gram241_checked : box19941_24_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram241_run (by decide +kernel)

def box19941_24_gram225 : Tree 12 := .split 0 0x0 3 11 (-94769787918477) box19941_24_gram226 box19941_24_gram241
private theorem box19941_24_gram225_checked : box19941_24_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram225_run box19941_24_gram225_left_eq box19941_24_gram225_right_eq box19941_24_gram226_checked box19941_24_gram241_checked

private theorem box19941_24_gram242_run : box19941_24_gram224_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram224_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram224_right

private def box19941_24_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram224_right 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram242_left : Option (Grid 12) := box19941_24_gram242_leftRows.map Grid.ofRows
private theorem box19941_24_gram242_left_eq : splitChild? row19941Orientation.signs box19941_24_gram224_right 0 0 3 11 (-94769787918477) false = box19941_24_gram242_left := by decide +kernel

private def box19941_24_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram224_right 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram242_right : Option (Grid 12) := box19941_24_gram242_rightRows.map Grid.ofRows
private theorem box19941_24_gram242_right_eq : splitChild? row19941Orientation.signs box19941_24_gram224_right 0 0 3 11 (-94769787918477) true = box19941_24_gram242_right := by decide +kernel

private theorem box19941_24_gram243_run : box19941_24_gram242_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram242_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram242_left

private def box19941_24_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram242_left 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram243_left : Option (Grid 12) := box19941_24_gram243_leftRows.map Grid.ofRows
private theorem box19941_24_gram243_left_eq : splitChild? row19941Orientation.signs box19941_24_gram242_left 0 0 4 11 (94769787918475) false = box19941_24_gram243_left := by decide +kernel

private def box19941_24_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram242_left 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram243_right : Option (Grid 12) := box19941_24_gram243_rightRows.map Grid.ofRows
private theorem box19941_24_gram243_right_eq : splitChild? row19941Orientation.signs box19941_24_gram242_left 0 0 4 11 (94769787918475) true = box19941_24_gram243_right := by decide +kernel

private def box19941_24_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram243_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram244_run0 : Option (Grid 12) := box19941_24_gram244_run0Rows.map Grid.ofRows
private theorem box19941_24_gram244_run0_eq : (box19941_24_gram243_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram244_run0 := by decide +kernel

private theorem box19941_24_gram244_run : box19941_24_gram243_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram244_run0 :=
  box19941_24_gram244_run0_eq

private def box19941_24_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram244_run0 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram244_left : Option (Grid 12) := box19941_24_gram244_leftRows.map Grid.ofRows
private theorem box19941_24_gram244_left_eq : splitChild? row19941Orientation.signs box19941_24_gram244_run0 0 0 1 11 (49315370295797) false = box19941_24_gram244_left := by decide +kernel

private def box19941_24_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram244_run0 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram244_right : Option (Grid 12) := box19941_24_gram244_rightRows.map Grid.ofRows
private theorem box19941_24_gram244_right_eq : splitChild? row19941Orientation.signs box19941_24_gram244_run0 0 0 1 11 (49315370295797) true = box19941_24_gram244_right := by decide +kernel

private def box19941_24_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram244_left.bind (run row19941Orientation.signs 4 0x43baa3b1b251b031))).map Grid.toRows)
private def box19941_24_gram245_run0 : Option (Grid 12) := box19941_24_gram245_run0Rows.map Grid.ofRows
private theorem box19941_24_gram245_run0_eq : (box19941_24_gram244_left.bind (run row19941Orientation.signs 4 0x43baa3b1b251b031)) = box19941_24_gram245_run0 := by decide +kernel

private theorem box19941_24_gram245_run : box19941_24_gram244_left.bind (run row19941Orientation.signs 4 0x43baa3b1b251b031) = box19941_24_gram245_run0 :=
  box19941_24_gram245_run0_eq

private def box19941_24_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram245_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram245_left : Option (Grid 12) := box19941_24_gram245_leftRows.map Grid.ofRows
private theorem box19941_24_gram245_left_eq : splitChild? row19941Orientation.signs box19941_24_gram245_run0 0 0 1 11 (37951765890127) false = box19941_24_gram245_left := by decide +kernel

private def box19941_24_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram245_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram245_right : Option (Grid 12) := box19941_24_gram245_rightRows.map Grid.ofRows
private theorem box19941_24_gram245_right_eq : splitChild? row19941Orientation.signs box19941_24_gram245_run0 0 0 1 11 (37951765890127) true = box19941_24_gram245_right := by decide +kernel

private def box19941_24_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram245_left.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210))).map Grid.toRows)
private def box19941_24_gram246_run0 : Option (Grid 12) := box19941_24_gram246_run0Rows.map Grid.ofRows
private theorem box19941_24_gram246_run0_eq : (box19941_24_gram245_left.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210)) = box19941_24_gram246_run0 := by decide +kernel

private theorem box19941_24_gram246_run : box19941_24_gram245_left.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210) = box19941_24_gram246_run0 :=
  box19941_24_gram246_run0_eq

def box19941_24_gram246 : Tree 12 := .close 18 0x52b3b253536232102153536232102153653221b063203210b05221b0b210b052b031b210
private theorem box19941_24_gram246_checked : box19941_24_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram245_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram246_run (by decide +kernel)

private def box19941_24_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram245_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1))).map Grid.toRows)
private def box19941_24_gram247_run0 : Option (Grid 12) := box19941_24_gram247_run0Rows.map Grid.ofRows
private theorem box19941_24_gram247_run0_eq : (box19941_24_gram245_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1)) = box19941_24_gram247_run0 := by decide +kernel

private theorem box19941_24_gram247_run : box19941_24_gram245_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1) = box19941_24_gram247_run0 :=
  box19941_24_gram247_run0_eq

def box19941_24_gram247 : Tree 12 := .close 4 0x543143b554b143b1
private theorem box19941_24_gram247_checked : box19941_24_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram247_run (by decide +kernel)

def box19941_24_gram245 : Tree 12 := .split 4 0x43baa3b1b251b031 1 11 (37951765890127) box19941_24_gram246 box19941_24_gram247
private theorem box19941_24_gram245_checked : box19941_24_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram245_run box19941_24_gram245_left_eq box19941_24_gram245_right_eq box19941_24_gram246_checked box19941_24_gram247_checked

private theorem box19941_24_gram248_run : box19941_24_gram244_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram244_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram244_right

private def box19941_24_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram244_right 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram248_left : Option (Grid 12) := box19941_24_gram248_leftRows.map Grid.ofRows
private theorem box19941_24_gram248_left_eq : splitChild? row19941Orientation.signs box19941_24_gram244_right 0 0 1 11 (60678974701466) false = box19941_24_gram248_left := by decide +kernel

private def box19941_24_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram244_right 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram248_right : Option (Grid 12) := box19941_24_gram248_rightRows.map Grid.ofRows
private theorem box19941_24_gram248_right_eq : splitChild? row19941Orientation.signs box19941_24_gram244_right 0 0 1 11 (60678974701466) true = box19941_24_gram248_right := by decide +kernel

private def box19941_24_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram248_left.bind (run row19941Orientation.signs 3 0x10b3b031b051))).map Grid.toRows)
private def box19941_24_gram249_run0 : Option (Grid 12) := box19941_24_gram249_run0Rows.map Grid.ofRows
private theorem box19941_24_gram249_run0_eq : (box19941_24_gram248_left.bind (run row19941Orientation.signs 3 0x10b3b031b051)) = box19941_24_gram249_run0 := by decide +kernel

private theorem box19941_24_gram249_run : box19941_24_gram248_left.bind (run row19941Orientation.signs 3 0x10b3b031b051) = box19941_24_gram249_run0 :=
  box19941_24_gram249_run0_eq

def box19941_24_gram249 : Tree 12 := .close 3 0x10b3b031b051
private theorem box19941_24_gram249_checked : box19941_24_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram248_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram249_run (by decide +kernel)

private def box19941_24_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram248_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_24_gram250_run0 : Option (Grid 12) := box19941_24_gram250_run0Rows.map Grid.ofRows
private theorem box19941_24_gram250_run0_eq : (box19941_24_gram248_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_24_gram250_run0 := by decide +kernel

private theorem box19941_24_gram250_run : box19941_24_gram248_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_24_gram250_run0 :=
  box19941_24_gram250_run0_eq

private def box19941_24_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram250_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram250_left : Option (Grid 12) := box19941_24_gram250_leftRows.map Grid.ofRows
private theorem box19941_24_gram250_left_eq : splitChild? row19941Orientation.signs box19941_24_gram250_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram250_left := by decide +kernel

private def box19941_24_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram250_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram250_right : Option (Grid 12) := box19941_24_gram250_rightRows.map Grid.ofRows
private theorem box19941_24_gram250_right_eq : splitChild? row19941Orientation.signs box19941_24_gram250_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram250_right := by decide +kernel

private def box19941_24_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram250_left.bind (run row19941Orientation.signs 12 0xb153536253b132506520531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_24_gram251_run0 : Option (Grid 12) := box19941_24_gram251_run0Rows.map Grid.ofRows
private theorem box19941_24_gram251_run0_eq : (box19941_24_gram250_left.bind (run row19941Orientation.signs 12 0xb153536253b132506520531050b1b031b073708187b381b3)) = box19941_24_gram251_run0 := by decide +kernel

private theorem box19941_24_gram251_run : box19941_24_gram250_left.bind (run row19941Orientation.signs 12 0xb153536253b132506520531050b1b031b073708187b381b3) = box19941_24_gram251_run0 :=
  box19941_24_gram251_run0_eq

def box19941_24_gram251 : Tree 12 := .close 12 0xb153536253b132506520531050b1b031b073708187b381b3
private theorem box19941_24_gram251_checked : box19941_24_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram250_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram251_run (by decide +kernel)

private def box19941_24_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram250_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_24_gram252_run0 : Option (Grid 12) := box19941_24_gram252_run0Rows.map Grid.ofRows
private theorem box19941_24_gram252_run0_eq : (box19941_24_gram250_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_24_gram252_run0 := by decide +kernel

private theorem box19941_24_gram252_run : box19941_24_gram250_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_24_gram252_run0 :=
  box19941_24_gram252_run0_eq

def box19941_24_gram252 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_24_gram252_checked : box19941_24_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram250_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram252_run (by decide +kernel)

def box19941_24_gram250 : Tree 12 := .split 1 0xb051 3 11 (-106133392324147) box19941_24_gram251 box19941_24_gram252
private theorem box19941_24_gram250_checked : box19941_24_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram248_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram250_run box19941_24_gram250_left_eq box19941_24_gram250_right_eq box19941_24_gram251_checked box19941_24_gram252_checked

def box19941_24_gram248 : Tree 12 := .split 0 0x0 1 11 (60678974701466) box19941_24_gram249 box19941_24_gram250
private theorem box19941_24_gram248_checked : box19941_24_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram248_run box19941_24_gram248_left_eq box19941_24_gram248_right_eq box19941_24_gram249_checked box19941_24_gram250_checked

def box19941_24_gram244 : Tree 12 := .split 1 0xa1b4 1 11 (49315370295797) box19941_24_gram245 box19941_24_gram248
private theorem box19941_24_gram244_checked : box19941_24_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram244_run box19941_24_gram244_left_eq box19941_24_gram244_right_eq box19941_24_gram245_checked box19941_24_gram248_checked

private theorem box19941_24_gram253_run : box19941_24_gram243_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram243_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram243_right

private def box19941_24_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram243_right 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram253_left : Option (Grid 12) := box19941_24_gram253_leftRows.map Grid.ofRows
private theorem box19941_24_gram253_left_eq : splitChild? row19941Orientation.signs box19941_24_gram243_right 0 0 1 11 (49315370295797) false = box19941_24_gram253_left := by decide +kernel

private def box19941_24_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram243_right 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram253_right : Option (Grid 12) := box19941_24_gram253_rightRows.map Grid.ofRows
private theorem box19941_24_gram253_right_eq : splitChild? row19941Orientation.signs box19941_24_gram243_right 0 0 1 11 (49315370295797) true = box19941_24_gram253_right := by decide +kernel

private def box19941_24_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram253_left.bind (run row19941Orientation.signs 5 0x43b774b1b7a1a1b4b251))).map Grid.toRows)
private def box19941_24_gram254_run0 : Option (Grid 12) := box19941_24_gram254_run0Rows.map Grid.ofRows
private theorem box19941_24_gram254_run0_eq : (box19941_24_gram253_left.bind (run row19941Orientation.signs 5 0x43b774b1b7a1a1b4b251)) = box19941_24_gram254_run0 := by decide +kernel

private theorem box19941_24_gram254_run : box19941_24_gram253_left.bind (run row19941Orientation.signs 5 0x43b774b1b7a1a1b4b251) = box19941_24_gram254_run0 :=
  box19941_24_gram254_run0_eq

private def box19941_24_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram254_run0 0 0 4 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram254_left : Option (Grid 12) := box19941_24_gram254_leftRows.map Grid.ofRows
private theorem box19941_24_gram254_left_eq : splitChild? row19941Orientation.signs box19941_24_gram254_run0 0 0 4 11 (106133392324145) false = box19941_24_gram254_left := by decide +kernel

private def box19941_24_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram254_run0 0 0 4 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram254_right : Option (Grid 12) := box19941_24_gram254_rightRows.map Grid.ofRows
private theorem box19941_24_gram254_right_eq : splitChild? row19941Orientation.signs box19941_24_gram254_run0 0 0 4 11 (106133392324145) true = box19941_24_gram254_right := by decide +kernel

private def box19941_24_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram254_left.bind (run row19941Orientation.signs 14 0xb073b05270b1b210b073b05270b1b21071b3b07370b1b7a1b052a1b4))).map Grid.toRows)
private def box19941_24_gram255_run0 : Option (Grid 12) := box19941_24_gram255_run0Rows.map Grid.ofRows
private theorem box19941_24_gram255_run0_eq : (box19941_24_gram254_left.bind (run row19941Orientation.signs 14 0xb073b05270b1b210b073b05270b1b21071b3b07370b1b7a1b052a1b4)) = box19941_24_gram255_run0 := by decide +kernel

private theorem box19941_24_gram255_run : box19941_24_gram254_left.bind (run row19941Orientation.signs 14 0xb073b05270b1b210b073b05270b1b21071b3b07370b1b7a1b052a1b4) = box19941_24_gram255_run0 :=
  box19941_24_gram255_run0_eq

private def box19941_24_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram255_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram255_left : Option (Grid 12) := box19941_24_gram255_leftRows.map Grid.ofRows
private theorem box19941_24_gram255_left_eq : splitChild? row19941Orientation.signs box19941_24_gram255_run0 0 0 1 11 (37951765890127) false = box19941_24_gram255_left := by decide +kernel

private def box19941_24_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram255_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram255_right : Option (Grid 12) := box19941_24_gram255_rightRows.map Grid.ofRows
private theorem box19941_24_gram255_right_eq : splitChild? row19941Orientation.signs box19941_24_gram255_run0 0 0 1 11 (37951765890127) true = box19941_24_gram255_right := by decide +kernel

private def box19941_24_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram255_left.bind (run row19941Orientation.signs 24 0x312032b521535362321021535362653221b063203210b2532153b05221b03240b2534253b05254b143b140b1b031b210))).map Grid.toRows)
private def box19941_24_gram256_run0 : Option (Grid 12) := box19941_24_gram256_run0Rows.map Grid.ofRows
private theorem box19941_24_gram256_run0_eq : (box19941_24_gram255_left.bind (run row19941Orientation.signs 24 0x312032b521535362321021535362653221b063203210b2532153b05221b03240b2534253b05254b143b140b1b031b210)) = box19941_24_gram256_run0 := by decide +kernel

private theorem box19941_24_gram256_run : box19941_24_gram255_left.bind (run row19941Orientation.signs 24 0x312032b521535362321021535362653221b063203210b2532153b05221b03240b2534253b05254b143b140b1b031b210) = box19941_24_gram256_run0 :=
  box19941_24_gram256_run0_eq

def box19941_24_gram256 : Tree 12 := .close 24 0x312032b521535362321021535362653221b063203210b2532153b05221b03240b2534253b05254b143b140b1b031b210
private theorem box19941_24_gram256_checked : box19941_24_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram255_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram256_run (by decide +kernel)

private def box19941_24_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram255_right.bind (run row19941Orientation.signs 3 0x43b554b143b1))).map Grid.toRows)
private def box19941_24_gram257_run0 : Option (Grid 12) := box19941_24_gram257_run0Rows.map Grid.ofRows
private theorem box19941_24_gram257_run0_eq : (box19941_24_gram255_right.bind (run row19941Orientation.signs 3 0x43b554b143b1)) = box19941_24_gram257_run0 := by decide +kernel

private theorem box19941_24_gram257_run : box19941_24_gram255_right.bind (run row19941Orientation.signs 3 0x43b554b143b1) = box19941_24_gram257_run0 :=
  box19941_24_gram257_run0_eq

def box19941_24_gram257 : Tree 12 := .close 3 0x43b554b143b1
private theorem box19941_24_gram257_checked : box19941_24_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram255_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram257_run (by decide +kernel)

def box19941_24_gram255 : Tree 12 := .split 14 0xb073b05270b1b210b073b05270b1b21071b3b07370b1b7a1b052a1b4 1 11 (37951765890127) box19941_24_gram256 box19941_24_gram257
private theorem box19941_24_gram255_checked : box19941_24_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram254_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram255_run box19941_24_gram255_left_eq box19941_24_gram255_right_eq box19941_24_gram256_checked box19941_24_gram257_checked

private def box19941_24_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram254_right.bind (run row19941Orientation.signs 5 0x657171b3b7a1a1b443b1))).map Grid.toRows)
private def box19941_24_gram258_run0 : Option (Grid 12) := box19941_24_gram258_run0Rows.map Grid.ofRows
private theorem box19941_24_gram258_run0_eq : (box19941_24_gram254_right.bind (run row19941Orientation.signs 5 0x657171b3b7a1a1b443b1)) = box19941_24_gram258_run0 := by decide +kernel

private theorem box19941_24_gram258_run : box19941_24_gram254_right.bind (run row19941Orientation.signs 5 0x657171b3b7a1a1b443b1) = box19941_24_gram258_run0 :=
  box19941_24_gram258_run0_eq

private def box19941_24_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram258_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram258_left : Option (Grid 12) := box19941_24_gram258_leftRows.map Grid.ofRows
private theorem box19941_24_gram258_left_eq : splitChild? row19941Orientation.signs box19941_24_gram258_run0 0 0 1 11 (37951765890127) false = box19941_24_gram258_left := by decide +kernel

private def box19941_24_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram258_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram258_right : Option (Grid 12) := box19941_24_gram258_rightRows.map Grid.ofRows
private theorem box19941_24_gram258_right_eq : splitChild? row19941Orientation.signs box19941_24_gram258_run0 0 0 1 11 (37951765890127) true = box19941_24_gram258_right := by decide +kernel

private def box19941_24_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram258_left.bind (run row19941Orientation.signs 11 0x543143b553626532324053b4425354b143b140b1b031))).map Grid.toRows)
private def box19941_24_gram259_run0 : Option (Grid 12) := box19941_24_gram259_run0Rows.map Grid.ofRows
private theorem box19941_24_gram259_run0_eq : (box19941_24_gram258_left.bind (run row19941Orientation.signs 11 0x543143b553626532324053b4425354b143b140b1b031)) = box19941_24_gram259_run0 := by decide +kernel

private theorem box19941_24_gram259_run : box19941_24_gram258_left.bind (run row19941Orientation.signs 11 0x543143b553626532324053b4425354b143b140b1b031) = box19941_24_gram259_run0 :=
  box19941_24_gram259_run0_eq

def box19941_24_gram259 : Tree 12 := .close 11 0x543143b553626532324053b4425354b143b140b1b031
private theorem box19941_24_gram259_checked : box19941_24_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram258_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram259_run (by decide +kernel)

private def box19941_24_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram258_right.bind (run row19941Orientation.signs 2 0x43b554b1))).map Grid.toRows)
private def box19941_24_gram260_run0 : Option (Grid 12) := box19941_24_gram260_run0Rows.map Grid.ofRows
private theorem box19941_24_gram260_run0_eq : (box19941_24_gram258_right.bind (run row19941Orientation.signs 2 0x43b554b1)) = box19941_24_gram260_run0 := by decide +kernel

private theorem box19941_24_gram260_run : box19941_24_gram258_right.bind (run row19941Orientation.signs 2 0x43b554b1) = box19941_24_gram260_run0 :=
  box19941_24_gram260_run0_eq

def box19941_24_gram260 : Tree 12 := .close 2 0x43b554b1
private theorem box19941_24_gram260_checked : box19941_24_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram260_run (by decide +kernel)

def box19941_24_gram258 : Tree 12 := .split 5 0x657171b3b7a1a1b443b1 1 11 (37951765890127) box19941_24_gram259 box19941_24_gram260
private theorem box19941_24_gram258_checked : box19941_24_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram254_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram258_run box19941_24_gram258_left_eq box19941_24_gram258_right_eq box19941_24_gram259_checked box19941_24_gram260_checked

def box19941_24_gram254 : Tree 12 := .split 5 0x43b774b1b7a1a1b4b251 4 11 (106133392324145) box19941_24_gram255 box19941_24_gram258
private theorem box19941_24_gram254_checked : box19941_24_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram253_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram254_run box19941_24_gram254_left_eq box19941_24_gram254_right_eq box19941_24_gram255_checked box19941_24_gram258_checked

private def box19941_24_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram253_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_24_gram261_run0 : Option (Grid 12) := box19941_24_gram261_run0Rows.map Grid.ofRows
private theorem box19941_24_gram261_run0_eq : (box19941_24_gram253_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_24_gram261_run0 := by decide +kernel

private theorem box19941_24_gram261_run : box19941_24_gram253_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_24_gram261_run0 :=
  box19941_24_gram261_run0_eq

private def box19941_24_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram261_run0 0 0 4 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram261_left : Option (Grid 12) := box19941_24_gram261_leftRows.map Grid.ofRows
private theorem box19941_24_gram261_left_eq : splitChild? row19941Orientation.signs box19941_24_gram261_run0 0 0 4 11 (106133392324145) false = box19941_24_gram261_left := by decide +kernel

private def box19941_24_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram261_run0 0 0 4 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram261_right : Option (Grid 12) := box19941_24_gram261_rightRows.map Grid.ofRows
private theorem box19941_24_gram261_right_eq : splitChild? row19941Orientation.signs box19941_24_gram261_run0 0 0 4 11 (106133392324145) true = box19941_24_gram261_right := by decide +kernel

private def box19941_24_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram261_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram262_run0 : Option (Grid 12) := box19941_24_gram262_run0Rows.map Grid.ofRows
private theorem box19941_24_gram262_run0_eq : (box19941_24_gram261_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram262_run0 := by decide +kernel

private theorem box19941_24_gram262_run : box19941_24_gram261_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram262_run0 :=
  box19941_24_gram262_run0_eq

private def box19941_24_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram262_run0 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram262_left : Option (Grid 12) := box19941_24_gram262_leftRows.map Grid.ofRows
private theorem box19941_24_gram262_left_eq : splitChild? row19941Orientation.signs box19941_24_gram262_run0 0 0 1 11 (60678974701466) false = box19941_24_gram262_left := by decide +kernel

private def box19941_24_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram262_run0 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram262_right : Option (Grid 12) := box19941_24_gram262_rightRows.map Grid.ofRows
private theorem box19941_24_gram262_right_eq : splitChild? row19941Orientation.signs box19941_24_gram262_run0 0 0 1 11 (60678974701466) true = box19941_24_gram262_right := by decide +kernel

private def box19941_24_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram262_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1b051))).map Grid.toRows)
private def box19941_24_gram263_run0 : Option (Grid 12) := box19941_24_gram263_run0Rows.map Grid.ofRows
private theorem box19941_24_gram263_run0_eq : (box19941_24_gram262_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1b051)) = box19941_24_gram263_run0 := by decide +kernel

private theorem box19941_24_gram263_run : box19941_24_gram262_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1b051) = box19941_24_gram263_run0 :=
  box19941_24_gram263_run0_eq

def box19941_24_gram263 : Tree 12 := .close 5 0x10b3b07370b1b7a1b051
private theorem box19941_24_gram263_checked : box19941_24_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram262_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram263_run (by decide +kernel)

private def box19941_24_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram262_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1a1b4b051))).map Grid.toRows)
private def box19941_24_gram264_run0 : Option (Grid 12) := box19941_24_gram264_run0Rows.map Grid.ofRows
private theorem box19941_24_gram264_run0_eq : (box19941_24_gram262_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1a1b4b051)) = box19941_24_gram264_run0 := by decide +kernel

private theorem box19941_24_gram264_run : box19941_24_gram262_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1a1b4b051) = box19941_24_gram264_run0 :=
  box19941_24_gram264_run0_eq

def box19941_24_gram264 : Tree 12 := .close 5 0xb07370b1b7a1a1b4b051
private theorem box19941_24_gram264_checked : box19941_24_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram264_run (by decide +kernel)

def box19941_24_gram262 : Tree 12 := .split 1 0xa1b4 1 11 (60678974701466) box19941_24_gram263 box19941_24_gram264
private theorem box19941_24_gram262_checked : box19941_24_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram261_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram262_run box19941_24_gram262_left_eq box19941_24_gram262_right_eq box19941_24_gram263_checked box19941_24_gram264_checked

private def box19941_24_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram261_right.bind (run row19941Orientation.signs 7 0x71b575b474b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_24_gram265_run0 : Option (Grid 12) := box19941_24_gram265_run0Rows.map Grid.ofRows
private theorem box19941_24_gram265_run0_eq : (box19941_24_gram261_right.bind (run row19941Orientation.signs 7 0x71b575b474b1b7a174baa1b454b1)) = box19941_24_gram265_run0 := by decide +kernel

private theorem box19941_24_gram265_run : box19941_24_gram261_right.bind (run row19941Orientation.signs 7 0x71b575b474b1b7a174baa1b454b1) = box19941_24_gram265_run0 :=
  box19941_24_gram265_run0_eq

def box19941_24_gram265 : Tree 12 := .close 7 0x71b575b474b1b7a174baa1b454b1
private theorem box19941_24_gram265_checked : box19941_24_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram261_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram265_run (by decide +kernel)

def box19941_24_gram261 : Tree 12 := .split 1 0xb731 4 11 (106133392324145) box19941_24_gram262 box19941_24_gram265
private theorem box19941_24_gram261_checked : box19941_24_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram253_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram261_run box19941_24_gram261_left_eq box19941_24_gram261_right_eq box19941_24_gram262_checked box19941_24_gram265_checked

def box19941_24_gram253 : Tree 12 := .split 0 0x0 1 11 (49315370295797) box19941_24_gram254 box19941_24_gram261
private theorem box19941_24_gram253_checked : box19941_24_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram243_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram253_run box19941_24_gram253_left_eq box19941_24_gram253_right_eq box19941_24_gram254_checked box19941_24_gram261_checked

def box19941_24_gram243 : Tree 12 := .split 0 0x0 4 11 (94769787918475) box19941_24_gram244 box19941_24_gram253
private theorem box19941_24_gram243_checked : box19941_24_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram243_run box19941_24_gram243_left_eq box19941_24_gram243_right_eq box19941_24_gram244_checked box19941_24_gram253_checked

private def box19941_24_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram242_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231))).map Grid.toRows)
private def box19941_24_gram266_run0 : Option (Grid 12) := box19941_24_gram266_run0Rows.map Grid.ofRows
private theorem box19941_24_gram266_run0_eq : (box19941_24_gram242_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231)) = box19941_24_gram266_run0 := by decide +kernel

private theorem box19941_24_gram266_run : box19941_24_gram242_right.bind (run row19941Orientation.signs 7 0x312032b5b210b031b083b052b231) = box19941_24_gram266_run0 :=
  box19941_24_gram266_run0_eq

def box19941_24_gram266 : Tree 12 := .close 7 0x312032b5b210b031b083b052b231
private theorem box19941_24_gram266_checked : box19941_24_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram266_run (by decide +kernel)

def box19941_24_gram242 : Tree 12 := .split 0 0x0 3 11 (-94769787918477) box19941_24_gram243 box19941_24_gram266
private theorem box19941_24_gram242_checked : box19941_24_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram242_run box19941_24_gram242_left_eq box19941_24_gram242_right_eq box19941_24_gram243_checked box19941_24_gram266_checked

def box19941_24_gram224 : Tree 12 := .split 0 0x0 4 11 (72042579107136) box19941_24_gram225 box19941_24_gram242
theorem box19941_24_gram224_checked : box19941_24_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram224_run box19941_24_gram224_left_eq box19941_24_gram224_right_eq box19941_24_gram225_checked box19941_24_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
