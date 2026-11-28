module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram114_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_9_gram218_run0 : Option (Grid 12) := box27679_9_gram218_run0Rows.map Grid.ofRows
private theorem box27679_9_gram218_run0_eq : (box27679_9_gram114_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_9_gram218_run0 := by decide +kernel

private theorem box27679_9_gram218_run : box27679_9_gram114_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_9_gram218_run0 :=
  box27679_9_gram218_run0_eq

private def box27679_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram218_run0 0 0 1 7 (-61211255911231) false).map Grid.toRows)
private def box27679_9_gram218_left : Option (Grid 12) := box27679_9_gram218_leftRows.map Grid.ofRows
private theorem box27679_9_gram218_left_eq : splitChild? row27679Orientation.signs box27679_9_gram218_run0 0 0 1 7 (-61211255911231) false = box27679_9_gram218_left := by decide +kernel

private def box27679_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram218_run0 0 0 1 7 (-61211255911231) true).map Grid.toRows)
private def box27679_9_gram218_right : Option (Grid 12) := box27679_9_gram218_rightRows.map Grid.ofRows
private theorem box27679_9_gram218_right_eq : splitChild? row27679Orientation.signs box27679_9_gram218_run0 0 0 1 7 (-61211255911231) true = box27679_9_gram218_right := by decide +kernel

private theorem box27679_9_gram219_run : box27679_9_gram218_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram218_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram218_left

private def box27679_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram218_left 0 0 3 4 (186312251512098) false).map Grid.toRows)
private def box27679_9_gram219_left : Option (Grid 12) := box27679_9_gram219_leftRows.map Grid.ofRows
private theorem box27679_9_gram219_left_eq : splitChild? row27679Orientation.signs box27679_9_gram218_left 0 0 3 4 (186312251512098) false = box27679_9_gram219_left := by decide +kernel

private def box27679_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram218_left 0 0 3 4 (186312251512098) true).map Grid.toRows)
private def box27679_9_gram219_right : Option (Grid 12) := box27679_9_gram219_rightRows.map Grid.ofRows
private theorem box27679_9_gram219_right_eq : splitChild? row27679Orientation.signs box27679_9_gram218_left 0 0 3 4 (186312251512098) true = box27679_9_gram219_right := by decide +kernel

private theorem box27679_9_gram220_run : box27679_9_gram219_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram219_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram219_left

private def box27679_9_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram219_left 0 0 1 7 (-80158180435889) false).map Grid.toRows)
private def box27679_9_gram220_left : Option (Grid 12) := box27679_9_gram220_leftRows.map Grid.ofRows
private theorem box27679_9_gram220_left_eq : splitChild? row27679Orientation.signs box27679_9_gram219_left 0 0 1 7 (-80158180435889) false = box27679_9_gram220_left := by decide +kernel

private def box27679_9_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram219_left 0 0 1 7 (-80158180435889) true).map Grid.toRows)
private def box27679_9_gram220_right : Option (Grid 12) := box27679_9_gram220_rightRows.map Grid.ofRows
private theorem box27679_9_gram220_right_eq : splitChild? row27679Orientation.signs box27679_9_gram219_left 0 0 1 7 (-80158180435889) true = box27679_9_gram220_right := by decide +kernel

private theorem box27679_9_gram221_run : box27679_9_gram220_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram220_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram220_left

private def box27679_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram220_left 0 0 3 4 (176508592264215) false).map Grid.toRows)
private def box27679_9_gram221_left : Option (Grid 12) := box27679_9_gram221_leftRows.map Grid.ofRows
private theorem box27679_9_gram221_left_eq : splitChild? row27679Orientation.signs box27679_9_gram220_left 0 0 3 4 (176508592264215) false = box27679_9_gram221_left := by decide +kernel

private def box27679_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram220_left 0 0 3 4 (176508592264215) true).map Grid.toRows)
private def box27679_9_gram221_right : Option (Grid 12) := box27679_9_gram221_rightRows.map Grid.ofRows
private theorem box27679_9_gram221_right_eq : splitChild? row27679Orientation.signs box27679_9_gram220_left 0 0 3 4 (176508592264215) true = box27679_9_gram221_right := by decide +kernel

private def box27679_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram221_left.bind (run row27679Orientation.signs 10 0x98319140b1938193b08398439143904380434031))).map Grid.toRows)
private def box27679_9_gram222_run0 : Option (Grid 12) := box27679_9_gram222_run0Rows.map Grid.ofRows
private theorem box27679_9_gram222_run0_eq : (box27679_9_gram221_left.bind (run row27679Orientation.signs 10 0x98319140b1938193b08398439143904380434031)) = box27679_9_gram222_run0 := by decide +kernel

private theorem box27679_9_gram222_run : box27679_9_gram221_left.bind (run row27679Orientation.signs 10 0x98319140b1938193b08398439143904380434031) = box27679_9_gram222_run0 :=
  box27679_9_gram222_run0_eq

private def box27679_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram222_run0 0 0 1 7 (-89631642698218) false).map Grid.toRows)
private def box27679_9_gram222_left : Option (Grid 12) := box27679_9_gram222_leftRows.map Grid.ofRows
private theorem box27679_9_gram222_left_eq : splitChild? row27679Orientation.signs box27679_9_gram222_run0 0 0 1 7 (-89631642698218) false = box27679_9_gram222_left := by decide +kernel

private def box27679_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram222_run0 0 0 1 7 (-89631642698218) true).map Grid.toRows)
private def box27679_9_gram222_right : Option (Grid 12) := box27679_9_gram222_rightRows.map Grid.ofRows
private theorem box27679_9_gram222_right_eq : splitChild? row27679Orientation.signs box27679_9_gram222_run0 0 0 1 7 (-89631642698218) true = box27679_9_gram222_right := by decide +kernel

private def box27679_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram222_left.bind (run row27679Orientation.signs 20 0x75bab57175bab571a39775637632b781b1903270b184b0847031b490a387b084847397417341b490))).map Grid.toRows)
private def box27679_9_gram223_run0 : Option (Grid 12) := box27679_9_gram223_run0Rows.map Grid.ofRows
private theorem box27679_9_gram223_run0_eq : (box27679_9_gram222_left.bind (run row27679Orientation.signs 20 0x75bab57175bab571a39775637632b781b1903270b184b0847031b490a387b084847397417341b490)) = box27679_9_gram223_run0 := by decide +kernel

private theorem box27679_9_gram223_run : box27679_9_gram222_left.bind (run row27679Orientation.signs 20 0x75bab57175bab571a39775637632b781b1903270b184b0847031b490a387b084847397417341b490) = box27679_9_gram223_run0 :=
  box27679_9_gram223_run0_eq

private def box27679_9_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram223_run0 0 0 3 4 (171606762640273) false).map Grid.toRows)
private def box27679_9_gram223_left : Option (Grid 12) := box27679_9_gram223_leftRows.map Grid.ofRows
private theorem box27679_9_gram223_left_eq : splitChild? row27679Orientation.signs box27679_9_gram223_run0 0 0 3 4 (171606762640273) false = box27679_9_gram223_left := by decide +kernel

private def box27679_9_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram223_run0 0 0 3 4 (171606762640273) true).map Grid.toRows)
private def box27679_9_gram223_right : Option (Grid 12) := box27679_9_gram223_rightRows.map Grid.ofRows
private theorem box27679_9_gram223_right_eq : splitChild? row27679Orientation.signs box27679_9_gram223_run0 0 0 3 4 (171606762640273) true = box27679_9_gram223_right := by decide +kernel

private def box27679_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram223_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a7759652965273b5719571b790b190927075ba7596b0847632b781b57195719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031))).map Grid.toRows)
private def box27679_9_gram224_run0 : Option (Grid 12) := box27679_9_gram224_run0Rows.map Grid.ofRows
private theorem box27679_9_gram224_run0_eq : (box27679_9_gram223_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a7759652965273b5719571b790b190927075ba7596b0847632b781b57195719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031)) = box27679_9_gram224_run0 := by decide +kernel

private def box27679_9_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram224_run0.bind (run row27679Orientation.signs 5 0x7352537175bab5a77596))).map Grid.toRows)
private def box27679_9_gram224_run32 : Option (Grid 12) := box27679_9_gram224_run32Rows.map Grid.ofRows
private theorem box27679_9_gram224_run32_eq : (box27679_9_gram224_run0.bind (run row27679Orientation.signs 5 0x7352537175bab5a77596)) = box27679_9_gram224_run32 := by decide +kernel

private theorem box27679_9_gram224_run : box27679_9_gram223_left.bind (run row27679Orientation.signs 37 0x7352537175bab5a7759652965273b5719571b790b190927075ba7596b0847632b781b57195719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031) = box27679_9_gram224_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x7352537175bab5a7759652965273b5719571b790b190927075ba7596b0847632b781b57195719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031 box27679_9_gram224_run0_eq (box27679_9_gram224_run32_eq)

def box27679_9_gram224 : Tree 12 := .close 37 0x7352537175bab5a7759652965273b5719571b790b190927075ba7596b0847632b781b57195719741b790b490b1903270974075bab184b084819384739843914390438043b57170414031
private theorem box27679_9_gram224_checked : box27679_9_gram224.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram223_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram224_run (by decide +kernel)

private def box27679_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram223_right.bind (run row27679Orientation.signs 32 0xb1a7a187a895a965a165b184a6737632b78195718571b490b19032808270813075baa1b8a8976197a387a365b784b184b08481939183a973a67384737563984397439143904380437043b57173414031))).map Grid.toRows)
private def box27679_9_gram225_run0 : Option (Grid 12) := box27679_9_gram225_run0Rows.map Grid.ofRows
private theorem box27679_9_gram225_run0_eq : (box27679_9_gram223_right.bind (run row27679Orientation.signs 32 0xb1a7a187a895a965a165b184a6737632b78195718571b490b19032808270813075baa1b8a8976197a387a365b784b184b08481939183a973a67384737563984397439143904380437043b57173414031)) = box27679_9_gram225_run0 := by decide +kernel

private def box27679_9_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram225_run0.bind (run row27679Orientation.signs 8 0xb1a7a187a895a965a165b184a6737632))).map Grid.toRows)
private def box27679_9_gram225_run32 : Option (Grid 12) := box27679_9_gram225_run32Rows.map Grid.ofRows
private theorem box27679_9_gram225_run32_eq : (box27679_9_gram225_run0.bind (run row27679Orientation.signs 8 0xb1a7a187a895a965a165b184a6737632)) = box27679_9_gram225_run32 := by decide +kernel

private theorem box27679_9_gram225_run : box27679_9_gram223_right.bind (run row27679Orientation.signs 40 0xb1a7a187a895a965a165b184a6737632b78195718571b490b19032808270813075baa1b8a8976197a387a365b784b184b08481939183a973a67384737563984397439143904380437043b57173414031) = box27679_9_gram225_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0xb1a7a187a895a965a165b184a6737632b78195718571b490b19032808270813075baa1b8a8976197a387a365b784b184b08481939183a973a67384737563984397439143904380437043b57173414031 box27679_9_gram225_run0_eq (box27679_9_gram225_run32_eq)

def box27679_9_gram225 : Tree 12 := .close 40 0xb1a7a187a895a965a165b184a6737632b78195718571b490b19032808270813075baa1b8a8976197a387a365b784b184b08481939183a973a67384737563984397439143904380437043b57173414031
private theorem box27679_9_gram225_checked : box27679_9_gram225.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram223_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram225_run (by decide +kernel)

def box27679_9_gram223 : Tree 12 := .split 20 0x75bab57175bab571a39775637632b781b1903270b184b0847031b490a387b084847397417341b490 3 4 (171606762640273) box27679_9_gram224 box27679_9_gram225
private theorem box27679_9_gram223_checked : box27679_9_gram223.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram222_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram223_run box27679_9_gram223_left_eq box27679_9_gram223_right_eq box27679_9_gram224_checked box27679_9_gram225_checked

private def box27679_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram222_right.bind (run row27679Orientation.signs 32 0x976161a5a673a371a3b8a187a165a673a871a371a187a165a873a673a371a165a673a371a365a165a673617376323270a1737031a1b8a897a397a387b1848473974173419731b490))).map Grid.toRows)
private def box27679_9_gram226_run0 : Option (Grid 12) := box27679_9_gram226_run0Rows.map Grid.ofRows
private theorem box27679_9_gram226_run0_eq : (box27679_9_gram222_right.bind (run row27679Orientation.signs 32 0x976161a5a673a371a3b8a187a165a673a871a371a187a165a873a673a371a165a673a371a365a165a673617376323270a1737031a1b8a897a397a387b1848473974173419731b490)) = box27679_9_gram226_run0 := by decide +kernel

private def box27679_9_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram226_run0.bind (run row27679Orientation.signs 4 0x976161a5a673a371))).map Grid.toRows)
private def box27679_9_gram226_run32 : Option (Grid 12) := box27679_9_gram226_run32Rows.map Grid.ofRows
private theorem box27679_9_gram226_run32_eq : (box27679_9_gram226_run0.bind (run row27679Orientation.signs 4 0x976161a5a673a371)) = box27679_9_gram226_run32 := by decide +kernel

private theorem box27679_9_gram226_run : box27679_9_gram222_right.bind (run row27679Orientation.signs 36 0x976161a5a673a371a3b8a187a165a673a871a371a187a165a873a673a371a165a673a371a365a165a673617376323270a1737031a1b8a897a397a387b1848473974173419731b490) = box27679_9_gram226_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x976161a5a673a371a3b8a187a165a673a871a371a187a165a873a673a371a165a673a371a365a165a673617376323270a1737031a1b8a897a397a387b1848473974173419731b490 box27679_9_gram226_run0_eq (box27679_9_gram226_run32_eq)

def box27679_9_gram226 : Tree 12 := .close 36 0x976161a5a673a371a3b8a187a165a673a871a371a187a165a873a673a371a165a673a371a365a165a673617376323270a1737031a1b8a897a397a387b1848473974173419731b490
private theorem box27679_9_gram226_checked : box27679_9_gram226.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram222_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram226_run (by decide +kernel)

def box27679_9_gram222 : Tree 12 := .split 10 0x98319140b1938193b08398439143904380434031 1 7 (-89631642698218) box27679_9_gram223 box27679_9_gram226
private theorem box27679_9_gram222_checked : box27679_9_gram222.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram221_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram222_run box27679_9_gram222_left_eq box27679_9_gram222_right_eq box27679_9_gram223_checked box27679_9_gram226_checked

private def box27679_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram221_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_9_gram227_run0 : Option (Grid 12) := box27679_9_gram227_run0Rows.map Grid.ofRows
private theorem box27679_9_gram227_run0_eq : (box27679_9_gram221_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_9_gram227_run0 := by decide +kernel

private theorem box27679_9_gram227_run : box27679_9_gram221_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_9_gram227_run0 :=
  box27679_9_gram227_run0_eq

def box27679_9_gram227 : Tree 12 := .close 1 0x7043
private theorem box27679_9_gram227_checked : box27679_9_gram227.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram221_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram227_run (by decide +kernel)

def box27679_9_gram221 : Tree 12 := .split 0 0x0 3 4 (176508592264215) box27679_9_gram222 box27679_9_gram227
private theorem box27679_9_gram221_checked : box27679_9_gram221.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram220_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram221_run box27679_9_gram221_left_eq box27679_9_gram221_right_eq box27679_9_gram222_checked box27679_9_gram227_checked

private def box27679_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram220_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_9_gram228_run0 : Option (Grid 12) := box27679_9_gram228_run0Rows.map Grid.ofRows
private theorem box27679_9_gram228_run0_eq : (box27679_9_gram220_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_9_gram228_run0 := by decide +kernel

private theorem box27679_9_gram228_run : box27679_9_gram220_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_9_gram228_run0 :=
  box27679_9_gram228_run0_eq

private def box27679_9_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram228_run0 0 0 3 4 (176508592264215) false).map Grid.toRows)
private def box27679_9_gram228_left : Option (Grid 12) := box27679_9_gram228_leftRows.map Grid.ofRows
private theorem box27679_9_gram228_left_eq : splitChild? row27679Orientation.signs box27679_9_gram228_run0 0 0 3 4 (176508592264215) false = box27679_9_gram228_left := by decide +kernel

private def box27679_9_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram228_run0 0 0 3 4 (176508592264215) true).map Grid.toRows)
private def box27679_9_gram228_right : Option (Grid 12) := box27679_9_gram228_rightRows.map Grid.ofRows
private theorem box27679_9_gram228_right_eq : splitChild? row27679Orientation.signs box27679_9_gram228_run0 0 0 3 4 (176508592264215) true = box27679_9_gram228_right := by decide +kernel

private def box27679_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram228_left.bind (run row27679Orientation.signs 12 0xa8b7b184b084b7818430b193819398439143904380434031))).map Grid.toRows)
private def box27679_9_gram229_run0 : Option (Grid 12) := box27679_9_gram229_run0Rows.map Grid.ofRows
private theorem box27679_9_gram229_run0_eq : (box27679_9_gram228_left.bind (run row27679Orientation.signs 12 0xa8b7b184b084b7818430b193819398439143904380434031)) = box27679_9_gram229_run0 := by decide +kernel

private theorem box27679_9_gram229_run : box27679_9_gram228_left.bind (run row27679Orientation.signs 12 0xa8b7b184b084b7818430b193819398439143904380434031) = box27679_9_gram229_run0 :=
  box27679_9_gram229_run0_eq

private def box27679_9_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram229_run0 0 0 1 7 (-70684718173560) false).map Grid.toRows)
private def box27679_9_gram229_left : Option (Grid 12) := box27679_9_gram229_leftRows.map Grid.ofRows
private theorem box27679_9_gram229_left_eq : splitChild? row27679Orientation.signs box27679_9_gram229_run0 0 0 1 7 (-70684718173560) false = box27679_9_gram229_left := by decide +kernel

private def box27679_9_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram229_run0 0 0 1 7 (-70684718173560) true).map Grid.toRows)
private def box27679_9_gram229_right : Option (Grid 12) := box27679_9_gram229_rightRows.map Grid.ofRows
private theorem box27679_9_gram229_right_eq : splitChild? row27679Orientation.signs box27679_9_gram229_run0 0 0 1 7 (-70684718173560) true = box27679_9_gram229_right := by decide +kernel

private def box27679_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram229_left.bind (run row27679Orientation.signs 24 0x97619731763161a5a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b7819741734170417031))).map Grid.toRows)
private def box27679_9_gram230_run0 : Option (Grid 12) := box27679_9_gram230_run0Rows.map Grid.ofRows
private theorem box27679_9_gram230_run0_eq : (box27679_9_gram229_left.bind (run row27679Orientation.signs 24 0x97619731763161a5a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b7819741734170417031)) = box27679_9_gram230_run0 := by decide +kernel

private theorem box27679_9_gram230_run : box27679_9_gram229_left.bind (run row27679Orientation.signs 24 0x97619731763161a5a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b7819741734170417031) = box27679_9_gram230_run0 :=
  box27679_9_gram230_run0_eq

def box27679_9_gram230 : Tree 12 := .close 24 0x97619731763161a5a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b7819741734170417031
private theorem box27679_9_gram230_checked : box27679_9_gram230.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram229_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram230_run (by decide +kernel)

private def box27679_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram229_right.bind (run row27679Orientation.signs 29 0x706276a1a671a65160b9a18761a5a165b084b673a673617376327031b4903270a3b8a8b7a397a187b784b0848473b7819741734197317031b490))).map Grid.toRows)
private def box27679_9_gram231_run0 : Option (Grid 12) := box27679_9_gram231_run0Rows.map Grid.ofRows
private theorem box27679_9_gram231_run0_eq : (box27679_9_gram229_right.bind (run row27679Orientation.signs 29 0x706276a1a671a65160b9a18761a5a165b084b673a673617376327031b4903270a3b8a8b7a397a187b784b0848473b7819741734197317031b490)) = box27679_9_gram231_run0 := by decide +kernel

private theorem box27679_9_gram231_run : box27679_9_gram229_right.bind (run row27679Orientation.signs 29 0x706276a1a671a65160b9a18761a5a165b084b673a673617376327031b4903270a3b8a8b7a397a187b784b0848473b7819741734197317031b490) = box27679_9_gram231_run0 :=
  box27679_9_gram231_run0_eq

def box27679_9_gram231 : Tree 12 := .close 29 0x706276a1a671a65160b9a18761a5a165b084b673a673617376327031b4903270a3b8a8b7a397a187b784b0848473b7819741734197317031b490
private theorem box27679_9_gram231_checked : box27679_9_gram231.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram229_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram231_run (by decide +kernel)

def box27679_9_gram229 : Tree 12 := .split 12 0xa8b7b184b084b7818430b193819398439143904380434031 1 7 (-70684718173560) box27679_9_gram230 box27679_9_gram231
private theorem box27679_9_gram229_checked : box27679_9_gram229.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram228_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram229_run box27679_9_gram229_left_eq box27679_9_gram229_right_eq box27679_9_gram230_checked box27679_9_gram231_checked

private def box27679_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram228_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_9_gram232_run0 : Option (Grid 12) := box27679_9_gram232_run0Rows.map Grid.ofRows
private theorem box27679_9_gram232_run0_eq : (box27679_9_gram228_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_9_gram232_run0 := by decide +kernel

private theorem box27679_9_gram232_run : box27679_9_gram228_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_9_gram232_run0 :=
  box27679_9_gram232_run0_eq

def box27679_9_gram232 : Tree 12 := .close 1 0x7043
private theorem box27679_9_gram232_checked : box27679_9_gram232.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram228_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram232_run (by decide +kernel)

def box27679_9_gram228 : Tree 12 := .split 1 0x7341 3 4 (176508592264215) box27679_9_gram229 box27679_9_gram232
private theorem box27679_9_gram228_checked : box27679_9_gram228.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram220_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram228_run box27679_9_gram228_left_eq box27679_9_gram228_right_eq box27679_9_gram229_checked box27679_9_gram232_checked

def box27679_9_gram220 : Tree 12 := .split 0 0x0 1 7 (-80158180435889) box27679_9_gram221 box27679_9_gram228
private theorem box27679_9_gram220_checked : box27679_9_gram220.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram219_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram220_run box27679_9_gram220_left_eq box27679_9_gram220_right_eq box27679_9_gram221_checked box27679_9_gram228_checked

private def box27679_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram219_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_9_gram233_run0 : Option (Grid 12) := box27679_9_gram233_run0Rows.map Grid.ofRows
private theorem box27679_9_gram233_run0_eq : (box27679_9_gram219_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_9_gram233_run0 := by decide +kernel

private theorem box27679_9_gram233_run : box27679_9_gram219_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_9_gram233_run0 :=
  box27679_9_gram233_run0_eq

def box27679_9_gram233 : Tree 12 := .close 1 0x7043
private theorem box27679_9_gram233_checked : box27679_9_gram233.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram219_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram233_run (by decide +kernel)

def box27679_9_gram219 : Tree 12 := .split 0 0x0 3 4 (186312251512098) box27679_9_gram220 box27679_9_gram233
private theorem box27679_9_gram219_checked : box27679_9_gram219.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram218_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram219_run box27679_9_gram219_left_eq box27679_9_gram219_right_eq box27679_9_gram220_checked box27679_9_gram233_checked

private def box27679_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram218_right.bind (run row27679Orientation.signs 17 0x213032707032327070323270a8b7b7817031b184b1938193b7839843914343717341))).map Grid.toRows)
private def box27679_9_gram234_run0 : Option (Grid 12) := box27679_9_gram234_run0Rows.map Grid.ofRows
private theorem box27679_9_gram234_run0_eq : (box27679_9_gram218_right.bind (run row27679Orientation.signs 17 0x213032707032327070323270a8b7b7817031b184b1938193b7839843914343717341)) = box27679_9_gram234_run0 := by decide +kernel

private theorem box27679_9_gram234_run : box27679_9_gram218_right.bind (run row27679Orientation.signs 17 0x213032707032327070323270a8b7b7817031b184b1938193b7839843914343717341) = box27679_9_gram234_run0 :=
  box27679_9_gram234_run0_eq

private def box27679_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram234_run0 0 0 1 7 (-42264331386573) false).map Grid.toRows)
private def box27679_9_gram234_left : Option (Grid 12) := box27679_9_gram234_leftRows.map Grid.ofRows
private theorem box27679_9_gram234_left_eq : splitChild? row27679Orientation.signs box27679_9_gram234_run0 0 0 1 7 (-42264331386573) false = box27679_9_gram234_left := by decide +kernel

private def box27679_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram234_run0 0 0 1 7 (-42264331386573) true).map Grid.toRows)
private def box27679_9_gram234_right : Option (Grid 12) := box27679_9_gram234_rightRows.map Grid.ofRows
private theorem box27679_9_gram234_right_eq : splitChild? row27679Orientation.signs box27679_9_gram234_run0 0 0 1 7 (-42264331386573) true = box27679_9_gram234_right := by decide +kernel

private def box27679_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram234_left.bind (run row27679Orientation.signs 31 0x763276a1a671a6513210a18761a5a165a67361732173763221303210a3b8a8b7a3972173b781974121303210a187b1848473817321739743914343717341))).map Grid.toRows)
private def box27679_9_gram235_run0 : Option (Grid 12) := box27679_9_gram235_run0Rows.map Grid.ofRows
private theorem box27679_9_gram235_run0_eq : (box27679_9_gram234_left.bind (run row27679Orientation.signs 31 0x763276a1a671a6513210a18761a5a165a67361732173763221303210a3b8a8b7a3972173b781974121303210a187b1848473817321739743914343717341)) = box27679_9_gram235_run0 := by decide +kernel

private theorem box27679_9_gram235_run : box27679_9_gram234_left.bind (run row27679Orientation.signs 31 0x763276a1a671a6513210a18761a5a165a67361732173763221303210a3b8a8b7a3972173b781974121303210a187b1848473817321739743914343717341) = box27679_9_gram235_run0 :=
  box27679_9_gram235_run0_eq

def box27679_9_gram235 : Tree 12 := .close 31 0x763276a1a671a6513210a18761a5a165a67361732173763221303210a3b8a8b7a3972173b781974121303210a187b1848473817321739743914343717341
private theorem box27679_9_gram235_checked : box27679_9_gram235.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram234_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram235_run (by decide +kernel)

private def box27679_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram234_right.bind (run row27679Orientation.signs 2 0x80438471))).map Grid.toRows)
private def box27679_9_gram236_run0 : Option (Grid 12) := box27679_9_gram236_run0Rows.map Grid.ofRows
private theorem box27679_9_gram236_run0_eq : (box27679_9_gram234_right.bind (run row27679Orientation.signs 2 0x80438471)) = box27679_9_gram236_run0 := by decide +kernel

private theorem box27679_9_gram236_run : box27679_9_gram234_right.bind (run row27679Orientation.signs 2 0x80438471) = box27679_9_gram236_run0 :=
  box27679_9_gram236_run0_eq

def box27679_9_gram236 : Tree 12 := .close 2 0x80438471
private theorem box27679_9_gram236_checked : box27679_9_gram236.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram234_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram236_run (by decide +kernel)

def box27679_9_gram234 : Tree 12 := .split 17 0x213032707032327070323270a8b7b7817031b184b1938193b7839843914343717341 1 7 (-42264331386573) box27679_9_gram235 box27679_9_gram236
private theorem box27679_9_gram234_checked : box27679_9_gram234.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram218_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram234_run box27679_9_gram234_left_eq box27679_9_gram234_right_eq box27679_9_gram235_checked box27679_9_gram236_checked

def box27679_9_gram218 : Tree 12 := .split 1 0xb384 1 7 (-61211255911231) box27679_9_gram219 box27679_9_gram234
theorem box27679_9_gram218_checked : box27679_9_gram218.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram114_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram218_run box27679_9_gram218_left_eq box27679_9_gram218_right_eq box27679_9_gram219_checked box27679_9_gram234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
