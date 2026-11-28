module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

/-! # Gram checks for row 17606 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram24_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_15_gram25_run0 : Option (Grid 12) := box17606_15_gram25_run0Rows.map Grid.ofRows
private theorem box17606_15_gram25_run0_eq : (box17606_15_gram24_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_15_gram25_run0 := by decide +kernel

private theorem box17606_15_gram25_run : box17606_15_gram24_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_15_gram25_run0 :=
  box17606_15_gram25_run0_eq

private def box17606_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram25_run0 0 0 1 5 (165712614131302) false).map Grid.toRows)
private def box17606_15_gram25_left : Option (Grid 12) := box17606_15_gram25_leftRows.map Grid.ofRows
private theorem box17606_15_gram25_left_eq : splitChild? row17606Orientation.signs box17606_15_gram25_run0 0 0 1 5 (165712614131302) false = box17606_15_gram25_left := by decide +kernel

private def box17606_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram25_run0 0 0 1 5 (165712614131302) true).map Grid.toRows)
private def box17606_15_gram25_right : Option (Grid 12) := box17606_15_gram25_rightRows.map Grid.ofRows
private theorem box17606_15_gram25_right_eq : splitChild? row17606Orientation.signs box17606_15_gram25_run0 0 0 1 5 (165712614131302) true = box17606_15_gram25_right := by decide +kernel

private def box17606_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram25_left.bind (run row17606Orientation.signs 1 0xb154))).map Grid.toRows)
private def box17606_15_gram26_run0 : Option (Grid 12) := box17606_15_gram26_run0Rows.map Grid.ofRows
private theorem box17606_15_gram26_run0_eq : (box17606_15_gram25_left.bind (run row17606Orientation.signs 1 0xb154)) = box17606_15_gram26_run0 := by decide +kernel

private theorem box17606_15_gram26_run : box17606_15_gram25_left.bind (run row17606Orientation.signs 1 0xb154) = box17606_15_gram26_run0 :=
  box17606_15_gram26_run0_eq

private def box17606_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram26_run0 0 0 0 5 (143719492372233) false).map Grid.toRows)
private def box17606_15_gram26_left : Option (Grid 12) := box17606_15_gram26_leftRows.map Grid.ofRows
private theorem box17606_15_gram26_left_eq : splitChild? row17606Orientation.signs box17606_15_gram26_run0 0 0 0 5 (143719492372233) false = box17606_15_gram26_left := by decide +kernel

private def box17606_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram26_run0 0 0 0 5 (143719492372233) true).map Grid.toRows)
private def box17606_15_gram26_right : Option (Grid 12) := box17606_15_gram26_rightRows.map Grid.ofRows
private theorem box17606_15_gram26_right_eq : splitChild? row17606Orientation.signs box17606_15_gram26_run0 0 0 0 5 (143719492372233) true = box17606_15_gram26_right := by decide +kernel

private def box17606_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram26_left.bind (run row17606Orientation.signs 10 0x82b1321092659560956292602130321060522150))).map Grid.toRows)
private def box17606_15_gram27_run0 : Option (Grid 12) := box17606_15_gram27_run0Rows.map Grid.ofRows
private theorem box17606_15_gram27_run0_eq : (box17606_15_gram26_left.bind (run row17606Orientation.signs 10 0x82b1321092659560956292602130321060522150)) = box17606_15_gram27_run0 := by decide +kernel

private theorem box17606_15_gram27_run : box17606_15_gram26_left.bind (run row17606Orientation.signs 10 0x82b1321092659560956292602130321060522150) = box17606_15_gram27_run0 :=
  box17606_15_gram27_run0_eq

private def box17606_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram27_run0 0 0 1 5 (143719492372233) false).map Grid.toRows)
private def box17606_15_gram27_left : Option (Grid 12) := box17606_15_gram27_leftRows.map Grid.ofRows
private theorem box17606_15_gram27_left_eq : splitChild? row17606Orientation.signs box17606_15_gram27_run0 0 0 1 5 (143719492372233) false = box17606_15_gram27_left := by decide +kernel

private def box17606_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram27_run0 0 0 1 5 (143719492372233) true).map Grid.toRows)
private def box17606_15_gram27_right : Option (Grid 12) := box17606_15_gram27_rightRows.map Grid.ofRows
private theorem box17606_15_gram27_right_eq : splitChild? row17606Orientation.signs box17606_15_gram27_run0 0 0 1 5 (143719492372233) true = box17606_15_gram27_right := by decide +kernel

private def box17606_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram27_left.bind (run row17606Orientation.signs 11 0x324085b14321a395b154425342514051852121505310))).map Grid.toRows)
private def box17606_15_gram28_run0 : Option (Grid 12) := box17606_15_gram28_run0Rows.map Grid.ofRows
private theorem box17606_15_gram28_run0_eq : (box17606_15_gram27_left.bind (run row17606Orientation.signs 11 0x324085b14321a395b154425342514051852121505310)) = box17606_15_gram28_run0 := by decide +kernel

private theorem box17606_15_gram28_run : box17606_15_gram27_left.bind (run row17606Orientation.signs 11 0x324085b14321a395b154425342514051852121505310) = box17606_15_gram28_run0 :=
  box17606_15_gram28_run0_eq

private def box17606_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram28_run0 0 0 0 5 (132722931492699) false).map Grid.toRows)
private def box17606_15_gram28_left : Option (Grid 12) := box17606_15_gram28_leftRows.map Grid.ofRows
private theorem box17606_15_gram28_left_eq : splitChild? row17606Orientation.signs box17606_15_gram28_run0 0 0 0 5 (132722931492699) false = box17606_15_gram28_left := by decide +kernel

private def box17606_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram28_run0 0 0 0 5 (132722931492699) true).map Grid.toRows)
private def box17606_15_gram28_right : Option (Grid 12) := box17606_15_gram28_rightRows.map Grid.ofRows
private theorem box17606_15_gram28_right_eq : splitChild? row17606Orientation.signs box17606_15_gram28_run0 0 0 0 5 (132722931492699) true = box17606_15_gram28_right := by decide +kernel

private def box17606_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram28_left.bind (run row17606Orientation.signs 30 0x82a7a89797a597859853a543a243753285b182b1432185909560425081303210a895a39580957385985342539053a543605240514321956021505310))).map Grid.toRows)
private def box17606_15_gram29_run0 : Option (Grid 12) := box17606_15_gram29_run0Rows.map Grid.ofRows
private theorem box17606_15_gram29_run0_eq : (box17606_15_gram28_left.bind (run row17606Orientation.signs 30 0x82a7a89797a597859853a543a243753285b182b1432185909560425081303210a895a39580957385985342539053a543605240514321956021505310)) = box17606_15_gram29_run0 := by decide +kernel

private theorem box17606_15_gram29_run : box17606_15_gram28_left.bind (run row17606Orientation.signs 30 0x82a7a89797a597859853a543a243753285b182b1432185909560425081303210a895a39580957385985342539053a543605240514321956021505310) = box17606_15_gram29_run0 :=
  box17606_15_gram29_run0_eq

def box17606_15_gram29 : Tree 12 := .close 30 0x82a7a89797a597859853a543a243753285b182b1432185909560425081303210a895a39580957385985342539053a543605240514321956021505310
private theorem box17606_15_gram29_checked : box17606_15_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram29_run (by decide +kernel)

private def box17606_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram28_right.bind (run row17606Orientation.signs 22 0xa095a543a052432195604250a287a895a39598534253a053a5439052605282b1405143219560425021505310))).map Grid.toRows)
private def box17606_15_gram30_run0 : Option (Grid 12) := box17606_15_gram30_run0Rows.map Grid.ofRows
private theorem box17606_15_gram30_run0_eq : (box17606_15_gram28_right.bind (run row17606Orientation.signs 22 0xa095a543a052432195604250a287a895a39598534253a053a5439052605282b1405143219560425021505310)) = box17606_15_gram30_run0 := by decide +kernel

private theorem box17606_15_gram30_run : box17606_15_gram28_right.bind (run row17606Orientation.signs 22 0xa095a543a052432195604250a287a895a39598534253a053a5439052605282b1405143219560425021505310) = box17606_15_gram30_run0 :=
  box17606_15_gram30_run0_eq

def box17606_15_gram30 : Tree 12 := .close 22 0xa095a543a052432195604250a287a895a39598534253a053a5439052605282b1405143219560425021505310
private theorem box17606_15_gram30_checked : box17606_15_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram30_run (by decide +kernel)

def box17606_15_gram28 : Tree 12 := .split 11 0x324085b14321a395b154425342514051852121505310 0 5 (132722931492699) box17606_15_gram29 box17606_15_gram30
private theorem box17606_15_gram28_checked : box17606_15_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram28_run box17606_15_gram28_left_eq box17606_15_gram28_right_eq box17606_15_gram29_checked box17606_15_gram30_checked

private def box17606_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram27_right.bind (run row17606Orientation.signs 32 0x84b5a3957385753285b1738581547532321084b5738585b1815443212130321084b5425385b1815443212130321084b585b1815484b585b1b154853282b1425121505310))).map Grid.toRows)
private def box17606_15_gram31_run0 : Option (Grid 12) := box17606_15_gram31_run0Rows.map Grid.ofRows
private theorem box17606_15_gram31_run0_eq : (box17606_15_gram27_right.bind (run row17606Orientation.signs 32 0x84b5a3957385753285b1738581547532321084b5738585b1815443212130321084b5425385b1815443212130321084b585b1815484b585b1b154853282b1425121505310)) = box17606_15_gram31_run0 := by decide +kernel

private def box17606_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram31_run0.bind (run row17606Orientation.signs 2 0x84b5a395))).map Grid.toRows)
private def box17606_15_gram31_run32 : Option (Grid 12) := box17606_15_gram31_run32Rows.map Grid.ofRows
private theorem box17606_15_gram31_run32_eq : (box17606_15_gram31_run0.bind (run row17606Orientation.signs 2 0x84b5a395)) = box17606_15_gram31_run32 := by decide +kernel

private theorem box17606_15_gram31_run : box17606_15_gram27_right.bind (run row17606Orientation.signs 34 0x84b5a3957385753285b1738581547532321084b5738585b1815443212130321084b5425385b1815443212130321084b585b1815484b585b1b154853282b1425121505310) = box17606_15_gram31_run32 :=
  run_from_eq row17606Orientation.signs 32 2 0x84b5a3957385753285b1738581547532321084b5738585b1815443212130321084b5425385b1815443212130321084b585b1815484b585b1b154853282b1425121505310 box17606_15_gram31_run0_eq (box17606_15_gram31_run32_eq)

private def box17606_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram31_run32 0 0 1 5 (154716053251767) false).map Grid.toRows)
private def box17606_15_gram31_left : Option (Grid 12) := box17606_15_gram31_leftRows.map Grid.ofRows
private theorem box17606_15_gram31_left_eq : splitChild? row17606Orientation.signs box17606_15_gram31_run32 0 0 1 5 (154716053251767) false = box17606_15_gram31_left := by decide +kernel

private def box17606_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram31_run32 0 0 1 5 (154716053251767) true).map Grid.toRows)
private def box17606_15_gram31_right : Option (Grid 12) := box17606_15_gram31_rightRows.map Grid.ofRows
private theorem box17606_15_gram31_right_eq : splitChild? row17606Orientation.signs box17606_15_gram31_run32 0 0 1 5 (154716053251767) true = box17606_15_gram31_right := by decide +kernel

private def box17606_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram31_left.bind (run row17606Orientation.signs 30 0x5397958797a573a5a39597857385a584a8539853a543753285b184514321324084b5a395a3857385a875b15481544253a543753285b1425140515310))).map Grid.toRows)
private def box17606_15_gram32_run0 : Option (Grid 12) := box17606_15_gram32_run0Rows.map Grid.ofRows
private theorem box17606_15_gram32_run0_eq : (box17606_15_gram31_left.bind (run row17606Orientation.signs 30 0x5397958797a573a5a39597857385a584a8539853a543753285b184514321324084b5a395a3857385a875b15481544253a543753285b1425140515310)) = box17606_15_gram32_run0 := by decide +kernel

private theorem box17606_15_gram32_run : box17606_15_gram31_left.bind (run row17606Orientation.signs 30 0x5397958797a573a5a39597857385a584a8539853a543753285b184514321324084b5a395a3857385a875b15481544253a543753285b1425140515310) = box17606_15_gram32_run0 :=
  box17606_15_gram32_run0_eq

def box17606_15_gram32 : Tree 12 := .close 30 0x5397958797a573a5a39597857385a584a8539853a543753285b184514321324084b5a395a3857385a875b15481544253a543753285b1425140515310
private theorem box17606_15_gram32_checked : box17606_15_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram32_run (by decide +kernel)

private def box17606_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram31_right.bind (run row17606Orientation.signs 32 0x3297928797a573a59785738598539253a543753285b182b1432132402130321082a773a5a395a3857385a875b1548154a853a543a243753285b1845142514051432121505310))).map Grid.toRows)
private def box17606_15_gram33_run0 : Option (Grid 12) := box17606_15_gram33_run0Rows.map Grid.ofRows
private theorem box17606_15_gram33_run0_eq : (box17606_15_gram31_right.bind (run row17606Orientation.signs 32 0x3297928797a573a59785738598539253a543753285b182b1432132402130321082a773a5a395a3857385a875b1548154a853a543a243753285b1845142514051432121505310)) = box17606_15_gram33_run0 := by decide +kernel

private def box17606_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram33_run0.bind (run row17606Orientation.signs 3 0x3297928797a5))).map Grid.toRows)
private def box17606_15_gram33_run32 : Option (Grid 12) := box17606_15_gram33_run32Rows.map Grid.ofRows
private theorem box17606_15_gram33_run32_eq : (box17606_15_gram33_run0.bind (run row17606Orientation.signs 3 0x3297928797a5)) = box17606_15_gram33_run32 := by decide +kernel

private theorem box17606_15_gram33_run : box17606_15_gram31_right.bind (run row17606Orientation.signs 35 0x3297928797a573a59785738598539253a543753285b182b1432132402130321082a773a5a395a3857385a875b1548154a853a543a243753285b1845142514051432121505310) = box17606_15_gram33_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x3297928797a573a59785738598539253a543753285b182b1432132402130321082a773a5a395a3857385a875b1548154a853a543a243753285b1845142514051432121505310 box17606_15_gram33_run0_eq (box17606_15_gram33_run32_eq)

def box17606_15_gram33 : Tree 12 := .close 35 0x3297928797a573a59785738598539253a543753285b182b1432132402130321082a773a5a395a3857385a875b1548154a853a543a243753285b1845142514051432121505310
private theorem box17606_15_gram33_checked : box17606_15_gram33.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram33_run (by decide +kernel)

def box17606_15_gram31 : Tree 12 := .split 34 0x84b5a3957385753285b1738581547532321084b5738585b1815443212130321084b5425385b1815443212130321084b585b1815484b585b1b154853282b1425121505310 1 5 (154716053251767) box17606_15_gram32 box17606_15_gram33
private theorem box17606_15_gram31_checked : box17606_15_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram31_run box17606_15_gram31_left_eq box17606_15_gram31_right_eq box17606_15_gram32_checked box17606_15_gram33_checked

def box17606_15_gram27 : Tree 12 := .split 10 0x82b1321092659560956292602130321060522150 1 5 (143719492372233) box17606_15_gram28 box17606_15_gram31
private theorem box17606_15_gram27_checked : box17606_15_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram27_run box17606_15_gram27_left_eq box17606_15_gram27_right_eq box17606_15_gram28_checked box17606_15_gram31_checked

private def box17606_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram26_right.bind (run row17606Orientation.signs 3 0x605282b12150))).map Grid.toRows)
private def box17606_15_gram34_run0 : Option (Grid 12) := box17606_15_gram34_run0Rows.map Grid.ofRows
private theorem box17606_15_gram34_run0_eq : (box17606_15_gram26_right.bind (run row17606Orientation.signs 3 0x605282b12150)) = box17606_15_gram34_run0 := by decide +kernel

private theorem box17606_15_gram34_run : box17606_15_gram26_right.bind (run row17606Orientation.signs 3 0x605282b12150) = box17606_15_gram34_run0 :=
  box17606_15_gram34_run0_eq

private def box17606_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram34_run0 0 0 1 5 (143719492372233) false).map Grid.toRows)
private def box17606_15_gram34_left : Option (Grid 12) := box17606_15_gram34_leftRows.map Grid.ofRows
private theorem box17606_15_gram34_left_eq : splitChild? row17606Orientation.signs box17606_15_gram34_run0 0 0 1 5 (143719492372233) false = box17606_15_gram34_left := by decide +kernel

private def box17606_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram34_run0 0 0 1 5 (143719492372233) true).map Grid.toRows)
private def box17606_15_gram34_right : Option (Grid 12) := box17606_15_gram34_rightRows.map Grid.ofRows
private theorem box17606_15_gram34_right_eq : splitChild? row17606Orientation.signs box17606_15_gram34_run0 0 0 1 5 (143719492372233) true = box17606_15_gram34_right := by decide +kernel

private def box17606_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram34_left.bind (run row17606Orientation.signs 29 0xa39540314321956090529265956042509052926595603240905240319265a041432195603240954385b194604310b15442514051852121505310))).map Grid.toRows)
private def box17606_15_gram35_run0 : Option (Grid 12) := box17606_15_gram35_run0Rows.map Grid.ofRows
private theorem box17606_15_gram35_run0_eq : (box17606_15_gram34_left.bind (run row17606Orientation.signs 29 0xa39540314321956090529265956042509052926595603240905240319265a041432195603240954385b194604310b15442514051852121505310)) = box17606_15_gram35_run0 := by decide +kernel

private theorem box17606_15_gram35_run : box17606_15_gram34_left.bind (run row17606Orientation.signs 29 0xa39540314321956090529265956042509052926595603240905240319265a041432195603240954385b194604310b15442514051852121505310) = box17606_15_gram35_run0 :=
  box17606_15_gram35_run0_eq

private def box17606_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram35_run0 0 0 0 5 (154716053251767) false).map Grid.toRows)
private def box17606_15_gram35_left : Option (Grid 12) := box17606_15_gram35_leftRows.map Grid.ofRows
private theorem box17606_15_gram35_left_eq : splitChild? row17606Orientation.signs box17606_15_gram35_run0 0 0 0 5 (154716053251767) false = box17606_15_gram35_left := by decide +kernel

private def box17606_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram35_run0 0 0 0 5 (154716053251767) true).map Grid.toRows)
private def box17606_15_gram35_right : Option (Grid 12) := box17606_15_gram35_rightRows.map Grid.ofRows
private theorem box17606_15_gram35_right_eq : splitChild? row17606Orientation.signs box17606_15_gram35_run0 0 0 0 5 (154716053251767) true = box17606_15_gram35_right := by decide +kernel

private def box17606_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram35_left.bind (run row17606Orientation.signs 13 0xa052a287a895a0959853a54382b1432195604250215032405310))).map Grid.toRows)
private def box17606_15_gram36_run0 : Option (Grid 12) := box17606_15_gram36_run0Rows.map Grid.ofRows
private theorem box17606_15_gram36_run0_eq : (box17606_15_gram35_left.bind (run row17606Orientation.signs 13 0xa052a287a895a0959853a54382b1432195604250215032405310)) = box17606_15_gram36_run0 := by decide +kernel

private theorem box17606_15_gram36_run : box17606_15_gram35_left.bind (run row17606Orientation.signs 13 0xa052a287a895a0959853a54382b1432195604250215032405310) = box17606_15_gram36_run0 :=
  box17606_15_gram36_run0_eq

def box17606_15_gram36 : Tree 12 := .close 13 0xa052a287a895a0959853a54382b1432195604250215032405310
private theorem box17606_15_gram36_checked : box17606_15_gram36.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram36_run (by decide +kernel)

private def box17606_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram35_right.bind (run row17606Orientation.signs 23 0x90a440a3a052a34240314321946042503240a287a895a395a0959853a54382b14051403143219560425021505310))).map Grid.toRows)
private def box17606_15_gram37_run0 : Option (Grid 12) := box17606_15_gram37_run0Rows.map Grid.ofRows
private theorem box17606_15_gram37_run0_eq : (box17606_15_gram35_right.bind (run row17606Orientation.signs 23 0x90a440a3a052a34240314321946042503240a287a895a395a0959853a54382b14051403143219560425021505310)) = box17606_15_gram37_run0 := by decide +kernel

private theorem box17606_15_gram37_run : box17606_15_gram35_right.bind (run row17606Orientation.signs 23 0x90a440a3a052a34240314321946042503240a287a895a395a0959853a54382b14051403143219560425021505310) = box17606_15_gram37_run0 :=
  box17606_15_gram37_run0_eq

def box17606_15_gram37 : Tree 12 := .close 23 0x90a440a3a052a34240314321946042503240a287a895a395a0959853a54382b14051403143219560425021505310
private theorem box17606_15_gram37_checked : box17606_15_gram37.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram37_run (by decide +kernel)

def box17606_15_gram35 : Tree 12 := .split 29 0xa39540314321956090529265956042509052926595603240905240319265a041432195603240954385b194604310b15442514051852121505310 0 5 (154716053251767) box17606_15_gram36 box17606_15_gram37
private theorem box17606_15_gram35_checked : box17606_15_gram35.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram35_run box17606_15_gram35_left_eq box17606_15_gram35_right_eq box17606_15_gram36_checked box17606_15_gram37_checked

private def box17606_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram34_right.bind (run row17606Orientation.signs 32 0x84b5738542539052753285b143213240a395738592658154956084b542539052753285b132407385926581544321956084b54253905285b1926581549560324090529265956084b5954385b1432194603210b15442514051852121505310))).map Grid.toRows)
private def box17606_15_gram38_run0 : Option (Grid 12) := box17606_15_gram38_run0Rows.map Grid.ofRows
private theorem box17606_15_gram38_run0_eq : (box17606_15_gram34_right.bind (run row17606Orientation.signs 32 0x84b5738542539052753285b143213240a395738592658154956084b542539052753285b132407385926581544321956084b54253905285b1926581549560324090529265956084b5954385b1432194603210b15442514051852121505310)) = box17606_15_gram38_run0 := by decide +kernel

private def box17606_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram38_run0.bind (run row17606Orientation.signs 15 0x84b5738542539052753285b143213240a395738592658154956084b54253))).map Grid.toRows)
private def box17606_15_gram38_run32 : Option (Grid 12) := box17606_15_gram38_run32Rows.map Grid.ofRows
private theorem box17606_15_gram38_run32_eq : (box17606_15_gram38_run0.bind (run row17606Orientation.signs 15 0x84b5738542539052753285b143213240a395738592658154956084b54253)) = box17606_15_gram38_run32 := by decide +kernel

private theorem box17606_15_gram38_run : box17606_15_gram34_right.bind (run row17606Orientation.signs 47 0x84b5738542539052753285b143213240a395738592658154956084b542539052753285b132407385926581544321956084b54253905285b1926581549560324090529265956084b5954385b1432194603210b15442514051852121505310) = box17606_15_gram38_run32 :=
  run_from_eq row17606Orientation.signs 32 15 0x84b5738542539052753285b143213240a395738592658154956084b542539052753285b132407385926581544321956084b54253905285b1926581549560324090529265956084b5954385b1432194603210b15442514051852121505310 box17606_15_gram38_run0_eq (box17606_15_gram38_run32_eq)

private def box17606_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram38_run32 0 0 0 5 (154716053251767) false).map Grid.toRows)
private def box17606_15_gram38_left : Option (Grid 12) := box17606_15_gram38_leftRows.map Grid.ofRows
private theorem box17606_15_gram38_left_eq : splitChild? row17606Orientation.signs box17606_15_gram38_run32 0 0 0 5 (154716053251767) false = box17606_15_gram38_left := by decide +kernel

private def box17606_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram38_run32 0 0 0 5 (154716053251767) true).map Grid.toRows)
private def box17606_15_gram38_right : Option (Grid 12) := box17606_15_gram38_rightRows.map Grid.ofRows
private theorem box17606_15_gram38_right_eq : splitChild? row17606Orientation.signs box17606_15_gram38_run32 0 0 0 5 (154716053251767) true = box17606_15_gram38_right := by decide +kernel

private def box17606_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram38_left.bind (run row17606Orientation.signs 30 0x928797a598539753a543753285b182b1432195609250321082a773a5a895a395a3857385a8758154a85398534253a543a24360524321956021505310))).map Grid.toRows)
private def box17606_15_gram39_run0 : Option (Grid 12) := box17606_15_gram39_run0Rows.map Grid.ofRows
private theorem box17606_15_gram39_run0_eq : (box17606_15_gram38_left.bind (run row17606Orientation.signs 30 0x928797a598539753a543753285b182b1432195609250321082a773a5a895a395a3857385a8758154a85398534253a543a24360524321956021505310)) = box17606_15_gram39_run0 := by decide +kernel

private theorem box17606_15_gram39_run : box17606_15_gram38_left.bind (run row17606Orientation.signs 30 0x928797a598539753a543753285b182b1432195609250321082a773a5a895a395a3857385a8758154a85398534253a543a24360524321956021505310) = box17606_15_gram39_run0 :=
  box17606_15_gram39_run0_eq

def box17606_15_gram39 : Tree 12 := .close 30 0x928797a598539753a543753285b182b1432195609250321082a773a5a895a395a3857385a8758154a85398534253a543a24360524321956021505310
private theorem box17606_15_gram39_checked : box17606_15_gram39.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram39_run (by decide +kernel)

private def box17606_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram38_right.bind (run row17606Orientation.signs 32 0x928797a598539753a543753285b182b1432195609250324082a773a5a395a3857385a8758154a853a2534253a5439052605275324051432195609250215032405310))).map Grid.toRows)
private def box17606_15_gram40_run0 : Option (Grid 12) := box17606_15_gram40_run0Rows.map Grid.ofRows
private theorem box17606_15_gram40_run0_eq : (box17606_15_gram38_right.bind (run row17606Orientation.signs 32 0x928797a598539753a543753285b182b1432195609250324082a773a5a395a3857385a8758154a853a2534253a5439052605275324051432195609250215032405310)) = box17606_15_gram40_run0 := by decide +kernel

private def box17606_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram40_run0.bind (run row17606Orientation.signs 1 0x9287))).map Grid.toRows)
private def box17606_15_gram40_run32 : Option (Grid 12) := box17606_15_gram40_run32Rows.map Grid.ofRows
private theorem box17606_15_gram40_run32_eq : (box17606_15_gram40_run0.bind (run row17606Orientation.signs 1 0x9287)) = box17606_15_gram40_run32 := by decide +kernel

private theorem box17606_15_gram40_run : box17606_15_gram38_right.bind (run row17606Orientation.signs 33 0x928797a598539753a543753285b182b1432195609250324082a773a5a395a3857385a8758154a853a2534253a5439052605275324051432195609250215032405310) = box17606_15_gram40_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0x928797a598539753a543753285b182b1432195609250324082a773a5a395a3857385a8758154a853a2534253a5439052605275324051432195609250215032405310 box17606_15_gram40_run0_eq (box17606_15_gram40_run32_eq)

def box17606_15_gram40 : Tree 12 := .close 33 0x928797a598539753a543753285b182b1432195609250324082a773a5a395a3857385a8758154a853a2534253a5439052605275324051432195609250215032405310
private theorem box17606_15_gram40_checked : box17606_15_gram40.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram40_run (by decide +kernel)

def box17606_15_gram38 : Tree 12 := .split 47 0x84b5738542539052753285b143213240a395738592658154956084b542539052753285b132407385926581544321956084b54253905285b1926581549560324090529265956084b5954385b1432194603210b15442514051852121505310 0 5 (154716053251767) box17606_15_gram39 box17606_15_gram40
private theorem box17606_15_gram38_checked : box17606_15_gram38.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram38_run box17606_15_gram38_left_eq box17606_15_gram38_right_eq box17606_15_gram39_checked box17606_15_gram40_checked

def box17606_15_gram34 : Tree 12 := .split 3 0x605282b12150 1 5 (143719492372233) box17606_15_gram35 box17606_15_gram38
private theorem box17606_15_gram34_checked : box17606_15_gram34.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram34_run box17606_15_gram34_left_eq box17606_15_gram34_right_eq box17606_15_gram35_checked box17606_15_gram38_checked

def box17606_15_gram26 : Tree 12 := .split 1 0xb154 0 5 (143719492372233) box17606_15_gram27 box17606_15_gram34
private theorem box17606_15_gram26_checked : box17606_15_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram26_run box17606_15_gram26_left_eq box17606_15_gram26_right_eq box17606_15_gram27_checked box17606_15_gram34_checked

private def box17606_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram25_right.bind (run row17606Orientation.signs 22 0x2154425395434321213053203210215442534321213032102154946042502130432032102154405121505310))).map Grid.toRows)
private def box17606_15_gram41_run0 : Option (Grid 12) := box17606_15_gram41_run0Rows.map Grid.ofRows
private theorem box17606_15_gram41_run0_eq : (box17606_15_gram25_right.bind (run row17606Orientation.signs 22 0x2154425395434321213053203210215442534321213032102154946042502130432032102154405121505310)) = box17606_15_gram41_run0 := by decide +kernel

private theorem box17606_15_gram41_run : box17606_15_gram25_right.bind (run row17606Orientation.signs 22 0x2154425395434321213053203210215442534321213032102154946042502130432032102154405121505310) = box17606_15_gram41_run0 :=
  box17606_15_gram41_run0_eq

private def box17606_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram41_run0 0 0 0 5 (143719492372233) false).map Grid.toRows)
private def box17606_15_gram41_left : Option (Grid 12) := box17606_15_gram41_leftRows.map Grid.ofRows
private theorem box17606_15_gram41_left_eq : splitChild? row17606Orientation.signs box17606_15_gram41_run0 0 0 0 5 (143719492372233) false = box17606_15_gram41_left := by decide +kernel

private def box17606_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram41_run0 0 0 0 5 (143719492372233) true).map Grid.toRows)
private def box17606_15_gram41_right : Option (Grid 12) := box17606_15_gram41_rightRows.map Grid.ofRows
private theorem box17606_15_gram41_right_eq : splitChild? row17606Orientation.signs box17606_15_gram41_run0 0 0 0 5 (143719492372233) true = box17606_15_gram41_right := by decide +kernel

private def box17606_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram41_left.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b186218421732143212130532071205120321084b5a3957095b15482534253a5436142853282b143212130532051203210a395b154865395602130532032104253615260522150213053103210))).map Grid.toRows)
private def box17606_15_gram42_run0 : Option (Grid 12) := box17606_15_gram42_run0Rows.map Grid.ofRows
private theorem box17606_15_gram42_run0_eq : (box17606_15_gram41_left.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b186218421732143212130532071205120321084b5a3957095b15482534253a5436142853282b143212130532051203210a395b154865395602130532032104253615260522150213053103210)) = box17606_15_gram42_run0 := by decide +kernel

private def box17606_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram42_run0.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b1862184217321432121305320))).map Grid.toRows)
private def box17606_15_gram42_run32 : Option (Grid 12) := box17606_15_gram42_run32Rows.map Grid.ofRows
private theorem box17606_15_gram42_run32_eq : (box17606_15_gram42_run0.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b1862184217321432121305320)) = box17606_15_gram42_run32 := by decide +kernel

private def box17606_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram42_run32.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253))).map Grid.toRows)
private def box17606_15_gram42_run64 : Option (Grid 12) := box17606_15_gram42_run64Rows.map Grid.ofRows
private theorem box17606_15_gram42_run64_eq : (box17606_15_gram42_run32.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253)) = box17606_15_gram42_run64 := by decide +kernel

private def box17606_15_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram42_run64.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a7))).map Grid.toRows)
private def box17606_15_gram42_run96 : Option (Grid 12) := box17606_15_gram42_run96Rows.map Grid.ofRows
private theorem box17606_15_gram42_run96_eq : (box17606_15_gram42_run64.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a7)) = box17606_15_gram42_run96 := by decide +kernel

private def box17606_15_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram42_run96.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543))).map Grid.toRows)
private def box17606_15_gram42_run128 : Option (Grid 12) := box17606_15_gram42_run128Rows.map Grid.ofRows
private theorem box17606_15_gram42_run128_eq : (box17606_15_gram42_run96.bind (run row17606Orientation.signs 32 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543)) = box17606_15_gram42_run128 := by decide +kernel

private def box17606_15_gram42_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram42_run128.bind (run row17606Orientation.signs 9 0x5031512021b882a75397958697a573a5a395))).map Grid.toRows)
private def box17606_15_gram42_run160 : Option (Grid 12) := box17606_15_gram42_run160Rows.map Grid.ofRows
private theorem box17606_15_gram42_run160_eq : (box17606_15_gram42_run128.bind (run row17606Orientation.signs 9 0x5031512021b882a75397958697a573a5a395)) = box17606_15_gram42_run160 := by decide +kernel

private theorem box17606_15_gram42_run : box17606_15_gram41_left.bind (run row17606Orientation.signs 169 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b186218421732143212130532071205120321084b5a3957095b15482534253a5436142853282b143212130532051203210a395b154865395602130532032104253615260522150213053103210) = box17606_15_gram42_run160 :=
  run_from_eq row17606Orientation.signs 32 137 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b186218421732143212130532071205120321084b5a3957095b15482534253a5436142853282b143212130532051203210a395b154865395602130532032104253615260522150213053103210 box17606_15_gram42_run0_eq (run_from_eq row17606Orientation.signs 32 105 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b1862184217321432121305320 box17606_15_gram42_run32_eq (run_from_eq row17606Orientation.signs 32 73 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253 box17606_15_gram42_run64_eq (run_from_eq row17606Orientation.signs 32 41 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a7 box17606_15_gram42_run96_eq (run_from_eq row17606Orientation.signs 32 9 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543 box17606_15_gram42_run128_eq (box17606_15_gram42_run160_eq)))))

def box17606_15_gram42 : Tree 12 := .close 169 0x5031512021b882a75397958697a573a5a3957385987585b4b154a85398539753a543a243753284218690213053205120321082a7958684b597a573a5a39573859875a37585b48154a853985397538053a543a243753286b182b18421869082a784b597a573a5a395a3857385a87585b4b1548154a853985342538053a543a243753282b184214321213053205120321082a784b573a5a395a3857385a87585b4b154a8534253a543a243615261427532813282b184214321213053205120321082a784b573a5a395738585b4b154a8534253a543a243b6427532813285b182b184214321213053205120321082a784b5a3957385b154a8534253a543a2438642803285b182b186218421732143212130532071205120321084b5a3957095b15482534253a5436142853282b143212130532051203210a395b154865395602130532032104253615260522150213053103210
private theorem box17606_15_gram42_checked : box17606_15_gram42.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram42_run (by decide +kernel)

private def box17606_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram41_right.bind (run row17606Orientation.signs 23 0x92659560213032109052926521549560425390529265432195602130905292659560905292659560605253103210))).map Grid.toRows)
private def box17606_15_gram43_run0 : Option (Grid 12) := box17606_15_gram43_run0Rows.map Grid.ofRows
private theorem box17606_15_gram43_run0_eq : (box17606_15_gram41_right.bind (run row17606Orientation.signs 23 0x92659560213032109052926521549560425390529265432195602130905292659560905292659560605253103210)) = box17606_15_gram43_run0 := by decide +kernel

private theorem box17606_15_gram43_run : box17606_15_gram41_right.bind (run row17606Orientation.signs 23 0x92659560213032109052926521549560425390529265432195602130905292659560905292659560605253103210) = box17606_15_gram43_run0 :=
  box17606_15_gram43_run0_eq

private def box17606_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram43_run0 0 0 1 5 (187705735890370) false).map Grid.toRows)
private def box17606_15_gram43_left : Option (Grid 12) := box17606_15_gram43_leftRows.map Grid.ofRows
private theorem box17606_15_gram43_left_eq : splitChild? row17606Orientation.signs box17606_15_gram43_run0 0 0 1 5 (187705735890370) false = box17606_15_gram43_left := by decide +kernel

private def box17606_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram43_run0 0 0 1 5 (187705735890370) true).map Grid.toRows)
private def box17606_15_gram43_right : Option (Grid 12) := box17606_15_gram43_rightRows.map Grid.ofRows
private theorem box17606_15_gram43_right_eq : splitChild? row17606Orientation.signs box17606_15_gram43_run0 0 0 1 5 (187705735890370) true = box17606_15_gram43_right := by decide +kernel

private def box17606_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram43_left.bind (run row17606Orientation.signs 6 0x85b1853282b13210b1542154))).map Grid.toRows)
private def box17606_15_gram44_run0 : Option (Grid 12) := box17606_15_gram44_run0Rows.map Grid.ofRows
private theorem box17606_15_gram44_run0_eq : (box17606_15_gram43_left.bind (run row17606Orientation.signs 6 0x85b1853282b13210b1542154)) = box17606_15_gram44_run0 := by decide +kernel

private theorem box17606_15_gram44_run : box17606_15_gram43_left.bind (run row17606Orientation.signs 6 0x85b1853282b13210b1542154) = box17606_15_gram44_run0 :=
  box17606_15_gram44_run0_eq

private def box17606_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram44_run0 0 0 0 5 (154716053251767) false).map Grid.toRows)
private def box17606_15_gram44_left : Option (Grid 12) := box17606_15_gram44_leftRows.map Grid.ofRows
private theorem box17606_15_gram44_left_eq : splitChild? row17606Orientation.signs box17606_15_gram44_run0 0 0 0 5 (154716053251767) false = box17606_15_gram44_left := by decide +kernel

private def box17606_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram44_run0 0 0 0 5 (154716053251767) true).map Grid.toRows)
private def box17606_15_gram44_right : Option (Grid 12) := box17606_15_gram44_rightRows.map Grid.ofRows
private theorem box17606_15_gram44_right_eq : splitChild? row17606Orientation.signs box17606_15_gram44_run0 0 0 0 5 (154716053251767) true = box17606_15_gram44_right := by decide +kernel

private def box17606_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram44_left.bind (run row17606Orientation.signs 27 0x21b882a7a853a543a243a3954253a5434321956021303210a395a54390524321956021303210a3959265905260529560215021305310))).map Grid.toRows)
private def box17606_15_gram45_run0 : Option (Grid 12) := box17606_15_gram45_run0Rows.map Grid.ofRows
private theorem box17606_15_gram45_run0_eq : (box17606_15_gram44_left.bind (run row17606Orientation.signs 27 0x21b882a7a853a543a243a3954253a5434321956021303210a395a54390524321956021303210a3959265905260529560215021305310)) = box17606_15_gram45_run0 := by decide +kernel

private theorem box17606_15_gram45_run : box17606_15_gram44_left.bind (run row17606Orientation.signs 27 0x21b882a7a853a543a243a3954253a5434321956021303210a395a54390524321956021303210a3959265905260529560215021305310) = box17606_15_gram45_run0 :=
  box17606_15_gram45_run0_eq

def box17606_15_gram45 : Tree 12 := .close 27 0x21b882a7a853a543a243a3954253a5434321956021303210a395a54390524321956021303210a3959265905260529560215021305310
private theorem box17606_15_gram45_checked : box17606_15_gram45.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram45_run (by decide +kernel)

private def box17606_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram44_right.bind (run row17606Orientation.signs 8 0x52969260905292659560905260529250))).map Grid.toRows)
private def box17606_15_gram46_run0 : Option (Grid 12) := box17606_15_gram46_run0Rows.map Grid.ofRows
private theorem box17606_15_gram46_run0_eq : (box17606_15_gram44_right.bind (run row17606Orientation.signs 8 0x52969260905292659560905260529250)) = box17606_15_gram46_run0 := by decide +kernel

private theorem box17606_15_gram46_run : box17606_15_gram44_right.bind (run row17606Orientation.signs 8 0x52969260905292659560905260529250) = box17606_15_gram46_run0 :=
  box17606_15_gram46_run0_eq

def box17606_15_gram46 : Tree 12 := .close 8 0x52969260905292659560905260529250
private theorem box17606_15_gram46_checked : box17606_15_gram46.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram46_run (by decide +kernel)

def box17606_15_gram44 : Tree 12 := .split 6 0x85b1853282b13210b1542154 0 5 (154716053251767) box17606_15_gram45 box17606_15_gram46
private theorem box17606_15_gram44_checked : box17606_15_gram44.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram44_run box17606_15_gram44_left_eq box17606_15_gram44_right_eq box17606_15_gram45_checked box17606_15_gram46_checked

private def box17606_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram43_right.bind (run row17606Orientation.signs 26 0x9265925395325321213032105396926521b46342953242b1b241432121305320321021b4b1544253432192502150213053103210))).map Grid.toRows)
private def box17606_15_gram47_run0 : Option (Grid 12) := box17606_15_gram47_run0Rows.map Grid.ofRows
private theorem box17606_15_gram47_run0_eq : (box17606_15_gram43_right.bind (run row17606Orientation.signs 26 0x9265925395325321213032105396926521b46342953242b1b241432121305320321021b4b1544253432192502150213053103210)) = box17606_15_gram47_run0 := by decide +kernel

private theorem box17606_15_gram47_run : box17606_15_gram43_right.bind (run row17606Orientation.signs 26 0x9265925395325321213032105396926521b46342953242b1b241432121305320321021b4b1544253432192502150213053103210) = box17606_15_gram47_run0 :=
  box17606_15_gram47_run0_eq

def box17606_15_gram47 : Tree 12 := .close 26 0x9265925395325321213032105396926521b46342953242b1b241432121305320321021b4b1544253432192502150213053103210
private theorem box17606_15_gram47_checked : box17606_15_gram47.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram47_run (by decide +kernel)

def box17606_15_gram43 : Tree 12 := .split 23 0x92659560213032109052926521549560425390529265432195602130905292659560905292659560605253103210 1 5 (187705735890370) box17606_15_gram44 box17606_15_gram47
private theorem box17606_15_gram43_checked : box17606_15_gram43.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram43_run box17606_15_gram43_left_eq box17606_15_gram43_right_eq box17606_15_gram44_checked box17606_15_gram47_checked

def box17606_15_gram41 : Tree 12 := .split 22 0x2154425395434321213053203210215442534321213032102154946042502130432032102154405121505310 0 5 (143719492372233) box17606_15_gram42 box17606_15_gram43
private theorem box17606_15_gram41_checked : box17606_15_gram41.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram41_run box17606_15_gram41_left_eq box17606_15_gram41_right_eq box17606_15_gram42_checked box17606_15_gram43_checked

def box17606_15_gram25 : Tree 12 := .split 1 0x6052 1 5 (165712614131302) box17606_15_gram26 box17606_15_gram41
theorem box17606_15_gram25_checked : box17606_15_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram25_run box17606_15_gram25_left_eq box17606_15_gram25_right_eq box17606_15_gram26_checked box17606_15_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
