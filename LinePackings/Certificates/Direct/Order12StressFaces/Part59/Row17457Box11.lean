module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17457_11_start : Option (Grid 12) := box17457_11_startRows.map Grid.ofRows
private theorem box17457_11_start_eq : (some (angleStart row17457Pattern row17457Cuts (207851678114774, 208221114021707))) = box17457_11_start := by decide +kernel

private def box17457_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_start.bind (run row17457Orientation.signs 4 0x2130a094b3823280))).map Grid.toRows)
private def box17457_11_gram0_run0 : Option (Grid 12) := box17457_11_gram0_run0Rows.map Grid.ofRows
private theorem box17457_11_gram0_run0_eq : (box17457_11_start.bind (run row17457Orientation.signs 4 0x2130a094b3823280)) = box17457_11_gram0_run0 := by decide +kernel

private theorem box17457_11_gram0_run : box17457_11_start.bind (run row17457Orientation.signs 4 0x2130a094b3823280) = box17457_11_gram0_run0 :=
  box17457_11_gram0_run0_eq

private def box17457_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram0_run0 0 0 3 5 (-112263214674255) false).map Grid.toRows)
private def box17457_11_gram0_left : Option (Grid 12) := box17457_11_gram0_leftRows.map Grid.ofRows
private theorem box17457_11_gram0_left_eq : splitChild? row17457Orientation.signs box17457_11_gram0_run0 0 0 3 5 (-112263214674255) false = box17457_11_gram0_left := by decide +kernel

private def box17457_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram0_run0 0 0 3 5 (-112263214674255) true).map Grid.toRows)
private def box17457_11_gram0_right : Option (Grid 12) := box17457_11_gram0_rightRows.map Grid.ofRows
private theorem box17457_11_gram0_right_eq : splitChild? row17457Orientation.signs box17457_11_gram0_run0 0 0 3 5 (-112263214674255) true = box17457_11_gram0_right := by decide +kernel

private def box17457_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram0_left.bind (run row17457Orientation.signs 32 0xb964b983985364b2b321b9602130321053b8b6a7b385b054b583b943b543b3824062ba42b6427642b2414031b3212130321053b8437521b4b25450934253b5437352))).map Grid.toRows)
private def box17457_11_gram1_run0 : Option (Grid 12) := box17457_11_gram1_run0Rows.map Grid.ofRows
private theorem box17457_11_gram1_run0_eq : (box17457_11_gram0_left.bind (run row17457Orientation.signs 32 0xb964b983985364b2b321b9602130321053b8b6a7b385b054b583b943b543b3824062ba42b6427642b2414031b3212130321053b8437521b4b25450934253b5437352)) = box17457_11_gram1_run0 := by decide +kernel

private def box17457_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram1_run0.bind (run row17457Orientation.signs 1 0xb964))).map Grid.toRows)
private def box17457_11_gram1_run32 : Option (Grid 12) := box17457_11_gram1_run32Rows.map Grid.ofRows
private theorem box17457_11_gram1_run32_eq : (box17457_11_gram1_run0.bind (run row17457Orientation.signs 1 0xb964)) = box17457_11_gram1_run32 := by decide +kernel

private theorem box17457_11_gram1_run : box17457_11_gram0_left.bind (run row17457Orientation.signs 33 0xb964b983985364b2b321b9602130321053b8b6a7b385b054b583b943b543b3824062ba42b6427642b2414031b3212130321053b8437521b4b25450934253b5437352) = box17457_11_gram1_run32 :=
  run_from_eq row17457Orientation.signs 32 1 0xb964b983985364b2b321b9602130321053b8b6a7b385b054b583b943b543b3824062ba42b6427642b2414031b3212130321053b8437521b4b25450934253b5437352 box17457_11_gram1_run0_eq (box17457_11_gram1_run32_eq)

def box17457_11_gram1 : Tree 12 := .close 33 0xb964b983985364b2b321b9602130321053b8b6a7b385b054b583b943b543b3824062ba42b6427642b2414031b3212130321053b8437521b4b25450934253b5437352
private theorem box17457_11_gram1_checked : box17457_11_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram1_run (by decide +kernel)

private theorem box17457_11_gram2_run : box17457_11_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_11_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_11_gram0_right

private def box17457_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram0_right 0 0 0 5 (111823116515630) false).map Grid.toRows)
private def box17457_11_gram2_left : Option (Grid 12) := box17457_11_gram2_leftRows.map Grid.ofRows
private theorem box17457_11_gram2_left_eq : splitChild? row17457Orientation.signs box17457_11_gram0_right 0 0 0 5 (111823116515630) false = box17457_11_gram2_left := by decide +kernel

private def box17457_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram0_right 0 0 0 5 (111823116515630) true).map Grid.toRows)
private def box17457_11_gram2_right : Option (Grid 12) := box17457_11_gram2_rightRows.map Grid.ofRows
private theorem box17457_11_gram2_right_eq : splitChild? row17457Orientation.signs box17457_11_gram0_right 0 0 0 5 (111823116515630) true = box17457_11_gram2_right := by decide +kernel

private def box17457_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram2_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_11_gram3_run0 : Option (Grid 12) := box17457_11_gram3_run0Rows.map Grid.ofRows
private theorem box17457_11_gram3_run0_eq : (box17457_11_gram2_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_11_gram3_run0 := by decide +kernel

private theorem box17457_11_gram3_run : box17457_11_gram2_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_11_gram3_run0 :=
  box17457_11_gram3_run0_eq

private def box17457_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram3_run0 0 0 3 5 (-68879592539677) false).map Grid.toRows)
private def box17457_11_gram3_left : Option (Grid 12) := box17457_11_gram3_leftRows.map Grid.ofRows
private theorem box17457_11_gram3_left_eq : splitChild? row17457Orientation.signs box17457_11_gram3_run0 0 0 3 5 (-68879592539677) false = box17457_11_gram3_left := by decide +kernel

private def box17457_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram3_run0 0 0 3 5 (-68879592539677) true).map Grid.toRows)
private def box17457_11_gram3_right : Option (Grid 12) := box17457_11_gram3_rightRows.map Grid.ofRows
private theorem box17457_11_gram3_right_eq : splitChild? row17457Orientation.signs box17457_11_gram3_run0 0 0 3 5 (-68879592539677) true = box17457_11_gram3_right := by decide +kernel

private def box17457_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543))).map Grid.toRows)
private def box17457_11_gram4_run0 : Option (Grid 12) := box17457_11_gram4_run0Rows.map Grid.ofRows
private theorem box17457_11_gram4_run0_eq : (box17457_11_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543)) = box17457_11_gram4_run0 := by decide +kernel

private theorem box17457_11_gram4_run : box17457_11_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543) = box17457_11_gram4_run0 :=
  box17457_11_gram4_run0_eq

private def box17457_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram4_run0 0 0 0 5 (70723602719196) false).map Grid.toRows)
private def box17457_11_gram4_left : Option (Grid 12) := box17457_11_gram4_leftRows.map Grid.ofRows
private theorem box17457_11_gram4_left_eq : splitChild? row17457Orientation.signs box17457_11_gram4_run0 0 0 0 5 (70723602719196) false = box17457_11_gram4_left := by decide +kernel

private def box17457_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram4_run0 0 0 0 5 (70723602719196) true).map Grid.toRows)
private def box17457_11_gram4_right : Option (Grid 12) := box17457_11_gram4_rightRows.map Grid.ofRows
private theorem box17457_11_gram4_right_eq : splitChild? row17457Orientation.signs box17457_11_gram4_run0 0 0 0 5 (70723602719196) true = box17457_11_gram4_right := by decide +kernel

private def box17457_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram4_left.bind (run row17457Orientation.signs 32 0xa098a8b7879580959785a8759875a07597659065ba74745375627062803287b18721a960a95097503250715021505130213076207520652073203210a07570625062705260526590765021506520))).map Grid.toRows)
private def box17457_11_gram5_run0 : Option (Grid 12) := box17457_11_gram5_run0Rows.map Grid.ofRows
private theorem box17457_11_gram5_run0_eq : (box17457_11_gram4_left.bind (run row17457Orientation.signs 32 0xa098a8b7879580959785a8759875a07597659065ba74745375627062803287b18721a960a95097503250715021505130213076207520652073203210a07570625062705260526590765021506520)) = box17457_11_gram5_run0 := by decide +kernel

private def box17457_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram5_run0.bind (run row17457Orientation.signs 7 0xa098a8b7879580959785a8759875))).map Grid.toRows)
private def box17457_11_gram5_run32 : Option (Grid 12) := box17457_11_gram5_run32Rows.map Grid.ofRows
private theorem box17457_11_gram5_run32_eq : (box17457_11_gram5_run0.bind (run row17457Orientation.signs 7 0xa098a8b7879580959785a8759875)) = box17457_11_gram5_run32 := by decide +kernel

private theorem box17457_11_gram5_run : box17457_11_gram4_left.bind (run row17457Orientation.signs 39 0xa098a8b7879580959785a8759875a07597659065ba74745375627062803287b18721a960a95097503250715021505130213076207520652073203210a07570625062705260526590765021506520) = box17457_11_gram5_run32 :=
  run_from_eq row17457Orientation.signs 32 7 0xa098a8b7879580959785a8759875a07597659065ba74745375627062803287b18721a960a95097503250715021505130213076207520652073203210a07570625062705260526590765021506520 box17457_11_gram5_run0_eq (box17457_11_gram5_run32_eq)

def box17457_11_gram5 : Tree 12 := .close 39 0xa098a8b7879580959785a8759875a07597659065ba74745375627062803287b18721a960a95097503250715021505130213076207520652073203210a07570625062705260526590765021506520
private theorem box17457_11_gram5_checked : box17457_11_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram5_run (by decide +kernel)

private theorem box17457_11_gram6_run : box17457_11_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_11_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_11_gram4_right

private def box17457_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram4_right 0 0 3 5 (-90571403606966) false).map Grid.toRows)
private def box17457_11_gram6_left : Option (Grid 12) := box17457_11_gram6_leftRows.map Grid.ofRows
private theorem box17457_11_gram6_left_eq : splitChild? row17457Orientation.signs box17457_11_gram4_right 0 0 3 5 (-90571403606966) false = box17457_11_gram6_left := by decide +kernel

private def box17457_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram4_right 0 0 3 5 (-90571403606966) true).map Grid.toRows)
private def box17457_11_gram6_right : Option (Grid 12) := box17457_11_gram6_rightRows.map Grid.ofRows
private theorem box17457_11_gram6_right_eq : splitChild? row17457Orientation.signs box17457_11_gram4_right 0 0 3 5 (-90571403606966) true = box17457_11_gram6_right := by decide +kernel

private def box17457_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram6_left.bind (run row17457Orientation.signs 7 0x40314310ba42985342534053b543))).map Grid.toRows)
private def box17457_11_gram7_run0 : Option (Grid 12) := box17457_11_gram7_run0Rows.map Grid.ofRows
private theorem box17457_11_gram7_run0_eq : (box17457_11_gram6_left.bind (run row17457Orientation.signs 7 0x40314310ba42985342534053b543)) = box17457_11_gram7_run0 := by decide +kernel

private theorem box17457_11_gram7_run : box17457_11_gram6_left.bind (run row17457Orientation.signs 7 0x40314310ba42985342534053b543) = box17457_11_gram7_run0 :=
  box17457_11_gram7_run0_eq

private def box17457_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram7_run0 0 0 0 5 (91273359617413) false).map Grid.toRows)
private def box17457_11_gram7_left : Option (Grid 12) := box17457_11_gram7_leftRows.map Grid.ofRows
private theorem box17457_11_gram7_left_eq : splitChild? row17457Orientation.signs box17457_11_gram7_run0 0 0 0 5 (91273359617413) false = box17457_11_gram7_left := by decide +kernel

private def box17457_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram7_run0 0 0 0 5 (91273359617413) true).map Grid.toRows)
private def box17457_11_gram7_right : Option (Grid 12) := box17457_11_gram7_rightRows.map Grid.ofRows
private theorem box17457_11_gram7_right_eq : splitChild? row17457Orientation.signs box17457_11_gram7_run0 0 0 0 5 (91273359617413) true = box17457_11_gram7_right := by decide +kernel

private def box17457_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram7_left.bind (run row17457Orientation.signs 13 0xb6a7809176506520b054914370526052b6424031659042504310))).map Grid.toRows)
private def box17457_11_gram8_run0 : Option (Grid 12) := box17457_11_gram8_run0Rows.map Grid.ofRows
private theorem box17457_11_gram8_run0_eq : (box17457_11_gram7_left.bind (run row17457Orientation.signs 13 0xb6a7809176506520b054914370526052b6424031659042504310)) = box17457_11_gram8_run0 := by decide +kernel

private theorem box17457_11_gram8_run : box17457_11_gram7_left.bind (run row17457Orientation.signs 13 0xb6a7809176506520b054914370526052b6424031659042504310) = box17457_11_gram8_run0 :=
  box17457_11_gram8_run0_eq

private def box17457_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram8_run0 0 0 3 5 (-101417309140611) false).map Grid.toRows)
private def box17457_11_gram8_left : Option (Grid 12) := box17457_11_gram8_leftRows.map Grid.ofRows
private theorem box17457_11_gram8_left_eq : splitChild? row17457Orientation.signs box17457_11_gram8_run0 0 0 3 5 (-101417309140611) false = box17457_11_gram8_left := by decide +kernel

private def box17457_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram8_run0 0 0 3 5 (-101417309140611) true).map Grid.toRows)
private def box17457_11_gram8_right : Option (Grid 12) := box17457_11_gram8_rightRows.map Grid.ofRows
private theorem box17457_11_gram8_right_eq : splitChild? row17457Orientation.signs box17457_11_gram8_run0 0 0 3 5 (-101417309140611) true = box17457_11_gram8_right := by decide +kernel

private def box17457_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram8_left.bind (run row17457Orientation.signs 12 0xb0868695b054985380534053b54380914031435091505130))).map Grid.toRows)
private def box17457_11_gram9_run0 : Option (Grid 12) := box17457_11_gram9_run0Rows.map Grid.ofRows
private theorem box17457_11_gram9_run0_eq : (box17457_11_gram8_left.bind (run row17457Orientation.signs 12 0xb0868695b054985380534053b54380914031435091505130)) = box17457_11_gram9_run0 := by decide +kernel

private theorem box17457_11_gram9_run : box17457_11_gram8_left.bind (run row17457Orientation.signs 12 0xb0868695b054985380534053b54380914031435091505130) = box17457_11_gram9_run0 :=
  box17457_11_gram9_run0_eq

def box17457_11_gram9 : Tree 12 := .close 12 0xb0868695b054985380534053b54380914031435091505130
private theorem box17457_11_gram9_checked : box17457_11_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram9_run (by decide +kernel)

private def box17457_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram8_right.bind (run row17457Orientation.signs 9 0xb0868695b0816590b6808695908398538053))).map Grid.toRows)
private def box17457_11_gram10_run0 : Option (Grid 12) := box17457_11_gram10_run0Rows.map Grid.ofRows
private theorem box17457_11_gram10_run0_eq : (box17457_11_gram8_right.bind (run row17457Orientation.signs 9 0xb0868695b0816590b6808695908398538053)) = box17457_11_gram10_run0 := by decide +kernel

private theorem box17457_11_gram10_run : box17457_11_gram8_right.bind (run row17457Orientation.signs 9 0xb0868695b0816590b6808695908398538053) = box17457_11_gram10_run0 :=
  box17457_11_gram10_run0_eq

def box17457_11_gram10 : Tree 12 := .close 9 0xb0868695b0816590b6808695908398538053
private theorem box17457_11_gram10_checked : box17457_11_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box17457_11_gram10_run (by decide +kernel)

def box17457_11_gram8 : Tree 12 := .split 13 0xb6a7809176506520b054914370526052b6424031659042504310 3 5 (-101417309140611) box17457_11_gram9 box17457_11_gram10
private theorem box17457_11_gram8_checked : box17457_11_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box17457_11_gram8_run box17457_11_gram8_left_eq box17457_11_gram8_right_eq box17457_11_gram9_checked box17457_11_gram10_checked

private def box17457_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram7_right.bind (run row17457Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box17457_11_gram11_run0 : Option (Grid 12) := box17457_11_gram11_run0Rows.map Grid.ofRows
private theorem box17457_11_gram11_run0_eq : (box17457_11_gram7_right.bind (run row17457Orientation.signs 2 0x30414053)) = box17457_11_gram11_run0 := by decide +kernel

private theorem box17457_11_gram11_run : box17457_11_gram7_right.bind (run row17457Orientation.signs 2 0x30414053) = box17457_11_gram11_run0 :=
  box17457_11_gram11_run0_eq

def box17457_11_gram11 : Tree 12 := .close 2 0x30414053
private theorem box17457_11_gram11_checked : box17457_11_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_11_gram11_run (by decide +kernel)

def box17457_11_gram7 : Tree 12 := .split 7 0x40314310ba42985342534053b543 0 5 (91273359617413) box17457_11_gram8 box17457_11_gram11
private theorem box17457_11_gram7_checked : box17457_11_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_11_gram7_run box17457_11_gram7_left_eq box17457_11_gram7_right_eq box17457_11_gram8_checked box17457_11_gram11_checked

private def box17457_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram6_right.bind (run row17457Orientation.signs 2 0x71209853))).map Grid.toRows)
private def box17457_11_gram12_run0 : Option (Grid 12) := box17457_11_gram12_run0Rows.map Grid.ofRows
private theorem box17457_11_gram12_run0_eq : (box17457_11_gram6_right.bind (run row17457Orientation.signs 2 0x71209853)) = box17457_11_gram12_run0 := by decide +kernel

private theorem box17457_11_gram12_run : box17457_11_gram6_right.bind (run row17457Orientation.signs 2 0x71209853) = box17457_11_gram12_run0 :=
  box17457_11_gram12_run0_eq

private def box17457_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram12_run0 0 0 0 5 (91273359617413) false).map Grid.toRows)
private def box17457_11_gram12_left : Option (Grid 12) := box17457_11_gram12_leftRows.map Grid.ofRows
private theorem box17457_11_gram12_left_eq : splitChild? row17457Orientation.signs box17457_11_gram12_run0 0 0 0 5 (91273359617413) false = box17457_11_gram12_left := by decide +kernel

private def box17457_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram12_run0 0 0 0 5 (91273359617413) true).map Grid.toRows)
private def box17457_11_gram12_right : Option (Grid 12) := box17457_11_gram12_rightRows.map Grid.ofRows
private theorem box17457_11_gram12_right_eq : splitChild? row17457Orientation.signs box17457_11_gram12_run0 0 0 0 5 (91273359617413) true = box17457_11_gram12_right := by decide +kernel

private def box17457_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram12_left.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b29762876275627062615240217650925021306520b28786957065928387626052803240314321659076504350425032502130321086959053403165904350215051306520))).map Grid.toRows)
private def box17457_11_gram13_run0 : Option (Grid 12) := box17457_11_gram13_run0Rows.map Grid.ofRows
private theorem box17457_11_gram13_run0_eq : (box17457_11_gram12_left.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b29762876275627062615240217650925021306520b28786957065928387626052803240314321659076504350425032502130321086959053403165904350215051306520)) = box17457_11_gram13_run0 := by decide +kernel

private def box17457_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram13_run0.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b297628762))).map Grid.toRows)
private def box17457_11_gram13_run32 : Option (Grid 12) := box17457_11_gram13_run32Rows.map Grid.ofRows
private theorem box17457_11_gram13_run32_eq : (box17457_11_gram13_run0.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b297628762)) = box17457_11_gram13_run32 := by decide +kernel

private def box17457_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram13_run32.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b5714321))).map Grid.toRows)
private def box17457_11_gram13_run64 : Option (Grid 12) := box17457_11_gram13_run64Rows.map Grid.ofRows
private theorem box17457_11_gram13_run64_eq : (box17457_11_gram13_run32.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b5714321)) = box17457_11_gram13_run64 := by decide +kernel

private def box17457_11_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram13_run64.bind (run row17457Orientation.signs 8 0x61b861a8a8b7b6a786a7879576a2ba82))).map Grid.toRows)
private def box17457_11_gram13_run96 : Option (Grid 12) := box17457_11_gram13_run96Rows.map Grid.ofRows
private theorem box17457_11_gram13_run96_eq : (box17457_11_gram13_run64.bind (run row17457Orientation.signs 8 0x61b861a8a8b7b6a786a7879576a2ba82)) = box17457_11_gram13_run96 := by decide +kernel

private theorem box17457_11_gram13_run : box17457_11_gram12_left.bind (run row17457Orientation.signs 104 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b29762876275627062615240217650925021306520b28786957065928387626052803240314321659076504350425032502130321086959053403165904350215051306520) = box17457_11_gram13_run96 :=
  run_from_eq row17457Orientation.signs 32 72 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b29762876275627062615240217650925021306520b28786957065928387626052803240314321659076504350425032502130321086959053403165904350215051306520 box17457_11_gram13_run0_eq (run_from_eq row17457Orientation.signs 32 40 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b297628762 box17457_11_gram13_run32_eq (run_from_eq row17457Orientation.signs 32 8 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b5714321 box17457_11_gram13_run64_eq (box17457_11_gram13_run96_eq)))

def box17457_11_gram13 : Tree 12 := .close 104 0x61b861a8a8b7b6a786a7879576a2ba82618287b186b1b691b981b971b271a860a1507150615021305120321071b8a8b7b6a786a7a297918797a6a296a096b985a985925391438762b6428032b571432186a09180a9602130321071b8a8b787959785a075ba7475627432803287b1a8609750765042507150213073205120321086958295a975a875a07587b29762876275627062615240217650925021306520b28786957065928387626052803240314321659076504350425032502130321086959053403165904350215051306520
private theorem box17457_11_gram13_checked : box17457_11_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram13_run (by decide +kernel)

private def box17457_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram12_right.bind (run row17457Orientation.signs 5 0x40314310a15440535130))).map Grid.toRows)
private def box17457_11_gram14_run0 : Option (Grid 12) := box17457_11_gram14_run0Rows.map Grid.ofRows
private theorem box17457_11_gram14_run0_eq : (box17457_11_gram12_right.bind (run row17457Orientation.signs 5 0x40314310a15440535130)) = box17457_11_gram14_run0 := by decide +kernel

private theorem box17457_11_gram14_run : box17457_11_gram12_right.bind (run row17457Orientation.signs 5 0x40314310a15440535130) = box17457_11_gram14_run0 :=
  box17457_11_gram14_run0_eq

private def box17457_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram14_run0 0 0 3 5 (-79725498073322) false).map Grid.toRows)
private def box17457_11_gram14_left : Option (Grid 12) := box17457_11_gram14_leftRows.map Grid.ofRows
private theorem box17457_11_gram14_left_eq : splitChild? row17457Orientation.signs box17457_11_gram14_run0 0 0 3 5 (-79725498073322) false = box17457_11_gram14_left := by decide +kernel

private def box17457_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram14_run0 0 0 3 5 (-79725498073322) true).map Grid.toRows)
private def box17457_11_gram14_right : Option (Grid 12) := box17457_11_gram14_rightRows.map Grid.ofRows
private theorem box17457_11_gram14_right_eq : splitChild? row17457Orientation.signs box17457_11_gram14_run0 0 0 3 5 (-79725498073322) true = box17457_11_gram14_right := by decide +kernel

private def box17457_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram14_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b09481938453b94391439043b091b981a0414031425043109485a09481939453845392814031849091804310b985a154b054985342538053405391434031435021505130))).map Grid.toRows)
private def box17457_11_gram15_run0 : Option (Grid 12) := box17457_11_gram15_run0Rows.map Grid.ofRows
private theorem box17457_11_gram15_run0_eq : (box17457_11_gram14_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b09481938453b94391439043b091b981a0414031425043109485a09481939453845392814031849091804310b985a154b054985342538053405391434031435021505130)) = box17457_11_gram15_run0 := by decide +kernel

private def box17457_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram15_run0.bind (run row17457Orientation.signs 13 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b0948193))).map Grid.toRows)
private def box17457_11_gram15_run32 : Option (Grid 12) := box17457_11_gram15_run32Rows.map Grid.ofRows
private theorem box17457_11_gram15_run32_eq : (box17457_11_gram15_run0.bind (run row17457Orientation.signs 13 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b0948193)) = box17457_11_gram15_run32 := by decide +kernel

private theorem box17457_11_gram15_run : box17457_11_gram14_left.bind (run row17457Orientation.signs 45 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b09481938453b94391439043b091b981a0414031425043109485a09481939453845392814031849091804310b985a154b054985342538053405391434031435021505130) = box17457_11_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 13 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b09481938453b94391439043b091b981a0414031425043109485a09481939453845392814031849091804310b985a154b054985342538053405391434031435021505130 box17457_11_gram15_run0_eq (box17457_11_gram15_run32_eq)

def box17457_11_gram15 : Tree 12 := .close 45 0x72a6a296a9b4b9a49253b981ba90a960a95032409485b09481938453b94391439043b091b981a0414031425043109485a09481939453845392814031849091804310b985a154b054985342538053405391434031435021505130
private theorem box17457_11_gram15_checked : box17457_11_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram15_run (by decide +kernel)

private def box17457_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram14_right.bind (run row17457Orientation.signs 13 0x3240431080914031918042504310b98598538053914340314310))).map Grid.toRows)
private def box17457_11_gram16_run0 : Option (Grid 12) := box17457_11_gram16_run0Rows.map Grid.ofRows
private theorem box17457_11_gram16_run0_eq : (box17457_11_gram14_right.bind (run row17457Orientation.signs 13 0x3240431080914031918042504310b98598538053914340314310)) = box17457_11_gram16_run0 := by decide +kernel

private theorem box17457_11_gram16_run : box17457_11_gram14_right.bind (run row17457Orientation.signs 13 0x3240431080914031918042504310b98598538053914340314310) = box17457_11_gram16_run0 :=
  box17457_11_gram16_run0_eq

private def box17457_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram16_run0 0 0 0 5 (101548238066521) false).map Grid.toRows)
private def box17457_11_gram16_left : Option (Grid 12) := box17457_11_gram16_leftRows.map Grid.ofRows
private theorem box17457_11_gram16_left_eq : splitChild? row17457Orientation.signs box17457_11_gram16_run0 0 0 0 5 (101548238066521) false = box17457_11_gram16_left := by decide +kernel

private def box17457_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram16_run0 0 0 0 5 (101548238066521) true).map Grid.toRows)
private def box17457_11_gram16_right : Option (Grid 12) := box17457_11_gram16_rightRows.map Grid.ofRows
private theorem box17457_11_gram16_right_eq : splitChild? row17457Orientation.signs box17457_11_gram16_run0 0 0 0 5 (101548238066521) true = box17457_11_gram16_right := by decide +kernel

private def box17457_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram16_left.bind (run row17457Orientation.signs 30 0xa786a8768695a875768265828672876287b18690659076507150813087a586958295a8b4845392539053805392437052843243216590325021505130))).map Grid.toRows)
private def box17457_11_gram17_run0 : Option (Grid 12) := box17457_11_gram17_run0Rows.map Grid.ofRows
private theorem box17457_11_gram17_run0_eq : (box17457_11_gram16_left.bind (run row17457Orientation.signs 30 0xa786a8768695a875768265828672876287b18690659076507150813087a586958295a8b4845392539053805392437052843243216590325021505130)) = box17457_11_gram17_run0 := by decide +kernel

private theorem box17457_11_gram17_run : box17457_11_gram16_left.bind (run row17457Orientation.signs 30 0xa786a8768695a875768265828672876287b18690659076507150813087a586958295a8b4845392539053805392437052843243216590325021505130) = box17457_11_gram17_run0 :=
  box17457_11_gram17_run0_eq

def box17457_11_gram17 : Tree 12 := .close 30 0xa786a8768695a875768265828672876287b18690659076507150813087a586958295a8b4845392539053805392437052843243216590325021505130
private theorem box17457_11_gram17_checked : box17457_11_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram17_run (by decide +kernel)

private def box17457_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram16_right.bind (run row17457Orientation.signs 32 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4ba42b981b281a0414031432164909180a960a9504250813082959485a094a154845392539053805391439043405284329281a041403143214250325021505130))).map Grid.toRows)
private def box17457_11_gram18_run0 : Option (Grid 12) := box17457_11_gram18_run0Rows.map Grid.ofRows
private theorem box17457_11_gram18_run0_eq : (box17457_11_gram16_right.bind (run row17457Orientation.signs 32 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4ba42b981b281a0414031432164909180a960a9504250813082959485a094a154845392539053805391439043405284329281a041403143214250325021505130)) = box17457_11_gram18_run0 := by decide +kernel

private def box17457_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram18_run0.bind (run row17457Orientation.signs 11 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4))).map Grid.toRows)
private def box17457_11_gram18_run32 : Option (Grid 12) := box17457_11_gram18_run32Rows.map Grid.ofRows
private theorem box17457_11_gram18_run32_eq : (box17457_11_gram18_run0.bind (run row17457Orientation.signs 11 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4)) = box17457_11_gram18_run32 := by decide +kernel

private theorem box17457_11_gram18_run : box17457_11_gram16_right.bind (run row17457Orientation.signs 43 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4ba42b981b281a0414031432164909180a960a9504250813082959485a094a154845392539053805391439043405284329281a041403143214250325021505130) = box17457_11_gram18_run32 :=
  run_from_eq row17457Orientation.signs 32 11 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4ba42b981b281a0414031432164909180a960a9504250813082959485a094a154845392539053805391439043405284329281a041403143214250325021505130 box17457_11_gram18_run0_eq (box17457_11_gram18_run32_eq)

def box17457_11_gram18 : Tree 12 := .close 43 0x60a4a094a964a05264a0649094a6a296a096a9b4b9a4ba42b981b281a0414031432164909180a960a9504250813082959485a094a154845392539053805391439043405284329281a041403143214250325021505130
private theorem box17457_11_gram18_checked : box17457_11_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_11_gram18_run (by decide +kernel)

def box17457_11_gram16 : Tree 12 := .split 13 0x3240431080914031918042504310b98598538053914340314310 0 5 (101548238066521) box17457_11_gram17 box17457_11_gram18
private theorem box17457_11_gram16_checked : box17457_11_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box17457_11_gram16_run box17457_11_gram16_left_eq box17457_11_gram16_right_eq box17457_11_gram17_checked box17457_11_gram18_checked

def box17457_11_gram14 : Tree 12 := .split 5 0x40314310a15440535130 3 5 (-79725498073322) box17457_11_gram15 box17457_11_gram16
private theorem box17457_11_gram14_checked : box17457_11_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_11_gram14_run box17457_11_gram14_left_eq box17457_11_gram14_right_eq box17457_11_gram15_checked box17457_11_gram16_checked

def box17457_11_gram12 : Tree 12 := .split 2 0x71209853 0 5 (91273359617413) box17457_11_gram13 box17457_11_gram14
private theorem box17457_11_gram12_checked : box17457_11_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_11_gram12_run box17457_11_gram12_left_eq box17457_11_gram12_right_eq box17457_11_gram13_checked box17457_11_gram14_checked

def box17457_11_gram6 : Tree 12 := .split 0 0x0 3 5 (-90571403606966) box17457_11_gram7 box17457_11_gram12
private theorem box17457_11_gram6_checked : box17457_11_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_11_gram6_run box17457_11_gram6_left_eq box17457_11_gram6_right_eq box17457_11_gram7_checked box17457_11_gram12_checked

def box17457_11_gram4 : Tree 12 := .split 4 0xba4298534253b543 0 5 (70723602719196) box17457_11_gram5 box17457_11_gram6
private theorem box17457_11_gram4_checked : box17457_11_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_11_gram4_run box17457_11_gram4_left_eq box17457_11_gram4_right_eq box17457_11_gram5_checked box17457_11_gram6_checked

private def box17457_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853))).map Grid.toRows)
private def box17457_11_gram19_run0 : Option (Grid 12) := box17457_11_gram19_run0Rows.map Grid.ofRows
private theorem box17457_11_gram19_run0_eq : (box17457_11_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853)) = box17457_11_gram19_run0 := by decide +kernel

private theorem box17457_11_gram19_run : box17457_11_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853) = box17457_11_gram19_run0 :=
  box17457_11_gram19_run0_eq

def box17457_11_gram19 : Tree 12 := .close 3 0x985353989853
private theorem box17457_11_gram19_checked : box17457_11_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_11_gram19_run (by decide +kernel)

def box17457_11_gram3 : Tree 12 := .split 1 0x7052 3 5 (-68879592539677) box17457_11_gram4 box17457_11_gram19
private theorem box17457_11_gram3_checked : box17457_11_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_11_gram3_run box17457_11_gram3_left_eq box17457_11_gram3_right_eq box17457_11_gram4_checked box17457_11_gram19_checked

private def box17457_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram2_right.bind (run row17457Orientation.signs 10 0x4031431050828091403143109143403143104095))).map Grid.toRows)
private def box17457_11_gram20_run0 : Option (Grid 12) := box17457_11_gram20_run0Rows.map Grid.ofRows
private theorem box17457_11_gram20_run0_eq : (box17457_11_gram2_right.bind (run row17457Orientation.signs 10 0x4031431050828091403143109143403143104095)) = box17457_11_gram20_run0 := by decide +kernel

private theorem box17457_11_gram20_run : box17457_11_gram2_right.bind (run row17457Orientation.signs 10 0x4031431050828091403143109143403143104095) = box17457_11_gram20_run0 :=
  box17457_11_gram20_run0_eq

private def box17457_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram20_run0 0 0 3 5 (-68879592539677) false).map Grid.toRows)
private def box17457_11_gram20_left : Option (Grid 12) := box17457_11_gram20_leftRows.map Grid.ofRows
private theorem box17457_11_gram20_left_eq : splitChild? row17457Orientation.signs box17457_11_gram20_run0 0 0 3 5 (-68879592539677) false = box17457_11_gram20_left := by decide +kernel

private def box17457_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_11_gram20_run0 0 0 3 5 (-68879592539677) true).map Grid.toRows)
private def box17457_11_gram20_right : Option (Grid 12) := box17457_11_gram20_rightRows.map Grid.ofRows
private theorem box17457_11_gram20_right_eq : splitChild? row17457Orientation.signs box17457_11_gram20_run0 0 0 3 5 (-68879592539677) true = box17457_11_gram20_right := by decide +kernel

private def box17457_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram20_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a95094505340924032404310b0549853945380539143904350438091a04140314250534091404310a154914390435043403151304310b985a094509442534053b543403198504350))).map Grid.toRows)
private def box17457_11_gram21_run0 : Option (Grid 12) := box17457_11_gram21_run0Rows.map Grid.ofRows
private theorem box17457_11_gram21_run0_eq : (box17457_11_gram20_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a95094505340924032404310b0549853945380539143904350438091a04140314250534091404310a154914390435043403151304310b985a094509442534053b543403198504350)) = box17457_11_gram21_run0 := by decide +kernel

private def box17457_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram21_run0.bind (run row17457Orientation.signs 16 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a950945053409240))).map Grid.toRows)
private def box17457_11_gram21_run32 : Option (Grid 12) := box17457_11_gram21_run32Rows.map Grid.ofRows
private theorem box17457_11_gram21_run32_eq : (box17457_11_gram21_run0.bind (run row17457Orientation.signs 16 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a950945053409240)) = box17457_11_gram21_run32 := by decide +kernel

private theorem box17457_11_gram21_run : box17457_11_gram20_left.bind (run row17457Orientation.signs 48 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a95094505340924032404310b0549853945380539143904350438091a04140314250534091404310a154914390435043403151304310b985a094509442534053b543403198504350) = box17457_11_gram21_run32 :=
  run_from_eq row17457Orientation.signs 32 16 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a95094505340924032404310b0549853945380539143904350438091a04140314250534091404310a154914390435043403151304310b985a094509442534053b543403198504350 box17457_11_gram21_run0_eq (box17457_11_gram21_run32_eq)

def box17457_11_gram21 : Tree 12 := .close 48 0x72a6a296a9b4b9a494539253b981ba908190b9809180a960a95094505340924032404310b0549853945380539143904350438091a04140314250534091404310a154914390435043403151304310b985a094509442534053b543403198504350
private theorem box17457_11_gram21_checked : box17457_11_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box17457_11_gram21_run (by decide +kernel)

private def box17457_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_11_gram20_right.bind (run row17457Orientation.signs 3 0x985353989853))).map Grid.toRows)
private def box17457_11_gram22_run0 : Option (Grid 12) := box17457_11_gram22_run0Rows.map Grid.ofRows
private theorem box17457_11_gram22_run0_eq : (box17457_11_gram20_right.bind (run row17457Orientation.signs 3 0x985353989853)) = box17457_11_gram22_run0 := by decide +kernel

private theorem box17457_11_gram22_run : box17457_11_gram20_right.bind (run row17457Orientation.signs 3 0x985353989853) = box17457_11_gram22_run0 :=
  box17457_11_gram22_run0_eq

def box17457_11_gram22 : Tree 12 := .close 3 0x985353989853
private theorem box17457_11_gram22_checked : box17457_11_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_11_gram22_run (by decide +kernel)

def box17457_11_gram20 : Tree 12 := .split 10 0x4031431050828091403143109143403143104095 3 5 (-68879592539677) box17457_11_gram21 box17457_11_gram22
private theorem box17457_11_gram20_checked : box17457_11_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_11_gram20_run box17457_11_gram20_left_eq box17457_11_gram20_right_eq box17457_11_gram21_checked box17457_11_gram22_checked

def box17457_11_gram2 : Tree 12 := .split 0 0x0 0 5 (111823116515630) box17457_11_gram3 box17457_11_gram20
private theorem box17457_11_gram2_checked : box17457_11_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_11_gram2_run box17457_11_gram2_left_eq box17457_11_gram2_right_eq box17457_11_gram3_checked box17457_11_gram20_checked

def box17457_11_gram0 : Tree 12 := .split 4 0x2130a094b3823280 3 5 (-112263214674255) box17457_11_gram1 box17457_11_gram2
private theorem box17457_11_gram0_checked : box17457_11_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_11_start = true :=
  Tree.checkToFrom_split_eq box17457_11_gram0_run box17457_11_gram0_left_eq box17457_11_gram0_right_eq box17457_11_gram1_checked box17457_11_gram2_checked

def box17457_11 : CoherenceTree 12 := .box box17457_11_gram0

theorem box17457_11_checked : box17457_11.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17457_11_gram0)
    box17457_11_start_eq box17457_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
