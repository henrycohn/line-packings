module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram721_run : box17503_2_gram720_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram720_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram720_left

private def box17503_2_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram720_left 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram721_left : Option (Grid 11) := box17503_2_gram721_leftRows.map Grid.ofRows
private theorem box17503_2_gram721_left_eq : splitChild? row17503Orientation.signs box17503_2_gram720_left 0 0 1 8 (170531361739392) false = box17503_2_gram721_left := by decide +kernel

private def box17503_2_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram720_left 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram721_right : Option (Grid 11) := box17503_2_gram721_rightRows.map Grid.ofRows
private theorem box17503_2_gram721_right_eq : splitChild? row17503Orientation.signs box17503_2_gram720_left 0 0 1 8 (170531361739392) true = box17503_2_gram721_right := by decide +kernel

private def box17503_2_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram721_left.bind (run row17503Orientation.signs 4 0x9183938191838031))).map Grid.toRows)
private def box17503_2_gram722_run0 : Option (Grid 11) := box17503_2_gram722_run0Rows.map Grid.ofRows
private theorem box17503_2_gram722_run0_eq : (box17503_2_gram721_left.bind (run row17503Orientation.signs 4 0x9183938191838031)) = box17503_2_gram722_run0 := by decide +kernel

private theorem box17503_2_gram722_run : box17503_2_gram721_left.bind (run row17503Orientation.signs 4 0x9183938191838031) = box17503_2_gram722_run0 :=
  box17503_2_gram722_run0_eq

private def box17503_2_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram722_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram722_left : Option (Grid 11) := box17503_2_gram722_leftRows.map Grid.ofRows
private theorem box17503_2_gram722_left_eq : splitChild? row17503Orientation.signs box17503_2_gram722_run0 0 0 1 10 (130949914761344) false = box17503_2_gram722_left := by decide +kernel

private def box17503_2_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram722_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram722_right : Option (Grid 11) := box17503_2_gram722_rightRows.map Grid.ofRows
private theorem box17503_2_gram722_right_eq : splitChild? row17503Orientation.signs box17503_2_gram722_run0 0 0 1 10 (130949914761344) true = box17503_2_gram722_right := by decide +kernel

private theorem box17503_2_gram723_run : box17503_2_gram722_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram722_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram722_left

private def box17503_2_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram722_left 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram723_left : Option (Grid 11) := box17503_2_gram723_leftRows.map Grid.ofRows
private theorem box17503_2_gram723_left_eq : splitChild? row17503Orientation.signs box17503_2_gram722_left 0 0 8 10 (-79303983267753) false = box17503_2_gram723_left := by decide +kernel

private def box17503_2_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram722_left 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram723_right : Option (Grid 11) := box17503_2_gram723_rightRows.map Grid.ofRows
private theorem box17503_2_gram723_right_eq : splitChild? row17503Orientation.signs box17503_2_gram722_left 0 0 8 10 (-79303983267753) true = box17503_2_gram723_right := by decide +kernel

private def box17503_2_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram723_left.bind (run row17503Orientation.signs 8 0x74a1745375a154a14381a25175a853a851a884a1a381))).map Grid.toRows)
private def box17503_2_gram724_run0 : Option (Grid 11) := box17503_2_gram724_run0Rows.map Grid.ofRows
private theorem box17503_2_gram724_run0_eq : (box17503_2_gram723_left.bind (run row17503Orientation.signs 8 0x74a1745375a154a14381a25175a853a851a884a1a381)) = box17503_2_gram724_run0 := by decide +kernel

private def box17503_2_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram724_run0.bind (run row17503Orientation.signs 3 0x74a1745375a1))).map Grid.toRows)
private def box17503_2_gram724_run8 : Option (Grid 11) := box17503_2_gram724_run8Rows.map Grid.ofRows
private theorem box17503_2_gram724_run8_eq : (box17503_2_gram724_run0.bind (run row17503Orientation.signs 3 0x74a1745375a1)) = box17503_2_gram724_run8 := by decide +kernel

private theorem box17503_2_gram724_run : box17503_2_gram723_left.bind (run row17503Orientation.signs 11 0x74a1745375a154a14381a25175a853a851a884a1a381) = box17503_2_gram724_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x74a1745375a154a14381a25175a853a851a884a1a381 box17503_2_gram724_run0_eq (box17503_2_gram724_run8_eq)

private def box17503_2_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram724_run8 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram724_left : Option (Grid 11) := box17503_2_gram724_leftRows.map Grid.ofRows
private theorem box17503_2_gram724_left_eq : splitChild? row17503Orientation.signs box17503_2_gram724_run8 0 0 1 8 (158043378044919) false = box17503_2_gram724_left := by decide +kernel

private def box17503_2_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram724_run8 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram724_right : Option (Grid 11) := box17503_2_gram724_rightRows.map Grid.ofRows
private theorem box17503_2_gram724_right_eq : splitChild? row17503Orientation.signs box17503_2_gram724_run8 0 0 1 8 (158043378044919) true = box17503_2_gram724_right := by decide +kernel

private def box17503_2_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram724_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a0215051a850a8a985954393814381a0818031))).map Grid.toRows)
private def box17503_2_gram725_run0 : Option (Grid 11) := box17503_2_gram725_run0Rows.map Grid.ofRows
private theorem box17503_2_gram725_run0_eq : (box17503_2_gram724_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a0215051a850a8a985954393814381a0818031)) = box17503_2_gram725_run0 := by decide +kernel

private def box17503_2_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram725_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a02150))).map Grid.toRows)
private def box17503_2_gram725_run8 : Option (Grid 11) := box17503_2_gram725_run8Rows.map Grid.ofRows
private theorem box17503_2_gram725_run8_eq : (box17503_2_gram725_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a02150)) = box17503_2_gram725_run8 := by decide +kernel

private theorem box17503_2_gram725_run : box17503_2_gram724_left.bind (run row17503Orientation.signs 16 0x9276928597a4954354a1725182a0215051a850a8a985954393814381a0818031) = box17503_2_gram725_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9276928597a4954354a1725182a0215051a850a8a985954393814381a0818031 box17503_2_gram725_run0_eq (box17503_2_gram725_run8_eq)

def box17503_2_gram725 : Tree 11 := .close 16 0x9276928597a4954354a1725182a0215051a850a8a985954393814381a0818031
private theorem box17503_2_gram725_checked : box17503_2_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram724_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram725_run (by decide +kernel)

private def box17503_2_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram724_right.bind (run row17503Orientation.signs 8 0x9276928597a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram726_run0 : Option (Grid 11) := box17503_2_gram726_run0Rows.map Grid.ofRows
private theorem box17503_2_gram726_run0_eq : (box17503_2_gram724_right.bind (run row17503Orientation.signs 8 0x9276928597a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031)) = box17503_2_gram726_run0 := by decide +kernel

private def box17503_2_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram726_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a19381725182a0215053a891a851a8))).map Grid.toRows)
private def box17503_2_gram726_run8 : Option (Grid 11) := box17503_2_gram726_run8Rows.map Grid.ofRows
private theorem box17503_2_gram726_run8_eq : (box17503_2_gram726_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a19381725182a0215053a891a851a8)) = box17503_2_gram726_run8 := by decide +kernel

private def box17503_2_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram726_run8.bind (run row17503Orientation.signs 4 0x9276928597a49543))).map Grid.toRows)
private def box17503_2_gram726_run16 : Option (Grid 11) := box17503_2_gram726_run16Rows.map Grid.ofRows
private theorem box17503_2_gram726_run16_eq : (box17503_2_gram726_run8.bind (run row17503Orientation.signs 4 0x9276928597a49543)) = box17503_2_gram726_run16 := by decide +kernel

private theorem box17503_2_gram726_run : box17503_2_gram724_right.bind (run row17503Orientation.signs 20 0x9276928597a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031) = box17503_2_gram726_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276928597a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031 box17503_2_gram726_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276928597a4954354a19381725182a0215053a891a851a8 box17503_2_gram726_run8_eq (box17503_2_gram726_run16_eq))

def box17503_2_gram726 : Tree 11 := .close 20 0x9276928597a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031
private theorem box17503_2_gram726_checked : box17503_2_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram724_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram726_run (by decide +kernel)

def box17503_2_gram724 : Tree 11 := .split 11 0x74a1745375a154a14381a25175a853a851a884a1a381 1 8 (158043378044919) box17503_2_gram725 box17503_2_gram726
private theorem box17503_2_gram724_checked : box17503_2_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram723_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram724_run box17503_2_gram724_left_eq box17503_2_gram724_right_eq box17503_2_gram725_checked box17503_2_gram726_checked

private def box17503_2_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram723_right.bind (run row17503Orientation.signs 8 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a575a154a1a081a25151a8a08384a1a381))).map Grid.toRows)
private def box17503_2_gram727_run0 : Option (Grid 11) := box17503_2_gram727_run0Rows.map Grid.ofRows
private theorem box17503_2_gram727_run0_eq : (box17503_2_gram723_right.bind (run row17503Orientation.signs 8 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a575a154a1a081a25151a8a08384a1a381)) = box17503_2_gram727_run0 := by decide +kernel

private def box17503_2_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram727_run0.bind (run row17503Orientation.signs 8 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a5))).map Grid.toRows)
private def box17503_2_gram727_run8 : Option (Grid 11) := box17503_2_gram727_run8Rows.map Grid.ofRows
private theorem box17503_2_gram727_run8_eq : (box17503_2_gram727_run0.bind (run row17503Orientation.signs 8 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a5)) = box17503_2_gram727_run8 := by decide +kernel

private def box17503_2_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram727_run8.bind (run row17503Orientation.signs 7 0x72a121a0a28582a053a8a285a371))).map Grid.toRows)
private def box17503_2_gram727_run16 : Option (Grid 11) := box17503_2_gram727_run16Rows.map Grid.ofRows
private theorem box17503_2_gram727_run16_eq : (box17503_2_gram727_run8.bind (run row17503Orientation.signs 7 0x72a121a0a28582a053a8a285a371)) = box17503_2_gram727_run16 := by decide +kernel

private theorem box17503_2_gram727_run : box17503_2_gram723_right.bind (run row17503Orientation.signs 23 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a575a154a1a081a25151a8a08384a1a381) = box17503_2_gram727_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a575a154a1a081a25151a8a08384a1a381 box17503_2_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a5 box17503_2_gram727_run8_eq (box17503_2_gram727_run16_eq))

private def box17503_2_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram727_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram727_left : Option (Grid 11) := box17503_2_gram727_leftRows.map Grid.ofRows
private theorem box17503_2_gram727_left_eq : splitChild? row17503Orientation.signs box17503_2_gram727_run16 0 0 1 8 (158043378044919) false = box17503_2_gram727_left := by decide +kernel

private def box17503_2_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram727_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram727_right : Option (Grid 11) := box17503_2_gram727_rightRows.map Grid.ofRows
private theorem box17503_2_gram727_right_eq : splitChild? row17503Orientation.signs box17503_2_gram727_run16 0 0 1 8 (158043378044919) true = box17503_2_gram727_right := by decide +kernel

private def box17503_2_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram727_left.bind (run row17503Orientation.signs 8 0xa24121a0a24021a9429882a772969276a98592859184954387a184a140a1a981978193814381a08187318031))).map Grid.toRows)
private def box17503_2_gram728_run0 : Option (Grid 11) := box17503_2_gram728_run0Rows.map Grid.ofRows
private theorem box17503_2_gram728_run0_eq : (box17503_2_gram727_left.bind (run row17503Orientation.signs 8 0xa24121a0a24021a9429882a772969276a98592859184954387a184a140a1a981978193814381a08187318031)) = box17503_2_gram728_run0 := by decide +kernel

private def box17503_2_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram728_run0.bind (run row17503Orientation.signs 8 0xa24121a0a24021a9429882a772969276a98592859184954387a184a1))).map Grid.toRows)
private def box17503_2_gram728_run8 : Option (Grid 11) := box17503_2_gram728_run8Rows.map Grid.ofRows
private theorem box17503_2_gram728_run8_eq : (box17503_2_gram728_run0.bind (run row17503Orientation.signs 8 0xa24121a0a24021a9429882a772969276a98592859184954387a184a1)) = box17503_2_gram728_run8 := by decide +kernel

private def box17503_2_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram728_run8.bind (run row17503Orientation.signs 6 0xa24121a0a24021a9429882a7))).map Grid.toRows)
private def box17503_2_gram728_run16 : Option (Grid 11) := box17503_2_gram728_run16Rows.map Grid.ofRows
private theorem box17503_2_gram728_run16_eq : (box17503_2_gram728_run8.bind (run row17503Orientation.signs 6 0xa24121a0a24021a9429882a7)) = box17503_2_gram728_run16 := by decide +kernel

private theorem box17503_2_gram728_run : box17503_2_gram727_left.bind (run row17503Orientation.signs 22 0xa24121a0a24021a9429882a772969276a98592859184954387a184a140a1a981978193814381a08187318031) = box17503_2_gram728_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa24121a0a24021a9429882a772969276a98592859184954387a184a140a1a981978193814381a08187318031 box17503_2_gram728_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa24121a0a24021a9429882a772969276a98592859184954387a184a1 box17503_2_gram728_run8_eq (box17503_2_gram728_run16_eq))

def box17503_2_gram728 : Tree 11 := .close 22 0xa24121a0a24021a9429882a772969276a98592859184954387a184a140a1a981978193814381a08187318031
private theorem box17503_2_gram728_checked : box17503_2_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram727_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram728_run (by decide +kernel)

private def box17503_2_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram727_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a891a851a8a381a08187318031))).map Grid.toRows)
private def box17503_2_gram729_run0 : Option (Grid 11) := box17503_2_gram729_run0Rows.map Grid.ofRows
private theorem box17503_2_gram729_run0_eq : (box17503_2_gram727_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a891a851a8a381a08187318031)) = box17503_2_gram729_run0 := by decide +kernel

private def box17503_2_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram729_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a0))).map Grid.toRows)
private def box17503_2_gram729_run8 : Option (Grid 11) := box17503_2_gram729_run8Rows.map Grid.ofRows
private theorem box17503_2_gram729_run8_eq : (box17503_2_gram729_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a0)) = box17503_2_gram729_run8 := by decide +kernel

private def box17503_2_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram729_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_2_gram729_run16 : Option (Grid 11) := box17503_2_gram729_run16Rows.map Grid.ofRows
private theorem box17503_2_gram729_run16_eq : (box17503_2_gram729_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_2_gram729_run16 := by decide +kernel

private theorem box17503_2_gram729_run : box17503_2_gram727_right.bind (run row17503Orientation.signs 17 0x92769285954354a1978193814381725182a021a053a891a851a8a381a08187318031) = box17503_2_gram729_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92769285954354a1978193814381725182a021a053a891a851a8a381a08187318031 box17503_2_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285954354a1978193814381725182a0 box17503_2_gram729_run8_eq (box17503_2_gram729_run16_eq))

def box17503_2_gram729 : Tree 11 := .close 17 0x92769285954354a1978193814381725182a021a053a891a851a8a381a08187318031
private theorem box17503_2_gram729_checked : box17503_2_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram727_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram729_run (by decide +kernel)

def box17503_2_gram727 : Tree 11 := .split 23 0x72a121a0a28582a053a8a285a37182a0a28571a487a17451425182a087a575a154a1a081a25151a8a08384a1a381 1 8 (158043378044919) box17503_2_gram728 box17503_2_gram729
private theorem box17503_2_gram727_checked : box17503_2_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram723_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram727_run box17503_2_gram727_left_eq box17503_2_gram727_right_eq box17503_2_gram728_checked box17503_2_gram729_checked

def box17503_2_gram723 : Tree 11 := .split 0 0x0 8 10 (-79303983267753) box17503_2_gram724 box17503_2_gram727
private theorem box17503_2_gram723_checked : box17503_2_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram722_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram723_run box17503_2_gram723_left_eq box17503_2_gram723_right_eq box17503_2_gram724_checked box17503_2_gram727_checked

private def box17503_2_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram722_right.bind (run row17503Orientation.signs 6 0x9183938191a451a440a1a371))).map Grid.toRows)
private def box17503_2_gram730_run0 : Option (Grid 11) := box17503_2_gram730_run0Rows.map Grid.ofRows
private theorem box17503_2_gram730_run0_eq : (box17503_2_gram722_right.bind (run row17503Orientation.signs 6 0x9183938191a451a440a1a371)) = box17503_2_gram730_run0 := by decide +kernel

private theorem box17503_2_gram730_run : box17503_2_gram722_right.bind (run row17503Orientation.signs 6 0x9183938191a451a440a1a371) = box17503_2_gram730_run0 :=
  box17503_2_gram730_run0_eq

private def box17503_2_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram730_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram730_left : Option (Grid 11) := box17503_2_gram730_leftRows.map Grid.ofRows
private theorem box17503_2_gram730_left_eq : splitChild? row17503Orientation.signs box17503_2_gram730_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram730_left := by decide +kernel

private def box17503_2_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram730_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram730_right : Option (Grid 11) := box17503_2_gram730_rightRows.map Grid.ofRows
private theorem box17503_2_gram730_right_eq : splitChild? row17503Orientation.signs box17503_2_gram730_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram730_right := by decide +kernel

private def box17503_2_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram730_left.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a081))).map Grid.toRows)
private def box17503_2_gram731_run0 : Option (Grid 11) := box17503_2_gram731_run0Rows.map Grid.ofRows
private theorem box17503_2_gram731_run0_eq : (box17503_2_gram730_left.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a081)) = box17503_2_gram731_run0 := by decide +kernel

private def box17503_2_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run0.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a19381))).map Grid.toRows)
private def box17503_2_gram731_run8 : Option (Grid 11) := box17503_2_gram731_run8Rows.map Grid.ofRows
private theorem box17503_2_gram731_run8_eq : (box17503_2_gram731_run0.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a19381)) = box17503_2_gram731_run8 := by decide +kernel

private def box17503_2_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run8.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a1938174517251))).map Grid.toRows)
private def box17503_2_gram731_run16 : Option (Grid 11) := box17503_2_gram731_run16Rows.map Grid.ofRows
private theorem box17503_2_gram731_run16_eq : (box17503_2_gram731_run8.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a1938174517251)) = box17503_2_gram731_run16 := by decide +kernel

private def box17503_2_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run16.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a985))).map Grid.toRows)
private def box17503_2_gram731_run24 : Option (Grid 11) := box17503_2_gram731_run24Rows.map Grid.ofRows
private theorem box17503_2_gram731_run24_eq : (box17503_2_gram731_run16.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a985)) = box17503_2_gram731_run24 := by decide +kernel

private def box17503_2_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run24.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543))).map Grid.toRows)
private def box17503_2_gram731_run32 : Option (Grid 11) := box17503_2_gram731_run32Rows.map Grid.ofRows
private theorem box17503_2_gram731_run32_eq : (box17503_2_gram731_run24.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543)) = box17503_2_gram731_run32 := by decide +kernel

private def box17503_2_gram731_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run32.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a49543))).map Grid.toRows)
private def box17503_2_gram731_run40 : Option (Grid 11) := box17503_2_gram731_run40Rows.map Grid.ofRows
private theorem box17503_2_gram731_run40_eq : (box17503_2_gram731_run32.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a49543)) = box17503_2_gram731_run40 := by decide +kernel

private def box17503_2_gram731_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run40.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8))).map Grid.toRows)
private def box17503_2_gram731_run48 : Option (Grid 11) := box17503_2_gram731_run48Rows.map Grid.ofRows
private theorem box17503_2_gram731_run48_eq : (box17503_2_gram731_run40.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8)) = box17503_2_gram731_run48 := by decide +kernel

private def box17503_2_gram731_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run48.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a4954393814381))).map Grid.toRows)
private def box17503_2_gram731_run56 : Option (Grid 11) := box17503_2_gram731_run56Rows.map Grid.ofRows
private theorem box17503_2_gram731_run56_eq : (box17503_2_gram731_run48.bind (run row17503Orientation.signs 8 0x95a8729691a497a192a1a94191a8a98591a4954393814381)) = box17503_2_gram731_run56 := by decide +kernel

private def box17503_2_gram731_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_run56.bind (run row17503Orientation.signs 4 0x95a8729691a497a1))).map Grid.toRows)
private def box17503_2_gram731_run64 : Option (Grid 11) := box17503_2_gram731_run64Rows.map Grid.ofRows
private theorem box17503_2_gram731_run64_eq : (box17503_2_gram731_run56.bind (run row17503Orientation.signs 4 0x95a8729691a497a1)) = box17503_2_gram731_run64 := by decide +kernel

private theorem box17503_2_gram731_run : box17503_2_gram730_left.bind (run row17503Orientation.signs 68 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a081) = box17503_2_gram731_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a081 box17503_2_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a19381 box17503_2_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a1938174517251 box17503_2_gram731_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a985 box17503_2_gram731_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543 box17503_2_gram731_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a49543 box17503_2_gram731_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8 box17503_2_gram731_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x95a8729691a497a192a1a94191a8a98591a4954393814381 box17503_2_gram731_run56_eq (box17503_2_gram731_run64_eq))))))))

private def box17503_2_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram731_run64 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram731_left : Option (Grid 11) := box17503_2_gram731_leftRows.map Grid.ofRows
private theorem box17503_2_gram731_left_eq : splitChild? row17503Orientation.signs box17503_2_gram731_run64 0 0 1 8 (158043378044919) false = box17503_2_gram731_left := by decide +kernel

private def box17503_2_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram731_run64 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram731_right : Option (Grid 11) := box17503_2_gram731_rightRows.map Grid.ofRows
private theorem box17503_2_gram731_right_eq : splitChild? row17503Orientation.signs box17503_2_gram731_run64 0 0 1 8 (158043378044919) true = box17503_2_gram731_right := by decide +kernel

private def box17503_2_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_left.bind (run row17503Orientation.signs 8 0x91309310905290a1a9819381a081908192718031))).map Grid.toRows)
private def box17503_2_gram732_run0 : Option (Grid 11) := box17503_2_gram732_run0Rows.map Grid.ofRows
private theorem box17503_2_gram732_run0_eq : (box17503_2_gram731_left.bind (run row17503Orientation.signs 8 0x91309310905290a1a9819381a081908192718031)) = box17503_2_gram732_run0 := by decide +kernel

private def box17503_2_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram732_run0.bind (run row17503Orientation.signs 2 0x91309310))).map Grid.toRows)
private def box17503_2_gram732_run8 : Option (Grid 11) := box17503_2_gram732_run8Rows.map Grid.ofRows
private theorem box17503_2_gram732_run8_eq : (box17503_2_gram732_run0.bind (run row17503Orientation.signs 2 0x91309310)) = box17503_2_gram732_run8 := by decide +kernel

private theorem box17503_2_gram732_run : box17503_2_gram731_left.bind (run row17503Orientation.signs 10 0x91309310905290a1a9819381a081908192718031) = box17503_2_gram732_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91309310905290a1a9819381a081908192718031 box17503_2_gram732_run0_eq (box17503_2_gram732_run8_eq)

def box17503_2_gram732 : Tree 11 := .close 10 0x91309310905290a1a9819381a081908192718031
private theorem box17503_2_gram732_checked : box17503_2_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram732_run (by decide +kernel)

private def box17503_2_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram731_right.bind (run row17503Orientation.signs 8 0x931093a8905292a190a1a391a9819081))).map Grid.toRows)
private def box17503_2_gram733_run0 : Option (Grid 11) := box17503_2_gram733_run0Rows.map Grid.ofRows
private theorem box17503_2_gram733_run0_eq : (box17503_2_gram731_right.bind (run row17503Orientation.signs 8 0x931093a8905292a190a1a391a9819081)) = box17503_2_gram733_run0 := by decide +kernel

private theorem box17503_2_gram733_run : box17503_2_gram731_right.bind (run row17503Orientation.signs 8 0x931093a8905292a190a1a391a9819081) = box17503_2_gram733_run0 :=
  box17503_2_gram733_run0_eq

def box17503_2_gram733 : Tree 11 := .close 8 0x931093a8905292a190a1a391a9819081
private theorem box17503_2_gram733_checked : box17503_2_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram731_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram733_run (by decide +kernel)

def box17503_2_gram731 : Tree 11 := .split 68 0x95a8729691a497a192a1a94191a8a98591a495439381438191a8a98591a4954384a18491938191a8a98591a49543938191a8a98591a495439381a98591a49543938191a8a9859543938191a8a9859543938153a891a8a98591a4a37171a4954374a193817451725191a850a8a9859543504375a154a193814381a25175a853a891a851a884a1a081 1 8 (158043378044919) box17503_2_gram732 box17503_2_gram733
private theorem box17503_2_gram731_checked : box17503_2_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram730_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram731_run box17503_2_gram731_left_eq box17503_2_gram731_right_eq box17503_2_gram732_checked box17503_2_gram733_checked

private def box17503_2_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram730_right.bind (run row17503Orientation.signs 5 0x54a1a25153a851a884a1))).map Grid.toRows)
private def box17503_2_gram734_run0 : Option (Grid 11) := box17503_2_gram734_run0Rows.map Grid.ofRows
private theorem box17503_2_gram734_run0_eq : (box17503_2_gram730_right.bind (run row17503Orientation.signs 5 0x54a1a25153a851a884a1)) = box17503_2_gram734_run0 := by decide +kernel

private theorem box17503_2_gram734_run : box17503_2_gram730_right.bind (run row17503Orientation.signs 5 0x54a1a25153a851a884a1) = box17503_2_gram734_run0 :=
  box17503_2_gram734_run0_eq

private def box17503_2_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram734_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram734_left : Option (Grid 11) := box17503_2_gram734_leftRows.map Grid.ofRows
private theorem box17503_2_gram734_left_eq : splitChild? row17503Orientation.signs box17503_2_gram734_run0 0 0 1 8 (158043378044919) false = box17503_2_gram734_left := by decide +kernel

private def box17503_2_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram734_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram734_right : Option (Grid 11) := box17503_2_gram734_rightRows.map Grid.ofRows
private theorem box17503_2_gram734_right_eq : splitChild? row17503Orientation.signs box17503_2_gram734_run0 0 0 1 8 (158043378044919) true = box17503_2_gram734_right := by decide +kernel

private def box17503_2_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram734_left.bind (run row17503Orientation.signs 8 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_2_gram735_run0 : Option (Grid 11) := box17503_2_gram735_run0Rows.map Grid.ofRows
private theorem box17503_2_gram735_run0_eq : (box17503_2_gram734_left.bind (run row17503Orientation.signs 8 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3954384a1a38193814381a08140818031)) = box17503_2_gram735_run0 := by decide +kernel

private def box17503_2_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram735_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3))).map Grid.toRows)
private def box17503_2_gram735_run8 : Option (Grid 11) := box17503_2_gram735_run8Rows.map Grid.ofRows
private theorem box17503_2_gram735_run8_eq : (box17503_2_gram735_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3)) = box17503_2_gram735_run8 := by decide +kernel

private def box17503_2_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram735_run8.bind (run row17503Orientation.signs 8 0x9276928597a4954374a154a193814381725182a02150743075a8))).map Grid.toRows)
private def box17503_2_gram735_run16 : Option (Grid 11) := box17503_2_gram735_run16Rows.map Grid.ofRows
private theorem box17503_2_gram735_run16_eq : (box17503_2_gram735_run8.bind (run row17503Orientation.signs 8 0x9276928597a4954374a154a193814381725182a02150743075a8)) = box17503_2_gram735_run16 := by decide +kernel

private def box17503_2_gram735_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram735_run16.bind (run row17503Orientation.signs 5 0x9276928597a4954374a1))).map Grid.toRows)
private def box17503_2_gram735_run24 : Option (Grid 11) := box17503_2_gram735_run24Rows.map Grid.ofRows
private theorem box17503_2_gram735_run24_eq : (box17503_2_gram735_run16.bind (run row17503Orientation.signs 5 0x9276928597a4954374a1)) = box17503_2_gram735_run24 := by decide +kernel

private theorem box17503_2_gram735_run : box17503_2_gram734_left.bind (run row17503Orientation.signs 29 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3954384a1a38193814381a08140818031) = box17503_2_gram735_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3954384a1a38193814381a08140818031 box17503_2_gram735_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3 box17503_2_gram735_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276928597a4954374a154a193814381725182a02150743075a8 box17503_2_gram735_run16_eq (box17503_2_gram735_run24_eq)))

def box17503_2_gram735 : Tree 11 := .close 29 0x9276928597a4954374a154a193814381725182a02150743075a853a891a851a870a850a8a985918487a3954384a1a38193814381a08140818031
private theorem box17503_2_gram735_checked : box17503_2_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram734_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram735_run (by decide +kernel)

private def box17503_2_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram734_right.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram736_run0 : Option (Grid 11) := box17503_2_gram736_run0Rows.map Grid.ofRows
private theorem box17503_2_gram736_run0_eq : (box17503_2_gram734_right.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943954384a1a981a38193814381a0818031)) = box17503_2_gram736_run0 := by decide +kernel

private def box17503_2_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram736_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943))).map Grid.toRows)
private def box17503_2_gram736_run8 : Option (Grid 11) := box17503_2_gram736_run8Rows.map Grid.ofRows
private theorem box17503_2_gram736_run8_eq : (box17503_2_gram736_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943)) = box17503_2_gram736_run8 := by decide +kernel

private def box17503_2_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram736_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a02150))).map Grid.toRows)
private def box17503_2_gram736_run16 : Option (Grid 11) := box17503_2_gram736_run16Rows.map Grid.ofRows
private theorem box17503_2_gram736_run16_eq : (box17503_2_gram736_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a02150)) = box17503_2_gram736_run16 := by decide +kernel

private def box17503_2_gram736_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram736_run16.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a1))).map Grid.toRows)
private def box17503_2_gram736_run24 : Option (Grid 11) := box17503_2_gram736_run24Rows.map Grid.ofRows
private theorem box17503_2_gram736_run24_eq : (box17503_2_gram736_run16.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a285928597a4954387a1)) = box17503_2_gram736_run24 := by decide +kernel

private def box17503_2_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram736_run24.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_2_gram736_run32 : Option (Grid 11) := box17503_2_gram736_run32Rows.map Grid.ofRows
private theorem box17503_2_gram736_run32_eq : (box17503_2_gram736_run24.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_2_gram736_run32 := by decide +kernel

private theorem box17503_2_gram736_run : box17503_2_gram734_right.bind (run row17503Orientation.signs 35 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943954384a1a981a38193814381a0818031) = box17503_2_gram736_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943954384a1a981a38193814381a0818031 box17503_2_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943 box17503_2_gram736_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a02150 box17503_2_gram736_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a7729692768295a285928597a4954387a1 box17503_2_gram736_run24_eq (box17503_2_gram736_run32_eq))))

def box17503_2_gram736 : Tree 11 := .close 35 0x429882a742a7729692768295a285928597a4954387a174a154a1438174517251425182a0215075a893a853a851a850a8a98587a3a943954384a1a981a38193814381a0818031
private theorem box17503_2_gram736_checked : box17503_2_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram734_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram736_run (by decide +kernel)

def box17503_2_gram734 : Tree 11 := .split 5 0x54a1a25153a851a884a1 1 8 (158043378044919) box17503_2_gram735 box17503_2_gram736
private theorem box17503_2_gram734_checked : box17503_2_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram730_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram734_run box17503_2_gram734_left_eq box17503_2_gram734_right_eq box17503_2_gram735_checked box17503_2_gram736_checked

def box17503_2_gram730 : Tree 11 := .split 6 0x9183938191a451a440a1a371 8 10 (-79303983267753) box17503_2_gram731 box17503_2_gram734
private theorem box17503_2_gram730_checked : box17503_2_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram722_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram730_run box17503_2_gram730_left_eq box17503_2_gram730_right_eq box17503_2_gram731_checked box17503_2_gram734_checked

def box17503_2_gram722 : Tree 11 := .split 4 0x9183938191838031 1 10 (130949914761344) box17503_2_gram723 box17503_2_gram730
private theorem box17503_2_gram722_checked : box17503_2_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram721_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram722_run box17503_2_gram722_left_eq box17503_2_gram722_right_eq box17503_2_gram723_checked box17503_2_gram730_checked

private def box17503_2_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram721_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_2_gram737_run0 : Option (Grid 11) := box17503_2_gram737_run0Rows.map Grid.ofRows
private theorem box17503_2_gram737_run0_eq : (box17503_2_gram721_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_2_gram737_run0 := by decide +kernel

private theorem box17503_2_gram737_run : box17503_2_gram721_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_2_gram737_run0 :=
  box17503_2_gram737_run0_eq

private def box17503_2_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram737_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram737_left : Option (Grid 11) := box17503_2_gram737_leftRows.map Grid.ofRows
private theorem box17503_2_gram737_left_eq : splitChild? row17503Orientation.signs box17503_2_gram737_run0 0 0 1 10 (130949914761344) false = box17503_2_gram737_left := by decide +kernel

private def box17503_2_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram737_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram737_right : Option (Grid 11) := box17503_2_gram737_rightRows.map Grid.ofRows
private theorem box17503_2_gram737_right_eq : splitChild? row17503Orientation.signs box17503_2_gram737_run0 0 0 1 10 (130949914761344) true = box17503_2_gram737_right := by decide +kernel

private def box17503_2_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram737_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_2_gram738_run0 : Option (Grid 11) := box17503_2_gram738_run0Rows.map Grid.ofRows
private theorem box17503_2_gram738_run0_eq : (box17503_2_gram737_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_2_gram738_run0 := by decide +kernel

private theorem box17503_2_gram738_run : box17503_2_gram737_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_2_gram738_run0 :=
  box17503_2_gram738_run0_eq

private def box17503_2_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram738_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram738_left : Option (Grid 11) := box17503_2_gram738_leftRows.map Grid.ofRows
private theorem box17503_2_gram738_left_eq : splitChild? row17503Orientation.signs box17503_2_gram738_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram738_left := by decide +kernel

private def box17503_2_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram738_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram738_right : Option (Grid 11) := box17503_2_gram738_rightRows.map Grid.ofRows
private theorem box17503_2_gram738_right_eq : splitChild? row17503Orientation.signs box17503_2_gram738_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram738_right := by decide +kernel

private def box17503_2_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram738_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381a251a941503153a891a851a884a1a081))).map Grid.toRows)
private def box17503_2_gram739_run0 : Option (Grid 11) := box17503_2_gram739_run0Rows.map Grid.ofRows
private theorem box17503_2_gram739_run0_eq : (box17503_2_gram738_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381a251a941503153a891a851a884a1a081)) = box17503_2_gram739_run0 := by decide +kernel

private def box17503_2_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram739_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381))).map Grid.toRows)
private def box17503_2_gram739_run8 : Option (Grid 11) := box17503_2_gram739_run8Rows.map Grid.ofRows
private theorem box17503_2_gram739_run8_eq : (box17503_2_gram739_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381)) = box17503_2_gram739_run8 := by decide +kernel

private def box17503_2_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram739_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a941))).map Grid.toRows)
private def box17503_2_gram739_run16 : Option (Grid 11) := box17503_2_gram739_run16Rows.map Grid.ofRows
private theorem box17503_2_gram739_run16_eq : (box17503_2_gram739_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a941)) = box17503_2_gram739_run16 := by decide +kernel

private def box17503_2_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram739_run16.bind (run row17503Orientation.signs 2 0x931093a8))).map Grid.toRows)
private def box17503_2_gram739_run24 : Option (Grid 11) := box17503_2_gram739_run24Rows.map Grid.ofRows
private theorem box17503_2_gram739_run24_eq : (box17503_2_gram739_run16.bind (run row17503Orientation.signs 2 0x931093a8)) = box17503_2_gram739_run24 := by decide +kernel

private theorem box17503_2_gram739_run : box17503_2_gram738_left.bind (run row17503Orientation.signs 26 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381a251a941503153a891a851a884a1a081) = box17503_2_gram739_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381a251a941503153a891a851a884a1a081 box17503_2_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381 box17503_2_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x931093a8905292a1a391a941903195a891a4a941 box17503_2_gram739_run16_eq (box17503_2_gram739_run24_eq)))

def box17503_2_gram739 : Tree 11 := .close 26 0x931093a8905292a1a391a941903195a891a4a94191a8a98595a850a8954354a193814381a251a941503153a891a851a884a1a081
private theorem box17503_2_gram739_checked : box17503_2_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram738_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram739_run (by decide +kernel)

private def box17503_2_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram738_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745175a154a191a851a8))).map Grid.toRows)
private def box17503_2_gram740_run0 : Option (Grid 11) := box17503_2_gram740_run0Rows.map Grid.ofRows
private theorem box17503_2_gram740_run0_eq : (box17503_2_gram738_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745175a154a191a851a8)) = box17503_2_gram740_run0 := by decide +kernel

private def box17503_2_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram740_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_2_gram740_run8 : Option (Grid 11) := box17503_2_gram740_run8Rows.map Grid.ofRows
private theorem box17503_2_gram740_run8_eq : (box17503_2_gram740_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_2_gram740_run8 := by decide +kernel

private theorem box17503_2_gram740_run : box17503_2_gram738_right.bind (run row17503Orientation.signs 9 0x53a874a1a37171a4745175a154a191a851a8) = box17503_2_gram740_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a874a1a37171a4745175a154a191a851a8 box17503_2_gram740_run0_eq (box17503_2_gram740_run8_eq)

private def box17503_2_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram740_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram740_left : Option (Grid 11) := box17503_2_gram740_leftRows.map Grid.ofRows
private theorem box17503_2_gram740_left_eq : splitChild? row17503Orientation.signs box17503_2_gram740_run8 0 0 1 8 (183019345433864) false = box17503_2_gram740_left := by decide +kernel

private def box17503_2_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram740_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram740_right : Option (Grid 11) := box17503_2_gram740_rightRows.map Grid.ofRows
private theorem box17503_2_gram740_right_eq : splitChild? row17503Orientation.signs box17503_2_gram740_run8 0 0 1 8 (183019345433864) true = box17503_2_gram740_right := by decide +kernel

private def box17503_2_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram740_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram741_run0 : Option (Grid 11) := box17503_2_gram741_run0Rows.map Grid.ofRows
private theorem box17503_2_gram741_run0_eq : (box17503_2_gram740_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8a985954384a1a38193814381a0818031)) = box17503_2_gram741_run0 := by decide +kernel

private def box17503_2_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram741_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8))).map Grid.toRows)
private def box17503_2_gram741_run8 : Option (Grid 11) := box17503_2_gram741_run8Rows.map Grid.ofRows
private theorem box17503_2_gram741_run8_eq : (box17503_2_gram741_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8)) = box17503_2_gram741_run8 := by decide +kernel

private def box17503_2_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram741_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8927697a491a4))).map Grid.toRows)
private def box17503_2_gram741_run16 : Option (Grid 11) := box17503_2_gram741_run16Rows.map Grid.ofRows
private theorem box17503_2_gram741_run16_eq : (box17503_2_gram741_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8927697a491a4)) = box17503_2_gram741_run16 := by decide +kernel

private theorem box17503_2_gram741_run : box17503_2_gram740_left.bind (run row17503Orientation.signs 23 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8a985954384a1a38193814381a0818031) = box17503_2_gram741_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8a985954384a1a38193814381a0818031 box17503_2_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8 box17503_2_gram741_run8_eq (box17503_2_gram741_run16_eq))

def box17503_2_gram741 : Tree 11 := .close 23 0x321032a921a993a8927697a491a4a9434381a2517251a941215051a850a8a985954384a1a38193814381a0818031
private theorem box17503_2_gram741_checked : box17503_2_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram741_run (by decide +kernel)

private def box17503_2_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram740_right.bind (run row17503Orientation.signs 8 0x905292a1903195a893a8927697a491a4a2517251a94191a851a850a8a985954350a193814381a0818431))).map Grid.toRows)
private def box17503_2_gram742_run0 : Option (Grid 11) := box17503_2_gram742_run0Rows.map Grid.ofRows
private theorem box17503_2_gram742_run0_eq : (box17503_2_gram740_right.bind (run row17503Orientation.signs 8 0x905292a1903195a893a8927697a491a4a2517251a94191a851a850a8a985954350a193814381a0818431)) = box17503_2_gram742_run0 := by decide +kernel

private def box17503_2_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram742_run0.bind (run row17503Orientation.signs 8 0x905292a1903195a893a8927697a491a4a2517251a94191a851a8))).map Grid.toRows)
private def box17503_2_gram742_run8 : Option (Grid 11) := box17503_2_gram742_run8Rows.map Grid.ofRows
private theorem box17503_2_gram742_run8_eq : (box17503_2_gram742_run0.bind (run row17503Orientation.signs 8 0x905292a1903195a893a8927697a491a4a2517251a94191a851a8)) = box17503_2_gram742_run8 := by decide +kernel

private def box17503_2_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram742_run8.bind (run row17503Orientation.signs 5 0x905292a1903195a893a8))).map Grid.toRows)
private def box17503_2_gram742_run16 : Option (Grid 11) := box17503_2_gram742_run16Rows.map Grid.ofRows
private theorem box17503_2_gram742_run16_eq : (box17503_2_gram742_run8.bind (run row17503Orientation.signs 5 0x905292a1903195a893a8)) = box17503_2_gram742_run16 := by decide +kernel

private theorem box17503_2_gram742_run : box17503_2_gram740_right.bind (run row17503Orientation.signs 21 0x905292a1903195a893a8927697a491a4a2517251a94191a851a850a8a985954350a193814381a0818431) = box17503_2_gram742_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a1903195a893a8927697a491a4a2517251a94191a851a850a8a985954350a193814381a0818431 box17503_2_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1903195a893a8927697a491a4a2517251a94191a851a8 box17503_2_gram742_run8_eq (box17503_2_gram742_run16_eq))

def box17503_2_gram742 : Tree 11 := .close 21 0x905292a1903195a893a8927697a491a4a2517251a94191a851a850a8a985954350a193814381a0818431
private theorem box17503_2_gram742_checked : box17503_2_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram742_run (by decide +kernel)

def box17503_2_gram740 : Tree 11 := .split 9 0x53a874a1a37171a4745175a154a191a851a8 1 8 (183019345433864) box17503_2_gram741 box17503_2_gram742
private theorem box17503_2_gram740_checked : box17503_2_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram740_run box17503_2_gram740_left_eq box17503_2_gram740_right_eq box17503_2_gram741_checked box17503_2_gram742_checked

def box17503_2_gram738 : Tree 11 := .split 2 0x84a1a371 8 10 (-79303983267753) box17503_2_gram739 box17503_2_gram740
private theorem box17503_2_gram738_checked : box17503_2_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram737_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram738_run box17503_2_gram738_left_eq box17503_2_gram738_right_eq box17503_2_gram739_checked box17503_2_gram740_checked

private def box17503_2_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram737_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_2_gram743_run0 : Option (Grid 11) := box17503_2_gram743_run0Rows.map Grid.ofRows
private theorem box17503_2_gram743_run0_eq : (box17503_2_gram737_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a891a451a484a1a371)) = box17503_2_gram743_run0 := by decide +kernel

private def box17503_2_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram743_run0.bind (run row17503Orientation.signs 4 0x954354a193814381))).map Grid.toRows)
private def box17503_2_gram743_run8 : Option (Grid 11) := box17503_2_gram743_run8Rows.map Grid.ofRows
private theorem box17503_2_gram743_run8_eq : (box17503_2_gram743_run0.bind (run row17503Orientation.signs 4 0x954354a193814381)) = box17503_2_gram743_run8 := by decide +kernel

private theorem box17503_2_gram743_run : box17503_2_gram737_right.bind (run row17503Orientation.signs 12 0x954354a193814381a94153a891a851a891a451a484a1a371) = box17503_2_gram743_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a193814381a94153a891a851a891a451a484a1a371 box17503_2_gram743_run0_eq (box17503_2_gram743_run8_eq)

private def box17503_2_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram743_run8 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram743_left : Option (Grid 11) := box17503_2_gram743_leftRows.map Grid.ofRows
private theorem box17503_2_gram743_left_eq : splitChild? row17503Orientation.signs box17503_2_gram743_run8 0 0 8 10 (-79303983267753) false = box17503_2_gram743_left := by decide +kernel

private def box17503_2_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram743_run8 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram743_right : Option (Grid 11) := box17503_2_gram743_rightRows.map Grid.ofRows
private theorem box17503_2_gram743_right_eq : splitChild? row17503Orientation.signs box17503_2_gram743_run8 0 0 8 10 (-79303983267753) true = box17503_2_gram743_right := by decide +kernel

private def box17503_2_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram743_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a94153a891a851a850a8a98584a150a1a081))).map Grid.toRows)
private def box17503_2_gram744_run0 : Option (Grid 11) := box17503_2_gram744_run0Rows.map Grid.ofRows
private theorem box17503_2_gram744_run0_eq : (box17503_2_gram743_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a94153a891a851a850a8a98584a150a1a081)) = box17503_2_gram744_run0 := by decide +kernel

private def box17503_2_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram744_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a941))).map Grid.toRows)
private def box17503_2_gram744_run8 : Option (Grid 11) := box17503_2_gram744_run8Rows.map Grid.ofRows
private theorem box17503_2_gram744_run8_eq : (box17503_2_gram744_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a941)) = box17503_2_gram744_run8 := by decide +kernel

private def box17503_2_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram744_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8))).map Grid.toRows)
private def box17503_2_gram744_run16 : Option (Grid 11) := box17503_2_gram744_run16Rows.map Grid.ofRows
private theorem box17503_2_gram744_run16_eq : (box17503_2_gram744_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a941903195a8)) = box17503_2_gram744_run16 := by decide +kernel

private def box17503_2_gram744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram744_run16.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_2_gram744_run24 : Option (Grid 11) := box17503_2_gram744_run24Rows.map Grid.ofRows
private theorem box17503_2_gram744_run24_eq : (box17503_2_gram744_run16.bind (run row17503Orientation.signs 1 0x9310)) = box17503_2_gram744_run24 := by decide +kernel

private theorem box17503_2_gram744_run : box17503_2_gram743_left.bind (run row17503Orientation.signs 25 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a94153a891a851a850a8a98584a150a1a081) = box17503_2_gram744_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a94153a891a851a850a8a98584a150a1a081 box17503_2_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a941 box17503_2_gram744_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a891a4905292a1a391a941903195a8 box17503_2_gram744_run16_eq (box17503_2_gram744_run24_eq)))

def box17503_2_gram744 : Tree 11 := .close 25 0x931093a891a4905292a1a391a941903195a893a891a8a98591a495434381a251a94153a891a851a850a8a98584a150a1a081
private theorem box17503_2_gram744_checked : box17503_2_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram743_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram744_run (by decide +kernel)

private def box17503_2_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram743_right.bind (run row17503Orientation.signs 8 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1a251a941503193a853a891a851a8a985))).map Grid.toRows)
private def box17503_2_gram745_run0 : Option (Grid 11) := box17503_2_gram745_run0Rows.map Grid.ofRows
private theorem box17503_2_gram745_run0_eq : (box17503_2_gram743_right.bind (run row17503Orientation.signs 8 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1a251a941503193a853a891a851a8a985)) = box17503_2_gram745_run0 := by decide +kernel

private def box17503_2_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram745_run0.bind (run row17503Orientation.signs 8 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1))).map Grid.toRows)
private def box17503_2_gram745_run8 : Option (Grid 11) := box17503_2_gram745_run8Rows.map Grid.ofRows
private theorem box17503_2_gram745_run8_eq : (box17503_2_gram745_run0.bind (run row17503Orientation.signs 8 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1)) = box17503_2_gram745_run8 := by decide +kernel

private def box17503_2_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram745_run8.bind (run row17503Orientation.signs 8 0x905292a1a941903195a893a8509891a4905292a1a391))).map Grid.toRows)
private def box17503_2_gram745_run16 : Option (Grid 11) := box17503_2_gram745_run16Rows.map Grid.ofRows
private theorem box17503_2_gram745_run16_eq : (box17503_2_gram745_run8.bind (run row17503Orientation.signs 8 0x905292a1a941903195a893a8509891a4905292a1a391)) = box17503_2_gram745_run16 := by decide +kernel

private def box17503_2_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram745_run16.bind (run row17503Orientation.signs 3 0x905292a1a941))).map Grid.toRows)
private def box17503_2_gram745_run24 : Option (Grid 11) := box17503_2_gram745_run24Rows.map Grid.ofRows
private theorem box17503_2_gram745_run24_eq : (box17503_2_gram745_run16.bind (run row17503Orientation.signs 3 0x905292a1a941)) = box17503_2_gram745_run24 := by decide +kernel

private theorem box17503_2_gram745_run : box17503_2_gram743_right.bind (run row17503Orientation.signs 27 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1a251a941503193a853a891a851a8a985) = box17503_2_gram745_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1a251a941503193a853a891a851a8a985 box17503_2_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1 box17503_2_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a941903195a893a8509891a4905292a1a391 box17503_2_gram745_run16_eq (box17503_2_gram745_run24_eq)))

def box17503_2_gram745 : Tree 11 := .close 27 0x905292a1a941903195a893a8509891a4905292a1a391a941903195a891a8a98591a4954354a1a251a941503193a853a891a851a8a985
private theorem box17503_2_gram745_checked : box17503_2_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram743_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram745_run (by decide +kernel)

def box17503_2_gram743 : Tree 11 := .split 12 0x954354a193814381a94153a891a851a891a451a484a1a371 8 10 (-79303983267753) box17503_2_gram744 box17503_2_gram745
private theorem box17503_2_gram743_checked : box17503_2_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram737_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram743_run box17503_2_gram743_left_eq box17503_2_gram743_right_eq box17503_2_gram744_checked box17503_2_gram745_checked

def box17503_2_gram737 : Tree 11 := .split 2 0x84318031 1 10 (130949914761344) box17503_2_gram738 box17503_2_gram743
private theorem box17503_2_gram737_checked : box17503_2_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram721_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram737_run box17503_2_gram737_left_eq box17503_2_gram737_right_eq box17503_2_gram738_checked box17503_2_gram743_checked

def box17503_2_gram721 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram722 box17503_2_gram737
theorem box17503_2_gram721_checked : box17503_2_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram720_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram721_run box17503_2_gram721_left_eq box17503_2_gram721_right_eq box17503_2_gram722_checked box17503_2_gram737_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
