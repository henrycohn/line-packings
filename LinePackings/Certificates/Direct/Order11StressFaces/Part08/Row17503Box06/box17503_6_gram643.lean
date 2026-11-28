module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram643_run : box17503_6_gram617_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram617_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram617_right

private def box17503_6_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram617_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram643_left : Option (Grid 11) := box17503_6_gram643_leftRows.map Grid.ofRows
private theorem box17503_6_gram643_left_eq : splitChild? row17503Orientation.signs box17503_6_gram617_right 0 0 1 8 (172583114980650) false = box17503_6_gram643_left := by decide +kernel

private def box17503_6_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram617_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram643_right : Option (Grid 11) := box17503_6_gram643_rightRows.map Grid.ofRows
private theorem box17503_6_gram643_right_eq : splitChild? row17503Orientation.signs box17503_6_gram617_right 0 0 1 8 (172583114980650) true = box17503_6_gram643_right := by decide +kernel

private def box17503_6_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram643_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram644_run0 : Option (Grid 11) := box17503_6_gram644_run0Rows.map Grid.ofRows
private theorem box17503_6_gram644_run0_eq : (box17503_6_gram643_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram644_run0 := by decide +kernel

private theorem box17503_6_gram644_run : box17503_6_gram643_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram644_run0 :=
  box17503_6_gram644_run0_eq

private def box17503_6_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram644_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram644_left : Option (Grid 11) := box17503_6_gram644_leftRows.map Grid.ofRows
private theorem box17503_6_gram644_left_eq : splitChild? row17503Orientation.signs box17503_6_gram644_run0 0 0 1 10 (108188775249349) false = box17503_6_gram644_left := by decide +kernel

private def box17503_6_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram644_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram644_right : Option (Grid 11) := box17503_6_gram644_rightRows.map Grid.ofRows
private theorem box17503_6_gram644_right_eq : splitChild? row17503Orientation.signs box17503_6_gram644_run0 0 0 1 10 (108188775249349) true = box17503_6_gram644_right := by decide +kernel

private theorem box17503_6_gram645_run : box17503_6_gram644_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram644_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram644_left

private def box17503_6_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram644_left 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram645_left : Option (Grid 11) := box17503_6_gram645_leftRows.map Grid.ofRows
private theorem box17503_6_gram645_left_eq : splitChild? row17503Orientation.signs box17503_6_gram644_left 0 0 8 10 (-108188775249351) false = box17503_6_gram645_left := by decide +kernel

private def box17503_6_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram644_left 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram645_right : Option (Grid 11) := box17503_6_gram645_rightRows.map Grid.ofRows
private theorem box17503_6_gram645_right_eq : splitChild? row17503Orientation.signs box17503_6_gram644_left 0 0 8 10 (-108188775249351) true = box17503_6_gram645_right := by decide +kernel

private def box17503_6_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram645_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_6_gram646_run0 : Option (Grid 11) := box17503_6_gram646_run0Rows.map Grid.ofRows
private theorem box17503_6_gram646_run0_eq : (box17503_6_gram645_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_6_gram646_run0 := by decide +kernel

private theorem box17503_6_gram646_run : box17503_6_gram645_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_6_gram646_run0 :=
  box17503_6_gram646_run0_eq

private def box17503_6_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram646_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram646_left : Option (Grid 11) := box17503_6_gram646_leftRows.map Grid.ofRows
private theorem box17503_6_gram646_left_eq : splitChild? row17503Orientation.signs box17503_6_gram646_run0 0 0 1 8 (160261277774816) false = box17503_6_gram646_left := by decide +kernel

private def box17503_6_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram646_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram646_right : Option (Grid 11) := box17503_6_gram646_rightRows.map Grid.ofRows
private theorem box17503_6_gram646_right_eq : splitChild? row17503Orientation.signs box17503_6_gram646_run0 0 0 1 8 (160261277774816) true = box17503_6_gram646_right := by decide +kernel

private def box17503_6_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram646_left.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8918487a387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram647_run0 : Option (Grid 11) := box17503_6_gram647_run0Rows.map Grid.ofRows
private theorem box17503_6_gram647_run0_eq : (box17503_6_gram646_left.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8918487a387a184a1a3819381a0818031)) = box17503_6_gram647_run0 := by decide +kernel

private def box17503_6_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram647_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram647_run8 : Option (Grid 11) := box17503_6_gram647_run8Rows.map Grid.ofRows
private theorem box17503_6_gram647_run8_eq : (box17503_6_gram647_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8)) = box17503_6_gram647_run8 := by decide +kernel

private def box17503_6_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram647_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081))).map Grid.toRows)
private def box17503_6_gram647_run16 : Option (Grid 11) := box17503_6_gram647_run16Rows.map Grid.ofRows
private theorem box17503_6_gram647_run16_eq : (box17503_6_gram647_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081)) = box17503_6_gram647_run16 := by decide +kernel

private def box17503_6_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram647_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a985))).map Grid.toRows)
private def box17503_6_gram647_run24 : Option (Grid 11) := box17503_6_gram647_run24Rows.map Grid.ofRows
private theorem box17503_6_gram647_run24_eq : (box17503_6_gram647_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251a92121a0a9805120a210321021a991a89276a985)) = box17503_6_gram647_run24 := by decide +kernel

private def box17503_6_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram647_run24.bind (run row17503Orientation.signs 6 0x953292a19381a251a92121a0))).map Grid.toRows)
private def box17503_6_gram647_run32 : Option (Grid 11) := box17503_6_gram647_run32Rows.map Grid.ofRows
private theorem box17503_6_gram647_run32_eq : (box17503_6_gram647_run24.bind (run row17503Orientation.signs 6 0x953292a19381a251a92121a0)) = box17503_6_gram647_run32 := by decide +kernel

private theorem box17503_6_gram647_run : box17503_6_gram646_left.bind (run row17503Orientation.signs 38 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8918487a387a184a1a3819381a0818031) = box17503_6_gram647_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8918487a387a184a1a3819381a0818031 box17503_6_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8 box17503_6_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081 box17503_6_gram647_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x953292a19381a251a92121a0a9805120a210321021a991a89276a985 box17503_6_gram647_run24_eq (box17503_6_gram647_run32_eq))))

def box17503_6_gram647 : Tree 11 := .close 38 0x953292a19381a251a92121a0a9805120a210321021a991a89276a9859084954397a154a1a981938143814081a25172519031215075a853a851a850a8918487a387a184a1a3819381a0818031
private theorem box17503_6_gram647_checked : box17503_6_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram646_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram647_run (by decide +kernel)

private def box17503_6_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram646_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381a251a94153a891a851a884a1a0818031))).map Grid.toRows)
private def box17503_6_gram648_run0 : Option (Grid 11) := box17503_6_gram648_run0Rows.map Grid.ofRows
private theorem box17503_6_gram648_run0_eq : (box17503_6_gram646_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381a251a94153a891a851a884a1a0818031)) = box17503_6_gram648_run0 := by decide +kernel

private def box17503_6_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram648_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381))).map Grid.toRows)
private def box17503_6_gram648_run8 : Option (Grid 11) := box17503_6_gram648_run8Rows.map Grid.ofRows
private theorem box17503_6_gram648_run8_eq : (box17503_6_gram648_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381)) = box17503_6_gram648_run8 := by decide +kernel

private def box17503_6_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram648_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28591a4725182a0))).map Grid.toRows)
private def box17503_6_gram648_run16 : Option (Grid 11) := box17503_6_gram648_run16Rows.map Grid.ofRows
private theorem box17503_6_gram648_run16_eq : (box17503_6_gram648_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28591a4725182a0)) = box17503_6_gram648_run16 := by decide +kernel

private theorem box17503_6_gram648_run : box17503_6_gram646_right.bind (run row17503Orientation.signs 23 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381a251a94153a891a851a884a1a0818031) = box17503_6_gram648_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381a251a94153a891a851a884a1a0818031 box17503_6_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381 box17503_6_gram648_run8_eq (box17503_6_gram648_run16_eq))

def box17503_6_gram648 : Tree 11 := .close 23 0xa21021a99276a28591a4725182a021a0a985954397a175a154a193814381a251a94153a891a851a884a1a0818031
private theorem box17503_6_gram648_checked : box17503_6_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram646_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram648_run (by decide +kernel)

def box17503_6_gram646 : Tree 11 := .split 2 0xa031a381 1 8 (160261277774816) box17503_6_gram647 box17503_6_gram648
private theorem box17503_6_gram646_checked : box17503_6_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram645_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram646_run box17503_6_gram646_left_eq box17503_6_gram646_right_eq box17503_6_gram647_checked box17503_6_gram648_checked

private def box17503_6_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram645_right.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a4745182a075a154a1a081a251a03151a8a381))).map Grid.toRows)
private def box17503_6_gram649_run0 : Option (Grid 11) := box17503_6_gram649_run0Rows.map Grid.ofRows
private theorem box17503_6_gram649_run0_eq : (box17503_6_gram645_right.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a4745182a075a154a1a081a251a03151a8a381)) = box17503_6_gram649_run0 := by decide +kernel

private def box17503_6_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram649_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a47451))).map Grid.toRows)
private def box17503_6_gram649_run8 : Option (Grid 11) := box17503_6_gram649_run8Rows.map Grid.ofRows
private theorem box17503_6_gram649_run8_eq : (box17503_6_gram649_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a47451)) = box17503_6_gram649_run8 := by decide +kernel

private def box17503_6_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram649_run8.bind (run row17503Orientation.signs 6 0x9276a28572a182a021a0a285))).map Grid.toRows)
private def box17503_6_gram649_run16 : Option (Grid 11) := box17503_6_gram649_run16Rows.map Grid.ofRows
private theorem box17503_6_gram649_run16_eq : (box17503_6_gram649_run8.bind (run row17503Orientation.signs 6 0x9276a28572a182a021a0a285)) = box17503_6_gram649_run16 := by decide +kernel

private theorem box17503_6_gram649_run : box17503_6_gram645_right.bind (run row17503Orientation.signs 22 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a4745182a075a154a1a081a251a03151a8a381) = box17503_6_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a4745182a075a154a1a081a251a03151a8a381 box17503_6_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a47451 box17503_6_gram649_run8_eq (box17503_6_gram649_run16_eq))

private def box17503_6_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram649_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram649_left : Option (Grid 11) := box17503_6_gram649_leftRows.map Grid.ofRows
private theorem box17503_6_gram649_left_eq : splitChild? row17503Orientation.signs box17503_6_gram649_run16 0 0 1 8 (160261277774816) false = box17503_6_gram649_left := by decide +kernel

private def box17503_6_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram649_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram649_right : Option (Grid 11) := box17503_6_gram649_rightRows.map Grid.ofRows
private theorem box17503_6_gram649_right_eq : splitChild? row17503Orientation.signs box17503_6_gram649_run16 0 0 1 8 (160261277774816) true = box17503_6_gram649_right := by decide +kernel

private def box17503_6_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram649_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a92121a0918484a1a0818031))).map Grid.toRows)
private def box17503_6_gram650_run0 : Option (Grid 11) := box17503_6_gram650_run0Rows.map Grid.ofRows
private theorem box17503_6_gram650_run0_eq : (box17503_6_gram649_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a92121a0918484a1a0818031)) = box17503_6_gram650_run0 := by decide +kernel

private def box17503_6_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram650_run0.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_6_gram650_run8 : Option (Grid 11) := box17503_6_gram650_run8Rows.map Grid.ofRows
private theorem box17503_6_gram650_run8_eq : (box17503_6_gram650_run0.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_6_gram650_run8 := by decide +kernel

private theorem box17503_6_gram650_run : box17503_6_gram649_left.bind (run row17503Orientation.signs 10 0x976297a192a1a981a92121a0918484a1a0818031) = box17503_6_gram650_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x976297a192a1a981a92121a0918484a1a0818031 box17503_6_gram650_run0_eq (box17503_6_gram650_run8_eq)

def box17503_6_gram650 : Tree 11 := .close 10 0x976297a192a1a981a92121a0918484a1a0818031
private theorem box17503_6_gram650_checked : box17503_6_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram650_run (by decide +kernel)

private def box17503_6_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram649_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a091a850a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_6_gram651_run0 : Option (Grid 11) := box17503_6_gram651_run0Rows.map Grid.ofRows
private theorem box17503_6_gram651_run0_eq : (box17503_6_gram649_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a091a850a890a4918484a140a1a0818031)) = box17503_6_gram651_run0 := by decide +kernel

private def box17503_6_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram651_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0))).map Grid.toRows)
private def box17503_6_gram651_run8 : Option (Grid 11) := box17503_6_gram651_run8Rows.map Grid.ofRows
private theorem box17503_6_gram651_run8_eq : (box17503_6_gram651_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0)) = box17503_6_gram651_run8 := by decide +kernel

private theorem box17503_6_gram651_run : box17503_6_gram649_right.bind (run row17503Orientation.signs 14 0x809490a2905292a1a98121a091a850a890a4918484a140a1a0818031) = box17503_6_gram651_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a98121a091a850a890a4918484a140a1a0818031 box17503_6_gram651_run0_eq (box17503_6_gram651_run8_eq)

def box17503_6_gram651 : Tree 11 := .close 14 0x809490a2905292a1a98121a091a850a890a4918484a140a1a0818031
private theorem box17503_6_gram651_checked : box17503_6_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram649_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram651_run (by decide +kernel)

def box17503_6_gram649 : Tree 11 := .split 22 0x9276a28572a182a021a0a28582a0a28597a474a182a0a28571a4745182a075a154a1a081a251a03151a8a381 1 8 (160261277774816) box17503_6_gram650 box17503_6_gram651
private theorem box17503_6_gram649_checked : box17503_6_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram645_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram649_run box17503_6_gram649_left_eq box17503_6_gram649_right_eq box17503_6_gram650_checked box17503_6_gram651_checked

def box17503_6_gram645 : Tree 11 := .split 0 0x0 8 10 (-108188775249351) box17503_6_gram646 box17503_6_gram649
private theorem box17503_6_gram645_checked : box17503_6_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram644_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram645_run box17503_6_gram645_left_eq box17503_6_gram645_right_eq box17503_6_gram646_checked box17503_6_gram649_checked

private def box17503_6_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram644_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_6_gram652_run0 : Option (Grid 11) := box17503_6_gram652_run0Rows.map Grid.ofRows
private theorem box17503_6_gram652_run0_eq : (box17503_6_gram644_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram652_run0 := by decide +kernel

private theorem box17503_6_gram652_run : box17503_6_gram644_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_6_gram652_run0 :=
  box17503_6_gram652_run0_eq

private def box17503_6_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram652_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram652_left : Option (Grid 11) := box17503_6_gram652_leftRows.map Grid.ofRows
private theorem box17503_6_gram652_left_eq : splitChild? row17503Orientation.signs box17503_6_gram652_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram652_left := by decide +kernel

private def box17503_6_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram652_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram652_right : Option (Grid 11) := box17503_6_gram652_rightRows.map Grid.ofRows
private theorem box17503_6_gram652_right_eq : splitChild? row17503Orientation.signs box17503_6_gram652_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram652_right := by decide +kernel

private def box17503_6_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram652_left.bind (run row17503Orientation.signs 2 0x75a891a8))).map Grid.toRows)
private def box17503_6_gram653_run0 : Option (Grid 11) := box17503_6_gram653_run0Rows.map Grid.ofRows
private theorem box17503_6_gram653_run0_eq : (box17503_6_gram652_left.bind (run row17503Orientation.signs 2 0x75a891a8)) = box17503_6_gram653_run0 := by decide +kernel

private theorem box17503_6_gram653_run : box17503_6_gram652_left.bind (run row17503Orientation.signs 2 0x75a891a8) = box17503_6_gram653_run0 :=
  box17503_6_gram653_run0_eq

private def box17503_6_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram653_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram653_left : Option (Grid 11) := box17503_6_gram653_leftRows.map Grid.ofRows
private theorem box17503_6_gram653_left_eq : splitChild? row17503Orientation.signs box17503_6_gram653_run0 0 0 1 8 (160261277774816) false = box17503_6_gram653_left := by decide +kernel

private def box17503_6_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram653_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram653_right : Option (Grid 11) := box17503_6_gram653_rightRows.map Grid.ofRows
private theorem box17503_6_gram653_right_eq : splitChild? row17503Orientation.signs box17503_6_gram653_run0 0 0 1 8 (160261277774816) true = box17503_6_gram653_right := by decide +kernel

private def box17503_6_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram653_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a851a850a8a08384a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram654_run0 : Option (Grid 11) := box17503_6_gram654_run0Rows.map Grid.ofRows
private theorem box17503_6_gram654_run0_eq : (box17503_6_gram653_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a851a850a8a08384a1a3819381a0818031)) = box17503_6_gram654_run0 := by decide +kernel

private def box17503_6_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram654_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a8))).map Grid.toRows)
private def box17503_6_gram654_run8 : Option (Grid 11) := box17503_6_gram654_run8Rows.map Grid.ofRows
private theorem box17503_6_gram654_run8_eq : (box17503_6_gram654_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a8)) = box17503_6_gram654_run8 := by decide +kernel

private def box17503_6_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram654_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4a94397a1725182a021a0a985))).map Grid.toRows)
private def box17503_6_gram654_run16 : Option (Grid 11) := box17503_6_gram654_run16Rows.map Grid.ofRows
private theorem box17503_6_gram654_run16_eq : (box17503_6_gram654_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28591a4a94397a1725182a021a0a985)) = box17503_6_gram654_run16 := by decide +kernel

private def box17503_6_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram654_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_6_gram654_run24 : Option (Grid 11) := box17503_6_gram654_run24Rows.map Grid.ofRows
private theorem box17503_6_gram654_run24_eq : (box17503_6_gram654_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_6_gram654_run24 := by decide +kernel

private theorem box17503_6_gram654_run : box17503_6_gram653_left.bind (run row17503Orientation.signs 27 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a851a850a8a08384a1a3819381a0818031) = box17503_6_gram654_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a851a850a8a08384a1a3819381a0818031 box17503_6_gram654_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a8 box17503_6_gram654_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a28591a4a94397a1725182a021a0a985 box17503_6_gram654_run16_eq (box17503_6_gram654_run24_eq)))

def box17503_6_gram654 : Tree 11 := .close 27 0xa21021a99276a28591a4a94397a1725182a021a0a985954375a154a14381a081a251215053a851a850a8a08384a1a3819381a0818031
private theorem box17503_6_gram654_checked : box17503_6_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram653_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram654_run (by decide +kernel)

private def box17503_6_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram653_right.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a1938143814081903153a891a851a884a1a381938184318031))).map Grid.toRows)
private def box17503_6_gram655_run0 : Option (Grid 11) := box17503_6_gram655_run0Rows.map Grid.ofRows
private theorem box17503_6_gram655_run0_eq : (box17503_6_gram653_right.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a1938143814081903153a891a851a884a1a381938184318031)) = box17503_6_gram655_run0 := by decide +kernel

private def box17503_6_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram655_run0.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a19381438140819031))).map Grid.toRows)
private def box17503_6_gram655_run8 : Option (Grid 11) := box17503_6_gram655_run8Rows.map Grid.ofRows
private theorem box17503_6_gram655_run8_eq : (box17503_6_gram655_run0.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a19381438140819031)) = box17503_6_gram655_run8 := by decide +kernel

private def box17503_6_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram655_run8.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a8))).map Grid.toRows)
private def box17503_6_gram655_run16 : Option (Grid 11) := box17503_6_gram655_run16Rows.map Grid.ofRows
private theorem box17503_6_gram655_run16_eq : (box17503_6_gram655_run8.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a8)) = box17503_6_gram655_run16 := by decide +kernel

private def box17503_6_gram655_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram655_run16.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198))).map Grid.toRows)
private def box17503_6_gram655_run24 : Option (Grid 11) := box17503_6_gram655_run24Rows.map Grid.ofRows
private theorem box17503_6_gram655_run24_eq : (box17503_6_gram655_run16.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198)) = box17503_6_gram655_run24 := by decide +kernel

private def box17503_6_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram655_run24.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081))).map Grid.toRows)
private def box17503_6_gram655_run32 : Option (Grid 11) := box17503_6_gram655_run32Rows.map Grid.ofRows
private theorem box17503_6_gram655_run32_eq : (box17503_6_gram655_run24.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081)) = box17503_6_gram655_run32 := by decide +kernel

private def box17503_6_gram655_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram655_run32.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a94191802130329590529276))).map Grid.toRows)
private def box17503_6_gram655_run40 : Option (Grid 11) := box17503_6_gram655_run40Rows.map Grid.ofRows
private theorem box17503_6_gram655_run40_eq : (box17503_6_gram655_run32.bind (run row17503Orientation.signs 8 0x312032a921a992769381a2517251a94191802130329590529276)) = box17503_6_gram655_run40 := by decide +kernel

private def box17503_6_gram655_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram655_run40.bind (run row17503Orientation.signs 5 0x312032a921a992769381))).map Grid.toRows)
private def box17503_6_gram655_run48 : Option (Grid 11) := box17503_6_gram655_run48Rows.map Grid.ofRows
private theorem box17503_6_gram655_run48_eq : (box17503_6_gram655_run40.bind (run row17503Orientation.signs 5 0x312032a921a992769381)) = box17503_6_gram655_run48 := by decide +kernel

private theorem box17503_6_gram655_run : box17503_6_gram653_right.bind (run row17503Orientation.signs 53 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a1938143814081903153a891a851a884a1a381938184318031) = box17503_6_gram655_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a1938143814081903153a891a851a884a1a381938184318031 box17503_6_gram655_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a19381438140819031 box17503_6_gram655_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a8 box17503_6_gram655_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198 box17503_6_gram655_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081 box17503_6_gram655_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a992769381a2517251a94191802130329590529276 box17503_6_gram655_run40_eq (box17503_6_gram655_run48_eq))))))

def box17503_6_gram655 : Tree 11 := .close 53 0x312032a921a992769381a2517251a941918021303295905292769543504397a175a154a192a193819081a2517251a941519891a475a191a85198a98591a471a4954374a154a1745191a85198a985954354a1938143814081903153a891a851a884a1a381938184318031
private theorem box17503_6_gram655_checked : box17503_6_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram653_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram655_run (by decide +kernel)

def box17503_6_gram653 : Tree 11 := .split 2 0x75a891a8 1 8 (160261277774816) box17503_6_gram654 box17503_6_gram655
private theorem box17503_6_gram653_checked : box17503_6_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram652_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram653_run box17503_6_gram653_left_eq box17503_6_gram653_right_eq box17503_6_gram654_checked box17503_6_gram655_checked

private def box17503_6_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram652_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a251a03175a891a851a8a381))).map Grid.toRows)
private def box17503_6_gram656_run0 : Option (Grid 11) := box17503_6_gram656_run0Rows.map Grid.ofRows
private theorem box17503_6_gram656_run0_eq : (box17503_6_gram652_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a251a03175a891a851a8a381)) = box17503_6_gram656_run0 := by decide +kernel

private def box17503_6_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram656_run0.bind (run row17503Orientation.signs 2 0x74a17451))).map Grid.toRows)
private def box17503_6_gram656_run8 : Option (Grid 11) := box17503_6_gram656_run8Rows.map Grid.ofRows
private theorem box17503_6_gram656_run8_eq : (box17503_6_gram656_run0.bind (run row17503Orientation.signs 2 0x74a17451)) = box17503_6_gram656_run8 := by decide +kernel

private theorem box17503_6_gram656_run : box17503_6_gram652_right.bind (run row17503Orientation.signs 10 0x74a1745175a154a1a251a03175a891a851a8a381) = box17503_6_gram656_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x74a1745175a154a1a251a03175a891a851a8a381 box17503_6_gram656_run0_eq (box17503_6_gram656_run8_eq)

private def box17503_6_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram656_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram656_left : Option (Grid 11) := box17503_6_gram656_leftRows.map Grid.ofRows
private theorem box17503_6_gram656_left_eq : splitChild? row17503Orientation.signs box17503_6_gram656_run8 0 0 1 8 (160261277774816) false = box17503_6_gram656_left := by decide +kernel

private def box17503_6_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram656_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram656_right : Option (Grid 11) := box17503_6_gram656_rightRows.map Grid.ofRows
private theorem box17503_6_gram656_right_eq : splitChild? row17503Orientation.signs box17503_6_gram656_run8 0 0 1 8 (160261277774816) true = box17503_6_gram656_right := by decide +kernel

private def box17503_6_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram656_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954393814381408182a053a850a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram657_run0 : Option (Grid 11) := box17503_6_gram657_run0Rows.map Grid.ofRows
private theorem box17503_6_gram657_run0_eq : (box17503_6_gram656_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954393814381408182a053a850a8918484a1a981a381a0818031)) = box17503_6_gram657_run0 := by decide +kernel

private def box17503_6_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram657_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954393814381408182a0))).map Grid.toRows)
private def box17503_6_gram657_run8 : Option (Grid 11) := box17503_6_gram657_run8Rows.map Grid.ofRows
private theorem box17503_6_gram657_run8_eq : (box17503_6_gram657_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954393814381408182a0)) = box17503_6_gram657_run8 := by decide +kernel

private def box17503_6_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram657_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_6_gram657_run16 : Option (Grid 11) := box17503_6_gram657_run16Rows.map Grid.ofRows
private theorem box17503_6_gram657_run16_eq : (box17503_6_gram657_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_6_gram657_run16 := by decide +kernel

private theorem box17503_6_gram657_run : box17503_6_gram656_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a285a943954393814381408182a053a850a8918484a1a981a381a0818031) = box17503_6_gram657_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a285a943954393814381408182a053a850a8918484a1a981a381a0818031 box17503_6_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a285a943954393814381408182a0 box17503_6_gram657_run8_eq (box17503_6_gram657_run16_eq))

def box17503_6_gram657 : Tree 11 := .close 20 0x809490a2905292a121a0a285a943954393814381408182a053a850a8918484a1a981a381a0818031
private theorem box17503_6_gram657_checked : box17503_6_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram656_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram657_run (by decide +kernel)

private def box17503_6_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram656_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a94182a053a891a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram658_run0 : Option (Grid 11) := box17503_6_gram658_run0Rows.map Grid.ofRows
private theorem box17503_6_gram658_run0_eq : (box17503_6_gram656_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a94182a053a891a851a884a1a381a0818031)) = box17503_6_gram658_run0 := by decide +kernel

private def box17503_6_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram658_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a941))).map Grid.toRows)
private def box17503_6_gram658_run8 : Option (Grid 11) := box17503_6_gram658_run8Rows.map Grid.ofRows
private theorem box17503_6_gram658_run8_eq : (box17503_6_gram658_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a941)) = box17503_6_gram658_run8 := by decide +kernel

private def box17503_6_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram658_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4725182a0))).map Grid.toRows)
private def box17503_6_gram658_run16 : Option (Grid 11) := box17503_6_gram658_run16Rows.map Grid.ofRows
private theorem box17503_6_gram658_run16_eq : (box17503_6_gram658_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a491a4725182a0)) = box17503_6_gram658_run16 := by decide +kernel

private def box17503_6_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram658_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_6_gram658_run24 : Option (Grid 11) := box17503_6_gram658_run24Rows.map Grid.ofRows
private theorem box17503_6_gram658_run24_eq : (box17503_6_gram658_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_6_gram658_run24 := by decide +kernel

private theorem box17503_6_gram658_run : box17503_6_gram656_right.bind (run row17503Orientation.signs 25 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a94182a053a891a851a884a1a381a0818031) = box17503_6_gram658_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a94182a053a891a851a884a1a381a0818031 box17503_6_gram658_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a941 box17503_6_gram658_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a28597a491a4725182a0 box17503_6_gram658_run16_eq (box17503_6_gram658_run24_eq)))

def box17503_6_gram658 : Tree 11 := .close 25 0x321032a921a99276a28597a491a4725182a021a0a985a285a943954393814381a94182a053a891a851a884a1a381a0818031
private theorem box17503_6_gram658_checked : box17503_6_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram656_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram658_run (by decide +kernel)

def box17503_6_gram656 : Tree 11 := .split 10 0x74a1745175a154a1a251a03175a891a851a8a381 1 8 (160261277774816) box17503_6_gram657 box17503_6_gram658
private theorem box17503_6_gram656_checked : box17503_6_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram652_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram656_run box17503_6_gram656_left_eq box17503_6_gram656_right_eq box17503_6_gram657_checked box17503_6_gram658_checked

def box17503_6_gram652 : Tree 11 := .split 2 0x91a451a4 8 10 (-108188775249351) box17503_6_gram653 box17503_6_gram656
private theorem box17503_6_gram652_checked : box17503_6_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram644_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram652_run box17503_6_gram652_left_eq box17503_6_gram652_right_eq box17503_6_gram653_checked box17503_6_gram656_checked

def box17503_6_gram644 : Tree 11 := .split 1 0x8031 1 10 (108188775249349) box17503_6_gram645 box17503_6_gram652
private theorem box17503_6_gram644_checked : box17503_6_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram643_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram644_run box17503_6_gram644_left_eq box17503_6_gram644_right_eq box17503_6_gram645_checked box17503_6_gram652_checked

private def box17503_6_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram643_right.bind (run row17503Orientation.signs 4 0x75a851a884318031))).map Grid.toRows)
private def box17503_6_gram659_run0 : Option (Grid 11) := box17503_6_gram659_run0Rows.map Grid.ofRows
private theorem box17503_6_gram659_run0_eq : (box17503_6_gram643_right.bind (run row17503Orientation.signs 4 0x75a851a884318031)) = box17503_6_gram659_run0 := by decide +kernel

private theorem box17503_6_gram659_run : box17503_6_gram643_right.bind (run row17503Orientation.signs 4 0x75a851a884318031) = box17503_6_gram659_run0 :=
  box17503_6_gram659_run0_eq

private def box17503_6_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram659_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram659_left : Option (Grid 11) := box17503_6_gram659_leftRows.map Grid.ofRows
private theorem box17503_6_gram659_left_eq : splitChild? row17503Orientation.signs box17503_6_gram659_run0 0 0 1 10 (108188775249349) false = box17503_6_gram659_left := by decide +kernel

private def box17503_6_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram659_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram659_right : Option (Grid 11) := box17503_6_gram659_rightRows.map Grid.ofRows
private theorem box17503_6_gram659_right_eq : splitChild? row17503Orientation.signs box17503_6_gram659_run0 0 0 1 10 (108188775249349) true = box17503_6_gram659_right := by decide +kernel

private def box17503_6_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram659_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_6_gram660_run0 : Option (Grid 11) := box17503_6_gram660_run0Rows.map Grid.ofRows
private theorem box17503_6_gram660_run0_eq : (box17503_6_gram659_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_6_gram660_run0 := by decide +kernel

private theorem box17503_6_gram660_run : box17503_6_gram659_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_6_gram660_run0 :=
  box17503_6_gram660_run0_eq

private def box17503_6_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram660_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram660_left : Option (Grid 11) := box17503_6_gram660_leftRows.map Grid.ofRows
private theorem box17503_6_gram660_left_eq : splitChild? row17503Orientation.signs box17503_6_gram660_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram660_left := by decide +kernel

private def box17503_6_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram660_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram660_right : Option (Grid 11) := box17503_6_gram660_rightRows.map Grid.ofRows
private theorem box17503_6_gram660_right_eq : splitChild? row17503Orientation.signs box17503_6_gram660_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram660_right := by decide +kernel

private def box17503_6_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram660_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a8a28584a1))).map Grid.toRows)
private def box17503_6_gram661_run0 : Option (Grid 11) := box17503_6_gram661_run0Rows.map Grid.ofRows
private theorem box17503_6_gram661_run0_eq : (box17503_6_gram660_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a8a28584a1)) = box17503_6_gram661_run0 := by decide +kernel

private def box17503_6_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram661_run0.bind (run row17503Orientation.signs 2 0x53a8a371))).map Grid.toRows)
private def box17503_6_gram661_run8 : Option (Grid 11) := box17503_6_gram661_run8Rows.map Grid.ofRows
private theorem box17503_6_gram661_run8_eq : (box17503_6_gram661_run0.bind (run row17503Orientation.signs 2 0x53a8a371)) = box17503_6_gram661_run8 := by decide +kernel

private theorem box17503_6_gram661_run : box17503_6_gram660_left.bind (run row17503Orientation.signs 10 0x53a8a37171a474a1745154a191a851a8a28584a1) = box17503_6_gram661_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a37171a474a1745154a191a851a8a28584a1 box17503_6_gram661_run0_eq (box17503_6_gram661_run8_eq)

private def box17503_6_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram661_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram661_left : Option (Grid 11) := box17503_6_gram661_leftRows.map Grid.ofRows
private theorem box17503_6_gram661_left_eq : splitChild? row17503Orientation.signs box17503_6_gram661_run8 0 0 1 8 (184904952186484) false = box17503_6_gram661_left := by decide +kernel

private def box17503_6_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram661_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram661_right : Option (Grid 11) := box17503_6_gram661_rightRows.map Grid.ofRows
private theorem box17503_6_gram661_right_eq : splitChild? row17503Orientation.signs box17503_6_gram661_run8 0 0 1 8 (184904952186484) true = box17503_6_gram661_right := by decide +kernel

private def box17503_6_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram661_left.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram662_run0 : Option (Grid 11) := box17503_6_gram662_run0Rows.map Grid.ofRows
private theorem box17503_6_gram662_run0_eq : (box17503_6_gram661_left.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198954384a140a1a38193814381a0818031)) = box17503_6_gram662_run0 := by decide +kernel

private def box17503_6_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram662_run0.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198))).map Grid.toRows)
private def box17503_6_gram662_run8 : Option (Grid 11) := box17503_6_gram662_run8Rows.map Grid.ofRows
private theorem box17503_6_gram662_run8_eq : (box17503_6_gram662_run0.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198)) = box17503_6_gram662_run8 := by decide +kernel

private def box17503_6_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram662_run8.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a985))).map Grid.toRows)
private def box17503_6_gram662_run16 : Option (Grid 11) := box17503_6_gram662_run16Rows.map Grid.ofRows
private theorem box17503_6_gram662_run16_eq : (box17503_6_gram662_run8.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a985)) = box17503_6_gram662_run16 := by decide +kernel

private def box17503_6_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram662_run16.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a05198))).map Grid.toRows)
private def box17503_6_gram662_run24 : Option (Grid 11) := box17503_6_gram662_run24Rows.map Grid.ofRows
private theorem box17503_6_gram662_run24_eq : (box17503_6_gram662_run16.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a05198)) = box17503_6_gram662_run24 := by decide +kernel

private def box17503_6_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram662_run24.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0))).map Grid.toRows)
private def box17503_6_gram662_run32 : Option (Grid 11) := box17503_6_gram662_run32Rows.map Grid.ofRows
private theorem box17503_6_gram662_run32_eq : (box17503_6_gram662_run24.bind (run row17503Orientation.signs 8 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0)) = box17503_6_gram662_run32 := by decide +kernel

private def box17503_6_gram662_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram662_run32.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251213051203210))).map Grid.toRows)
private def box17503_6_gram662_run40 : Option (Grid 11) := box17503_6_gram662_run40Rows.map Grid.ofRows
private theorem box17503_6_gram662_run40_eq : (box17503_6_gram662_run32.bind (run row17503Orientation.signs 8 0x42934253924342a19381a251213051203210)) = box17503_6_gram662_run40 := by decide +kernel

private def box17503_6_gram662_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram662_run40.bind (run row17503Orientation.signs 1 0x4293))).map Grid.toRows)
private def box17503_6_gram662_run48 : Option (Grid 11) := box17503_6_gram662_run48Rows.map Grid.ofRows
private theorem box17503_6_gram662_run48_eq : (box17503_6_gram662_run40.bind (run row17503Orientation.signs 1 0x4293)) = box17503_6_gram662_run48 := by decide +kernel

private theorem box17503_6_gram662_run : box17503_6_gram661_left.bind (run row17503Orientation.signs 49 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198954384a140a1a38193814381a0818031) = box17503_6_gram662_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198954384a140a1a38193814381a0818031 box17503_6_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198 box17503_6_gram662_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a985 box17503_6_gram662_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a05198 box17503_6_gram662_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0 box17503_6_gram662_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x42934253924342a19381a251213051203210 box17503_6_gram662_run40_eq (box17503_6_gram662_run48_eq))))))

def box17503_6_gram662 : Tree 11 := .close 49 0x42934253924342a19381a25121305120321021a94296927692a1a2517251425121a0504397a175a154a1a251a94121a0519891a4a251a0414031215091a85198a9859543504354a14381403153a851a85198954384a140a1a38193814381a0818031
private theorem box17503_6_gram662_checked : box17503_6_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram661_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram662_run (by decide +kernel)

private def box17503_6_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram661_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031a21053a891a884a1a3814381a0818431))).map Grid.toRows)
private def box17503_6_gram663_run0 : Option (Grid 11) := box17503_6_gram663_run0Rows.map Grid.ofRows
private theorem box17503_6_gram663_run0_eq : (box17503_6_gram661_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031a21053a891a884a1a3814381a0818431)) = box17503_6_gram663_run0 := by decide +kernel

private def box17503_6_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram663_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031))).map Grid.toRows)
private def box17503_6_gram663_run8 : Option (Grid 11) := box17503_6_gram663_run8Rows.map Grid.ofRows
private theorem box17503_6_gram663_run8_eq : (box17503_6_gram663_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031)) = box17503_6_gram663_run8 := by decide +kernel

private def box17503_6_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram663_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0))).map Grid.toRows)
private def box17503_6_gram663_run16 : Option (Grid 11) := box17503_6_gram663_run16Rows.map Grid.ofRows
private theorem box17503_6_gram663_run16_eq : (box17503_6_gram663_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0)) = box17503_6_gram663_run16 := by decide +kernel

private def box17503_6_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram663_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a851987296))).map Grid.toRows)
private def box17503_6_gram663_run24 : Option (Grid 11) := box17503_6_gram663_run24Rows.map Grid.ofRows
private theorem box17503_6_gram663_run24_eq : (box17503_6_gram663_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a25172512130321032a851987296)) = box17503_6_gram663_run24 := by decide +kernel

private def box17503_6_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram663_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276976297a1))).map Grid.toRows)
private def box17503_6_gram663_run32 : Option (Grid 11) := box17503_6_gram663_run32Rows.map Grid.ofRows
private theorem box17503_6_gram663_run32_eq : (box17503_6_gram663_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276976297a1)) = box17503_6_gram663_run32 := by decide +kernel

private theorem box17503_6_gram663_run : box17503_6_gram661_right.bind (run row17503Orientation.signs 38 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031a21053a891a884a1a3814381a0818431) = box17503_6_gram663_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031a21053a891a884a1a3814381a0818431 box17503_6_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031 box17503_6_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0 box17503_6_gram663_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276976297a192a1a25172512130321032a851987296 box17503_6_gram663_run24_eq (box17503_6_gram663_run32_eq))))

def box17503_6_gram663 : Tree 11 := .close 38 0x21a7219772969276976297a192a1a25172512130321032a85198729691a497a175a192a1a251a941a34121a0519882a5a985954393814381a0414031a21053a891a884a1a3814381a0818431
private theorem box17503_6_gram663_checked : box17503_6_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram661_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram663_run (by decide +kernel)

def box17503_6_gram661 : Tree 11 := .split 10 0x53a8a37171a474a1745154a191a851a8a28584a1 1 8 (184904952186484) box17503_6_gram662 box17503_6_gram663
private theorem box17503_6_gram661_checked : box17503_6_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram660_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram661_run box17503_6_gram661_left_eq box17503_6_gram661_right_eq box17503_6_gram662_checked box17503_6_gram663_checked

private def box17503_6_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram660_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a8))).map Grid.toRows)
private def box17503_6_gram664_run0 : Option (Grid 11) := box17503_6_gram664_run0Rows.map Grid.ofRows
private theorem box17503_6_gram664_run0_eq : (box17503_6_gram660_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a8)) = box17503_6_gram664_run0 := by decide +kernel

private theorem box17503_6_gram664_run : box17503_6_gram660_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a191a851a8) = box17503_6_gram664_run0 :=
  box17503_6_gram664_run0_eq

private def box17503_6_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram664_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram664_left : Option (Grid 11) := box17503_6_gram664_leftRows.map Grid.ofRows
private theorem box17503_6_gram664_left_eq : splitChild? row17503Orientation.signs box17503_6_gram664_run0 0 0 1 8 (184904952186484) false = box17503_6_gram664_left := by decide +kernel

private def box17503_6_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram664_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram664_right : Option (Grid 11) := box17503_6_gram664_rightRows.map Grid.ofRows
private theorem box17503_6_gram664_right_eq : splitChild? row17503Orientation.signs box17503_6_gram664_run0 0 0 1 8 (184904952186484) true = box17503_6_gram664_right := by decide +kernel

private def box17503_6_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram664_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381a081a251a03151a884a1a38193818031))).map Grid.toRows)
private def box17503_6_gram665_run0 : Option (Grid 11) := box17503_6_gram665_run0Rows.map Grid.ofRows
private theorem box17503_6_gram665_run0_eq : (box17503_6_gram664_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381a081a251a03151a884a1a38193818031)) = box17503_6_gram665_run0 := by decide +kernel

private def box17503_6_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram665_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381))).map Grid.toRows)
private def box17503_6_gram665_run8 : Option (Grid 11) := box17503_6_gram665_run8Rows.map Grid.ofRows
private theorem box17503_6_gram665_run8_eq : (box17503_6_gram665_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381)) = box17503_6_gram665_run8 := by decide +kernel

private def box17503_6_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram665_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a491a4a251))).map Grid.toRows)
private def box17503_6_gram665_run16 : Option (Grid 11) := box17503_6_gram665_run16Rows.map Grid.ofRows
private theorem box17503_6_gram665_run16_eq : (box17503_6_gram665_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a491a4a251)) = box17503_6_gram665_run16 := by decide +kernel

private theorem box17503_6_gram665_run : box17503_6_gram664_left.bind (run row17503Orientation.signs 22 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381a081a251a03151a884a1a38193818031) = box17503_6_gram665_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381a081a251a03151a884a1a38193818031 box17503_6_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381 box17503_6_gram665_run8_eq (box17503_6_gram665_run16_eq))

def box17503_6_gram665 : Tree 11 := .close 22 0xa21021a9927697a491a4a2517251a94121a0a985954375a154a14381a081a251a03151a884a1a38193818031
private theorem box17503_6_gram665_checked : box17503_6_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram664_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram665_run (by decide +kernel)

private def box17503_6_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram664_right.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8504384a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_6_gram666_run0 : Option (Grid 11) := box17503_6_gram666_run0Rows.map Grid.ofRows
private theorem box17503_6_gram666_run0_eq : (box17503_6_gram664_right.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8504384a140a1a3814381a08184318031)) = box17503_6_gram666_run0 := by decide +kernel

private def box17503_6_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram666_run0.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8))).map Grid.toRows)
private def box17503_6_gram666_run8 : Option (Grid 11) := box17503_6_gram666_run8Rows.map Grid.ofRows
private theorem box17503_6_gram666_run8_eq : (box17503_6_gram666_run0.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8)) = box17503_6_gram666_run8 := by decide +kernel

private def box17503_6_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram666_run8.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a1))).map Grid.toRows)
private def box17503_6_gram666_run16 : Option (Grid 11) := box17503_6_gram666_run16Rows.map Grid.ofRows
private theorem box17503_6_gram666_run16_eq : (box17503_6_gram666_run8.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a1)) = box17503_6_gram666_run16 := by decide +kernel

private def box17503_6_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram666_run16.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031))).map Grid.toRows)
private def box17503_6_gram666_run24 : Option (Grid 11) := box17503_6_gram666_run24Rows.map Grid.ofRows
private theorem box17503_6_gram666_run24_eq : (box17503_6_gram666_run16.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031)) = box17503_6_gram666_run24 := by decide +kernel

private def box17503_6_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram666_run24.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a941))).map Grid.toRows)
private def box17503_6_gram666_run32 : Option (Grid 11) := box17503_6_gram666_run32Rows.map Grid.ofRows
private theorem box17503_6_gram666_run32_eq : (box17503_6_gram666_run24.bind (run row17503Orientation.signs 8 0x715275a121a05120a21021a97296927697a192a1a2517251a941)) = box17503_6_gram666_run32 := by decide +kernel

private def box17503_6_gram666_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram666_run32.bind (run row17503Orientation.signs 5 0x715275a121a05120a210))).map Grid.toRows)
private def box17503_6_gram666_run40 : Option (Grid 11) := box17503_6_gram666_run40Rows.map Grid.ofRows
private theorem box17503_6_gram666_run40_eq : (box17503_6_gram666_run32.bind (run row17503Orientation.signs 5 0x715275a121a05120a210)) = box17503_6_gram666_run40 := by decide +kernel

private theorem box17503_6_gram666_run : box17503_6_gram664_right.bind (run row17503Orientation.signs 45 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8504384a140a1a3814381a08184318031) = box17503_6_gram666_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8504384a140a1a3814381a08184318031 box17503_6_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8 box17503_6_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a1 box17503_6_gram666_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031 box17503_6_gram666_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x715275a121a05120a21021a97296927697a192a1a2517251a941 box17503_6_gram666_run32_eq (box17503_6_gram666_run40_eq)))))

def box17503_6_gram666 : Tree 11 := .close 45 0x715275a121a05120a21021a97296927697a192a1a2517251a94121a050a8519891a475a1a251a0414031215095a891a850a85198a985954354a193814381a941a041403153a891a851a8504384a140a1a3814381a08184318031
private theorem box17503_6_gram666_checked : box17503_6_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram666_run (by decide +kernel)

def box17503_6_gram664 : Tree 11 := .split 8 0x53a8a37171a474a1745154a191a851a8 1 8 (184904952186484) box17503_6_gram665 box17503_6_gram666
private theorem box17503_6_gram664_checked : box17503_6_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram660_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram664_run box17503_6_gram664_left_eq box17503_6_gram664_right_eq box17503_6_gram665_checked box17503_6_gram666_checked

def box17503_6_gram660 : Tree 11 := .split 1 0x75a1 8 10 (-108188775249351) box17503_6_gram661 box17503_6_gram664
private theorem box17503_6_gram660_checked : box17503_6_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram659_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram660_run box17503_6_gram660_left_eq box17503_6_gram660_right_eq box17503_6_gram661_checked box17503_6_gram664_checked

private def box17503_6_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram659_right.bind (run row17503Orientation.signs 8 0xa37171a474a17451403175a154a1438153a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_6_gram667_run0 : Option (Grid 11) := box17503_6_gram667_run0Rows.map Grid.ofRows
private theorem box17503_6_gram667_run0_eq : (box17503_6_gram659_right.bind (run row17503Orientation.signs 8 0xa37171a474a17451403175a154a1438153a851a891a451a484a1a371)) = box17503_6_gram667_run0 := by decide +kernel

private def box17503_6_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram667_run0.bind (run row17503Orientation.signs 6 0xa37171a474a17451403175a1))).map Grid.toRows)
private def box17503_6_gram667_run8 : Option (Grid 11) := box17503_6_gram667_run8Rows.map Grid.ofRows
private theorem box17503_6_gram667_run8_eq : (box17503_6_gram667_run0.bind (run row17503Orientation.signs 6 0xa37171a474a17451403175a1)) = box17503_6_gram667_run8 := by decide +kernel

private theorem box17503_6_gram667_run : box17503_6_gram659_right.bind (run row17503Orientation.signs 14 0xa37171a474a17451403175a154a1438153a851a891a451a484a1a371) = box17503_6_gram667_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa37171a474a17451403175a154a1438153a851a891a451a484a1a371 box17503_6_gram667_run0_eq (box17503_6_gram667_run8_eq)

private def box17503_6_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram667_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram667_left : Option (Grid 11) := box17503_6_gram667_leftRows.map Grid.ofRows
private theorem box17503_6_gram667_left_eq : splitChild? row17503Orientation.signs box17503_6_gram667_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram667_left := by decide +kernel

private def box17503_6_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram667_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram667_right : Option (Grid 11) := box17503_6_gram667_rightRows.map Grid.ofRows
private theorem box17503_6_gram667_right_eq : splitChild? row17503Orientation.signs box17503_6_gram667_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram667_right := by decide +kernel

private def box17503_6_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram667_left.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a31091a850a8504387a184a170a140a1a081))).map Grid.toRows)
private def box17503_6_gram668_run0 : Option (Grid 11) := box17503_6_gram668_run0Rows.map Grid.ofRows
private theorem box17503_6_gram668_run0_eq : (box17503_6_gram667_left.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a31091a850a8504387a184a170a140a1a081)) = box17503_6_gram668_run0 := by decide +kernel

private def box17503_6_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run0.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a310))).map Grid.toRows)
private def box17503_6_gram668_run8 : Option (Grid 11) := box17503_6_gram668_run8Rows.map Grid.ofRows
private theorem box17503_6_gram668_run8_eq : (box17503_6_gram668_run0.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a310)) = box17503_6_gram668_run8 := by decide +kernel

private def box17503_6_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run8.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a941))).map Grid.toRows)
private def box17503_6_gram668_run16 : Option (Grid 11) := box17503_6_gram668_run16Rows.map Grid.ofRows
private theorem box17503_6_gram668_run16_eq : (box17503_6_gram668_run8.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a941)) = box17503_6_gram668_run16 := by decide +kernel

private def box17503_6_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run16.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a1))).map Grid.toRows)
private def box17503_6_gram668_run24 : Option (Grid 11) := box17503_6_gram668_run24Rows.map Grid.ofRows
private theorem box17503_6_gram668_run24_eq : (box17503_6_gram668_run16.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a1)) = box17503_6_gram668_run24 := by decide +kernel

private def box17503_6_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run24.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571))).map Grid.toRows)
private def box17503_6_gram668_run32 : Option (Grid 11) := box17503_6_gram668_run32Rows.map Grid.ofRows
private theorem box17503_6_gram668_run32_eq : (box17503_6_gram668_run24.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571)) = box17503_6_gram668_run32 := by decide +kernel

private def box17503_6_gram668_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run32.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a251648021508630612063105098907661946052657164802150612050989076))).map Grid.toRows)
private def box17503_6_gram668_run40 : Option (Grid 11) := box17503_6_gram668_run40Rows.map Grid.ofRows
private theorem box17503_6_gram668_run40_eq : (box17503_6_gram668_run32.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a251648021508630612063105098907661946052657164802150612050989076)) = box17503_6_gram668_run40 := by decide +kernel

private def box17503_6_gram668_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run40.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a2516480215086306120631050989076))).map Grid.toRows)
private def box17503_6_gram668_run48 : Option (Grid 11) := box17503_6_gram668_run48Rows.map Grid.ofRows
private theorem box17503_6_gram668_run48_eq : (box17503_6_gram668_run40.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571a2516480215086306120631050989076)) = box17503_6_gram668_run48 := by decide +kernel

private def box17503_6_gram668_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run48.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571))).map Grid.toRows)
private def box17503_6_gram668_run56 : Option (Grid 11) := box17503_6_gram668_run56Rows.map Grid.ofRows
private theorem box17503_6_gram668_run56_eq : (box17503_6_gram668_run48.bind (run row17503Orientation.signs 8 0x6094906440939062605292a160a1a6716571)) = box17503_6_gram668_run56 := by decide +kernel

private def box17503_6_gram668_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram668_run56.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_6_gram668_run64 : Option (Grid 11) := box17503_6_gram668_run64Rows.map Grid.ofRows
private theorem box17503_6_gram668_run64_eq : (box17503_6_gram668_run56.bind (run row17503Orientation.signs 1 0x6094)) = box17503_6_gram668_run64 := by decide +kernel

private theorem box17503_6_gram668_run : box17503_6_gram667_left.bind (run row17503Orientation.signs 65 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a31091a850a8504387a184a170a140a1a081) = box17503_6_gram668_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a31091a850a8504387a184a170a140a1a081 box17503_6_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a310 box17503_6_gram668_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a941 box17503_6_gram668_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a1 box17503_6_gram668_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571 box17503_6_gram668_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x6094906440939062605292a160a1a6716571a251648021508630612063105098907661946052657164802150612050989076 box17503_6_gram668_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x6094906440939062605292a160a1a6716571a2516480215086306120631050989076 box17503_6_gram668_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x6094906440939062605292a160a1a6716571 box17503_6_gram668_run56_eq (box17503_6_gram668_run64_eq))))))))

def box17503_6_gram668 : Tree 11 := .close 65 0x6094906440939062605292a160a1a6716571a25164802150863061206310509890766194605265716480215061205098907660528671657140316120619460526571435164a961a995a8a697619497a175a154a19381a941903164a9519891a4a94191a8a98595a853a895439381a941a31091a850a8504387a184a170a140a1a081
private theorem box17503_6_gram668_checked : box17503_6_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram667_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram668_run (by decide +kernel)

private def box17503_6_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram667_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_6_gram669_run0 : Option (Grid 11) := box17503_6_gram669_run0Rows.map Grid.ofRows
private theorem box17503_6_gram669_run0_eq : (box17503_6_gram667_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_6_gram669_run0 := by decide +kernel

private theorem box17503_6_gram669_run : box17503_6_gram667_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_6_gram669_run0 :=
  box17503_6_gram669_run0_eq

private def box17503_6_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram669_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram669_left : Option (Grid 11) := box17503_6_gram669_leftRows.map Grid.ofRows
private theorem box17503_6_gram669_left_eq : splitChild? row17503Orientation.signs box17503_6_gram669_run0 0 0 1 8 (184904952186484) false = box17503_6_gram669_left := by decide +kernel

private def box17503_6_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram669_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram669_right : Option (Grid 11) := box17503_6_gram669_rightRows.map Grid.ofRows
private theorem box17503_6_gram669_right_eq : splitChild? row17503Orientation.signs box17503_6_gram669_run0 0 0 1 8 (184904952186484) true = box17503_6_gram669_right := by decide +kernel

private def box17503_6_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram669_left.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a853a891a851a8a9859543a38193814381))).map Grid.toRows)
private def box17503_6_gram670_run0 : Option (Grid 11) := box17503_6_gram670_run0Rows.map Grid.ofRows
private theorem box17503_6_gram670_run0_eq : (box17503_6_gram669_left.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a853a891a851a8a9859543a38193814381)) = box17503_6_gram670_run0 := by decide +kernel

private def box17503_6_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram670_run0.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a8))).map Grid.toRows)
private def box17503_6_gram670_run8 : Option (Grid 11) := box17503_6_gram670_run8Rows.map Grid.ofRows
private theorem box17503_6_gram670_run8_eq : (box17503_6_gram670_run0.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a8)) = box17503_6_gram670_run8 := by decide +kernel

private def box17503_6_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram670_run8.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a4))).map Grid.toRows)
private def box17503_6_gram670_run16 : Option (Grid 11) := box17503_6_gram670_run16Rows.map Grid.ofRows
private theorem box17503_6_gram670_run16_eq : (box17503_6_gram670_run8.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a4)) = box17503_6_gram670_run16 := by decide +kernel

private def box17503_6_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram670_run16.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a942969276))).map Grid.toRows)
private def box17503_6_gram670_run24 : Option (Grid 11) := box17503_6_gram670_run24Rows.map Grid.ofRows
private theorem box17503_6_gram670_run24_eq : (box17503_6_gram670_run16.bind (run row17503Orientation.signs 8 0x429392534253953254a192a1a2512130321021a942969276)) = box17503_6_gram670_run24 := by decide +kernel

private def box17503_6_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram670_run24.bind (run row17503Orientation.signs 4 0x4293925342539532))).map Grid.toRows)
private def box17503_6_gram670_run32 : Option (Grid 11) := box17503_6_gram670_run32Rows.map Grid.ofRows
private theorem box17503_6_gram670_run32_eq : (box17503_6_gram670_run24.bind (run row17503Orientation.signs 4 0x4293925342539532)) = box17503_6_gram670_run32 := by decide +kernel

private theorem box17503_6_gram670_run : box17503_6_gram669_left.bind (run row17503Orientation.signs 36 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a853a891a851a8a9859543a38193814381) = box17503_6_gram670_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a853a891a851a8a9859543a38193814381 box17503_6_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a8 box17503_6_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a4 box17503_6_gram670_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x429392534253953254a192a1a2512130321021a942969276 box17503_6_gram670_run24_eq (box17503_6_gram670_run32_eq))))

def box17503_6_gram670 : Tree 11 := .close 36 0x429392534253953254a192a1a2512130321021a94296927697a19381a25172514251a941519891a475a195a891a85198a98591a4a94195a853a891a851a8a9859543a38193814381
private theorem box17503_6_gram670_checked : box17503_6_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram669_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram670_run (by decide +kernel)

private def box17503_6_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram669_right.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8a985954340a1a38193814381a0818431))).map Grid.toRows)
private def box17503_6_gram671_run0 : Option (Grid 11) := box17503_6_gram671_run0Rows.map Grid.ofRows
private theorem box17503_6_gram671_run0_eq : (box17503_6_gram669_right.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8a985954340a1a38193814381a0818431)) = box17503_6_gram671_run0 := by decide +kernel

private def box17503_6_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run0.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8))).map Grid.toRows)
private def box17503_6_gram671_run8 : Option (Grid 11) := box17503_6_gram671_run8Rows.map Grid.ofRows
private theorem box17503_6_gram671_run8_eq : (box17503_6_gram671_run0.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8)) = box17503_6_gram671_run8 := by decide +kernel

private def box17503_6_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run8.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198))).map Grid.toRows)
private def box17503_6_gram671_run16 : Option (Grid 11) := box17503_6_gram671_run16Rows.map Grid.ofRows
private theorem box17503_6_gram671_run16_eq : (box17503_6_gram671_run8.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198)) = box17503_6_gram671_run16 := by decide +kernel

private def box17503_6_gram671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run16.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a1))).map Grid.toRows)
private def box17503_6_gram671_run24 : Option (Grid 11) := box17503_6_gram671_run24Rows.map Grid.ofRows
private theorem box17503_6_gram671_run24_eq : (box17503_6_gram671_run16.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a1)) = box17503_6_gram671_run24 := by decide +kernel

private def box17503_6_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run24.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296))).map Grid.toRows)
private def box17503_6_gram671_run32 : Option (Grid 11) := box17503_6_gram671_run32Rows.map Grid.ofRows
private theorem box17503_6_gram671_run32_eq : (box17503_6_gram671_run24.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296)) = box17503_6_gram671_run32 := by decide +kernel

private def box17503_6_gram671_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run32.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a251))).map Grid.toRows)
private def box17503_6_gram671_run40 : Option (Grid 11) := box17503_6_gram671_run40Rows.map Grid.ofRows
private theorem box17503_6_gram671_run40_eq : (box17503_6_gram671_run32.bind (run row17503Orientation.signs 8 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a251)) = box17503_6_gram671_run40 := by decide +kernel

private def box17503_6_gram671_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run40.bind (run row17503Orientation.signs 8 0x706460546493709340936453659260925092937263729762))).map Grid.toRows)
private def box17503_6_gram671_run48 : Option (Grid 11) := box17503_6_gram671_run48Rows.map Grid.ofRows
private theorem box17503_6_gram671_run48_eq : (box17503_6_gram671_run40.bind (run row17503Orientation.signs 8 0x706460546493709340936453659260925092937263729762)) = box17503_6_gram671_run48 := by decide +kernel

private def box17503_6_gram671_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram671_run48.bind (run row17503Orientation.signs 4 0x7064605464937093))).map Grid.toRows)
private def box17503_6_gram671_run56 : Option (Grid 11) := box17503_6_gram671_run56Rows.map Grid.ofRows
private theorem box17503_6_gram671_run56_eq : (box17503_6_gram671_run48.bind (run row17503Orientation.signs 4 0x7064605464937093)) = box17503_6_gram671_run56 := by decide +kernel

private theorem box17503_6_gram671_run : box17503_6_gram669_right.bind (run row17503Orientation.signs 60 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8a985954340a1a38193814381a0818431) = box17503_6_gram671_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8a985954340a1a38193814381a0818431 box17503_6_gram671_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8 box17503_6_gram671_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198 box17503_6_gram671_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a1 box17503_6_gram671_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296 box17503_6_gram671_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a251 box17503_6_gram671_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x706460546493709340936453659260925092937263729762 box17503_6_gram671_run48_eq (box17503_6_gram671_run56_eq)))))))

def box17503_6_gram671 : Tree 11 := .close 60 0x7064605464937093409364536592609250929372637297629052605292a193816571a2714351a25172513251903150212130612032107296329591a4639461945043605297a175a154a192a19381a251215064a995a85198a98591a45043a941403195a853a891a8a985954340a1a38193814381a0818431
private theorem box17503_6_gram671_checked : box17503_6_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram669_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram671_run (by decide +kernel)

def box17503_6_gram669 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (184904952186484) box17503_6_gram670 box17503_6_gram671
private theorem box17503_6_gram669_checked : box17503_6_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram667_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram669_run box17503_6_gram669_left_eq box17503_6_gram669_right_eq box17503_6_gram670_checked box17503_6_gram671_checked

def box17503_6_gram667 : Tree 11 := .split 14 0xa37171a474a17451403175a154a1438153a851a891a451a484a1a371 8 10 (-108188775249351) box17503_6_gram668 box17503_6_gram669
private theorem box17503_6_gram667_checked : box17503_6_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram659_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram667_run box17503_6_gram667_left_eq box17503_6_gram667_right_eq box17503_6_gram668_checked box17503_6_gram669_checked

def box17503_6_gram659 : Tree 11 := .split 4 0x75a851a884318031 1 10 (108188775249349) box17503_6_gram660 box17503_6_gram667
private theorem box17503_6_gram659_checked : box17503_6_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram643_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram659_run box17503_6_gram659_left_eq box17503_6_gram659_right_eq box17503_6_gram660_checked box17503_6_gram667_checked

def box17503_6_gram643 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram644 box17503_6_gram659
theorem box17503_6_gram643_checked : box17503_6_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram617_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram643_run box17503_6_gram643_left_eq box17503_6_gram643_right_eq box17503_6_gram644_checked box17503_6_gram659_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
