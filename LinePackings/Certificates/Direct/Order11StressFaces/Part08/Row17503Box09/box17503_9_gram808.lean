module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram808_run : box17503_9_gram807_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram807_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram807_left

private def box17503_9_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram807_left 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram808_left : Option (Grid 11) := box17503_9_gram808_leftRows.map Grid.ofRows
private theorem box17503_9_gram808_left_eq : splitChild? row17503Orientation.signs box17503_9_gram807_left 0 0 1 10 (110497207829156) false = box17503_9_gram808_left := by decide +kernel

private def box17503_9_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram807_left 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram808_right : Option (Grid 11) := box17503_9_gram808_rightRows.map Grid.ofRows
private theorem box17503_9_gram808_right_eq : splitChild? row17503Orientation.signs box17503_9_gram807_left 0 0 1 10 (110497207829156) true = box17503_9_gram808_right := by decide +kernel

private theorem box17503_9_gram809_run : box17503_9_gram808_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram808_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram808_left

private def box17503_9_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram808_left 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram809_left : Option (Grid 11) := box17503_9_gram809_leftRows.map Grid.ofRows
private theorem box17503_9_gram809_left_eq : splitChild? row17503Orientation.signs box17503_9_gram808_left 0 0 8 10 (-110497207829158) false = box17503_9_gram809_left := by decide +kernel

private def box17503_9_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram808_left 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram809_right : Option (Grid 11) := box17503_9_gram809_rightRows.map Grid.ofRows
private theorem box17503_9_gram809_right_eq : splitChild? row17503Orientation.signs box17503_9_gram808_left 0 0 8 10 (-110497207829158) true = box17503_9_gram809_right := by decide +kernel

private def box17503_9_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram809_left.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381))).map Grid.toRows)
private def box17503_9_gram810_run0 : Option (Grid 11) := box17503_9_gram810_run0Rows.map Grid.ofRows
private theorem box17503_9_gram810_run0_eq : (box17503_9_gram809_left.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381)) = box17503_9_gram810_run0 := by decide +kernel

private theorem box17503_9_gram810_run : box17503_9_gram809_left.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381) = box17503_9_gram810_run0 :=
  box17503_9_gram810_run0_eq

private def box17503_9_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram810_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram810_left : Option (Grid 11) := box17503_9_gram810_leftRows.map Grid.ofRows
private theorem box17503_9_gram810_left_eq : splitChild? row17503Orientation.signs box17503_9_gram810_run0 0 0 1 8 (161932018082701) false = box17503_9_gram810_left := by decide +kernel

private def box17503_9_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram810_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram810_right : Option (Grid 11) := box17503_9_gram810_rightRows.map Grid.ofRows
private theorem box17503_9_gram810_right_eq : splitChild? row17503Orientation.signs box17503_9_gram810_run0 0 0 1 8 (161932018082701) true = box17503_9_gram810_right := by decide +kernel

private def box17503_9_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram810_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_9_gram811_run0 : Option (Grid 11) := box17503_9_gram811_run0Rows.map Grid.ofRows
private theorem box17503_9_gram811_run0_eq : (box17503_9_gram810_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a0818031)) = box17503_9_gram811_run0 := by decide +kernel

private def box17503_9_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram811_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a8))).map Grid.toRows)
private def box17503_9_gram811_run8 : Option (Grid 11) := box17503_9_gram811_run8Rows.map Grid.ofRows
private theorem box17503_9_gram811_run8_eq : (box17503_9_gram811_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a8)) = box17503_9_gram811_run8 := by decide +kernel

private def box17503_9_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram811_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a2857251))).map Grid.toRows)
private def box17503_9_gram811_run16 : Option (Grid 11) := box17503_9_gram811_run16Rows.map Grid.ofRows
private theorem box17503_9_gram811_run16_eq : (box17503_9_gram811_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a2857251)) = box17503_9_gram811_run16 := by decide +kernel

private theorem box17503_9_gram811_run : box17503_9_gram810_left.bind (run row17503Orientation.signs 24 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a0818031) = box17503_9_gram811_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a0818031 box17503_9_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a8 box17503_9_gram811_run8_eq (box17503_9_gram811_run16_eq))

def box17503_9_gram811 : Tree 11 := .close 24 0xa25121a05120a21021a99276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a0818031
private theorem box17503_9_gram811_checked : box17503_9_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram810_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram811_run (by decide +kernel)

private def box17503_9_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram810_right.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_9_gram812_run0 : Option (Grid 11) := box17503_9_gram812_run0Rows.map Grid.ofRows
private theorem box17503_9_gram812_run0_eq : (box17503_9_gram810_right.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031)) = box17503_9_gram812_run0 := by decide +kernel

private def box17503_9_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram812_run0.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081))).map Grid.toRows)
private def box17503_9_gram812_run8 : Option (Grid 11) := box17503_9_gram812_run8Rows.map Grid.ofRows
private theorem box17503_9_gram812_run8_eq : (box17503_9_gram812_run0.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081)) = box17503_9_gram812_run8 := by decide +kernel

private def box17503_9_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram812_run8.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a8))).map Grid.toRows)
private def box17503_9_gram812_run16 : Option (Grid 11) := box17503_9_gram812_run16Rows.map Grid.ofRows
private theorem box17503_9_gram812_run16_eq : (box17503_9_gram812_run8.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a8)) = box17503_9_gram812_run16 := by decide +kernel

private def box17503_9_gram812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram812_run16.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_9_gram812_run24 : Option (Grid 11) := box17503_9_gram812_run24Rows.map Grid.ofRows
private theorem box17503_9_gram812_run24_eq : (box17503_9_gram812_run16.bind (run row17503Orientation.signs 8 0x9276a251725121a0a25121a0a25121a0)) = box17503_9_gram812_run24 := by decide +kernel

private theorem box17503_9_gram812_run : box17503_9_gram810_right.bind (run row17503Orientation.signs 32 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031) = box17503_9_gram812_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031 box17503_9_gram812_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081 box17503_9_gram812_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a8 box17503_9_gram812_run16_eq (box17503_9_gram812_run24_eq)))

private def box17503_9_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram812_run24 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram812_left : Option (Grid 11) := box17503_9_gram812_leftRows.map Grid.ofRows
private theorem box17503_9_gram812_left_eq : splitChild? row17503Orientation.signs box17503_9_gram812_run24 0 0 1 10 (104210123774788) false = box17503_9_gram812_left := by decide +kernel

private def box17503_9_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram812_run24 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram812_right : Option (Grid 11) := box17503_9_gram812_rightRows.map Grid.ofRows
private theorem box17503_9_gram812_right_eq : splitChild? row17503Orientation.signs box17503_9_gram812_run24 0 0 1 10 (104210123774788) true = box17503_9_gram812_right := by decide +kernel

private def box17503_9_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram812_left.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a184a192a140a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_9_gram813_run0 : Option (Grid 11) := box17503_9_gram813_run0Rows.map Grid.ofRows
private theorem box17503_9_gram813_run0_eq : (box17503_9_gram812_left.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a184a192a140a1a081a2517251a94121a0)) = box17503_9_gram813_run0 := by decide +kernel

private def box17503_9_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram813_run0.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a1))).map Grid.toRows)
private def box17503_9_gram813_run8 : Option (Grid 11) := box17503_9_gram813_run8Rows.map Grid.ofRows
private theorem box17503_9_gram813_run8_eq : (box17503_9_gram813_run0.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a1)) = box17503_9_gram813_run8 := by decide +kernel

private def box17503_9_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram813_run8.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a091805120a210))).map Grid.toRows)
private def box17503_9_gram813_run16 : Option (Grid 11) := box17503_9_gram813_run16Rows.map Grid.ofRows
private theorem box17503_9_gram813_run16_eq : (box17503_9_gram813_run8.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a091805120a210)) = box17503_9_gram813_run16 := by decide +kernel

private theorem box17503_9_gram813_run : box17503_9_gram812_left.bind (run row17503Orientation.signs 24 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a184a192a140a1a081a2517251a94121a0) = box17503_9_gram813_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a184a192a140a1a081a2517251a94121a0 box17503_9_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a1 box17503_9_gram813_run8_eq (box17503_9_gram813_run16_eq))

def box17503_9_gram813 : Tree 11 := .close 24 0x92a1a251a941a92121a091805120a21021a951a850a8927691849084905297a184a192a140a1a081a2517251a94121a0
private theorem box17503_9_gram813_checked : box17503_9_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram812_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram813_run (by decide +kernel)

private def box17503_9_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram812_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a891a4a381a081))).map Grid.toRows)
private def box17503_9_gram814_run0 : Option (Grid 11) := box17503_9_gram814_run0Rows.map Grid.ofRows
private theorem box17503_9_gram814_run0_eq : (box17503_9_gram812_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a891a4a381a081)) = box17503_9_gram814_run0 := by decide +kernel

private def box17503_9_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram814_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a19381a251))).map Grid.toRows)
private def box17503_9_gram814_run8 : Option (Grid 11) := box17503_9_gram814_run8Rows.map Grid.ofRows
private theorem box17503_9_gram814_run8_eq : (box17503_9_gram814_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a19381a251)) = box17503_9_gram814_run8 := by decide +kernel

private theorem box17503_9_gram814_run : box17503_9_gram812_right.bind (run row17503Orientation.signs 15 0x312032a921a9927697a19381a2517251a94121a091a851a891a4a381a081) = box17503_9_gram814_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a19381a2517251a94121a091a851a891a4a381a081 box17503_9_gram814_run0_eq (box17503_9_gram814_run8_eq)

def box17503_9_gram814 : Tree 11 := .close 15 0x312032a921a9927697a19381a2517251a94121a091a851a891a4a381a081
private theorem box17503_9_gram814_checked : box17503_9_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram812_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram814_run (by decide +kernel)

def box17503_9_gram812 : Tree 11 := .split 32 0x9276a251725121a0a25121a0a25121a0a25121a0954375a154a1a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031 1 10 (104210123774788) box17503_9_gram813 box17503_9_gram814
private theorem box17503_9_gram812_checked : box17503_9_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram810_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram812_run box17503_9_gram812_left_eq box17503_9_gram812_right_eq box17503_9_gram813_checked box17503_9_gram814_checked

def box17503_9_gram810 : Tree 11 := .split 6 0x90319381a941a03191a8a381 1 8 (161932018082701) box17503_9_gram811 box17503_9_gram812
private theorem box17503_9_gram810_checked : box17503_9_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram809_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram810_run box17503_9_gram810_left_eq box17503_9_gram810_right_eq box17503_9_gram811_checked box17503_9_gram812_checked

private def box17503_9_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram809_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_9_gram815_run0 : Option (Grid 11) := box17503_9_gram815_run0Rows.map Grid.ofRows
private theorem box17503_9_gram815_run0_eq : (box17503_9_gram809_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_9_gram815_run0 := by decide +kernel

private theorem box17503_9_gram815_run : box17503_9_gram809_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_9_gram815_run0 :=
  box17503_9_gram815_run0_eq

private def box17503_9_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram815_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram815_left : Option (Grid 11) := box17503_9_gram815_leftRows.map Grid.ofRows
private theorem box17503_9_gram815_left_eq : splitChild? row17503Orientation.signs box17503_9_gram815_run0 0 0 1 8 (161932018082701) false = box17503_9_gram815_left := by decide +kernel

private def box17503_9_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram815_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram815_right : Option (Grid 11) := box17503_9_gram815_rightRows.map Grid.ofRows
private theorem box17503_9_gram815_right_eq : splitChild? row17503Orientation.signs box17503_9_gram815_run0 0 0 1 8 (161932018082701) true = box17503_9_gram815_right := by decide +kernel

private def box17503_9_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram815_left.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram816_run0 : Option (Grid 11) := box17503_9_gram816_run0Rows.map Grid.ofRows
private theorem box17503_9_gram816_run0_eq : (box17503_9_gram815_left.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031)) = box17503_9_gram816_run0 := by decide +kernel

private def box17503_9_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram816_run0.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a8))).map Grid.toRows)
private def box17503_9_gram816_run8 : Option (Grid 11) := box17503_9_gram816_run8Rows.map Grid.ofRows
private theorem box17503_9_gram816_run8_eq : (box17503_9_gram816_run0.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a8)) = box17503_9_gram816_run8 := by decide +kernel

private def box17503_9_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram816_run8.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9809084954375a1))).map Grid.toRows)
private def box17503_9_gram816_run16 : Option (Grid 11) := box17503_9_gram816_run16Rows.map Grid.ofRows
private theorem box17503_9_gram816_run16_eq : (box17503_9_gram816_run8.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9809084954375a1)) = box17503_9_gram816_run16 := by decide +kernel

private def box17503_9_gram816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram816_run16.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_9_gram816_run24 : Option (Grid 11) := box17503_9_gram816_run24Rows.map Grid.ofRows
private theorem box17503_9_gram816_run24_eq : (box17503_9_gram816_run16.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_9_gram816_run24 := by decide +kernel

private theorem box17503_9_gram816_run : box17503_9_gram815_left.bind (run row17503Orientation.signs 26 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031) = box17503_9_gram816_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031 box17503_9_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a8 box17503_9_gram816_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276928597a1725182a021a0a9809084954375a1 box17503_9_gram816_run16_eq (box17503_9_gram816_run24_eq)))

def box17503_9_gram816 : Tree 11 := .close 26 0x9276928597a1725182a021a0a9809084954375a154a1938143814081a2519031215053a851a850a8918484a1a3819381a0818031
private theorem box17503_9_gram816_checked : box17503_9_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram815_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram816_run (by decide +kernel)

private def box17503_9_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram815_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a890a4918484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram817_run0 : Option (Grid 11) := box17503_9_gram817_run0Rows.map Grid.ofRows
private theorem box17503_9_gram817_run0_eq : (box17503_9_gram815_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a890a4918484a140a1a981a381a0818031)) = box17503_9_gram817_run0 := by decide +kernel

private def box17503_9_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram817_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a8))).map Grid.toRows)
private def box17503_9_gram817_run8 : Option (Grid 11) := box17503_9_gram817_run8Rows.map Grid.ofRows
private theorem box17503_9_gram817_run8_eq : (box17503_9_gram817_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a8)) = box17503_9_gram817_run8 := by decide +kernel

private def box17503_9_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram817_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a94375a1))).map Grid.toRows)
private def box17503_9_gram817_run16 : Option (Grid 11) := box17503_9_gram817_run16Rows.map Grid.ofRows
private theorem box17503_9_gram817_run16_eq : (box17503_9_gram817_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a94375a1)) = box17503_9_gram817_run16 := by decide +kernel

private def box17503_9_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram817_run16.bind (run row17503Orientation.signs 5 0x409890a2905292a121a0))).map Grid.toRows)
private def box17503_9_gram817_run24 : Option (Grid 11) := box17503_9_gram817_run24Rows.map Grid.ofRows
private theorem box17503_9_gram817_run24_eq : (box17503_9_gram817_run16.bind (run row17503Orientation.signs 5 0x409890a2905292a121a0)) = box17503_9_gram817_run24 := by decide +kernel

private theorem box17503_9_gram817_run : box17503_9_gram815_right.bind (run row17503Orientation.signs 29 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a890a4918484a140a1a981a381a0818031) = box17503_9_gram817_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a890a4918484a140a1a981a381a0818031 box17503_9_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a8 box17503_9_gram817_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409890a2905292a121a09276a28597a1725182a021a0a94375a1 box17503_9_gram817_run16_eq (box17503_9_gram817_run24_eq)))

def box17503_9_gram817 : Tree 11 := .close 29 0x409890a2905292a121a09276a28597a1725182a021a0a94375a193814381a251a941215091a851a850a890a4918484a140a1a981a381a0818031
private theorem box17503_9_gram817_checked : box17503_9_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram815_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram817_run (by decide +kernel)

def box17503_9_gram815 : Tree 11 := .split 2 0xa031a381 1 8 (161932018082701) box17503_9_gram816 box17503_9_gram817
private theorem box17503_9_gram815_checked : box17503_9_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram809_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram815_run box17503_9_gram815_left_eq box17503_9_gram815_right_eq box17503_9_gram816_checked box17503_9_gram817_checked

def box17503_9_gram809 : Tree 11 := .split 0 0x0 8 10 (-110497207829158) box17503_9_gram810 box17503_9_gram815
private theorem box17503_9_gram809_checked : box17503_9_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram808_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram809_run box17503_9_gram809_left_eq box17503_9_gram809_right_eq box17503_9_gram810_checked box17503_9_gram815_checked

private def box17503_9_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram808_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram818_run0 : Option (Grid 11) := box17503_9_gram818_run0Rows.map Grid.ofRows
private theorem box17503_9_gram818_run0_eq : (box17503_9_gram808_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram818_run0 := by decide +kernel

private theorem box17503_9_gram818_run : box17503_9_gram808_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram818_run0 :=
  box17503_9_gram818_run0_eq

private def box17503_9_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram818_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram818_left : Option (Grid 11) := box17503_9_gram818_leftRows.map Grid.ofRows
private theorem box17503_9_gram818_left_eq : splitChild? row17503Orientation.signs box17503_9_gram818_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram818_left := by decide +kernel

private def box17503_9_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram818_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram818_right : Option (Grid 11) := box17503_9_gram818_rightRows.map Grid.ofRows
private theorem box17503_9_gram818_right_eq : splitChild? row17503Orientation.signs box17503_9_gram818_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram818_right := by decide +kernel

private def box17503_9_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram818_left.bind (run row17503Orientation.signs 2 0x75a891a8))).map Grid.toRows)
private def box17503_9_gram819_run0 : Option (Grid 11) := box17503_9_gram819_run0Rows.map Grid.ofRows
private theorem box17503_9_gram819_run0_eq : (box17503_9_gram818_left.bind (run row17503Orientation.signs 2 0x75a891a8)) = box17503_9_gram819_run0 := by decide +kernel

private theorem box17503_9_gram819_run : box17503_9_gram818_left.bind (run row17503Orientation.signs 2 0x75a891a8) = box17503_9_gram819_run0 :=
  box17503_9_gram819_run0_eq

private def box17503_9_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram819_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram819_left : Option (Grid 11) := box17503_9_gram819_leftRows.map Grid.ofRows
private theorem box17503_9_gram819_left_eq : splitChild? row17503Orientation.signs box17503_9_gram819_run0 0 0 1 8 (161932018082701) false = box17503_9_gram819_left := by decide +kernel

private def box17503_9_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram819_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram819_right : Option (Grid 11) := box17503_9_gram819_rightRows.map Grid.ofRows
private theorem box17503_9_gram819_right_eq : splitChild? row17503Orientation.signs box17503_9_gram819_run0 0 0 1 8 (161932018082701) true = box17503_9_gram819_right := by decide +kernel

private def box17503_9_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram819_left.bind (run row17503Orientation.signs 8 0x321021a0a28582a06052a251215050a875a14381a081a03153a851a8a38193818031))).map Grid.toRows)
private def box17503_9_gram820_run0 : Option (Grid 11) := box17503_9_gram820_run0Rows.map Grid.ofRows
private theorem box17503_9_gram820_run0_eq : (box17503_9_gram819_left.bind (run row17503Orientation.signs 8 0x321021a0a28582a06052a251215050a875a14381a081a03153a851a8a38193818031)) = box17503_9_gram820_run0 := by decide +kernel

private def box17503_9_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram820_run0.bind (run row17503Orientation.signs 8 0x321021a0a28582a06052a251215050a875a1))).map Grid.toRows)
private def box17503_9_gram820_run8 : Option (Grid 11) := box17503_9_gram820_run8Rows.map Grid.ofRows
private theorem box17503_9_gram820_run8_eq : (box17503_9_gram820_run0.bind (run row17503Orientation.signs 8 0x321021a0a28582a06052a251215050a875a1)) = box17503_9_gram820_run8 := by decide +kernel

private def box17503_9_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram820_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram820_run16 : Option (Grid 11) := box17503_9_gram820_run16Rows.map Grid.ofRows
private theorem box17503_9_gram820_run16_eq : (box17503_9_gram820_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram820_run16 := by decide +kernel

private theorem box17503_9_gram820_run : box17503_9_gram819_left.bind (run row17503Orientation.signs 17 0x321021a0a28582a06052a251215050a875a14381a081a03153a851a8a38193818031) = box17503_9_gram820_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321021a0a28582a06052a251215050a875a14381a081a03153a851a8a38193818031 box17503_9_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a0a28582a06052a251215050a875a1 box17503_9_gram820_run8_eq (box17503_9_gram820_run16_eq))

private def box17503_9_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram820_run16 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram820_left : Option (Grid 11) := box17503_9_gram820_leftRows.map Grid.ofRows
private theorem box17503_9_gram820_left_eq : splitChild? row17503Orientation.signs box17503_9_gram820_run16 0 0 1 10 (116784291883524) false = box17503_9_gram820_left := by decide +kernel

private def box17503_9_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram820_run16 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram820_right : Option (Grid 11) := box17503_9_gram820_rightRows.map Grid.ofRows
private theorem box17503_9_gram820_right_eq : splitChild? row17503Orientation.signs box17503_9_gram820_run16 0 0 1 10 (116784291883524) true = box17503_9_gram820_right := by decide +kernel

private def box17503_9_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram820_left.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a184a154a192a1a381a0817251a94121a0))).map Grid.toRows)
private def box17503_9_gram821_run0 : Option (Grid 11) := box17503_9_gram821_run0Rows.map Grid.ofRows
private theorem box17503_9_gram821_run0_eq : (box17503_9_gram820_left.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a184a154a192a1a381a0817251a94121a0)) = box17503_9_gram821_run0 := by decide +kernel

private def box17503_9_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram821_run0.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a1))).map Grid.toRows)
private def box17503_9_gram821_run8 : Option (Grid 11) := box17503_9_gram821_run8Rows.map Grid.ofRows
private theorem box17503_9_gram821_run8_eq : (box17503_9_gram821_run0.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a1)) = box17503_9_gram821_run8 := by decide +kernel

private def box17503_9_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram821_run8.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a8))).map Grid.toRows)
private def box17503_9_gram821_run16 : Option (Grid 11) := box17503_9_gram821_run16Rows.map Grid.ofRows
private theorem box17503_9_gram821_run16_eq : (box17503_9_gram821_run8.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a8)) = box17503_9_gram821_run16 := by decide +kernel

private def box17503_9_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram821_run16.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a1))).map Grid.toRows)
private def box17503_9_gram821_run24 : Option (Grid 11) := box17503_9_gram821_run24Rows.map Grid.ofRows
private theorem box17503_9_gram821_run24_eq : (box17503_9_gram821_run16.bind (run row17503Orientation.signs 8 0x2176619471836453659263729172976287a154a192a1)) = box17503_9_gram821_run24 := by decide +kernel

private def box17503_9_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram821_run24.bind (run row17503Orientation.signs 3 0x217661947183))).map Grid.toRows)
private def box17503_9_gram821_run32 : Option (Grid 11) := box17503_9_gram821_run32Rows.map Grid.ofRows
private theorem box17503_9_gram821_run32_eq : (box17503_9_gram821_run24.bind (run row17503Orientation.signs 3 0x217661947183)) = box17503_9_gram821_run32 := by decide +kernel

private theorem box17503_9_gram821_run : box17503_9_gram820_left.bind (run row17503Orientation.signs 35 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a184a154a192a1a381a0817251a94121a0) = box17503_9_gram821_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a184a154a192a1a381a0817251a94121a0 box17503_9_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a1 box17503_9_gram821_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a8 box17503_9_gram821_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619471836453659263729172976287a154a192a1 box17503_9_gram821_run24_eq (box17503_9_gram821_run32_eq))))

def box17503_9_gram821 : Tree 11 := .close 35 0x2176619471836453659263729172976287a154a192a14381a271a251725121a06120321053a851a872969276918487a3954397a175a184a154a192a1a381a0817251a94121a0
private theorem box17503_9_gram821_checked : box17503_9_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram820_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram821_run (by decide +kernel)

private def box17503_9_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram820_right.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a851a891a487a3718387a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram822_run0 : Option (Grid 11) := box17503_9_gram822_run0Rows.map Grid.ofRows
private theorem box17503_9_gram822_run0_eq : (box17503_9_gram820_right.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a851a891a487a3718387a184a1a381a081)) = box17503_9_gram822_run0 := by decide +kernel

private def box17503_9_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram822_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a8))).map Grid.toRows)
private def box17503_9_gram822_run8 : Option (Grid 11) := box17503_9_gram822_run8Rows.map Grid.ofRows
private theorem box17503_9_gram822_run8_eq : (box17503_9_gram822_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a8)) = box17503_9_gram822_run8 := by decide +kernel

private def box17503_9_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram822_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a1))).map Grid.toRows)
private def box17503_9_gram822_run16 : Option (Grid 11) := box17503_9_gram822_run16Rows.map Grid.ofRows
private theorem box17503_9_gram822_run16_eq : (box17503_9_gram822_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a1)) = box17503_9_gram822_run16 := by decide +kernel

private def box17503_9_gram822_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram822_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_9_gram822_run24 : Option (Grid 11) := box17503_9_gram822_run24Rows.map Grid.ofRows
private theorem box17503_9_gram822_run24_eq : (box17503_9_gram822_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_9_gram822_run24 := by decide +kernel

private theorem box17503_9_gram822_run : box17503_9_gram820_right.bind (run row17503Orientation.signs 26 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a851a891a487a3718387a184a1a381a081) = box17503_9_gram822_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a851a891a487a3718387a184a1a381a081 box17503_9_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a8 box17503_9_gram822_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a921a772969276a2857183a94397a1 box17503_9_gram822_run16_eq (box17503_9_gram822_run24_eq)))

def box17503_9_gram822 : Tree 11 := .close 26 0x321032a921a921a772969276a2857183a94397a192a1938143817251a941823121a091a851a891a487a3718387a184a1a381a081
private theorem box17503_9_gram822_checked : box17503_9_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram820_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram822_run (by decide +kernel)

def box17503_9_gram820 : Tree 11 := .split 17 0x321021a0a28582a06052a251215050a875a14381a081a03153a851a8a38193818031 1 10 (116784291883524) box17503_9_gram821 box17503_9_gram822
private theorem box17503_9_gram820_checked : box17503_9_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram819_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram820_run box17503_9_gram820_left_eq box17503_9_gram820_right_eq box17503_9_gram821_checked box17503_9_gram822_checked

private def box17503_9_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram819_right.bind (run row17503Orientation.signs 8 0x403195a85198954354a14381a941903153a891a851a884a1a3819381a08184318031))).map Grid.toRows)
private def box17503_9_gram823_run0 : Option (Grid 11) := box17503_9_gram823_run0Rows.map Grid.ofRows
private theorem box17503_9_gram823_run0_eq : (box17503_9_gram819_right.bind (run row17503Orientation.signs 8 0x403195a85198954354a14381a941903153a891a851a884a1a3819381a08184318031)) = box17503_9_gram823_run0 := by decide +kernel

private def box17503_9_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram823_run0.bind (run row17503Orientation.signs 8 0x403195a85198954354a14381a941903153a8))).map Grid.toRows)
private def box17503_9_gram823_run8 : Option (Grid 11) := box17503_9_gram823_run8Rows.map Grid.ofRows
private theorem box17503_9_gram823_run8_eq : (box17503_9_gram823_run0.bind (run row17503Orientation.signs 8 0x403195a85198954354a14381a941903153a8)) = box17503_9_gram823_run8 := by decide +kernel

private def box17503_9_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram823_run8.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_9_gram823_run16 : Option (Grid 11) := box17503_9_gram823_run16Rows.map Grid.ofRows
private theorem box17503_9_gram823_run16_eq : (box17503_9_gram823_run8.bind (run row17503Orientation.signs 1 0x4031)) = box17503_9_gram823_run16 := by decide +kernel

private theorem box17503_9_gram823_run : box17503_9_gram819_right.bind (run row17503Orientation.signs 17 0x403195a85198954354a14381a941903153a891a851a884a1a3819381a08184318031) = box17503_9_gram823_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x403195a85198954354a14381a941903153a891a851a884a1a3819381a08184318031 box17503_9_gram823_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x403195a85198954354a14381a941903153a8 box17503_9_gram823_run8_eq (box17503_9_gram823_run16_eq))

private def box17503_9_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram823_run16 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram823_left : Option (Grid 11) := box17503_9_gram823_leftRows.map Grid.ofRows
private theorem box17503_9_gram823_left_eq : splitChild? row17503Orientation.signs box17503_9_gram823_run16 0 0 1 10 (116784291883524) false = box17503_9_gram823_left := by decide +kernel

private def box17503_9_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram823_run16 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram823_right : Option (Grid 11) := box17503_9_gram823_rightRows.map Grid.ofRows
private theorem box17503_9_gram823_right_eq : splitChild? row17503Orientation.signs box17503_9_gram823_run16 0 0 1 10 (116784291883524) true = box17503_9_gram823_right := by decide +kernel

private def box17503_9_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram823_left.bind (run row17503Orientation.signs 6 0xa03151a8718387a1a381a251))).map Grid.toRows)
private def box17503_9_gram824_run0 : Option (Grid 11) := box17503_9_gram824_run0Rows.map Grid.ofRows
private theorem box17503_9_gram824_run0_eq : (box17503_9_gram823_left.bind (run row17503Orientation.signs 6 0xa03151a8718387a1a381a251)) = box17503_9_gram824_run0 := by decide +kernel

private theorem box17503_9_gram824_run : box17503_9_gram823_left.bind (run row17503Orientation.signs 6 0xa03151a8718387a1a381a251) = box17503_9_gram824_run0 :=
  box17503_9_gram824_run0_eq

private def box17503_9_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram824_run0 0 0 8 10 (-116784291883526) false).map Grid.toRows)
private def box17503_9_gram824_left : Option (Grid 11) := box17503_9_gram824_leftRows.map Grid.ofRows
private theorem box17503_9_gram824_left_eq : splitChild? row17503Orientation.signs box17503_9_gram824_run0 0 0 8 10 (-116784291883526) false = box17503_9_gram824_left := by decide +kernel

private def box17503_9_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram824_run0 0 0 8 10 (-116784291883526) true).map Grid.toRows)
private def box17503_9_gram824_right : Option (Grid 11) := box17503_9_gram824_rightRows.map Grid.ofRows
private theorem box17503_9_gram824_right_eq : splitChild? row17503Orientation.signs box17503_9_gram824_run0 0 0 8 10 (-116784291883526) true = box17503_9_gram824_right := by decide +kernel

private def box17503_9_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram824_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8718387a175a1a381a081))).map Grid.toRows)
private def box17503_9_gram825_run0 : Option (Grid 11) := box17503_9_gram825_run0Rows.map Grid.ofRows
private theorem box17503_9_gram825_run0_eq : (box17503_9_gram824_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8718387a175a1a381a081)) = box17503_9_gram825_run0 := by decide +kernel

private def box17503_9_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram825_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941))).map Grid.toRows)
private def box17503_9_gram825_run8 : Option (Grid 11) := box17503_9_gram825_run8Rows.map Grid.ofRows
private theorem box17503_9_gram825_run8_eq : (box17503_9_gram825_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941)) = box17503_9_gram825_run8 := by decide +kernel

private theorem box17503_9_gram825_run : box17503_9_gram824_left.bind (run row17503Orientation.signs 16 0x321032a921a9927697a1a2517251a94121a091a851a8718387a175a1a381a081) = box17503_9_gram825_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a1a2517251a94121a091a851a8718387a175a1a381a081 box17503_9_gram825_run0_eq (box17503_9_gram825_run8_eq)

def box17503_9_gram825 : Tree 11 := .close 16 0x321032a921a9927697a1a2517251a94121a091a851a8718387a175a1a381a081
private theorem box17503_9_gram825_checked : box17503_9_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram824_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram825_run (by decide +kernel)

private def box17503_9_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram824_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a051a875a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram826_run0 : Option (Grid 11) := box17503_9_gram826_run0Rows.map Grid.ofRows
private theorem box17503_9_gram826_run0_eq : (box17503_9_gram824_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a051a875a1a381a081a25121a0)) = box17503_9_gram826_run0 := by decide +kernel

private def box17503_9_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram826_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251))).map Grid.toRows)
private def box17503_9_gram826_run8 : Option (Grid 11) := box17503_9_gram826_run8Rows.map Grid.ofRows
private theorem box17503_9_gram826_run8_eq : (box17503_9_gram826_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251)) = box17503_9_gram826_run8 := by decide +kernel

private theorem box17503_9_gram826_run : box17503_9_gram824_right.bind (run row17503Orientation.signs 16 0x321032a921a9927697a19381a2517251a94121a051a875a1a381a081a25121a0) = box17503_9_gram826_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a19381a2517251a94121a051a875a1a381a081a25121a0 box17503_9_gram826_run0_eq (box17503_9_gram826_run8_eq)

def box17503_9_gram826 : Tree 11 := .close 16 0x321032a921a9927697a19381a2517251a94121a051a875a1a381a081a25121a0
private theorem box17503_9_gram826_checked : box17503_9_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram826_run (by decide +kernel)

def box17503_9_gram824 : Tree 11 := .split 6 0xa03151a8718387a1a381a251 8 10 (-116784291883526) box17503_9_gram825 box17503_9_gram826
private theorem box17503_9_gram824_checked : box17503_9_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram823_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram824_run box17503_9_gram824_left_eq box17503_9_gram824_right_eq box17503_9_gram825_checked box17503_9_gram826_checked

private def box17503_9_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram823_right.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram827_run0 : Option (Grid 11) := box17503_9_gram827_run0Rows.map Grid.ofRows
private theorem box17503_9_gram827_run0_eq : (box17503_9_gram823_right.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941)) = box17503_9_gram827_run0 := by decide +kernel

private def box17503_9_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram827_run0.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a85198))).map Grid.toRows)
private def box17503_9_gram827_run8 : Option (Grid 11) := box17503_9_gram827_run8Rows.map Grid.ofRows
private theorem box17503_9_gram827_run8_eq : (box17503_9_gram827_run0.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a85198)) = box17503_9_gram827_run8 := by decide +kernel

private def box17503_9_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram827_run8.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a19781))).map Grid.toRows)
private def box17503_9_gram827_run16 : Option (Grid 11) := box17503_9_gram827_run16Rows.map Grid.ofRows
private theorem box17503_9_gram827_run16_eq : (box17503_9_gram827_run8.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a19781)) = box17503_9_gram827_run16 := by decide +kernel

private def box17503_9_gram827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram827_run16.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a9))).map Grid.toRows)
private def box17503_9_gram827_run24 : Option (Grid 11) := box17503_9_gram827_run24Rows.map Grid.ofRows
private theorem box17503_9_gram827_run24_eq : (box17503_9_gram827_run16.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480612061947183504360526571403164a9)) = box17503_9_gram827_run24 := by decide +kernel

private def box17503_9_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram827_run24.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480))).map Grid.toRows)
private def box17503_9_gram827_run32 : Option (Grid 11) := box17503_9_gram827_run32Rows.map Grid.ofRows
private theorem box17503_9_gram827_run32_eq : (box17503_9_gram827_run24.bind (run row17503Orientation.signs 8 0x986086408630631090766194605265716480)) = box17503_9_gram827_run32 := by decide +kernel

private def box17503_9_gram827_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram827_run32.bind (run row17503Orientation.signs 1 0x9860))).map Grid.toRows)
private def box17503_9_gram827_run40 : Option (Grid 11) := box17503_9_gram827_run40Rows.map Grid.ofRows
private theorem box17503_9_gram827_run40_eq : (box17503_9_gram827_run32.bind (run row17503Orientation.signs 1 0x9860)) = box17503_9_gram827_run40 := by decide +kernel

private theorem box17503_9_gram827_run : box17503_9_gram823_right.bind (run row17503Orientation.signs 41 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941) = box17503_9_gram827_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941 box17503_9_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a85198 box17503_9_gram827_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a19781 box17503_9_gram827_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x986086408630631090766194605265716480612061947183504360526571403164a9 box17503_9_gram827_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x986086408630631090766194605265716480 box17503_9_gram827_run32_eq (box17503_9_gram827_run40_eq)))))

def box17503_9_gram827 : Tree 11 := .close 41 0x986086408630631090766194605265716480612061947183504360526571403164a987a56194504397a175a154a170a1978143819081a94164a953a891a851a8519891a4718387a184a140a1a381a081a941
private theorem box17503_9_gram827_checked : box17503_9_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram823_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram827_run (by decide +kernel)

def box17503_9_gram823 : Tree 11 := .split 17 0x403195a85198954354a14381a941903153a891a851a884a1a3819381a08184318031 1 10 (116784291883524) box17503_9_gram824 box17503_9_gram827
private theorem box17503_9_gram823_checked : box17503_9_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram819_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram823_run box17503_9_gram823_left_eq box17503_9_gram823_right_eq box17503_9_gram824_checked box17503_9_gram827_checked

def box17503_9_gram819 : Tree 11 := .split 2 0x75a891a8 1 8 (161932018082701) box17503_9_gram820 box17503_9_gram823
private theorem box17503_9_gram819_checked : box17503_9_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram818_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram819_run box17503_9_gram819_left_eq box17503_9_gram819_right_eq box17503_9_gram820_checked box17503_9_gram823_checked

private def box17503_9_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram818_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_9_gram828_run0 : Option (Grid 11) := box17503_9_gram828_run0Rows.map Grid.ofRows
private theorem box17503_9_gram828_run0_eq : (box17503_9_gram818_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_9_gram828_run0 := by decide +kernel

private theorem box17503_9_gram828_run : box17503_9_gram818_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_9_gram828_run0 :=
  box17503_9_gram828_run0_eq

private def box17503_9_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram828_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram828_left : Option (Grid 11) := box17503_9_gram828_leftRows.map Grid.ofRows
private theorem box17503_9_gram828_left_eq : splitChild? row17503Orientation.signs box17503_9_gram828_run0 0 0 1 8 (161932018082701) false = box17503_9_gram828_left := by decide +kernel

private def box17503_9_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram828_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram828_right : Option (Grid 11) := box17503_9_gram828_rightRows.map Grid.ofRows
private theorem box17503_9_gram828_right_eq : splitChild? row17503Orientation.signs box17503_9_gram828_run0 0 0 1 8 (161932018082701) true = box17503_9_gram828_right := by decide +kernel

private def box17503_9_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram828_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram829_run0 : Option (Grid 11) := box17503_9_gram829_run0Rows.map Grid.ofRows
private theorem box17503_9_gram829_run0_eq : (box17503_9_gram828_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_9_gram829_run0 := by decide +kernel

private def box17503_9_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram829_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a2512150))).map Grid.toRows)
private def box17503_9_gram829_run8 : Option (Grid 11) := box17503_9_gram829_run8Rows.map Grid.ofRows
private theorem box17503_9_gram829_run8_eq : (box17503_9_gram829_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a2512150)) = box17503_9_gram829_run8 := by decide +kernel

private def box17503_9_gram829_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram829_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a282a021a0a28582a0))).map Grid.toRows)
private def box17503_9_gram829_run16 : Option (Grid 11) := box17503_9_gram829_run16Rows.map Grid.ofRows
private theorem box17503_9_gram829_run16_eq : (box17503_9_gram829_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a282a021a0a28582a0)) = box17503_9_gram829_run16 := by decide +kernel

private def box17503_9_gram829_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram829_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_9_gram829_run24 : Option (Grid 11) := box17503_9_gram829_run24Rows.map Grid.ofRows
private theorem box17503_9_gram829_run24_eq : (box17503_9_gram829_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_9_gram829_run24 := by decide +kernel

private theorem box17503_9_gram829_run : box17503_9_gram828_left.bind (run row17503Orientation.signs 27 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_9_gram829_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a251215053a851a850a8918484a1a381a0818031 box17503_9_gram829_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a2512150 box17503_9_gram829_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a941a28591a282a021a0a28582a0 box17503_9_gram829_run16_eq (box17503_9_gram829_run24_eq)))

def box17503_9_gram829 : Tree 11 := .close 27 0x809490a2905292a1a941a28591a282a021a0a28582a0a943954354a1938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_9_gram829_checked : box17503_9_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram828_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram829_run (by decide +kernel)

private def box17503_9_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram828_right.bind (run row17503Orientation.signs 8 0xa25121a09381a081a251a03191a851a8a3818031))).map Grid.toRows)
private def box17503_9_gram830_run0 : Option (Grid 11) := box17503_9_gram830_run0Rows.map Grid.ofRows
private theorem box17503_9_gram830_run0_eq : (box17503_9_gram828_right.bind (run row17503Orientation.signs 8 0xa25121a09381a081a251a03191a851a8a3818031)) = box17503_9_gram830_run0 := by decide +kernel

private def box17503_9_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram830_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_9_gram830_run8 : Option (Grid 11) := box17503_9_gram830_run8Rows.map Grid.ofRows
private theorem box17503_9_gram830_run8_eq : (box17503_9_gram830_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_9_gram830_run8 := by decide +kernel

private theorem box17503_9_gram830_run : box17503_9_gram828_right.bind (run row17503Orientation.signs 10 0xa25121a09381a081a251a03191a851a8a3818031) = box17503_9_gram830_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a09381a081a251a03191a851a8a3818031 box17503_9_gram830_run0_eq (box17503_9_gram830_run8_eq)

private def box17503_9_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram830_run8 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram830_left : Option (Grid 11) := box17503_9_gram830_leftRows.map Grid.ofRows
private theorem box17503_9_gram830_left_eq : splitChild? row17503Orientation.signs box17503_9_gram830_run8 0 0 1 10 (116784291883524) false = box17503_9_gram830_left := by decide +kernel

private def box17503_9_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram830_run8 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram830_right : Option (Grid 11) := box17503_9_gram830_rightRows.map Grid.ofRows
private theorem box17503_9_gram830_right_eq : splitChild? row17503Orientation.signs box17503_9_gram830_run8 0 0 1 10 (116784291883524) true = box17503_9_gram830_right := by decide +kernel

private def box17503_9_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram830_left.bind (run row17503Orientation.signs 8 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a897a175a184a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_9_gram831_run0 : Option (Grid 11) := box17503_9_gram831_run0Rows.map Grid.ofRows
private theorem box17503_9_gram831_run0_eq : (box17503_9_gram830_left.bind (run row17503Orientation.signs 8 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a897a175a184a1a381a081a251a94121a0)) = box17503_9_gram831_run0 := by decide +kernel

private def box17503_9_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram831_run0.bind (run row17503Orientation.signs 8 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a8))).map Grid.toRows)
private def box17503_9_gram831_run8 : Option (Grid 11) := box17503_9_gram831_run8Rows.map Grid.ofRows
private theorem box17503_9_gram831_run8_eq : (box17503_9_gram831_run0.bind (run row17503Orientation.signs 8 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a8)) = box17503_9_gram831_run8 := by decide +kernel

private def box17503_9_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram831_run8.bind (run row17503Orientation.signs 8 0x9352953292a121a0321032a921a99276a285a943))).map Grid.toRows)
private def box17503_9_gram831_run16 : Option (Grid 11) := box17503_9_gram831_run16Rows.map Grid.ofRows
private theorem box17503_9_gram831_run16_eq : (box17503_9_gram831_run8.bind (run row17503Orientation.signs 8 0x9352953292a121a0321032a921a99276a285a943)) = box17503_9_gram831_run16 := by decide +kernel

private def box17503_9_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram831_run16.bind (run row17503Orientation.signs 2 0x93529532))).map Grid.toRows)
private def box17503_9_gram831_run24 : Option (Grid 11) := box17503_9_gram831_run24Rows.map Grid.ofRows
private theorem box17503_9_gram831_run24_eq : (box17503_9_gram831_run16.bind (run row17503Orientation.signs 2 0x93529532)) = box17503_9_gram831_run24 := by decide +kernel

private theorem box17503_9_gram831_run : box17503_9_gram830_left.bind (run row17503Orientation.signs 26 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a897a175a184a1a381a081a251a94121a0) = box17503_9_gram831_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a897a175a184a1a381a081a251a94121a0 box17503_9_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a8 box17503_9_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9352953292a121a0321032a921a99276a285a943 box17503_9_gram831_run16_eq (box17503_9_gram831_run24_eq)))

def box17503_9_gram831 : Tree 11 := .close 26 0x9352953292a121a0321032a921a99276a285a943954354a14381725182a021a053a851a897a175a184a1a381a081a251a94121a0
private theorem box17503_9_gram831_checked : box17503_9_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram830_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram831_run (by decide +kernel)

private def box17503_9_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram830_right.bind (run row17503Orientation.signs 8 0x9381438191a851a891a487a387a175a184a1a381))).map Grid.toRows)
private def box17503_9_gram832_run0 : Option (Grid 11) := box17503_9_gram832_run0Rows.map Grid.ofRows
private theorem box17503_9_gram832_run0_eq : (box17503_9_gram830_right.bind (run row17503Orientation.signs 8 0x9381438191a851a891a487a387a175a184a1a381)) = box17503_9_gram832_run0 := by decide +kernel

private def box17503_9_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram832_run0.bind (run row17503Orientation.signs 2 0x93814381))).map Grid.toRows)
private def box17503_9_gram832_run8 : Option (Grid 11) := box17503_9_gram832_run8Rows.map Grid.ofRows
private theorem box17503_9_gram832_run8_eq : (box17503_9_gram832_run0.bind (run row17503Orientation.signs 2 0x93814381)) = box17503_9_gram832_run8 := by decide +kernel

private theorem box17503_9_gram832_run : box17503_9_gram830_right.bind (run row17503Orientation.signs 10 0x9381438191a851a891a487a387a175a184a1a381) = box17503_9_gram832_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9381438191a851a891a487a387a175a184a1a381 box17503_9_gram832_run0_eq (box17503_9_gram832_run8_eq)

private def box17503_9_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram832_run8 0 0 8 10 (-104210123774790) false).map Grid.toRows)
private def box17503_9_gram832_left : Option (Grid 11) := box17503_9_gram832_leftRows.map Grid.ofRows
private theorem box17503_9_gram832_left_eq : splitChild? row17503Orientation.signs box17503_9_gram832_run8 0 0 8 10 (-104210123774790) false = box17503_9_gram832_left := by decide +kernel

private def box17503_9_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram832_run8 0 0 8 10 (-104210123774790) true).map Grid.toRows)
private def box17503_9_gram832_right : Option (Grid 11) := box17503_9_gram832_rightRows.map Grid.ofRows
private theorem box17503_9_gram832_right_eq : splitChild? row17503Orientation.signs box17503_9_gram832_run8 0 0 8 10 (-104210123774790) true = box17503_9_gram832_right := by decide +kernel

private def box17503_9_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram832_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a251))).map Grid.toRows)
private def box17503_9_gram833_run0 : Option (Grid 11) := box17503_9_gram833_run0Rows.map Grid.ofRows
private theorem box17503_9_gram833_run0_eq : (box17503_9_gram832_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a251)) = box17503_9_gram833_run0 := by decide +kernel

private def box17503_9_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram833_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941))).map Grid.toRows)
private def box17503_9_gram833_run8 : Option (Grid 11) := box17503_9_gram833_run8Rows.map Grid.ofRows
private theorem box17503_9_gram833_run8_eq : (box17503_9_gram833_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941)) = box17503_9_gram833_run8 := by decide +kernel

private def box17503_9_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram833_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram833_run16 : Option (Grid 11) := box17503_9_gram833_run16Rows.map Grid.ofRows
private theorem box17503_9_gram833_run16_eq : (box17503_9_gram833_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram833_run16 := by decide +kernel

private theorem box17503_9_gram833_run : box17503_9_gram832_left.bind (run row17503Orientation.signs 17 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a251) = box17503_9_gram833_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a251 box17503_9_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927697a19381a2517251a941 box17503_9_gram833_run8_eq (box17503_9_gram833_run16_eq))

def box17503_9_gram833 : Tree 11 := .close 17 0x321032a921a9927697a19381a2517251a94121a091a851a8718387a1a381a081a251
private theorem box17503_9_gram833_checked : box17503_9_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram832_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram833_run (by decide +kernel)

private def box17503_9_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram832_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram834_run0 : Option (Grid 11) := box17503_9_gram834_run0Rows.map Grid.ofRows
private theorem box17503_9_gram834_run0_eq : (box17503_9_gram832_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0)) = box17503_9_gram834_run0 := by decide +kernel

private def box17503_9_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram834_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8))).map Grid.toRows)
private def box17503_9_gram834_run8 : Option (Grid 11) := box17503_9_gram834_run8Rows.map Grid.ofRows
private theorem box17503_9_gram834_run8_eq : (box17503_9_gram834_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a893a851a8)) = box17503_9_gram834_run8 := by decide +kernel

private def box17503_9_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram834_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a89276))).map Grid.toRows)
private def box17503_9_gram834_run16 : Option (Grid 11) := box17503_9_gram834_run16Rows.map Grid.ofRows
private theorem box17503_9_gram834_run16_eq : (box17503_9_gram834_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a89276)) = box17503_9_gram834_run16 := by decide +kernel

private theorem box17503_9_gram834_run : box17503_9_gram832_right.bind (run row17503Orientation.signs 21 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0) = box17503_9_gram834_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0 box17503_9_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a89276a9434381a251725121a097a893a851a8 box17503_9_gram834_run8_eq (box17503_9_gram834_run16_eq))

def box17503_9_gram834 : Tree 11 := .close 21 0x321032a921a993a89276a9434381a251725121a097a893a851a8918487a3a94384a1a381a081a25121a0
private theorem box17503_9_gram834_checked : box17503_9_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram832_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram834_run (by decide +kernel)

def box17503_9_gram832 : Tree 11 := .split 10 0x9381438191a851a891a487a387a175a184a1a381 8 10 (-104210123774790) box17503_9_gram833 box17503_9_gram834
private theorem box17503_9_gram832_checked : box17503_9_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram832_run box17503_9_gram832_left_eq box17503_9_gram832_right_eq box17503_9_gram833_checked box17503_9_gram834_checked

def box17503_9_gram830 : Tree 11 := .split 10 0xa25121a09381a081a251a03191a851a8a3818031 1 10 (116784291883524) box17503_9_gram831 box17503_9_gram832
private theorem box17503_9_gram830_checked : box17503_9_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram828_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram830_run box17503_9_gram830_left_eq box17503_9_gram830_right_eq box17503_9_gram831_checked box17503_9_gram832_checked

def box17503_9_gram828 : Tree 11 := .split 2 0xa94191a8 1 8 (161932018082701) box17503_9_gram829 box17503_9_gram830
private theorem box17503_9_gram828_checked : box17503_9_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram818_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram828_run box17503_9_gram828_left_eq box17503_9_gram828_right_eq box17503_9_gram829_checked box17503_9_gram830_checked

def box17503_9_gram818 : Tree 11 := .split 2 0x91a451a4 8 10 (-110497207829158) box17503_9_gram819 box17503_9_gram828
private theorem box17503_9_gram818_checked : box17503_9_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram808_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram818_run box17503_9_gram818_left_eq box17503_9_gram818_right_eq box17503_9_gram819_checked box17503_9_gram828_checked

def box17503_9_gram808 : Tree 11 := .split 0 0x0 1 10 (110497207829156) box17503_9_gram809 box17503_9_gram818
theorem box17503_9_gram808_checked : box17503_9_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram807_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram808_run box17503_9_gram808_left_eq box17503_9_gram808_right_eq box17503_9_gram809_checked box17503_9_gram818_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
