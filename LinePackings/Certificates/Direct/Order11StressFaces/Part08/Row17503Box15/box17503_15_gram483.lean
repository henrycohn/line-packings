module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram483_run : box17503_15_gram482_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram482_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram482_left

private def box17503_15_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram482_left 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram483_left : Option (Grid 11) := box17503_15_gram483_leftRows.map Grid.ofRows
private theorem box17503_15_gram483_left_eq : splitChild? row17503Orientation.signs box17503_15_gram482_left 0 0 1 10 (90587810997658) false = box17503_15_gram483_left := by decide +kernel

private def box17503_15_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram482_left 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram483_right : Option (Grid 11) := box17503_15_gram483_rightRows.map Grid.ofRows
private theorem box17503_15_gram483_right_eq : splitChild? row17503Orientation.signs box17503_15_gram482_left 0 0 1 10 (90587810997658) true = box17503_15_gram483_right := by decide +kernel

private theorem box17503_15_gram484_run : box17503_15_gram483_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram483_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram483_left

private def box17503_15_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram483_left 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram484_left : Option (Grid 11) := box17503_15_gram484_leftRows.map Grid.ofRows
private theorem box17503_15_gram484_left_eq : splitChild? row17503Orientation.signs box17503_15_gram483_left 0 0 8 10 (-115145091884018) false = box17503_15_gram484_left := by decide +kernel

private def box17503_15_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram483_left 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram484_right : Option (Grid 11) := box17503_15_gram484_rightRows.map Grid.ofRows
private theorem box17503_15_gram484_right_eq : splitChild? row17503Orientation.signs box17503_15_gram483_left 0 0 8 10 (-115145091884018) true = box17503_15_gram484_right := by decide +kernel

private def box17503_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram484_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_15_gram485_run0 : Option (Grid 11) := box17503_15_gram485_run0Rows.map Grid.ofRows
private theorem box17503_15_gram485_run0_eq : (box17503_15_gram484_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_15_gram485_run0 := by decide +kernel

private theorem box17503_15_gram485_run : box17503_15_gram484_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_15_gram485_run0 :=
  box17503_15_gram485_run0_eq

private def box17503_15_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram485_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram485_left : Option (Grid 11) := box17503_15_gram485_leftRows.map Grid.ofRows
private theorem box17503_15_gram485_left_eq : splitChild? row17503Orientation.signs box17503_15_gram485_run0 0 0 1 8 (165292165390749) false = box17503_15_gram485_left := by decide +kernel

private def box17503_15_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram485_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram485_right : Option (Grid 11) := box17503_15_gram485_rightRows.map Grid.ofRows
private theorem box17503_15_gram485_right_eq : splitChild? row17503Orientation.signs box17503_15_gram485_run0 0 0 1 8 (165292165390749) true = box17503_15_gram485_right := by decide +kernel

private def box17503_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram485_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031512050a8918484a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram486_run0 : Option (Grid 11) := box17503_15_gram486_run0Rows.map Grid.ofRows
private theorem box17503_15_gram486_run0_eq : (box17503_15_gram485_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031512050a8918484a140a19381a0818031)) = box17503_15_gram486_run0 := by decide +kernel

private def box17503_15_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram486_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031))).map Grid.toRows)
private def box17503_15_gram486_run8 : Option (Grid 11) := box17503_15_gram486_run8Rows.map Grid.ofRows
private theorem box17503_15_gram486_run8_eq : (box17503_15_gram486_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031)) = box17503_15_gram486_run8 := by decide +kernel

private def box17503_15_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram486_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a1))).map Grid.toRows)
private def box17503_15_gram486_run16 : Option (Grid 11) := box17503_15_gram486_run16Rows.map Grid.ofRows
private theorem box17503_15_gram486_run16_eq : (box17503_15_gram486_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a1)) = box17503_15_gram486_run16 := by decide +kernel

private def box17503_15_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram486_run16.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_15_gram486_run24 : Option (Grid 11) := box17503_15_gram486_run24Rows.map Grid.ofRows
private theorem box17503_15_gram486_run24_eq : (box17503_15_gram486_run16.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_15_gram486_run24 := by decide +kernel

private theorem box17503_15_gram486_run : box17503_15_gram485_left.bind (run row17503Orientation.signs 27 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031512050a8918484a140a19381a0818031) = box17503_15_gram486_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031512050a8918484a140a19381a0818031 box17503_15_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031 box17503_15_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a99276a285725182a021a097a1 box17503_15_gram486_run16_eq (box17503_15_gram486_run24_eq)))

def box17503_15_gram486 : Tree 11 := .close 27 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9819031512050a8918484a140a19381a0818031
private theorem box17503_15_gram486_checked : box17503_15_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram485_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram486_run (by decide +kernel)

private def box17503_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram485_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a9419041512091a850a887a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram487_run0 : Option (Grid 11) := box17503_15_gram487_run0Rows.map Grid.ofRows
private theorem box17503_15_gram487_run0_eq : (box17503_15_gram485_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a9419041512091a850a887a384a140a1a381a0818031)) = box17503_15_gram487_run0 := by decide +kernel

private def box17503_15_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram487_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a94190415120))).map Grid.toRows)
private def box17503_15_gram487_run8 : Option (Grid 11) := box17503_15_gram487_run8Rows.map Grid.ofRows
private theorem box17503_15_gram487_run8_eq : (box17503_15_gram487_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a94190415120)) = box17503_15_gram487_run8 := by decide +kernel

private def box17503_15_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram487_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25142a021a075a1))).map Grid.toRows)
private def box17503_15_gram487_run16 : Option (Grid 11) := box17503_15_gram487_run16Rows.map Grid.ofRows
private theorem box17503_15_gram487_run16_eq : (box17503_15_gram487_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25142a021a075a1)) = box17503_15_gram487_run16 := by decide +kernel

private theorem box17503_15_gram487_run : box17503_15_gram485_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a9419041512091a850a887a384a140a1a381a0818031) = box17503_15_gram487_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a9419041512091a850a887a384a140a1a381a0818031 box17503_15_gram487_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a94190415120 box17503_15_gram487_run8_eq (box17503_15_gram487_run16_eq))

private def box17503_15_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram487_run16 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram487_left : Option (Grid 11) := box17503_15_gram487_leftRows.map Grid.ofRows
private theorem box17503_15_gram487_left_eq : splitChild? row17503Orientation.signs box17503_15_gram487_run16 0 0 1 10 (84448490776068) false = box17503_15_gram487_left := by decide +kernel

private def box17503_15_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram487_run16 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram487_right : Option (Grid 11) := box17503_15_gram487_rightRows.map Grid.ofRows
private theorem box17503_15_gram487_right_eq : splitChild? row17503Orientation.signs box17503_15_gram487_run16 0 0 1 10 (84448490776068) true = box17503_15_gram487_right := by decide +kernel

private def box17503_15_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram487_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0a980a92051a8729692769184908497a175a184a192a172a140a1a08121a0))).map Grid.toRows)
private def box17503_15_gram488_run0 : Option (Grid 11) := box17503_15_gram488_run0Rows.map Grid.ofRows
private theorem box17503_15_gram488_run0_eq : (box17503_15_gram487_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0a980a92051a8729692769184908497a175a184a192a172a140a1a08121a0)) = box17503_15_gram488_run0 := by decide +kernel

private def box17503_15_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram488_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0a980a92051a87296927691849084))).map Grid.toRows)
private def box17503_15_gram488_run8 : Option (Grid 11) := box17503_15_gram488_run8Rows.map Grid.ofRows
private theorem box17503_15_gram488_run8_eq : (box17503_15_gram488_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a0a980a92051a87296927691849084)) = box17503_15_gram488_run8 := by decide +kernel

private def box17503_15_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram488_run8.bind (run row17503Orientation.signs 6 0x976297a192a1a2517251a921))).map Grid.toRows)
private def box17503_15_gram488_run16 : Option (Grid 11) := box17503_15_gram488_run16Rows.map Grid.ofRows
private theorem box17503_15_gram488_run16_eq : (box17503_15_gram488_run8.bind (run row17503Orientation.signs 6 0x976297a192a1a2517251a921)) = box17503_15_gram488_run16 := by decide +kernel

private theorem box17503_15_gram488_run : box17503_15_gram487_left.bind (run row17503Orientation.signs 22 0x976297a192a1a2517251a92121a0a980a92051a8729692769184908497a175a184a192a172a140a1a08121a0) = box17503_15_gram488_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x976297a192a1a2517251a92121a0a980a92051a8729692769184908497a175a184a192a172a140a1a08121a0 box17503_15_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a1a2517251a92121a0a980a92051a87296927691849084 box17503_15_gram488_run8_eq (box17503_15_gram488_run16_eq))

def box17503_15_gram488 : Tree 11 := .close 22 0x976297a192a1a2517251a92121a0a980a92051a8729692769184908497a175a184a192a172a140a1a08121a0
private theorem box17503_15_gram488_checked : box17503_15_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram487_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram488_run (by decide +kernel)

private def box17503_15_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram487_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a1725121a0a98051a89184908487a184a1a081))).map Grid.toRows)
private def box17503_15_gram489_run0 : Option (Grid 11) := box17503_15_gram489_run0Rows.map Grid.ofRows
private theorem box17503_15_gram489_run0_eq : (box17503_15_gram487_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a1725121a0a98051a89184908487a184a1a081)) = box17503_15_gram489_run0 := by decide +kernel

private def box17503_15_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram489_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a17251))).map Grid.toRows)
private def box17503_15_gram489_run8 : Option (Grid 11) := box17503_15_gram489_run8Rows.map Grid.ofRows
private theorem box17503_15_gram489_run8_eq : (box17503_15_gram489_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a17251)) = box17503_15_gram489_run8 := by decide +kernel

private theorem box17503_15_gram489_run : box17503_15_gram487_right.bind (run row17503Orientation.signs 16 0x429882a77296927697a192a142a1725121a0a98051a89184908487a184a1a081) = box17503_15_gram489_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x429882a77296927697a192a142a1725121a0a98051a89184908487a184a1a081 box17503_15_gram489_run0_eq (box17503_15_gram489_run8_eq)

def box17503_15_gram489 : Tree 11 := .close 16 0x429882a77296927697a192a142a1725121a0a98051a89184908487a184a1a081
private theorem box17503_15_gram489_checked : box17503_15_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram487_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram489_run (by decide +kernel)

def box17503_15_gram487 : Tree 11 := .split 24 0xa28582a0a28582a0a25142a021a075a1a251a98051a8908490a1a9419041512091a850a887a384a140a1a381a0818031 1 10 (84448490776068) box17503_15_gram488 box17503_15_gram489
private theorem box17503_15_gram487_checked : box17503_15_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram485_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram487_run box17503_15_gram487_left_eq box17503_15_gram487_right_eq box17503_15_gram488_checked box17503_15_gram489_checked

def box17503_15_gram485 : Tree 11 := .split 2 0xa031a381 1 8 (165292165390749) box17503_15_gram486 box17503_15_gram487
private theorem box17503_15_gram485_checked : box17503_15_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram484_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram485_run box17503_15_gram485_left_eq box17503_15_gram485_right_eq box17503_15_gram486_checked box17503_15_gram487_checked

private def box17503_15_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram484_right.bind (run row17503Orientation.signs 7 0x75a1a25151a85183a03153a8a381))).map Grid.toRows)
private def box17503_15_gram490_run0 : Option (Grid 11) := box17503_15_gram490_run0Rows.map Grid.ofRows
private theorem box17503_15_gram490_run0_eq : (box17503_15_gram484_right.bind (run row17503Orientation.signs 7 0x75a1a25151a85183a03153a8a381)) = box17503_15_gram490_run0 := by decide +kernel

private theorem box17503_15_gram490_run : box17503_15_gram484_right.bind (run row17503Orientation.signs 7 0x75a1a25151a85183a03153a8a381) = box17503_15_gram490_run0 :=
  box17503_15_gram490_run0_eq

private def box17503_15_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram490_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram490_left : Option (Grid 11) := box17503_15_gram490_leftRows.map Grid.ofRows
private theorem box17503_15_gram490_left_eq : splitChild? row17503Orientation.signs box17503_15_gram490_run0 0 0 1 8 (165292165390749) false = box17503_15_gram490_left := by decide +kernel

private def box17503_15_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram490_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram490_right : Option (Grid 11) := box17503_15_gram490_rightRows.map Grid.ofRows
private theorem box17503_15_gram490_right_eq : splitChild? row17503Orientation.signs box17503_15_gram490_run0 0 0 1 8 (165292165390749) true = box17503_15_gram490_right := by decide +kernel

private def box17503_15_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram490_left.bind (run row17503Orientation.signs 8 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a251725182a0215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram491_run0 : Option (Grid 11) := box17503_15_gram491_run0Rows.map Grid.ofRows
private theorem box17503_15_gram491_run0_eq : (box17503_15_gram490_left.bind (run row17503Orientation.signs 8 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a251725182a0215051a850a8918484a1a0818031)) = box17503_15_gram491_run0 := by decide +kernel

private def box17503_15_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram491_run0.bind (run row17503Orientation.signs 8 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a2517251))).map Grid.toRows)
private def box17503_15_gram491_run8 : Option (Grid 11) := box17503_15_gram491_run8Rows.map Grid.ofRows
private theorem box17503_15_gram491_run8_eq : (box17503_15_gram491_run0.bind (run row17503Orientation.signs 8 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a2517251)) = box17503_15_gram491_run8 := by decide +kernel

private def box17503_15_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram491_run8.bind (run row17503Orientation.signs 8 0x934242a1a291a251425121a05120321021a942989276))).map Grid.toRows)
private def box17503_15_gram491_run16 : Option (Grid 11) := box17503_15_gram491_run16Rows.map Grid.ofRows
private theorem box17503_15_gram491_run16_eq : (box17503_15_gram491_run8.bind (run row17503Orientation.signs 8 0x934242a1a291a251425121a05120321021a942989276)) = box17503_15_gram491_run16 := by decide +kernel

private def box17503_15_gram491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram491_run16.bind (run row17503Orientation.signs 3 0x934242a1a291))).map Grid.toRows)
private def box17503_15_gram491_run24 : Option (Grid 11) := box17503_15_gram491_run24Rows.map Grid.ofRows
private theorem box17503_15_gram491_run24_eq : (box17503_15_gram491_run16.bind (run row17503Orientation.signs 3 0x934242a1a291)) = box17503_15_gram491_run24 := by decide +kernel

private theorem box17503_15_gram491_run : box17503_15_gram490_left.bind (run row17503Orientation.signs 27 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a251725182a0215051a850a8918484a1a0818031) = box17503_15_gram491_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a251725182a0215051a850a8918484a1a0818031 box17503_15_gram491_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a2517251 box17503_15_gram491_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a1a291a251425121a05120321021a942989276 box17503_15_gram491_run16_eq (box17503_15_gram491_run24_eq)))

def box17503_15_gram491 : Tree 11 := .close 27 0x934242a1a291a251425121a05120321021a942989276a28597a192a1a98193814381a251725182a0215051a850a8918484a1a0818031
private theorem box17503_15_gram491_checked : box17503_15_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram490_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram491_run (by decide +kernel)

private def box17503_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram490_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a850a89384918484a140a14381a0818031))).map Grid.toRows)
private def box17503_15_gram492_run0 : Option (Grid 11) := box17503_15_gram492_run0Rows.map Grid.ofRows
private theorem box17503_15_gram492_run0_eq : (box17503_15_gram490_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a850a89384918484a140a14381a0818031)) = box17503_15_gram492_run0 := by decide +kernel

private def box17503_15_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram492_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a8))).map Grid.toRows)
private def box17503_15_gram492_run8 : Option (Grid 11) := box17503_15_gram492_run8Rows.map Grid.ofRows
private theorem box17503_15_gram492_run8_eq : (box17503_15_gram492_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a8)) = box17503_15_gram492_run8 := by decide +kernel

private def box17503_15_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram492_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084))).map Grid.toRows)
private def box17503_15_gram492_run16 : Option (Grid 11) := box17503_15_gram492_run16Rows.map Grid.ofRows
private theorem box17503_15_gram492_run16_eq : (box17503_15_gram492_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084)) = box17503_15_gram492_run16 := by decide +kernel

private def box17503_15_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram492_run16.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a99276))).map Grid.toRows)
private def box17503_15_gram492_run24 : Option (Grid 11) := box17503_15_gram492_run24Rows.map Grid.ofRows
private theorem box17503_15_gram492_run24_eq : (box17503_15_gram492_run16.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a99276)) = box17503_15_gram492_run24 := by decide +kernel

private theorem box17503_15_gram492_run : box17503_15_gram490_right.bind (run row17503Orientation.signs 31 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a850a89384918484a140a14381a0818031) = box17503_15_gram492_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a850a89384918484a140a14381a0818031 box17503_15_gram492_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a8 box17503_15_gram492_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084 box17503_15_gram492_run16_eq (box17503_15_gram492_run24_eq)))

def box17503_15_gram492 : Tree 11 := .close 31 0x92a1a251a92121a0512021a99276a28597a1725182a021a0a980a2859084904375a190a1a9814381903182a051a850a89384918484a140a14381a0818031
private theorem box17503_15_gram492_checked : box17503_15_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram490_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram492_run (by decide +kernel)

def box17503_15_gram490 : Tree 11 := .split 7 0x75a1a25151a85183a03153a8a381 1 8 (165292165390749) box17503_15_gram491 box17503_15_gram492
private theorem box17503_15_gram490_checked : box17503_15_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram484_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram490_run box17503_15_gram490_left_eq box17503_15_gram490_right_eq box17503_15_gram491_checked box17503_15_gram492_checked

def box17503_15_gram484 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram485 box17503_15_gram490
private theorem box17503_15_gram484_checked : box17503_15_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram483_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram484_run box17503_15_gram484_left_eq box17503_15_gram484_right_eq box17503_15_gram485_checked box17503_15_gram490_checked

private def box17503_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram483_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram493_run0 : Option (Grid 11) := box17503_15_gram493_run0Rows.map Grid.ofRows
private theorem box17503_15_gram493_run0_eq : (box17503_15_gram483_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram493_run0 := by decide +kernel

private theorem box17503_15_gram493_run : box17503_15_gram483_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram493_run0 :=
  box17503_15_gram493_run0_eq

private def box17503_15_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram493_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram493_left : Option (Grid 11) := box17503_15_gram493_leftRows.map Grid.ofRows
private theorem box17503_15_gram493_left_eq : splitChild? row17503Orientation.signs box17503_15_gram493_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram493_left := by decide +kernel

private def box17503_15_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram493_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram493_right : Option (Grid 11) := box17503_15_gram493_rightRows.map Grid.ofRows
private theorem box17503_15_gram493_right_eq : splitChild? row17503Orientation.signs box17503_15_gram493_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram493_right := by decide +kernel

private def box17503_15_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram493_left.bind (run row17503Orientation.signs 3 0xa03191a8a381))).map Grid.toRows)
private def box17503_15_gram494_run0 : Option (Grid 11) := box17503_15_gram494_run0Rows.map Grid.ofRows
private theorem box17503_15_gram494_run0_eq : (box17503_15_gram493_left.bind (run row17503Orientation.signs 3 0xa03191a8a381)) = box17503_15_gram494_run0 := by decide +kernel

private theorem box17503_15_gram494_run : box17503_15_gram493_left.bind (run row17503Orientation.signs 3 0xa03191a8a381) = box17503_15_gram494_run0 :=
  box17503_15_gram494_run0_eq

private def box17503_15_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram494_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram494_left : Option (Grid 11) := box17503_15_gram494_leftRows.map Grid.ofRows
private theorem box17503_15_gram494_left_eq : splitChild? row17503Orientation.signs box17503_15_gram494_run0 0 0 1 8 (165292165390749) false = box17503_15_gram494_left := by decide +kernel

private def box17503_15_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram494_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram494_right : Option (Grid 11) := box17503_15_gram494_rightRows.map Grid.ofRows
private theorem box17503_15_gram494_right_eq : splitChild? row17503Orientation.signs box17503_15_gram494_run0 0 0 1 8 (165292165390749) true = box17503_15_gram494_right := by decide +kernel

private def box17503_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram494_left.bind (run row17503Orientation.signs 8 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a850a89184908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram495_run0 : Option (Grid 11) := box17503_15_gram495_run0Rows.map Grid.ofRows
private theorem box17503_15_gram495_run0_eq : (box17503_15_gram494_left.bind (run row17503Orientation.signs 8 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a850a89184908384a1a3819381a0818031)) = box17503_15_gram495_run0 := by decide +kernel

private def box17503_15_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram495_run0.bind (run row17503Orientation.signs 8 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a8))).map Grid.toRows)
private def box17503_15_gram495_run8 : Option (Grid 11) := box17503_15_gram495_run8Rows.map Grid.ofRows
private theorem box17503_15_gram495_run8_eq : (box17503_15_gram495_run0.bind (run row17503Orientation.signs 8 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a8)) = box17503_15_gram495_run8 := by decide +kernel

private def box17503_15_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram495_run8.bind (run row17503Orientation.signs 8 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a1))).map Grid.toRows)
private def box17503_15_gram495_run16 : Option (Grid 11) := box17503_15_gram495_run16Rows.map Grid.ofRows
private theorem box17503_15_gram495_run16_eq : (box17503_15_gram495_run8.bind (run row17503Orientation.signs 8 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a1)) = box17503_15_gram495_run16 := by decide +kernel

private def box17503_15_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram495_run16.bind (run row17503Orientation.signs 7 0x954391a2927692a172a121a0a285))).map Grid.toRows)
private def box17503_15_gram495_run24 : Option (Grid 11) := box17503_15_gram495_run24Rows.map Grid.ofRows
private theorem box17503_15_gram495_run24_eq : (box17503_15_gram495_run16.bind (run row17503Orientation.signs 7 0x954391a2927692a172a121a0a285)) = box17503_15_gram495_run24 := by decide +kernel

private theorem box17503_15_gram495_run : box17503_15_gram494_left.bind (run row17503Orientation.signs 31 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a850a89184908384a1a3819381a0818031) = box17503_15_gram495_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a850a89184908384a1a3819381a0818031 box17503_15_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a8 box17503_15_gram495_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a1 box17503_15_gram495_run16_eq (box17503_15_gram495_run24_eq)))

private def box17503_15_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram495_run24 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram495_left : Option (Grid 11) := box17503_15_gram495_leftRows.map Grid.ofRows
private theorem box17503_15_gram495_left_eq : splitChild? row17503Orientation.signs box17503_15_gram495_run24 0 0 1 10 (96727131219248) false = box17503_15_gram495_left := by decide +kernel

private def box17503_15_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram495_run24 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram495_right : Option (Grid 11) := box17503_15_gram495_rightRows.map Grid.ofRows
private theorem box17503_15_gram495_right_eq : splitChild? row17503Orientation.signs box17503_15_gram495_run24 0 0 1 10 (96727131219248) true = box17503_15_gram495_right := by decide +kernel

private def box17503_15_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram495_left.bind (run row17503Orientation.signs 8 0xa92121a0a2909180a940409892769184908490a2905297a184a192a172a140a1a081a94121a0))).map Grid.toRows)
private def box17503_15_gram496_run0 : Option (Grid 11) := box17503_15_gram496_run0Rows.map Grid.ofRows
private theorem box17503_15_gram496_run0_eq : (box17503_15_gram495_left.bind (run row17503Orientation.signs 8 0xa92121a0a2909180a940409892769184908490a2905297a184a192a172a140a1a081a94121a0)) = box17503_15_gram496_run0 := by decide +kernel

private def box17503_15_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram496_run0.bind (run row17503Orientation.signs 8 0xa92121a0a2909180a940409892769184908490a29052))).map Grid.toRows)
private def box17503_15_gram496_run8 : Option (Grid 11) := box17503_15_gram496_run8Rows.map Grid.ofRows
private theorem box17503_15_gram496_run8_eq : (box17503_15_gram496_run0.bind (run row17503Orientation.signs 8 0xa92121a0a2909180a940409892769184908490a29052)) = box17503_15_gram496_run8 := by decide +kernel

private def box17503_15_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram496_run8.bind (run row17503Orientation.signs 3 0xa92121a0a290))).map Grid.toRows)
private def box17503_15_gram496_run16 : Option (Grid 11) := box17503_15_gram496_run16Rows.map Grid.ofRows
private theorem box17503_15_gram496_run16_eq : (box17503_15_gram496_run8.bind (run row17503Orientation.signs 3 0xa92121a0a290)) = box17503_15_gram496_run16 := by decide +kernel

private theorem box17503_15_gram496_run : box17503_15_gram495_left.bind (run row17503Orientation.signs 19 0xa92121a0a2909180a940409892769184908490a2905297a184a192a172a140a1a081a94121a0) = box17503_15_gram496_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa92121a0a2909180a940409892769184908490a2905297a184a192a172a140a1a081a94121a0 box17503_15_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa92121a0a2909180a940409892769184908490a29052 box17503_15_gram496_run8_eq (box17503_15_gram496_run16_eq))

def box17503_15_gram496 : Tree 11 := .close 19 0xa92121a0a2909180a940409892769184908490a2905297a184a192a172a140a1a081a94121a0
private theorem box17503_15_gram496_checked : box17503_15_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram495_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram496_run (by decide +kernel)

private def box17503_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram495_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a94121a07296918491a284a1a081a941))).map Grid.toRows)
private def box17503_15_gram497_run0 : Option (Grid 11) := box17503_15_gram497_run0Rows.map Grid.ofRows
private theorem box17503_15_gram497_run0_eq : (box17503_15_gram495_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a94121a07296918491a284a1a081a941)) = box17503_15_gram497_run0 := by decide +kernel

private def box17503_15_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram497_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_15_gram497_run8 : Option (Grid 11) := box17503_15_gram497_run8Rows.map Grid.ofRows
private theorem box17503_15_gram497_run8_eq : (box17503_15_gram497_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_15_gram497_run8 := by decide +kernel

private theorem box17503_15_gram497_run : box17503_15_gram495_right.bind (run row17503Orientation.signs 12 0x927697a192a172a1a94121a07296918491a284a1a081a941) = box17503_15_gram497_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a94121a07296918491a284a1a081a941 box17503_15_gram497_run0_eq (box17503_15_gram497_run8_eq)

def box17503_15_gram497 : Tree 11 := .close 12 0x927697a192a172a1a94121a07296918491a284a1a081a941
private theorem box17503_15_gram497_checked : box17503_15_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram495_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram497_run (by decide +kernel)

def box17503_15_gram495 : Tree 11 := .split 31 0x954391a2927692a172a121a0a28582a0a28582a0a251a98051a8908454a190a1938143814081a941512053a851a850a89184908384a1a3819381a0818031 1 10 (96727131219248) box17503_15_gram496 box17503_15_gram497
private theorem box17503_15_gram495_checked : box17503_15_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram494_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram495_run box17503_15_gram495_left_eq box17503_15_gram495_right_eq box17503_15_gram496_checked box17503_15_gram497_checked

private def box17503_15_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram494_right.bind (run row17503Orientation.signs 8 0x90a1a081a9419041a031403191a8a38143818031))).map Grid.toRows)
private def box17503_15_gram498_run0 : Option (Grid 11) := box17503_15_gram498_run0Rows.map Grid.ofRows
private theorem box17503_15_gram498_run0_eq : (box17503_15_gram494_right.bind (run row17503Orientation.signs 8 0x90a1a081a9419041a031403191a8a38143818031)) = box17503_15_gram498_run0 := by decide +kernel

private def box17503_15_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram498_run0.bind (run row17503Orientation.signs 2 0x90a1a081))).map Grid.toRows)
private def box17503_15_gram498_run8 : Option (Grid 11) := box17503_15_gram498_run8Rows.map Grid.ofRows
private theorem box17503_15_gram498_run8_eq : (box17503_15_gram498_run0.bind (run row17503Orientation.signs 2 0x90a1a081)) = box17503_15_gram498_run8 := by decide +kernel

private theorem box17503_15_gram498_run : box17503_15_gram494_right.bind (run row17503Orientation.signs 10 0x90a1a081a9419041a031403191a8a38143818031) = box17503_15_gram498_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a081a9419041a031403191a8a38143818031 box17503_15_gram498_run0_eq (box17503_15_gram498_run8_eq)

private def box17503_15_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram498_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram498_left : Option (Grid 11) := box17503_15_gram498_leftRows.map Grid.ofRows
private theorem box17503_15_gram498_left_eq : splitChild? row17503Orientation.signs box17503_15_gram498_run8 0 0 1 10 (96727131219248) false = box17503_15_gram498_left := by decide +kernel

private def box17503_15_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram498_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram498_right : Option (Grid 11) := box17503_15_gram498_rightRows.map Grid.ofRows
private theorem box17503_15_gram498_right_eq : splitChild? row17503Orientation.signs box17503_15_gram498_run8 0 0 1 10 (96727131219248) true = box17503_15_gram498_right := by decide +kernel

private def box17503_15_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram498_left.bind (run row17503Orientation.signs 8 0x21a0a25121a075a1a25151a8512050a887a3a381a081))).map Grid.toRows)
private def box17503_15_gram499_run0 : Option (Grid 11) := box17503_15_gram499_run0Rows.map Grid.ofRows
private theorem box17503_15_gram499_run0_eq : (box17503_15_gram498_left.bind (run row17503Orientation.signs 8 0x21a0a25121a075a1a25151a8512050a887a3a381a081)) = box17503_15_gram499_run0 := by decide +kernel

private def box17503_15_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram499_run0.bind (run row17503Orientation.signs 3 0x21a0a25121a0))).map Grid.toRows)
private def box17503_15_gram499_run8 : Option (Grid 11) := box17503_15_gram499_run8Rows.map Grid.ofRows
private theorem box17503_15_gram499_run8_eq : (box17503_15_gram499_run0.bind (run row17503Orientation.signs 3 0x21a0a25121a0)) = box17503_15_gram499_run8 := by decide +kernel

private theorem box17503_15_gram499_run : box17503_15_gram498_left.bind (run row17503Orientation.signs 11 0x21a0a25121a075a1a25151a8512050a887a3a381a081) = box17503_15_gram499_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a0a25121a075a1a25151a8512050a887a3a381a081 box17503_15_gram499_run0_eq (box17503_15_gram499_run8_eq)

private def box17503_15_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram499_run8 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram499_left : Option (Grid 11) := box17503_15_gram499_leftRows.map Grid.ofRows
private theorem box17503_15_gram499_left_eq : splitChild? row17503Orientation.signs box17503_15_gram499_run8 0 0 8 10 (-121284412105608) false = box17503_15_gram499_left := by decide +kernel

private def box17503_15_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram499_run8 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram499_right : Option (Grid 11) := box17503_15_gram499_rightRows.map Grid.ofRows
private theorem box17503_15_gram499_right_eq : splitChild? row17503Orientation.signs box17503_15_gram499_run8 0 0 8 10 (-121284412105608) true = box17503_15_gram499_right := by decide +kernel

private def box17503_15_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram499_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a851a8a2859184718387a184a1a08182313210))).map Grid.toRows)
private def box17503_15_gram500_run0 : Option (Grid 11) := box17503_15_gram500_run0Rows.map Grid.ofRows
private theorem box17503_15_gram500_run0_eq : (box17503_15_gram499_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a851a8a2859184718387a184a1a08182313210)) = box17503_15_gram500_run0 := by decide +kernel

private def box17503_15_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram500_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_15_gram500_run8 : Option (Grid 11) := box17503_15_gram500_run8Rows.map Grid.ofRows
private theorem box17503_15_gram500_run8_eq : (box17503_15_gram500_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a851a8)) = box17503_15_gram500_run8 := by decide +kernel

private def box17503_15_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram500_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram500_run16 : Option (Grid 11) := box17503_15_gram500_run16Rows.map Grid.ofRows
private theorem box17503_15_gram500_run16_eq : (box17503_15_gram500_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram500_run16 := by decide +kernel

private theorem box17503_15_gram500_run : box17503_15_gram499_left.bind (run row17503Orientation.signs 17 0x927697a192a1a2517251a94121a091a851a8a2859184718387a184a1a08182313210) = box17503_15_gram500_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a1a2517251a94121a091a851a8a2859184718387a184a1a08182313210 box17503_15_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a2517251a94121a091a851a8 box17503_15_gram500_run8_eq (box17503_15_gram500_run16_eq))

def box17503_15_gram500 : Tree 11 := .close 17 0x927697a192a1a2517251a94121a091a851a8a2859184718387a184a1a08182313210
private theorem box17503_15_gram500_checked : box17503_15_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram500_run (by decide +kernel)

private def box17503_15_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram499_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94151a8918484a1))).map Grid.toRows)
private def box17503_15_gram501_run0 : Option (Grid 11) := box17503_15_gram501_run0Rows.map Grid.ofRows
private theorem box17503_15_gram501_run0_eq : (box17503_15_gram499_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94151a8918484a1)) = box17503_15_gram501_run0 := by decide +kernel

private def box17503_15_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram501_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram501_run8 : Option (Grid 11) := box17503_15_gram501_run8Rows.map Grid.ofRows
private theorem box17503_15_gram501_run8_eq : (box17503_15_gram501_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram501_run8 := by decide +kernel

private theorem box17503_15_gram501_run : box17503_15_gram499_right.bind (run row17503Orientation.signs 9 0x927697a192a1a2517251a94151a8918484a1) = box17503_15_gram501_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a2517251a94151a8918484a1 box17503_15_gram501_run0_eq (box17503_15_gram501_run8_eq)

def box17503_15_gram501 : Tree 11 := .close 9 0x927697a192a1a2517251a94151a8918484a1
private theorem box17503_15_gram501_checked : box17503_15_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram499_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram501_run (by decide +kernel)

def box17503_15_gram499 : Tree 11 := .split 11 0x21a0a25121a075a1a25151a8512050a887a3a381a081 8 10 (-121284412105608) box17503_15_gram500 box17503_15_gram501
private theorem box17503_15_gram499_checked : box17503_15_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram498_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram499_run box17503_15_gram499_left_eq box17503_15_gram499_right_eq box17503_15_gram500_checked box17503_15_gram501_checked

private def box17503_15_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram498_right.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081512053a851a850a891a487a184a1a081))).map Grid.toRows)
private def box17503_15_gram502_run0 : Option (Grid 11) := box17503_15_gram502_run0Rows.map Grid.ofRows
private theorem box17503_15_gram502_run0_eq : (box17503_15_gram498_right.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081512053a851a850a891a487a184a1a081)) = box17503_15_gram502_run0 := by decide +kernel

private def box17503_15_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram502_run0.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081))).map Grid.toRows)
private def box17503_15_gram502_run8 : Option (Grid 11) := box17503_15_gram502_run8Rows.map Grid.ofRows
private theorem box17503_15_gram502_run8_eq : (box17503_15_gram502_run0.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081)) = box17503_15_gram502_run8 := by decide +kernel

private def box17503_15_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram502_run8.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a1a25121a07183a25121a087a575a1))).map Grid.toRows)
private def box17503_15_gram502_run16 : Option (Grid 11) := box17503_15_gram502_run16Rows.map Grid.ofRows
private theorem box17503_15_gram502_run16_eq : (box17503_15_gram502_run8.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a1a25121a07183a25121a087a575a1)) = box17503_15_gram502_run16 := by decide +kernel

private def box17503_15_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram502_run16.bind (run row17503Orientation.signs 4 0x7183a25121a087a5))).map Grid.toRows)
private def box17503_15_gram502_run24 : Option (Grid 11) := box17503_15_gram502_run24Rows.map Grid.ofRows
private theorem box17503_15_gram502_run24_eq : (box17503_15_gram502_run16.bind (run row17503Orientation.signs 4 0x7183a25121a087a5)) = box17503_15_gram502_run24 := by decide +kernel

private theorem box17503_15_gram502_run : box17503_15_gram498_right.bind (run row17503Orientation.signs 28 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081512053a851a850a891a487a184a1a081) = box17503_15_gram502_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081512053a851a850a891a487a184a1a081 box17503_15_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081 box17503_15_gram502_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x7183a25121a087a575a1a25121a07183a25121a087a575a1 box17503_15_gram502_run16_eq (box17503_15_gram502_run24_eq)))

private def box17503_15_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram502_run24 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram502_left : Option (Grid 11) := box17503_15_gram502_leftRows.map Grid.ofRows
private theorem box17503_15_gram502_left_eq : splitChild? row17503Orientation.signs box17503_15_gram502_run24 0 0 8 10 (-121284412105608) false = box17503_15_gram502_left := by decide +kernel

private def box17503_15_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram502_run24 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram502_right : Option (Grid 11) := box17503_15_gram502_rightRows.map Grid.ofRows
private theorem box17503_15_gram502_right_eq : splitChild? row17503Orientation.signs box17503_15_gram502_run24 0 0 8 10 (-121284412105608) true = box17503_15_gram502_right := by decide +kernel

private def box17503_15_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram502_left.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3718387a175a1a381a081823121a03210))).map Grid.toRows)
private def box17503_15_gram503_run0 : Option (Grid 11) := box17503_15_gram503_run0Rows.map Grid.ofRows
private theorem box17503_15_gram503_run0_eq : (box17503_15_gram502_left.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3718387a175a1a381a081823121a03210)) = box17503_15_gram503_run0 := by decide +kernel

private def box17503_15_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram503_run0.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3))).map Grid.toRows)
private def box17503_15_gram503_run8 : Option (Grid 11) := box17503_15_gram503_run8Rows.map Grid.ofRows
private theorem box17503_15_gram503_run8_eq : (box17503_15_gram503_run0.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3)) = box17503_15_gram503_run8 := by decide +kernel

private def box17503_15_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram503_run8.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a2517251))).map Grid.toRows)
private def box17503_15_gram503_run16 : Option (Grid 11) := box17503_15_gram503_run16Rows.map Grid.ofRows
private theorem box17503_15_gram503_run16_eq : (box17503_15_gram503_run8.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a2517251)) = box17503_15_gram503_run16 := by decide +kernel

private def box17503_15_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram503_run16.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183))).map Grid.toRows)
private def box17503_15_gram503_run24 : Option (Grid 11) := box17503_15_gram503_run24Rows.map Grid.ofRows
private theorem box17503_15_gram503_run24_eq : (box17503_15_gram503_run16.bind (run row17503Orientation.signs 8 0x709290729762703297a192a1a251725132512130321021a9729692767183)) = box17503_15_gram503_run24 := by decide +kernel

private def box17503_15_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram503_run24.bind (run row17503Orientation.signs 7 0x709290729762703297a192a1a251))).map Grid.toRows)
private def box17503_15_gram503_run32 : Option (Grid 11) := box17503_15_gram503_run32Rows.map Grid.ofRows
private theorem box17503_15_gram503_run32_eq : (box17503_15_gram503_run24.bind (run row17503Orientation.signs 7 0x709290729762703297a192a1a251)) = box17503_15_gram503_run32 := by decide +kernel

private theorem box17503_15_gram503_run : box17503_15_gram502_left.bind (run row17503Orientation.signs 39 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3718387a175a1a381a081823121a03210) = box17503_15_gram503_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3718387a175a1a381a081823121a03210 box17503_15_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3 box17503_15_gram503_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a2517251 box17503_15_gram503_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x709290729762703297a192a1a251725132512130321021a9729692767183 box17503_15_gram503_run24_eq (box17503_15_gram503_run32_eq))))

def box17503_15_gram503 : Tree 11 := .close 39 0x709290729762703297a192a1a251725132512130321021a9729692767183708397a187a175a192a170a1a25172513251a94121a053a891a851a8a28587a3718387a175a1a381a081823121a03210
private theorem box17503_15_gram503_checked : box17503_15_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram502_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram503_run (by decide +kernel)

private def box17503_15_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram502_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a891a851a8918487a375a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram504_run0 : Option (Grid 11) := box17503_15_gram504_run0Rows.map Grid.ofRows
private theorem box17503_15_gram504_run0_eq : (box17503_15_gram502_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a891a851a8918487a375a184a1a381a081)) = box17503_15_gram504_run0 := by decide +kernel

private def box17503_15_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram504_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a8))).map Grid.toRows)
private def box17503_15_gram504_run8 : Option (Grid 11) := box17503_15_gram504_run8Rows.map Grid.ofRows
private theorem box17503_15_gram504_run8_eq : (box17503_15_gram504_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a8)) = box17503_15_gram504_run8 := by decide +kernel

private def box17503_15_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram504_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a1))).map Grid.toRows)
private def box17503_15_gram504_run16 : Option (Grid 11) := box17503_15_gram504_run16Rows.map Grid.ofRows
private theorem box17503_15_gram504_run16_eq : (box17503_15_gram504_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a1)) = box17503_15_gram504_run16 := by decide +kernel

private def box17503_15_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram504_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210))).map Grid.toRows)
private def box17503_15_gram504_run24 : Option (Grid 11) := box17503_15_gram504_run24Rows.map Grid.ofRows
private theorem box17503_15_gram504_run24_eq : (box17503_15_gram504_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251213061203210)) = box17503_15_gram504_run24 := by decide +kernel

private def box17503_15_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram504_run24.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_15_gram504_run32 : Option (Grid 11) := box17503_15_gram504_run32Rows.map Grid.ofRows
private theorem box17503_15_gram504_run32_eq : (box17503_15_gram504_run24.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_15_gram504_run32 := by decide +kernel

private theorem box17503_15_gram504_run : box17503_15_gram502_right.bind (run row17503Orientation.signs 35 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a891a851a8918487a375a184a1a381a081) = box17503_15_gram504_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a891a851a8918487a375a184a1a381a081 box17503_15_gram504_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a8 box17503_15_gram504_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a1 box17503_15_gram504_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619464536592637292a1a2517251213061203210 box17503_15_gram504_run24_eq (box17503_15_gram504_run32_eq))))

def box17503_15_gram504 : Tree 11 := .close 35 0x2176619464536592637292a1a2517251213061203210729692767183605297a187a175a154a192a14381a25172513251a94121a053a891a851a8918487a375a184a1a381a081
private theorem box17503_15_gram504_checked : box17503_15_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram502_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram504_run (by decide +kernel)

def box17503_15_gram502 : Tree 11 := .split 28 0x7183a25121a087a575a1a25121a07183a25121a087a575a1a25151a85198954354a1938143819081512053a851a850a891a487a184a1a081 8 10 (-121284412105608) box17503_15_gram503 box17503_15_gram504
private theorem box17503_15_gram502_checked : box17503_15_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram502_run box17503_15_gram502_left_eq box17503_15_gram502_right_eq box17503_15_gram503_checked box17503_15_gram504_checked

def box17503_15_gram498 : Tree 11 := .split 10 0x90a1a081a9419041a031403191a8a38143818031 1 10 (96727131219248) box17503_15_gram499 box17503_15_gram502
private theorem box17503_15_gram498_checked : box17503_15_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram494_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram498_run box17503_15_gram498_left_eq box17503_15_gram498_right_eq box17503_15_gram499_checked box17503_15_gram502_checked

def box17503_15_gram494 : Tree 11 := .split 3 0xa03191a8a381 1 8 (165292165390749) box17503_15_gram495 box17503_15_gram498
private theorem box17503_15_gram494_checked : box17503_15_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram493_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram494_run box17503_15_gram494_left_eq box17503_15_gram494_right_eq box17503_15_gram495_checked box17503_15_gram498_checked

private def box17503_15_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram493_right.bind (run row17503Orientation.signs 3 0xa03191a8a381))).map Grid.toRows)
private def box17503_15_gram505_run0 : Option (Grid 11) := box17503_15_gram505_run0Rows.map Grid.ofRows
private theorem box17503_15_gram505_run0_eq : (box17503_15_gram493_right.bind (run row17503Orientation.signs 3 0xa03191a8a381)) = box17503_15_gram505_run0 := by decide +kernel

private theorem box17503_15_gram505_run : box17503_15_gram493_right.bind (run row17503Orientation.signs 3 0xa03191a8a381) = box17503_15_gram505_run0 :=
  box17503_15_gram505_run0_eq

private def box17503_15_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram505_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram505_left : Option (Grid 11) := box17503_15_gram505_leftRows.map Grid.ofRows
private theorem box17503_15_gram505_left_eq : splitChild? row17503Orientation.signs box17503_15_gram505_run0 0 0 1 8 (165292165390749) false = box17503_15_gram505_left := by decide +kernel

private def box17503_15_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram505_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram505_right : Option (Grid 11) := box17503_15_gram505_rightRows.map Grid.ofRows
private theorem box17503_15_gram505_right_eq : splitChild? row17503Orientation.signs box17503_15_gram505_run0 0 0 1 8 (165292165390749) true = box17503_15_gram505_right := by decide +kernel

private def box17503_15_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram505_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a850a89184908384a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram506_run0 : Option (Grid 11) := box17503_15_gram506_run0Rows.map Grid.ofRows
private theorem box17503_15_gram506_run0_eq : (box17503_15_gram505_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a850a89184908384a140a19381a0818031)) = box17503_15_gram506_run0 := by decide +kernel

private def box17503_15_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram506_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a8))).map Grid.toRows)
private def box17503_15_gram506_run8 : Option (Grid 11) := box17503_15_gram506_run8Rows.map Grid.ofRows
private theorem box17503_15_gram506_run8_eq : (box17503_15_gram506_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a8)) = box17503_15_gram506_run8 := by decide +kernel

private def box17503_15_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram506_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a0))).map Grid.toRows)
private def box17503_15_gram506_run16 : Option (Grid 11) := box17503_15_gram506_run16Rows.map Grid.ofRows
private theorem box17503_15_gram506_run16_eq : (box17503_15_gram506_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a0)) = box17503_15_gram506_run16 := by decide +kernel

private def box17503_15_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram506_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a17251))).map Grid.toRows)
private def box17503_15_gram506_run24 : Option (Grid 11) := box17503_15_gram506_run24Rows.map Grid.ofRows
private theorem box17503_15_gram506_run24_eq : (box17503_15_gram506_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2905292a142a17251)) = box17503_15_gram506_run24 := by decide +kernel

private def box17503_15_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram506_run24.bind (run row17503Orientation.signs 2 0x421021a9))).map Grid.toRows)
private def box17503_15_gram506_run32 : Option (Grid 11) := box17503_15_gram506_run32Rows.map Grid.ofRows
private theorem box17503_15_gram506_run32_eq : (box17503_15_gram506_run24.bind (run row17503Orientation.signs 2 0x421021a9)) = box17503_15_gram506_run32 := by decide +kernel

private theorem box17503_15_gram506_run : box17503_15_gram505_left.bind (run row17503Orientation.signs 34 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a850a89184908384a140a19381a0818031) = box17503_15_gram506_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a850a89184908384a140a19381a0818031 box17503_15_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a8 box17503_15_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a0 box17503_15_gram506_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x421021a940989276a28590a2905292a142a17251 box17503_15_gram506_run24_eq (box17503_15_gram506_run32_eq))))

def box17503_15_gram506 : Tree 11 := .close 34 0x421021a940989276a28590a2905292a142a1725182a042a021a09276a28597a1725182a021a0a980908475a190a1a981a25151a850a89184908384a140a19381a0818031
private theorem box17503_15_gram506_checked : box17503_15_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram505_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram506_run (by decide +kernel)

private def box17503_15_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram505_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a887a3908384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram507_run0 : Option (Grid 11) := box17503_15_gram507_run0Rows.map Grid.ofRows
private theorem box17503_15_gram507_run0_eq : (box17503_15_gram505_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a887a3908384a1a38193814381a0818031)) = box17503_15_gram507_run0 := by decide +kernel

private def box17503_15_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram507_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a8))).map Grid.toRows)
private def box17503_15_gram507_run8 : Option (Grid 11) := box17503_15_gram507_run8Rows.map Grid.ofRows
private theorem box17503_15_gram507_run8_eq : (box17503_15_gram507_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a8)) = box17503_15_gram507_run8 := by decide +kernel

private def box17503_15_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram507_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285425182a075a154a1))).map Grid.toRows)
private def box17503_15_gram507_run16 : Option (Grid 11) := box17503_15_gram507_run16Rows.map Grid.ofRows
private theorem box17503_15_gram507_run16_eq : (box17503_15_gram507_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285425182a075a154a1)) = box17503_15_gram507_run16 := by decide +kernel

private def box17503_15_gram507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram507_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram507_run24 : Option (Grid 11) := box17503_15_gram507_run24Rows.map Grid.ofRows
private theorem box17503_15_gram507_run24_eq : (box17503_15_gram507_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram507_run24 := by decide +kernel

private theorem box17503_15_gram507_run : box17503_15_gram505_right.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a887a3908384a1a38193814381a0818031) = box17503_15_gram507_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a887a3908384a1a38193814381a0818031 box17503_15_gram507_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a8 box17503_15_gram507_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a285425182a075a154a1 box17503_15_gram507_run16_eq (box17503_15_gram507_run24_eq)))

private def box17503_15_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram507_run24 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram507_left : Option (Grid 11) := box17503_15_gram507_leftRows.map Grid.ofRows
private theorem box17503_15_gram507_left_eq : splitChild? row17503Orientation.signs box17503_15_gram507_run24 0 0 1 10 (96727131219248) false = box17503_15_gram507_left := by decide +kernel

private def box17503_15_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram507_run24 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram507_right : Option (Grid 11) := box17503_15_gram507_rightRows.map Grid.ofRows
private theorem box17503_15_gram507_right_eq : splitChild? row17503Orientation.signs box17503_15_gram507_run24 0 0 1 10 (96727131219248) true = box17503_15_gram507_right := by decide +kernel

private def box17503_15_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram507_left.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0a98051a89184908475a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram508_run0 : Option (Grid 11) := box17503_15_gram508_run0Rows.map Grid.ofRows
private theorem box17503_15_gram508_run0_eq : (box17503_15_gram507_left.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0a98051a89184908475a184a140a1a081)) = box17503_15_gram508_run0 := by decide +kernel

private def box17503_15_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram508_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a251725121a0))).map Grid.toRows)
private def box17503_15_gram508_run8 : Option (Grid 11) := box17503_15_gram508_run8Rows.map Grid.ofRows
private theorem box17503_15_gram508_run8_eq : (box17503_15_gram508_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a251725121a0)) = box17503_15_gram508_run8 := by decide +kernel

private theorem box17503_15_gram508_run : box17503_15_gram507_left.bind (run row17503Orientation.signs 14 0x927697a192a1a251725121a0a98051a89184908475a184a140a1a081) = box17503_15_gram508_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a1a251725121a0a98051a89184908475a184a140a1a081 box17503_15_gram508_run0_eq (box17503_15_gram508_run8_eq)

def box17503_15_gram508 : Tree 11 := .close 14 0x927697a192a1a251725121a0a98051a89184908475a184a140a1a081
private theorem box17503_15_gram508_checked : box17503_15_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram507_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram508_run (by decide +kernel)

private def box17503_15_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram507_right.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a891849084954384a174a154a170a140a1a081))).map Grid.toRows)
private def box17503_15_gram509_run0 : Option (Grid 11) := box17503_15_gram509_run0Rows.map Grid.ofRows
private theorem box17503_15_gram509_run0_eq : (box17503_15_gram507_right.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a891849084954384a174a154a170a140a1a081)) = box17503_15_gram509_run0 := by decide +kernel

private def box17503_15_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram509_run0.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a89184))).map Grid.toRows)
private def box17503_15_gram509_run8 : Option (Grid 11) := box17503_15_gram509_run8Rows.map Grid.ofRows
private theorem box17503_15_gram509_run8_eq : (box17503_15_gram509_run0.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a89184)) = box17503_15_gram509_run8 := by decide +kernel

private def box17503_15_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram509_run8.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a251))).map Grid.toRows)
private def box17503_15_gram509_run16 : Option (Grid 11) := box17503_15_gram509_run16Rows.map Grid.ofRows
private theorem box17503_15_gram509_run16_eq : (box17503_15_gram509_run8.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a251)) = box17503_15_gram509_run16 := by decide +kernel

private def box17503_15_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram509_run16.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a920321042987296))).map Grid.toRows)
private def box17503_15_gram509_run24 : Option (Grid 11) := box17503_15_gram509_run24Rows.map Grid.ofRows
private theorem box17503_15_gram509_run24_eq : (box17503_15_gram509_run16.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a920321042987296)) = box17503_15_gram509_run24 := by decide +kernel

private def box17503_15_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram509_run24.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a27092907297629342))).map Grid.toRows)
private def box17503_15_gram509_run32 : Option (Grid 11) := box17503_15_gram509_run32Rows.map Grid.ofRows
private theorem box17503_15_gram509_run32_eq : (box17503_15_gram509_run24.bind (run row17503Orientation.signs 8 0x20977296927697a47093907390a27092907297629342)) = box17503_15_gram509_run32 := by decide +kernel

private def box17503_15_gram509_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram509_run32.bind (run row17503Orientation.signs 3 0x209772969276))).map Grid.toRows)
private def box17503_15_gram509_run40 : Option (Grid 11) := box17503_15_gram509_run40Rows.map Grid.ofRows
private theorem box17503_15_gram509_run40_eq : (box17503_15_gram509_run32.bind (run row17503Orientation.signs 3 0x209772969276)) = box17503_15_gram509_run40 := by decide +kernel

private theorem box17503_15_gram509_run : box17503_15_gram507_right.bind (run row17503Orientation.signs 43 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a891849084954384a174a154a170a140a1a081) = box17503_15_gram509_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a891849084954384a174a154a170a140a1a081 box17503_15_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a89184 box17503_15_gram509_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a251 box17503_15_gram509_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a920321042987296 box17503_15_gram509_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x20977296927697a47093907390a27092907297629342 box17503_15_gram509_run32_eq (box17503_15_gram509_run40_eq)))))

def box17503_15_gram509 : Tree 11 := .close 43 0x20977296927697a47093907390a2709290729762934297a142a1a2717251a9203210429872969276905297a175a192a193814381a2517251a941502121a091a851a850a891849084954384a174a154a170a140a1a081
private theorem box17503_15_gram509_checked : box17503_15_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram507_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram509_run (by decide +kernel)

def box17503_15_gram507 : Tree 11 := .split 25 0xa28582a0a28582a0a285425182a075a154a190a174819381a251a94153a891a851a887a3908384a1a38193814381a0818031 1 10 (96727131219248) box17503_15_gram508 box17503_15_gram509
private theorem box17503_15_gram507_checked : box17503_15_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram505_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram507_run box17503_15_gram507_left_eq box17503_15_gram507_right_eq box17503_15_gram508_checked box17503_15_gram509_checked

def box17503_15_gram505 : Tree 11 := .split 3 0xa03191a8a381 1 8 (165292165390749) box17503_15_gram506 box17503_15_gram507
private theorem box17503_15_gram505_checked : box17503_15_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram493_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram505_run box17503_15_gram505_left_eq box17503_15_gram505_right_eq box17503_15_gram506_checked box17503_15_gram507_checked

def box17503_15_gram493 : Tree 11 := .split 1 0x51a4 8 10 (-115145091884018) box17503_15_gram494 box17503_15_gram505
private theorem box17503_15_gram493_checked : box17503_15_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram483_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram493_run box17503_15_gram493_left_eq box17503_15_gram493_right_eq box17503_15_gram494_checked box17503_15_gram505_checked

def box17503_15_gram483 : Tree 11 := .split 0 0x0 1 10 (90587810997658) box17503_15_gram484 box17503_15_gram493
theorem box17503_15_gram483_checked : box17503_15_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram482_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram483_run box17503_15_gram483_left_eq box17503_15_gram483_right_eq box17503_15_gram484_checked box17503_15_gram493_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
