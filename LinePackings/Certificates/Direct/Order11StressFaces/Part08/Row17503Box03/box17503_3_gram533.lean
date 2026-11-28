module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram533_run : box17503_3_gram513_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram513_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram513_right

private def box17503_3_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram513_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram533_left : Option (Grid 11) := box17503_3_gram533_leftRows.map Grid.ofRows
private theorem box17503_3_gram533_left_eq : splitChild? row17503Orientation.signs box17503_3_gram513_right 0 0 1 8 (171043600849265) false = box17503_3_gram533_left := by decide +kernel

private def box17503_3_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram513_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram533_right : Option (Grid 11) := box17503_3_gram533_rightRows.map Grid.ofRows
private theorem box17503_3_gram533_right_eq : splitChild? row17503Orientation.signs box17503_3_gram513_right 0 0 1 8 (171043600849265) true = box17503_3_gram533_right := by decide +kernel

private def box17503_3_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram533_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram534_run0 : Option (Grid 11) := box17503_3_gram534_run0Rows.map Grid.ofRows
private theorem box17503_3_gram534_run0_eq : (box17503_3_gram533_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram534_run0 := by decide +kernel

private theorem box17503_3_gram534_run : box17503_3_gram533_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram534_run0 :=
  box17503_3_gram534_run0_eq

private def box17503_3_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram534_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram534_left : Option (Grid 11) := box17503_3_gram534_leftRows.map Grid.ofRows
private theorem box17503_3_gram534_left_eq : splitChild? row17503Orientation.signs box17503_3_gram534_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram534_left := by decide +kernel

private def box17503_3_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram534_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram534_right : Option (Grid 11) := box17503_3_gram534_rightRows.map Grid.ofRows
private theorem box17503_3_gram534_right_eq : splitChild? row17503Orientation.signs box17503_3_gram534_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram534_right := by decide +kernel

private def box17503_3_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram534_left.bind (run row17503Orientation.signs 3 0x75a882a5a285))).map Grid.toRows)
private def box17503_3_gram535_run0 : Option (Grid 11) := box17503_3_gram535_run0Rows.map Grid.ofRows
private theorem box17503_3_gram535_run0_eq : (box17503_3_gram534_left.bind (run row17503Orientation.signs 3 0x75a882a5a285)) = box17503_3_gram535_run0 := by decide +kernel

private theorem box17503_3_gram535_run : box17503_3_gram534_left.bind (run row17503Orientation.signs 3 0x75a882a5a285) = box17503_3_gram535_run0 :=
  box17503_3_gram535_run0_eq

private def box17503_3_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram535_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram535_left : Option (Grid 11) := box17503_3_gram535_leftRows.map Grid.ofRows
private theorem box17503_3_gram535_left_eq : splitChild? row17503Orientation.signs box17503_3_gram535_run0 0 0 1 10 (105890682301289) false = box17503_3_gram535_left := by decide +kernel

private def box17503_3_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram535_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram535_right : Option (Grid 11) := box17503_3_gram535_rightRows.map Grid.ofRows
private theorem box17503_3_gram535_right_eq : splitChild? row17503Orientation.signs box17503_3_gram535_run0 0 0 1 10 (105890682301289) true = box17503_3_gram535_right := by decide +kernel

private def box17503_3_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram535_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_3_gram536_run0 : Option (Grid 11) := box17503_3_gram536_run0Rows.map Grid.ofRows
private theorem box17503_3_gram536_run0_eq : (box17503_3_gram535_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_3_gram536_run0 := by decide +kernel

private theorem box17503_3_gram536_run : box17503_3_gram535_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_3_gram536_run0 :=
  box17503_3_gram536_run0_eq

private def box17503_3_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram536_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram536_left : Option (Grid 11) := box17503_3_gram536_leftRows.map Grid.ofRows
private theorem box17503_3_gram536_left_eq : splitChild? row17503Orientation.signs box17503_3_gram536_run0 0 0 1 8 (158596804176731) false = box17503_3_gram536_left := by decide +kernel

private def box17503_3_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram536_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram536_right : Option (Grid 11) := box17503_3_gram536_rightRows.map Grid.ofRows
private theorem box17503_3_gram536_right_eq : splitChild? row17503Orientation.signs box17503_3_gram536_run0 0 0 1 8 (158596804176731) true = box17503_3_gram536_right := by decide +kernel

private def box17503_3_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram536_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_3_gram537_run0 : Option (Grid 11) := box17503_3_gram537_run0Rows.map Grid.ofRows
private theorem box17503_3_gram537_run0_eq : (box17503_3_gram536_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031)) = box17503_3_gram537_run0 := by decide +kernel

private def box17503_3_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram537_run0.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a981))).map Grid.toRows)
private def box17503_3_gram537_run8 : Option (Grid 11) := box17503_3_gram537_run8Rows.map Grid.ofRows
private theorem box17503_3_gram537_run8_eq : (box17503_3_gram537_run0.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a981)) = box17503_3_gram537_run8 := by decide +kernel

private theorem box17503_3_gram537_run : box17503_3_gram536_left.bind (run row17503Orientation.signs 13 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031) = box17503_3_gram537_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031 box17503_3_gram537_run0_eq (box17503_3_gram537_run8_eq)

def box17503_3_gram537 : Tree 11 := .close 13 0x21a7729697a192a1a981a251215051a850a8918484a1a0818031
private theorem box17503_3_gram537_checked : box17503_3_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram536_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram537_run (by decide +kernel)

private def box17503_3_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram536_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a850a8918487a387a184a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram538_run0 : Option (Grid 11) := box17503_3_gram538_run0Rows.map Grid.ofRows
private theorem box17503_3_gram538_run0_eq : (box17503_3_gram536_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a850a8918487a387a184a1a381a0818031)) = box17503_3_gram538_run0 := by decide +kernel

private def box17503_3_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram538_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a8))).map Grid.toRows)
private def box17503_3_gram538_run8 : Option (Grid 11) := box17503_3_gram538_run8Rows.map Grid.ofRows
private theorem box17503_3_gram538_run8_eq : (box17503_3_gram538_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a8)) = box17503_3_gram538_run8 := by decide +kernel

private def box17503_3_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram538_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a193814381))).map Grid.toRows)
private def box17503_3_gram538_run16 : Option (Grid 11) := box17503_3_gram538_run16Rows.map Grid.ofRows
private theorem box17503_3_gram538_run16_eq : (box17503_3_gram538_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a193814381)) = box17503_3_gram538_run16 := by decide +kernel

private def box17503_3_gram538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram538_run16.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_3_gram538_run24 : Option (Grid 11) := box17503_3_gram538_run24Rows.map Grid.ofRows
private theorem box17503_3_gram538_run24_eq : (box17503_3_gram538_run16.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_3_gram538_run24 := by decide +kernel

private theorem box17503_3_gram538_run : box17503_3_gram536_right.bind (run row17503Orientation.signs 26 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a850a8918487a387a184a1a381a0818031) = box17503_3_gram538_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a850a8918487a387a184a1a381a0818031 box17503_3_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a8 box17503_3_gram538_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a99276a985954397a154a193814381 box17503_3_gram538_run16_eq (box17503_3_gram538_run24_eq)))

def box17503_3_gram538 : Tree 11 := .close 26 0x8051512021a99276a985954397a154a193814381a2517251a941215075a853a891a851a850a8918487a387a184a1a381a0818031
private theorem box17503_3_gram538_checked : box17503_3_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram536_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram538_run (by decide +kernel)

def box17503_3_gram536 : Tree 11 := .split 2 0xa083a381 1 8 (158596804176731) box17503_3_gram537 box17503_3_gram538
private theorem box17503_3_gram536_checked : box17503_3_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram535_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram536_run box17503_3_gram536_left_eq box17503_3_gram536_right_eq box17503_3_gram537_checked box17503_3_gram538_checked

private def box17503_3_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram535_right.bind (run row17503Orientation.signs 8 0x903175a154a1938153a891a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_3_gram539_run0 : Option (Grid 11) := box17503_3_gram539_run0Rows.map Grid.ofRows
private theorem box17503_3_gram539_run0_eq : (box17503_3_gram535_right.bind (run row17503Orientation.signs 8 0x903175a154a1938153a891a851a891a451a484a1a371)) = box17503_3_gram539_run0 := by decide +kernel

private def box17503_3_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram539_run0.bind (run row17503Orientation.signs 3 0x903175a154a1))).map Grid.toRows)
private def box17503_3_gram539_run8 : Option (Grid 11) := box17503_3_gram539_run8Rows.map Grid.ofRows
private theorem box17503_3_gram539_run8_eq : (box17503_3_gram539_run0.bind (run row17503Orientation.signs 3 0x903175a154a1)) = box17503_3_gram539_run8 := by decide +kernel

private theorem box17503_3_gram539_run : box17503_3_gram535_right.bind (run row17503Orientation.signs 11 0x903175a154a1938153a891a851a891a451a484a1a371) = box17503_3_gram539_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x903175a154a1938153a891a851a891a451a484a1a371 box17503_3_gram539_run0_eq (box17503_3_gram539_run8_eq)

private def box17503_3_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram539_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram539_left : Option (Grid 11) := box17503_3_gram539_leftRows.map Grid.ofRows
private theorem box17503_3_gram539_left_eq : splitChild? row17503Orientation.signs box17503_3_gram539_run8 0 0 1 8 (158596804176731) false = box17503_3_gram539_left := by decide +kernel

private def box17503_3_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram539_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram539_right : Option (Grid 11) := box17503_3_gram539_rightRows.map Grid.ofRows
private theorem box17503_3_gram539_right_eq : splitChild? row17503Orientation.signs box17503_3_gram539_run8 0 0 1 8 (158596804176731) true = box17503_3_gram539_right := by decide +kernel

private def box17503_3_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram539_left.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_3_gram540_run0 : Option (Grid 11) := box17503_3_gram540_run0Rows.map Grid.ofRows
private theorem box17503_3_gram540_run0_eq : (box17503_3_gram539_left.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031)) = box17503_3_gram540_run0 := by decide +kernel

private def box17503_3_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram540_run0.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a3))).map Grid.toRows)
private def box17503_3_gram540_run8 : Option (Grid 11) := box17503_3_gram540_run8Rows.map Grid.ofRows
private theorem box17503_3_gram540_run8_eq : (box17503_3_gram540_run0.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a3)) = box17503_3_gram540_run8 := by decide +kernel

private def box17503_3_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram540_run8.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0))).map Grid.toRows)
private def box17503_3_gram540_run16 : Option (Grid 11) := box17503_3_gram540_run16Rows.map Grid.ofRows
private theorem box17503_3_gram540_run16_eq : (box17503_3_gram540_run8.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0)) = box17503_3_gram540_run16 := by decide +kernel

private def box17503_3_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram540_run16.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943))).map Grid.toRows)
private def box17503_3_gram540_run24 : Option (Grid 11) := box17503_3_gram540_run24Rows.map Grid.ofRows
private theorem box17503_3_gram540_run24_eq : (box17503_3_gram540_run16.bind (run row17503Orientation.signs 8 0x502121305120321021a932a89276a985a285a943)) = box17503_3_gram540_run24 := by decide +kernel

private def box17503_3_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram540_run24.bind (run row17503Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box17503_3_gram540_run32 : Option (Grid 11) := box17503_3_gram540_run32Rows.map Grid.ofRows
private theorem box17503_3_gram540_run32_eq : (box17503_3_gram540_run24.bind (run row17503Orientation.signs 2 0x50212130)) = box17503_3_gram540_run32 := by decide +kernel

private theorem box17503_3_gram540_run : box17503_3_gram539_left.bind (run row17503Orientation.signs 34 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031) = box17503_3_gram540_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031 box17503_3_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a3 box17503_3_gram540_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0 box17503_3_gram540_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x502121305120321021a932a89276a985a285a943 box17503_3_gram540_run24_eq (box17503_3_gram540_run32_eq))))

def box17503_3_gram540 : Tree 11 := .close 34 0x502121305120321021a932a89276a985a285a943954397a154a192a193814381725182a0a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031
private theorem box17503_3_gram540_checked : box17503_3_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram539_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram540_run (by decide +kernel)

private def box17503_3_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram539_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a03153a891a851a8745384a1a38143818031))).map Grid.toRows)
private def box17503_3_gram541_run0 : Option (Grid 11) := box17503_3_gram541_run0Rows.map Grid.ofRows
private theorem box17503_3_gram541_run0_eq : (box17503_3_gram539_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a03153a891a851a8745384a1a38143818031)) = box17503_3_gram541_run0 := by decide +kernel

private def box17503_3_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram541_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a031))).map Grid.toRows)
private def box17503_3_gram541_run8 : Option (Grid 11) := box17503_3_gram541_run8Rows.map Grid.ofRows
private theorem box17503_3_gram541_run8_eq : (box17503_3_gram541_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a031)) = box17503_3_gram541_run8 := by decide +kernel

private def box17503_3_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram541_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a474a1a2517251a941215091a851a850a8))).map Grid.toRows)
private def box17503_3_gram541_run16 : Option (Grid 11) := box17503_3_gram541_run16Rows.map Grid.ofRows
private theorem box17503_3_gram541_run16_eq : (box17503_3_gram541_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a474a1a2517251a941215091a851a850a8)) = box17503_3_gram541_run16 := by decide +kernel

private def box17503_3_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram541_run16.bind (run row17503Orientation.signs 5 0x512021a9927697a491a4))).map Grid.toRows)
private def box17503_3_gram541_run24 : Option (Grid 11) := box17503_3_gram541_run24Rows.map Grid.ofRows
private theorem box17503_3_gram541_run24_eq : (box17503_3_gram541_run16.bind (run row17503Orientation.signs 5 0x512021a9927697a491a4)) = box17503_3_gram541_run24 := by decide +kernel

private theorem box17503_3_gram541_run : box17503_3_gram539_right.bind (run row17503Orientation.signs 29 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a03153a891a851a8745384a1a38143818031) = box17503_3_gram541_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a03153a891a851a8745384a1a38143818031 box17503_3_gram541_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a031 box17503_3_gram541_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a9927697a491a474a1a2517251a941215091a851a850a8 box17503_3_gram541_run16_eq (box17503_3_gram541_run24_eq)))

def box17503_3_gram541 : Tree 11 := .close 29 0x512021a9927697a491a474a1a2517251a941215091a851a850a85198a985954354a193814381a081a03153a891a851a8745384a1a38143818031
private theorem box17503_3_gram541_checked : box17503_3_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram539_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram541_run (by decide +kernel)

def box17503_3_gram539 : Tree 11 := .split 11 0x903175a154a1938153a891a851a891a451a484a1a371 1 8 (158596804176731) box17503_3_gram540 box17503_3_gram541
private theorem box17503_3_gram539_checked : box17503_3_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram535_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram539_run box17503_3_gram539_left_eq box17503_3_gram539_right_eq box17503_3_gram540_checked box17503_3_gram541_checked

def box17503_3_gram535 : Tree 11 := .split 3 0x75a882a5a285 1 10 (105890682301289) box17503_3_gram536 box17503_3_gram539
private theorem box17503_3_gram535_checked : box17503_3_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram534_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram535_run box17503_3_gram535_left_eq box17503_3_gram535_right_eq box17503_3_gram536_checked box17503_3_gram539_checked

private def box17503_3_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram534_right.bind (run row17503Orientation.signs 2 0x75a851a8))).map Grid.toRows)
private def box17503_3_gram542_run0 : Option (Grid 11) := box17503_3_gram542_run0Rows.map Grid.ofRows
private theorem box17503_3_gram542_run0_eq : (box17503_3_gram534_right.bind (run row17503Orientation.signs 2 0x75a851a8)) = box17503_3_gram542_run0 := by decide +kernel

private theorem box17503_3_gram542_run : box17503_3_gram534_right.bind (run row17503Orientation.signs 2 0x75a851a8) = box17503_3_gram542_run0 :=
  box17503_3_gram542_run0_eq

private def box17503_3_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram542_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram542_left : Option (Grid 11) := box17503_3_gram542_leftRows.map Grid.ofRows
private theorem box17503_3_gram542_left_eq : splitChild? row17503Orientation.signs box17503_3_gram542_run0 0 0 1 10 (105890682301289) false = box17503_3_gram542_left := by decide +kernel

private def box17503_3_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram542_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram542_right : Option (Grid 11) := box17503_3_gram542_rightRows.map Grid.ofRows
private theorem box17503_3_gram542_right_eq : splitChild? row17503Orientation.signs box17503_3_gram542_run0 0 0 1 10 (105890682301289) true = box17503_3_gram542_right := by decide +kernel

private def box17503_3_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram542_left.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a25153a851a89184a08375a184a154a1a381))).map Grid.toRows)
private def box17503_3_gram543_run0 : Option (Grid 11) := box17503_3_gram543_run0Rows.map Grid.ofRows
private theorem box17503_3_gram543_run0_eq : (box17503_3_gram542_left.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a25153a851a89184a08375a184a154a1a381)) = box17503_3_gram543_run0 := by decide +kernel

private def box17503_3_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram543_run0.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a251))).map Grid.toRows)
private def box17503_3_gram543_run8 : Option (Grid 11) := box17503_3_gram543_run8Rows.map Grid.ofRows
private theorem box17503_3_gram543_run8_eq : (box17503_3_gram543_run0.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a251)) = box17503_3_gram543_run8 := by decide +kernel

private def box17503_3_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram543_run8.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4))).map Grid.toRows)
private def box17503_3_gram543_run16 : Option (Grid 11) := box17503_3_gram543_run16Rows.map Grid.ofRows
private theorem box17503_3_gram543_run16_eq : (box17503_3_gram543_run8.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4)) = box17503_3_gram543_run16 := by decide +kernel

private def box17503_3_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram543_run16.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4))).map Grid.toRows)
private def box17503_3_gram543_run24 : Option (Grid 11) := box17503_3_gram543_run24Rows.map Grid.ofRows
private theorem box17503_3_gram543_run24_eq : (box17503_3_gram543_run16.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4)) = box17503_3_gram543_run24 := by decide +kernel

private def box17503_3_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram543_run24.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a2859285))).map Grid.toRows)
private def box17503_3_gram543_run32 : Option (Grid 11) := box17503_3_gram543_run32Rows.map Grid.ofRows
private theorem box17503_3_gram543_run32_eq : (box17503_3_gram543_run24.bind (run row17503Orientation.signs 8 0xa291a941a24121a021a942989276a2859285)) = box17503_3_gram543_run32 := by decide +kernel

private def box17503_3_gram543_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram543_run32.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_3_gram543_run40 : Option (Grid 11) := box17503_3_gram543_run40Rows.map Grid.ofRows
private theorem box17503_3_gram543_run40_eq : (box17503_3_gram543_run32.bind (run row17503Orientation.signs 1 0xa291)) = box17503_3_gram543_run40 := by decide +kernel

private theorem box17503_3_gram543_run : box17503_3_gram542_left.bind (run row17503Orientation.signs 41 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a25153a851a89184a08375a184a154a1a381) = box17503_3_gram543_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a25153a851a89184a08375a184a154a1a381 box17503_3_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a251 box17503_3_gram543_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4 box17503_3_gram543_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4 box17503_3_gram543_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a941a24121a021a942989276a2859285 box17503_3_gram543_run32_eq (box17503_3_gram543_run40_eq)))))

def box17503_3_gram543 : Tree 11 := .close 41 0xa291a941a24121a021a942989276a285928591a27251425182a021a09276a28597a4a974954375a174a1725182a097a471a4938475a174a154a14381a0817451a25153a851a89184a08375a184a154a1a381
private theorem box17503_3_gram543_checked : box17503_3_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram542_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram543_run (by decide +kernel)

private def box17503_3_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram542_right.bind (run row17503Orientation.signs 8 0x71a487a174a1725187a571a4745375a154a14381a25153a891a851a891a451a484a1a381a371))).map Grid.toRows)
private def box17503_3_gram544_run0 : Option (Grid 11) := box17503_3_gram544_run0Rows.map Grid.ofRows
private theorem box17503_3_gram544_run0_eq : (box17503_3_gram542_right.bind (run row17503Orientation.signs 8 0x71a487a174a1725187a571a4745375a154a14381a25153a891a851a891a451a484a1a381a371)) = box17503_3_gram544_run0 := by decide +kernel

private def box17503_3_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram544_run0.bind (run row17503Orientation.signs 8 0x71a487a174a1725187a571a4745375a154a14381a251))).map Grid.toRows)
private def box17503_3_gram544_run8 : Option (Grid 11) := box17503_3_gram544_run8Rows.map Grid.ofRows
private theorem box17503_3_gram544_run8_eq : (box17503_3_gram544_run0.bind (run row17503Orientation.signs 8 0x71a487a174a1725187a571a4745375a154a14381a251)) = box17503_3_gram544_run8 := by decide +kernel

private def box17503_3_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram544_run8.bind (run row17503Orientation.signs 3 0x71a487a174a1))).map Grid.toRows)
private def box17503_3_gram544_run16 : Option (Grid 11) := box17503_3_gram544_run16Rows.map Grid.ofRows
private theorem box17503_3_gram544_run16_eq : (box17503_3_gram544_run8.bind (run row17503Orientation.signs 3 0x71a487a174a1)) = box17503_3_gram544_run16 := by decide +kernel

private theorem box17503_3_gram544_run : box17503_3_gram542_right.bind (run row17503Orientation.signs 19 0x71a487a174a1725187a571a4745375a154a14381a25153a891a851a891a451a484a1a381a371) = box17503_3_gram544_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x71a487a174a1725187a571a4745375a154a14381a25153a891a851a891a451a484a1a381a371 box17503_3_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x71a487a174a1725187a571a4745375a154a14381a251 box17503_3_gram544_run8_eq (box17503_3_gram544_run16_eq))

private def box17503_3_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram544_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram544_left : Option (Grid 11) := box17503_3_gram544_leftRows.map Grid.ofRows
private theorem box17503_3_gram544_left_eq : splitChild? row17503Orientation.signs box17503_3_gram544_run16 0 0 1 8 (158596804176731) false = box17503_3_gram544_left := by decide +kernel

private def box17503_3_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram544_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram544_right : Option (Grid 11) := box17503_3_gram544_rightRows.map Grid.ofRows
private theorem box17503_3_gram544_right_eq : splitChild? row17503Orientation.signs box17503_3_gram544_run16 0 0 1 8 (158596804176731) true = box17503_3_gram544_right := by decide +kernel

private def box17503_3_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram544_left.bind (run row17503Orientation.signs 8 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184954384a1978193814381a08187318031))).map Grid.toRows)
private def box17503_3_gram545_run0 : Option (Grid 11) := box17503_3_gram545_run0Rows.map Grid.ofRows
private theorem box17503_3_gram545_run0_eq : (box17503_3_gram544_left.bind (run row17503Orientation.signs 8 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184954384a1978193814381a08187318031)) = box17503_3_gram545_run0 := by decide +kernel

private def box17503_3_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram545_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184))).map Grid.toRows)
private def box17503_3_gram545_run8 : Option (Grid 11) := box17503_3_gram545_run8Rows.map Grid.ofRows
private theorem box17503_3_gram545_run8_eq : (box17503_3_gram545_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184)) = box17503_3_gram545_run8 := by decide +kernel

private def box17503_3_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram545_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905292a1a98193814081a251))).map Grid.toRows)
private def box17503_3_gram545_run16 : Option (Grid 11) := box17503_3_gram545_run16Rows.map Grid.ofRows
private theorem box17503_3_gram545_run16_eq : (box17503_3_gram545_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905292a1a98193814081a251)) = box17503_3_gram545_run16 := by decide +kernel

private def box17503_3_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram545_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_3_gram545_run24 : Option (Grid 11) := box17503_3_gram545_run24Rows.map Grid.ofRows
private theorem box17503_3_gram545_run24_eq : (box17503_3_gram545_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_3_gram545_run24 := by decide +kernel

private theorem box17503_3_gram545_run : box17503_3_gram544_left.bind (run row17503Orientation.signs 25 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184954384a1978193814381a08187318031) = box17503_3_gram545_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184954384a1978193814381a08187318031 box17503_3_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184 box17503_3_gram545_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9084409390a2905292a1a98193814081a251 box17503_3_gram545_run16_eq (box17503_3_gram545_run24_eq)))

def box17503_3_gram545 : Tree 11 := .close 25 0x9084409390a2905292a1a98193814081a2519031215091a851a850a89276a9859184954384a1978193814381a08187318031
private theorem box17503_3_gram545_checked : box17503_3_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram544_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram545_run (by decide +kernel)

private def box17503_3_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram544_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a891a851a887a184a1a08187318031))).map Grid.toRows)
private def box17503_3_gram546_run0 : Option (Grid 11) := box17503_3_gram546_run0Rows.map Grid.ofRows
private theorem box17503_3_gram546_run0_eq : (box17503_3_gram544_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a891a851a887a184a1a08187318031)) = box17503_3_gram546_run0 := by decide +kernel

private def box17503_3_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram546_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a0))).map Grid.toRows)
private def box17503_3_gram546_run8 : Option (Grid 11) := box17503_3_gram546_run8Rows.map Grid.ofRows
private theorem box17503_3_gram546_run8_eq : (box17503_3_gram546_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a0)) = box17503_3_gram546_run8 := by decide +kernel

private def box17503_3_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram546_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_3_gram546_run16 : Option (Grid 11) := box17503_3_gram546_run16Rows.map Grid.ofRows
private theorem box17503_3_gram546_run16_eq : (box17503_3_gram546_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_3_gram546_run16 := by decide +kernel

private theorem box17503_3_gram546_run : box17503_3_gram544_right.bind (run row17503Orientation.signs 18 0x92769285954354a1978193814381725182a021a075a891a851a887a184a1a08187318031) = box17503_3_gram546_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92769285954354a1978193814381725182a021a075a891a851a887a184a1a08187318031 box17503_3_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285954354a1978193814381725182a021a0 box17503_3_gram546_run8_eq (box17503_3_gram546_run16_eq))

def box17503_3_gram546 : Tree 11 := .close 18 0x92769285954354a1978193814381725182a021a075a891a851a887a184a1a08187318031
private theorem box17503_3_gram546_checked : box17503_3_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram544_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram546_run (by decide +kernel)

def box17503_3_gram544 : Tree 11 := .split 19 0x71a487a174a1725187a571a4745375a154a14381a25153a891a851a891a451a484a1a381a371 1 8 (158596804176731) box17503_3_gram545 box17503_3_gram546
private theorem box17503_3_gram544_checked : box17503_3_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram542_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram544_run box17503_3_gram544_left_eq box17503_3_gram544_right_eq box17503_3_gram545_checked box17503_3_gram546_checked

def box17503_3_gram542 : Tree 11 := .split 2 0x75a851a8 1 10 (105890682301289) box17503_3_gram543 box17503_3_gram544
private theorem box17503_3_gram542_checked : box17503_3_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram542_run box17503_3_gram542_left_eq box17503_3_gram542_right_eq box17503_3_gram543_checked box17503_3_gram544_checked

def box17503_3_gram534 : Tree 11 := .split 1 0x8031 8 10 (-105890682301291) box17503_3_gram535 box17503_3_gram542
private theorem box17503_3_gram534_checked : box17503_3_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram534_run box17503_3_gram534_left_eq box17503_3_gram534_right_eq box17503_3_gram535_checked box17503_3_gram542_checked

private def box17503_3_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram533_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_3_gram547_run0 : Option (Grid 11) := box17503_3_gram547_run0Rows.map Grid.ofRows
private theorem box17503_3_gram547_run0_eq : (box17503_3_gram533_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram547_run0 := by decide +kernel

private theorem box17503_3_gram547_run : box17503_3_gram533_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram547_run0 :=
  box17503_3_gram547_run0_eq

private def box17503_3_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram547_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram547_left : Option (Grid 11) := box17503_3_gram547_leftRows.map Grid.ofRows
private theorem box17503_3_gram547_left_eq : splitChild? row17503Orientation.signs box17503_3_gram547_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram547_left := by decide +kernel

private def box17503_3_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram547_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram547_right : Option (Grid 11) := box17503_3_gram547_rightRows.map Grid.ofRows
private theorem box17503_3_gram547_right_eq : splitChild? row17503Orientation.signs box17503_3_gram547_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram547_right := by decide +kernel

private def box17503_3_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram547_left.bind (run row17503Orientation.signs 8 0x4031438175a853a891a851a8a28584a1))).map Grid.toRows)
private def box17503_3_gram548_run0 : Option (Grid 11) := box17503_3_gram548_run0Rows.map Grid.ofRows
private theorem box17503_3_gram548_run0_eq : (box17503_3_gram547_left.bind (run row17503Orientation.signs 8 0x4031438175a853a891a851a8a28584a1)) = box17503_3_gram548_run0 := by decide +kernel

private theorem box17503_3_gram548_run : box17503_3_gram547_left.bind (run row17503Orientation.signs 8 0x4031438175a853a891a851a8a28584a1) = box17503_3_gram548_run0 :=
  box17503_3_gram548_run0_eq

private def box17503_3_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram548_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram548_left : Option (Grid 11) := box17503_3_gram548_leftRows.map Grid.ofRows
private theorem box17503_3_gram548_left_eq : splitChild? row17503Orientation.signs box17503_3_gram548_run0 0 0 1 10 (105890682301289) false = box17503_3_gram548_left := by decide +kernel

private def box17503_3_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram548_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram548_right : Option (Grid 11) := box17503_3_gram548_rightRows.map Grid.ofRows
private theorem box17503_3_gram548_right_eq : splitChild? row17503Orientation.signs box17503_3_gram548_run0 0 0 1 10 (105890682301289) true = box17503_3_gram548_right := by decide +kernel

private def box17503_3_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram548_left.bind (run row17503Orientation.signs 7 0x74a171a474a1745175a184a154a1))).map Grid.toRows)
private def box17503_3_gram549_run0 : Option (Grid 11) := box17503_3_gram549_run0Rows.map Grid.ofRows
private theorem box17503_3_gram549_run0_eq : (box17503_3_gram548_left.bind (run row17503Orientation.signs 7 0x74a171a474a1745175a184a154a1)) = box17503_3_gram549_run0 := by decide +kernel

private theorem box17503_3_gram549_run : box17503_3_gram548_left.bind (run row17503Orientation.signs 7 0x74a171a474a1745175a184a154a1) = box17503_3_gram549_run0 :=
  box17503_3_gram549_run0_eq

private def box17503_3_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram549_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram549_left : Option (Grid 11) := box17503_3_gram549_leftRows.map Grid.ofRows
private theorem box17503_3_gram549_left_eq : splitChild? row17503Orientation.signs box17503_3_gram549_run0 0 0 1 8 (183490397521799) false = box17503_3_gram549_left := by decide +kernel

private def box17503_3_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram549_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram549_right : Option (Grid 11) := box17503_3_gram549_rightRows.map Grid.ofRows
private theorem box17503_3_gram549_right_eq : splitChild? row17503Orientation.signs box17503_3_gram549_run0 0 0 1 8 (183490397521799) true = box17503_3_gram549_right := by decide +kernel

private def box17503_3_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram549_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a493817251a94191a8a985954375a154a1a25151a851989543a38193814381))).map Grid.toRows)
private def box17503_3_gram550_run0 : Option (Grid 11) := box17503_3_gram550_run0Rows.map Grid.ofRows
private theorem box17503_3_gram550_run0_eq : (box17503_3_gram549_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a493817251a94191a8a985954375a154a1a25151a851989543a38193814381)) = box17503_3_gram550_run0 := by decide +kernel

private def box17503_3_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram550_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a493817251a94191a8a985954375a1))).map Grid.toRows)
private def box17503_3_gram550_run8 : Option (Grid 11) := box17503_3_gram550_run8Rows.map Grid.ofRows
private theorem box17503_3_gram550_run8_eq : (box17503_3_gram550_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a493817251a94191a8a985954375a1)) = box17503_3_gram550_run8 := by decide +kernel

private def box17503_3_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram550_run8.bind (run row17503Orientation.signs 5 0x321032a921a9927697a4))).map Grid.toRows)
private def box17503_3_gram550_run16 : Option (Grid 11) := box17503_3_gram550_run16Rows.map Grid.ofRows
private theorem box17503_3_gram550_run16_eq : (box17503_3_gram550_run8.bind (run row17503Orientation.signs 5 0x321032a921a9927697a4)) = box17503_3_gram550_run16 := by decide +kernel

private theorem box17503_3_gram550_run : box17503_3_gram549_left.bind (run row17503Orientation.signs 21 0x321032a921a9927697a491a493817251a94191a8a985954375a154a1a25151a851989543a38193814381) = box17503_3_gram550_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a9927697a491a493817251a94191a8a985954375a154a1a25151a851989543a38193814381 box17503_3_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9927697a491a493817251a94191a8a985954375a1 box17503_3_gram550_run8_eq (box17503_3_gram550_run16_eq))

def box17503_3_gram550 : Tree 11 := .close 21 0x321032a921a9927697a491a493817251a94191a8a985954375a154a1a25151a851989543a38193814381
private theorem box17503_3_gram550_checked : box17503_3_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram550_run (by decide +kernel)

private def box17503_3_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram549_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381a041403191a851a884a14381a0818431))).map Grid.toRows)
private def box17503_3_gram551_run0 : Option (Grid 11) := box17503_3_gram551_run0Rows.map Grid.ofRows
private theorem box17503_3_gram551_run0_eq : (box17503_3_gram549_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381a041403191a851a884a14381a0818431)) = box17503_3_gram551_run0 := by decide +kernel

private def box17503_3_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram551_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381))).map Grid.toRows)
private def box17503_3_gram551_run8 : Option (Grid 11) := box17503_3_gram551_run8Rows.map Grid.ofRows
private theorem box17503_3_gram551_run8_eq : (box17503_3_gram551_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381)) = box17503_3_gram551_run8 := by decide +kernel

private def box17503_3_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram551_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a941a0414031))).map Grid.toRows)
private def box17503_3_gram551_run16 : Option (Grid 11) := box17503_3_gram551_run16Rows.map Grid.ofRows
private theorem box17503_3_gram551_run16_eq : (box17503_3_gram551_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a2517251a941a0414031)) = box17503_3_gram551_run16 := by decide +kernel

private def box17503_3_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram551_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_3_gram551_run24 : Option (Grid 11) := box17503_3_gram551_run24Rows.map Grid.ofRows
private theorem box17503_3_gram551_run24_eq : (box17503_3_gram551_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_3_gram551_run24 := by decide +kernel

private theorem box17503_3_gram551_run : box17503_3_gram549_right.bind (run row17503Orientation.signs 26 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381a041403191a851a884a14381a0818431) = box17503_3_gram551_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381a041403191a851a884a14381a0818431 box17503_3_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381 box17503_3_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a9927697a491a4a2517251a941a0414031 box17503_3_gram551_run16_eq (box17503_3_gram551_run24_eq)))

def box17503_3_gram551 : Tree 11 := .close 26 0xa21021a9927697a491a4a2517251a941a041403121a091a85198a985954354a193814381a041403191a851a884a14381a0818431
private theorem box17503_3_gram551_checked : box17503_3_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram549_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram551_run (by decide +kernel)

def box17503_3_gram549 : Tree 11 := .split 7 0x74a171a474a1745175a184a154a1 1 8 (183490397521799) box17503_3_gram550 box17503_3_gram551
private theorem box17503_3_gram549_checked : box17503_3_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram548_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram549_run box17503_3_gram549_left_eq box17503_3_gram549_right_eq box17503_3_gram550_checked box17503_3_gram551_checked

private def box17503_3_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram548_right.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a4504387a184a154a1a381))).map Grid.toRows)
private def box17503_3_gram552_run0 : Option (Grid 11) := box17503_3_gram552_run0Rows.map Grid.ofRows
private theorem box17503_3_gram552_run0_eq : (box17503_3_gram548_right.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a4504387a184a154a1a381)) = box17503_3_gram552_run0 := by decide +kernel

private def box17503_3_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run0.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a8))).map Grid.toRows)
private def box17503_3_gram552_run8 : Option (Grid 11) := box17503_3_gram552_run8Rows.map Grid.ofRows
private theorem box17503_3_gram552_run8_eq : (box17503_3_gram552_run0.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a8)) = box17503_3_gram552_run8 := by decide +kernel

private def box17503_3_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run8.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a1))).map Grid.toRows)
private def box17503_3_gram552_run16 : Option (Grid 11) := box17503_3_gram552_run16Rows.map Grid.ofRows
private theorem box17503_3_gram552_run16_eq : (box17503_3_gram552_run8.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a1)) = box17503_3_gram552_run16 := by decide +kernel

private def box17503_3_gram552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run16.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4))).map Grid.toRows)
private def box17503_3_gram552_run24 : Option (Grid 11) := box17503_3_gram552_run24Rows.map Grid.ofRows
private theorem box17503_3_gram552_run24_eq : (box17503_3_gram552_run16.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4)) = box17503_3_gram552_run24 := by decide +kernel

private def box17503_3_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run24.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a251))).map Grid.toRows)
private def box17503_3_gram552_run32 : Option (Grid 11) := box17503_3_gram552_run32Rows.map Grid.ofRows
private theorem box17503_3_gram552_run32_eq : (box17503_3_gram552_run24.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a251)) = box17503_3_gram552_run32 := by decide +kernel

private def box17503_3_gram552_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run32.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a69772969276))).map Grid.toRows)
private def box17503_3_gram552_run40 : Option (Grid 11) := box17503_3_gram552_run40Rows.map Grid.ofRows
private theorem box17503_3_gram552_run40_eq : (box17503_3_gram552_run32.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130321061a921a951985098a69772969276)) = box17503_3_gram552_run40 := by decide +kernel

private def box17503_3_gram552_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run40.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130))).map Grid.toRows)
private def box17503_3_gram552_run48 : Option (Grid 11) := box17503_3_gram552_run48Rows.map Grid.ofRows
private theorem box17503_3_gram552_run48_eq : (box17503_3_gram552_run40.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a271a251725190312130)) = box17503_3_gram552_run48 := by decide +kernel

private def box17503_3_gram552_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram552_run48.bind (run row17503Orientation.signs 3 0x907297627062))).map Grid.toRows)
private def box17503_3_gram552_run56 : Option (Grid 11) := box17503_3_gram552_run56Rows.map Grid.ofRows
private theorem box17503_3_gram552_run56_eq : (box17503_3_gram552_run48.bind (run row17503Orientation.signs 3 0x907297627062)) = box17503_3_gram552_run56 := by decide +kernel

private theorem box17503_3_gram552_run : box17503_3_gram548_right.bind (run row17503Orientation.signs 59 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a4504387a184a154a1a381) = box17503_3_gram552_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a4504387a184a154a1a381 box17503_3_gram552_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a8 box17503_3_gram552_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a1 box17503_3_gram552_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4 box17503_3_gram552_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a251 box17503_3_gram552_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x907297627062605292a16571a271a251725190312130321061a921a951985098a69772969276 box17503_3_gram552_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x907297627062605292a16571a271a251725190312130 box17503_3_gram552_run48_eq (box17503_3_gram552_run56_eq)))))))

def box17503_3_gram552 : Tree 11 := .close 59 0x907297627062605292a16571a271a251725190312130321061a921a951985098a6977296927691a46194905297a175a192a19381a2517251a941903195a891a85198a98591a4a94195a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a4504387a184a154a1a381
private theorem box17503_3_gram552_checked : box17503_3_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram548_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram552_run (by decide +kernel)

def box17503_3_gram548 : Tree 11 := .split 8 0x4031438175a853a891a851a8a28584a1 1 10 (105890682301289) box17503_3_gram549 box17503_3_gram552
private theorem box17503_3_gram548_checked : box17503_3_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram547_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram548_run box17503_3_gram548_left_eq box17503_3_gram548_right_eq box17503_3_gram549_checked box17503_3_gram552_checked

private def box17503_3_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram547_right.bind (run row17503Orientation.signs 3 0x75a175a851a8))).map Grid.toRows)
private def box17503_3_gram553_run0 : Option (Grid 11) := box17503_3_gram553_run0Rows.map Grid.ofRows
private theorem box17503_3_gram553_run0_eq : (box17503_3_gram547_right.bind (run row17503Orientation.signs 3 0x75a175a851a8)) = box17503_3_gram553_run0 := by decide +kernel

private theorem box17503_3_gram553_run : box17503_3_gram547_right.bind (run row17503Orientation.signs 3 0x75a175a851a8) = box17503_3_gram553_run0 :=
  box17503_3_gram553_run0_eq

private def box17503_3_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram553_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram553_left : Option (Grid 11) := box17503_3_gram553_leftRows.map Grid.ofRows
private theorem box17503_3_gram553_left_eq : splitChild? row17503Orientation.signs box17503_3_gram553_run0 0 0 1 10 (105890682301289) false = box17503_3_gram553_left := by decide +kernel

private def box17503_3_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram553_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram553_right : Option (Grid 11) := box17503_3_gram553_rightRows.map Grid.ofRows
private theorem box17503_3_gram553_right_eq : splitChild? row17503Orientation.signs box17503_3_gram553_run0 0 0 1 10 (105890682301289) true = box17503_3_gram553_right := by decide +kernel

private def box17503_3_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram553_left.bind (run row17503Orientation.signs 8 0x504374a1403171a474a14381745153a851a875a184a154a1))).map Grid.toRows)
private def box17503_3_gram554_run0 : Option (Grid 11) := box17503_3_gram554_run0Rows.map Grid.ofRows
private theorem box17503_3_gram554_run0_eq : (box17503_3_gram553_left.bind (run row17503Orientation.signs 8 0x504374a1403171a474a14381745153a851a875a184a154a1)) = box17503_3_gram554_run0 := by decide +kernel

private def box17503_3_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram554_run0.bind (run row17503Orientation.signs 4 0x504374a1403171a4))).map Grid.toRows)
private def box17503_3_gram554_run8 : Option (Grid 11) := box17503_3_gram554_run8Rows.map Grid.ofRows
private theorem box17503_3_gram554_run8_eq : (box17503_3_gram554_run0.bind (run row17503Orientation.signs 4 0x504374a1403171a4)) = box17503_3_gram554_run8 := by decide +kernel

private theorem box17503_3_gram554_run : box17503_3_gram553_left.bind (run row17503Orientation.signs 12 0x504374a1403171a474a14381745153a851a875a184a154a1) = box17503_3_gram554_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504374a1403171a474a14381745153a851a875a184a154a1 box17503_3_gram554_run0_eq (box17503_3_gram554_run8_eq)

private def box17503_3_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram554_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram554_left : Option (Grid 11) := box17503_3_gram554_leftRows.map Grid.ofRows
private theorem box17503_3_gram554_left_eq : splitChild? row17503Orientation.signs box17503_3_gram554_run8 0 0 1 8 (183490397521799) false = box17503_3_gram554_left := by decide +kernel

private def box17503_3_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram554_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram554_right : Option (Grid 11) := box17503_3_gram554_rightRows.map Grid.ofRows
private theorem box17503_3_gram554_right_eq : splitChild? row17503Orientation.signs box17503_3_gram554_run8 0 0 1 8 (183490397521799) true = box17503_3_gram554_right := by decide +kernel

private def box17503_3_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram554_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a887a175a1a081a25151a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_3_gram555_run0 : Option (Grid 11) := box17503_3_gram555_run0Rows.map Grid.ofRows
private theorem box17503_3_gram555_run0_eq : (box17503_3_gram554_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a887a175a1a081a25151a8918487a3a08384a1a3818031)) = box17503_3_gram555_run0 := by decide +kernel

private def box17503_3_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram555_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a887a175a1a081))).map Grid.toRows)
private def box17503_3_gram555_run8 : Option (Grid 11) := box17503_3_gram555_run8Rows.map Grid.ofRows
private theorem box17503_3_gram555_run8_eq : (box17503_3_gram555_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a887a175a1a081)) = box17503_3_gram555_run8 := by decide +kernel

private def box17503_3_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram555_run8.bind (run row17503Orientation.signs 4 0x927692a19781a251))).map Grid.toRows)
private def box17503_3_gram555_run16 : Option (Grid 11) := box17503_3_gram555_run16Rows.map Grid.ofRows
private theorem box17503_3_gram555_run16_eq : (box17503_3_gram555_run8.bind (run row17503Orientation.signs 4 0x927692a19781a251)) = box17503_3_gram555_run16 := by decide +kernel

private theorem box17503_3_gram555_run : box17503_3_gram554_left.bind (run row17503Orientation.signs 20 0x927692a19781a2517251a941873121a091a887a175a1a081a25151a8918487a3a08384a1a3818031) = box17503_3_gram555_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927692a19781a2517251a941873121a091a887a175a1a081a25151a8918487a3a08384a1a3818031 box17503_3_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927692a19781a2517251a941873121a091a887a175a1a081 box17503_3_gram555_run8_eq (box17503_3_gram555_run16_eq))

def box17503_3_gram555 : Tree 11 := .close 20 0x927692a19781a2517251a941873121a091a887a175a1a081a25151a8918487a3a08384a1a3818031
private theorem box17503_3_gram555_checked : box17503_3_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram555_run (by decide +kernel)

private def box17503_3_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram554_right.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a891a851a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_3_gram556_run0 : Option (Grid 11) := box17503_3_gram556_run0Rows.map Grid.ofRows
private theorem box17503_3_gram556_run0_eq : (box17503_3_gram554_right.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a891a851a884a1a3814381a08184318031)) = box17503_3_gram556_run0 := by decide +kernel

private def box17503_3_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram556_run0.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a8))).map Grid.toRows)
private def box17503_3_gram556_run8 : Option (Grid 11) := box17503_3_gram556_run8Rows.map Grid.ofRows
private theorem box17503_3_gram556_run8_eq : (box17503_3_gram556_run0.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a8)) = box17503_3_gram556_run8 := by decide +kernel

private def box17503_3_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram556_run8.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985))).map Grid.toRows)
private def box17503_3_gram556_run16 : Option (Grid 11) := box17503_3_gram556_run16Rows.map Grid.ofRows
private theorem box17503_3_gram556_run16_eq : (box17503_3_gram556_run8.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985)) = box17503_3_gram556_run16 := by decide +kernel

private def box17503_3_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram556_run16.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a041))).map Grid.toRows)
private def box17503_3_gram556_run24 : Option (Grid 11) := box17503_3_gram556_run24Rows.map Grid.ofRows
private theorem box17503_3_gram556_run24_eq : (box17503_3_gram556_run16.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a041)) = box17503_3_gram556_run24 := by decide +kernel

private def box17503_3_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram556_run24.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276))).map Grid.toRows)
private def box17503_3_gram556_run32 : Option (Grid 11) := box17503_3_gram556_run32Rows.map Grid.ofRows
private theorem box17503_3_gram556_run32_eq : (box17503_3_gram556_run24.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276)) = box17503_3_gram556_run32 := by decide +kernel

private def box17503_3_gram556_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram556_run32.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a9415321))).map Grid.toRows)
private def box17503_3_gram556_run40 : Option (Grid 11) := box17503_3_gram556_run40Rows.map Grid.ofRows
private theorem box17503_3_gram556_run40_eq : (box17503_3_gram556_run32.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2513251a9415321)) = box17503_3_gram556_run40 := by decide +kernel

private theorem box17503_3_gram556_run : box17503_3_gram554_right.bind (run row17503Orientation.signs 48 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a891a851a884a1a3814381a08184318031) = box17503_3_gram556_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a891a851a884a1a3814381a08184318031 box17503_3_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a8 box17503_3_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985 box17503_3_gram556_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a041 box17503_3_gram556_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276 box17503_3_gram556_run32_eq (box17503_3_gram556_run40_eq)))))

def box17503_3_gram556 : Tree 11 := .close 48 0x953292a1a2919381a2513251a941532121305120a210321021a991a850a89276a98597a491a492a1a2517251a941a0414031215095a891a851a850a85198a985954354a193814381a941a041403153a891a851a884a1a3814381a08184318031
private theorem box17503_3_gram556_checked : box17503_3_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram556_run (by decide +kernel)

def box17503_3_gram554 : Tree 11 := .split 12 0x504374a1403171a474a14381745153a851a875a184a154a1 1 8 (183490397521799) box17503_3_gram555 box17503_3_gram556
private theorem box17503_3_gram554_checked : box17503_3_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram553_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram554_run box17503_3_gram554_left_eq box17503_3_gram554_right_eq box17503_3_gram555_checked box17503_3_gram556_checked

private def box17503_3_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram553_right.bind (run row17503Orientation.signs 8 0x53a875a1a37171a474a154a17451503153a891a851a891a451a484a154a1a371))).map Grid.toRows)
private def box17503_3_gram557_run0 : Option (Grid 11) := box17503_3_gram557_run0Rows.map Grid.ofRows
private theorem box17503_3_gram557_run0_eq : (box17503_3_gram553_right.bind (run row17503Orientation.signs 8 0x53a875a1a37171a474a154a17451503153a891a851a891a451a484a154a1a371)) = box17503_3_gram557_run0 := by decide +kernel

private def box17503_3_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram557_run0.bind (run row17503Orientation.signs 8 0x53a875a1a37171a474a154a174515031))).map Grid.toRows)
private def box17503_3_gram557_run8 : Option (Grid 11) := box17503_3_gram557_run8Rows.map Grid.ofRows
private theorem box17503_3_gram557_run8_eq : (box17503_3_gram557_run0.bind (run row17503Orientation.signs 8 0x53a875a1a37171a474a154a174515031)) = box17503_3_gram557_run8 := by decide +kernel

private theorem box17503_3_gram557_run : box17503_3_gram553_right.bind (run row17503Orientation.signs 16 0x53a875a1a37171a474a154a17451503153a891a851a891a451a484a154a1a371) = box17503_3_gram557_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x53a875a1a37171a474a154a17451503153a891a851a891a451a484a154a1a371 box17503_3_gram557_run0_eq (box17503_3_gram557_run8_eq)

private def box17503_3_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram557_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram557_left : Option (Grid 11) := box17503_3_gram557_leftRows.map Grid.ofRows
private theorem box17503_3_gram557_left_eq : splitChild? row17503Orientation.signs box17503_3_gram557_run8 0 0 1 8 (183490397521799) false = box17503_3_gram557_left := by decide +kernel

private def box17503_3_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram557_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram557_right : Option (Grid 11) := box17503_3_gram557_rightRows.map Grid.ofRows
private theorem box17503_3_gram557_right_eq : splitChild? row17503Orientation.signs box17503_3_gram557_run8 0 0 1 8 (183490397521799) true = box17503_3_gram557_right := by decide +kernel

private def box17503_3_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram557_left.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a2517251a94191a851a8a985954393814381))).map Grid.toRows)
private def box17503_3_gram558_run0 : Option (Grid 11) := box17503_3_gram558_run0Rows.map Grid.ofRows
private theorem box17503_3_gram558_run0_eq : (box17503_3_gram557_left.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a2517251a94191a851a8a985954393814381)) = box17503_3_gram558_run0 := by decide +kernel

private def box17503_3_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram558_run0.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a251))).map Grid.toRows)
private def box17503_3_gram558_run8 : Option (Grid 11) := box17503_3_gram558_run8Rows.map Grid.ofRows
private theorem box17503_3_gram558_run8_eq : (box17503_3_gram558_run0.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a251)) = box17503_3_gram558_run8 := by decide +kernel

private def box17503_3_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram558_run8.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a17251a94191a872969276))).map Grid.toRows)
private def box17503_3_gram558_run16 : Option (Grid 11) := box17503_3_gram558_run16Rows.map Grid.ofRows
private theorem box17503_3_gram558_run16_eq : (box17503_3_gram558_run8.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a17251a94191a872969276)) = box17503_3_gram558_run16 := by decide +kernel

private def box17503_3_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram558_run16.bind (run row17503Orientation.signs 5 0x21a7a297219772969276))).map Grid.toRows)
private def box17503_3_gram558_run24 : Option (Grid 11) := box17503_3_gram558_run24Rows.map Grid.ofRows
private theorem box17503_3_gram558_run24_eq : (box17503_3_gram558_run16.bind (run row17503Orientation.signs 5 0x21a7a297219772969276)) = box17503_3_gram558_run24 := by decide +kernel

private theorem box17503_3_gram558_run : box17503_3_gram557_left.bind (run row17503Orientation.signs 29 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a2517251a94191a851a8a985954393814381) = box17503_3_gram558_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a2517251a94191a851a8a985954393814381 box17503_3_gram558_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a251 box17503_3_gram558_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7a297219772969276976297a192a17251a94191a872969276 box17503_3_gram558_run16_eq (box17503_3_gram558_run24_eq)))

def box17503_3_gram558 : Tree 11 := .close 29 0x21a7a297219772969276976297a192a17251a94191a872969276a98597a491a4954375a154a192a1a2517251a94191a851a8a985954393814381
private theorem box17503_3_gram558_checked : box17503_3_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram557_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram558_run (by decide +kernel)

private def box17503_3_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram557_right.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8a985954370a193814381a08184318031))).map Grid.toRows)
private def box17503_3_gram559_run0 : Option (Grid 11) := box17503_3_gram559_run0Rows.map Grid.ofRows
private theorem box17503_3_gram559_run0_eq : (box17503_3_gram557_right.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8a985954370a193814381a08184318031)) = box17503_3_gram559_run0 := by decide +kernel

private def box17503_3_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram559_run0.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8))).map Grid.toRows)
private def box17503_3_gram559_run8 : Option (Grid 11) := box17503_3_gram559_run8Rows.map Grid.ofRows
private theorem box17503_3_gram559_run8_eq : (box17503_3_gram559_run0.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8)) = box17503_3_gram559_run8 := by decide +kernel

private def box17503_3_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram559_run8.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a861985198a697a985))).map Grid.toRows)
private def box17503_3_gram559_run16 : Option (Grid 11) := box17503_3_gram559_run16Rows.map Grid.ofRows
private theorem box17503_3_gram559_run16_eq : (box17503_3_gram559_run8.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a861985198a697a985)) = box17503_3_gram559_run16 := by decide +kernel

private def box17503_3_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram559_run16.bind (run row17503Orientation.signs 5 0x9076605297a16571a941))).map Grid.toRows)
private def box17503_3_gram559_run24 : Option (Grid 11) := box17503_3_gram559_run24Rows.map Grid.ofRows
private theorem box17503_3_gram559_run24_eq : (box17503_3_gram559_run16.bind (run row17503Orientation.signs 5 0x9076605297a16571a941)) = box17503_3_gram559_run24 := by decide +kernel

private theorem box17503_3_gram559_run : box17503_3_gram557_right.bind (run row17503Orientation.signs 29 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8a985954370a193814381a08184318031) = box17503_3_gram559_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8a985954370a193814381a08184318031 box17503_3_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8 box17503_3_gram559_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9076605297a16571a9419031612061a991a861985198a697a985 box17503_3_gram559_run16_eq (box17503_3_gram559_run24_eq)))

def box17503_3_gram559 : Tree 11 := .close 29 0x9076605297a16571a9419031612061a991a861985198a697a98597a491a4954360529381a94191a850a8a985954370a193814381a08184318031
private theorem box17503_3_gram559_checked : box17503_3_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram559_run (by decide +kernel)

def box17503_3_gram557 : Tree 11 := .split 16 0x53a875a1a37171a474a154a17451503153a891a851a891a451a484a154a1a371 1 8 (183490397521799) box17503_3_gram558 box17503_3_gram559
private theorem box17503_3_gram557_checked : box17503_3_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram553_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram557_run box17503_3_gram557_left_eq box17503_3_gram557_right_eq box17503_3_gram558_checked box17503_3_gram559_checked

def box17503_3_gram553 : Tree 11 := .split 3 0x75a175a851a8 1 10 (105890682301289) box17503_3_gram554 box17503_3_gram557
private theorem box17503_3_gram553_checked : box17503_3_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram547_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram553_run box17503_3_gram553_left_eq box17503_3_gram553_right_eq box17503_3_gram554_checked box17503_3_gram557_checked

def box17503_3_gram547 : Tree 11 := .split 1 0x8431 8 10 (-105890682301291) box17503_3_gram548 box17503_3_gram553
private theorem box17503_3_gram547_checked : box17503_3_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram547_run box17503_3_gram547_left_eq box17503_3_gram547_right_eq box17503_3_gram548_checked box17503_3_gram553_checked

def box17503_3_gram533 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram534 box17503_3_gram547
theorem box17503_3_gram533_checked : box17503_3_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram513_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram533_run box17503_3_gram533_left_eq box17503_3_gram533_right_eq box17503_3_gram534_checked box17503_3_gram547_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
