module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram884_run : box17503_5_gram858_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram858_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram858_right

private def box17503_5_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram858_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram884_left : Option (Grid 11) := box17503_5_gram884_leftRows.map Grid.ofRows
private theorem box17503_5_gram884_left_eq : splitChild? row17503Orientation.signs box17503_5_gram858_right 0 0 1 8 (172069478299726) false = box17503_5_gram884_left := by decide +kernel

private def box17503_5_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram858_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram884_right : Option (Grid 11) := box17503_5_gram884_rightRows.map Grid.ofRows
private theorem box17503_5_gram884_right_eq : splitChild? row17503Orientation.signs box17503_5_gram858_right 0 0 1 8 (172069478299726) true = box17503_5_gram884_right := by decide +kernel

private def box17503_5_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram884_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram885_run0 : Option (Grid 11) := box17503_5_gram885_run0Rows.map Grid.ofRows
private theorem box17503_5_gram885_run0_eq : (box17503_5_gram884_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram885_run0 := by decide +kernel

private theorem box17503_5_gram885_run : box17503_5_gram884_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram885_run0 :=
  box17503_5_gram885_run0_eq

private def box17503_5_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram885_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram885_left : Option (Grid 11) := box17503_5_gram885_leftRows.map Grid.ofRows
private theorem box17503_5_gram885_left_eq : splitChild? row17503Orientation.signs box17503_5_gram885_run0 0 0 1 10 (132957403678015) false = box17503_5_gram885_left := by decide +kernel

private def box17503_5_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram885_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram885_right : Option (Grid 11) := box17503_5_gram885_rightRows.map Grid.ofRows
private theorem box17503_5_gram885_right_eq : splitChild? row17503Orientation.signs box17503_5_gram885_run0 0 0 1 10 (132957403678015) true = box17503_5_gram885_right := by decide +kernel

private def box17503_5_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram885_left.bind (run row17503Orientation.signs 7 0x54a1a08151a8a08340a1a381a371))).map Grid.toRows)
private def box17503_5_gram886_run0 : Option (Grid 11) := box17503_5_gram886_run0Rows.map Grid.ofRows
private theorem box17503_5_gram886_run0_eq : (box17503_5_gram885_left.bind (run row17503Orientation.signs 7 0x54a1a08151a8a08340a1a381a371)) = box17503_5_gram886_run0 := by decide +kernel

private theorem box17503_5_gram886_run : box17503_5_gram885_left.bind (run row17503Orientation.signs 7 0x54a1a08151a8a08340a1a381a371) = box17503_5_gram886_run0 :=
  box17503_5_gram886_run0_eq

private def box17503_5_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram886_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram886_left : Option (Grid 11) := box17503_5_gram886_leftRows.map Grid.ofRows
private theorem box17503_5_gram886_left_eq : splitChild? row17503Orientation.signs box17503_5_gram886_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram886_left := by decide +kernel

private def box17503_5_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram886_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram886_right : Option (Grid 11) := box17503_5_gram886_rightRows.map Grid.ofRows
private theorem box17503_5_gram886_right_eq : splitChild? row17503Orientation.signs box17503_5_gram886_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram886_right := by decide +kernel

private def box17503_5_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram886_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28582a0a285904182a04081a25151a884a1))).map Grid.toRows)
private def box17503_5_gram887_run0 : Option (Grid 11) := box17503_5_gram887_run0Rows.map Grid.ofRows
private theorem box17503_5_gram887_run0_eq : (box17503_5_gram886_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28582a0a285904182a04081a25151a884a1)) = box17503_5_gram887_run0 := by decide +kernel

private def box17503_5_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram887_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a053a8a285))).map Grid.toRows)
private def box17503_5_gram887_run8 : Option (Grid 11) := box17503_5_gram887_run8Rows.map Grid.ofRows
private theorem box17503_5_gram887_run8_eq : (box17503_5_gram887_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a053a8a285)) = box17503_5_gram887_run8 := by decide +kernel

private theorem box17503_5_gram887_run : box17503_5_gram886_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a053a8a28582a0a285904182a04081a25151a884a1) = box17503_5_gram887_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a053a8a28582a0a285904182a04081a25151a884a1 box17503_5_gram887_run0_eq (box17503_5_gram887_run8_eq)

private def box17503_5_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram887_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram887_left : Option (Grid 11) := box17503_5_gram887_leftRows.map Grid.ofRows
private theorem box17503_5_gram887_left_eq : splitChild? row17503Orientation.signs box17503_5_gram887_run8 0 0 1 8 (159705755286427) false = box17503_5_gram887_left := by decide +kernel

private def box17503_5_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram887_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram887_right : Option (Grid 11) := box17503_5_gram887_rightRows.map Grid.ofRows
private theorem box17503_5_gram887_right_eq : splitChild? row17503Orientation.signs box17503_5_gram887_run8 0 0 1 8 (159705755286427) true = box17503_5_gram887_right := by decide +kernel

private def box17503_5_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram887_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a050a891849183954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_5_gram888_run0 : Option (Grid 11) := box17503_5_gram888_run0Rows.map Grid.ofRows
private theorem box17503_5_gram888_run0_eq : (box17503_5_gram887_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a050a891849183954384a140a193814381a0818031)) = box17503_5_gram888_run0 := by decide +kernel

private def box17503_5_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram888_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a050a89184))).map Grid.toRows)
private def box17503_5_gram888_run8 : Option (Grid 11) := box17503_5_gram888_run8Rows.map Grid.ofRows
private theorem box17503_5_gram888_run8_eq : (box17503_5_gram888_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a050a89184)) = box17503_5_gram888_run8 := by decide +kernel

private theorem box17503_5_gram888_run : box17503_5_gram887_left.bind (run row17503Orientation.signs 15 0x8094905292a1a98121a050a891849183954384a140a193814381a0818031) = box17503_5_gram888_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a98121a050a891849183954384a140a193814381a0818031 box17503_5_gram888_run0_eq (box17503_5_gram888_run8_eq)

def box17503_5_gram888 : Tree 11 := .close 15 0x8094905292a1a98121a050a891849183954384a140a193814381a0818031
private theorem box17503_5_gram888_checked : box17503_5_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram887_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram888_run (by decide +kernel)

private def box17503_5_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram887_right.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a891849183954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_5_gram889_run0 : Option (Grid 11) := box17503_5_gram889_run0Rows.map Grid.ofRows
private theorem box17503_5_gram889_run0_eq : (box17503_5_gram887_right.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a891849183954384a140a193814381a0818031)) = box17503_5_gram889_run0 := by decide +kernel

private def box17503_5_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram889_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a89184))).map Grid.toRows)
private def box17503_5_gram889_run8 : Option (Grid 11) := box17503_5_gram889_run8Rows.map Grid.ofRows
private theorem box17503_5_gram889_run8_eq : (box17503_5_gram889_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a89184)) = box17503_5_gram889_run8 := by decide +kernel

private def box17503_5_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram889_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a1))).map Grid.toRows)
private def box17503_5_gram889_run16 : Option (Grid 11) := box17503_5_gram889_run16Rows.map Grid.ofRows
private theorem box17503_5_gram889_run16_eq : (box17503_5_gram889_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a1)) = box17503_5_gram889_run16 := by decide +kernel

private def box17503_5_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram889_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a920))).map Grid.toRows)
private def box17503_5_gram889_run24 : Option (Grid 11) := box17503_5_gram889_run24Rows.map Grid.ofRows
private theorem box17503_5_gram889_run24_eq : (box17503_5_gram889_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a140a1a041a940a920)) = box17503_5_gram889_run24 := by decide +kernel

private def box17503_5_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram889_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram889_run32 : Option (Grid 11) := box17503_5_gram889_run32Rows.map Grid.ofRows
private theorem box17503_5_gram889_run32_eq : (box17503_5_gram889_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram889_run32 := by decide +kernel

private theorem box17503_5_gram889_run : box17503_5_gram887_right.bind (run row17503Orientation.signs 33 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a891849183954384a140a193814381a0818031) = box17503_5_gram889_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a891849183954384a140a193814381a0818031 box17503_5_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a89184 box17503_5_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a1 box17503_5_gram889_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9052504292a190a150a140a1a041a940a920 box17503_5_gram889_run24_eq (box17503_5_gram889_run32_eq))))

def box17503_5_gram889 : Tree 11 := .close 33 0x9052504292a190a150a140a1a041a940a92042984098a285928590849543905254a192a1a981938182a021a051a850a891849183954384a140a193814381a0818031
private theorem box17503_5_gram889_checked : box17503_5_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram887_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram889_run (by decide +kernel)

def box17503_5_gram887 : Tree 11 := .split 14 0xa28582a0a28582a053a8a28582a0a285904182a04081a25151a884a1 1 8 (159705755286427) box17503_5_gram888 box17503_5_gram889
private theorem box17503_5_gram887_checked : box17503_5_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram886_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram887_run box17503_5_gram887_left_eq box17503_5_gram887_right_eq box17503_5_gram888_checked box17503_5_gram889_checked

private def box17503_5_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram886_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251425175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram890_run0 : Option (Grid 11) := box17503_5_gram890_run0Rows.map Grid.ofRows
private theorem box17503_5_gram890_run0_eq : (box17503_5_gram886_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251425175a851a8918487a384a1a381a081)) = box17503_5_gram890_run0 := by decide +kernel

private def box17503_5_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram890_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251))).map Grid.toRows)
private def box17503_5_gram890_run8 : Option (Grid 11) := box17503_5_gram890_run8Rows.map Grid.ofRows
private theorem box17503_5_gram890_run8_eq : (box17503_5_gram890_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251)) = box17503_5_gram890_run8 := by decide +kernel

private def box17503_5_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram890_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28591839381a37182a075a8a087))).map Grid.toRows)
private def box17503_5_gram890_run16 : Option (Grid 11) := box17503_5_gram890_run16Rows.map Grid.ofRows
private theorem box17503_5_gram890_run16_eq : (box17503_5_gram890_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a28591839381a37182a075a8a087)) = box17503_5_gram890_run16 := by decide +kernel

private def box17503_5_gram890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram890_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_5_gram890_run24 : Option (Grid 11) := box17503_5_gram890_run24Rows.map Grid.ofRows
private theorem box17503_5_gram890_run24_eq : (box17503_5_gram890_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_5_gram890_run24 := by decide +kernel

private theorem box17503_5_gram890_run : box17503_5_gram886_right.bind (run row17503Orientation.signs 28 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251425175a851a8918487a384a1a381a081) = box17503_5_gram890_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251425175a851a8918487a384a1a381a081 box17503_5_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251 box17503_5_gram890_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a053a8a28591839381a37182a075a8a087 box17503_5_gram890_run16_eq (box17503_5_gram890_run24_eq)))

private def box17503_5_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram890_run24 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram890_left : Option (Grid 11) := box17503_5_gram890_leftRows.map Grid.ofRows
private theorem box17503_5_gram890_left_eq : splitChild? row17503Orientation.signs box17503_5_gram890_run24 0 0 1 8 (159705755286427) false = box17503_5_gram890_left := by decide +kernel

private def box17503_5_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram890_run24 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram890_right : Option (Grid 11) := box17503_5_gram890_rightRows.map Grid.ofRows
private theorem box17503_5_gram890_right_eq : splitChild? row17503Orientation.signs box17503_5_gram890_run24 0 0 1 8 (159705755286427) true = box17503_5_gram890_right := by decide +kernel

private def box17503_5_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram890_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927692857285954387a184a1978193814381))).map Grid.toRows)
private def box17503_5_gram891_run0 : Option (Grid 11) := box17503_5_gram891_run0Rows.map Grid.ofRows
private theorem box17503_5_gram891_run0_eq : (box17503_5_gram890_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927692857285954387a184a1978193814381)) = box17503_5_gram891_run0 := by decide +kernel

private def box17503_5_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram891_run0.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_5_gram891_run8 : Option (Grid 11) := box17503_5_gram891_run8Rows.map Grid.ofRows
private theorem box17503_5_gram891_run8_eq : (box17503_5_gram891_run0.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_5_gram891_run8 := by decide +kernel

private theorem box17503_5_gram891_run : box17503_5_gram890_left.bind (run row17503Orientation.signs 13 0x429882a742a77296927692857285954387a184a1978193814381) = box17503_5_gram891_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x429882a742a77296927692857285954387a184a1978193814381 box17503_5_gram891_run0_eq (box17503_5_gram891_run8_eq)

def box17503_5_gram891 : Tree 11 := .close 13 0x429882a742a77296927692857285954387a184a1978193814381
private theorem box17503_5_gram891_checked : box17503_5_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram890_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram891_run (by decide +kernel)

private def box17503_5_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram890_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a051a8918384a1a0818031))).map Grid.toRows)
private def box17503_5_gram892_run0 : Option (Grid 11) := box17503_5_gram892_run0Rows.map Grid.ofRows
private theorem box17503_5_gram892_run0_eq : (box17503_5_gram890_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a051a8918384a1a0818031)) = box17503_5_gram892_run0 := by decide +kernel

private def box17503_5_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram892_run0.bind (run row17503Orientation.signs 7 0x92769285954354a1978193814381))).map Grid.toRows)
private def box17503_5_gram892_run8 : Option (Grid 11) := box17503_5_gram892_run8Rows.map Grid.ofRows
private theorem box17503_5_gram892_run8_eq : (box17503_5_gram892_run0.bind (run row17503Orientation.signs 7 0x92769285954354a1978193814381)) = box17503_5_gram892_run8 := by decide +kernel

private theorem box17503_5_gram892_run : box17503_5_gram890_right.bind (run row17503Orientation.signs 15 0x92769285954354a1978193814381725182a021a051a8918384a1a0818031) = box17503_5_gram892_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x92769285954354a1978193814381725182a021a051a8918384a1a0818031 box17503_5_gram892_run0_eq (box17503_5_gram892_run8_eq)

def box17503_5_gram892 : Tree 11 := .close 15 0x92769285954354a1978193814381725182a021a051a8918384a1a0818031
private theorem box17503_5_gram892_checked : box17503_5_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram890_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram892_run (by decide +kernel)

def box17503_5_gram890 : Tree 11 := .split 28 0xa28582a0a28582a053a8a28591839381a37182a075a8a08771a4918387a175a174a154a17451a251425175a851a8918487a384a1a381a081 1 8 (159705755286427) box17503_5_gram891 box17503_5_gram892
private theorem box17503_5_gram890_checked : box17503_5_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram886_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram890_run box17503_5_gram890_left_eq box17503_5_gram890_right_eq box17503_5_gram891_checked box17503_5_gram892_checked

def box17503_5_gram886 : Tree 11 := .split 7 0x54a1a08151a8a08340a1a381a371 8 10 (-56349978900045) box17503_5_gram887 box17503_5_gram890
private theorem box17503_5_gram886_checked : box17503_5_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram885_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram886_run box17503_5_gram886_left_eq box17503_5_gram886_right_eq box17503_5_gram887_checked box17503_5_gram890_checked

private def box17503_5_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram885_right.bind (run row17503Orientation.signs 6 0x9031938191a4a083a381a041))).map Grid.toRows)
private def box17503_5_gram893_run0 : Option (Grid 11) := box17503_5_gram893_run0Rows.map Grid.ofRows
private theorem box17503_5_gram893_run0_eq : (box17503_5_gram885_right.bind (run row17503Orientation.signs 6 0x9031938191a4a083a381a041)) = box17503_5_gram893_run0 := by decide +kernel

private theorem box17503_5_gram893_run : box17503_5_gram885_right.bind (run row17503Orientation.signs 6 0x9031938191a4a083a381a041) = box17503_5_gram893_run0 :=
  box17503_5_gram893_run0_eq

private def box17503_5_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram893_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram893_left : Option (Grid 11) := box17503_5_gram893_leftRows.map Grid.ofRows
private theorem box17503_5_gram893_left_eq : splitChild? row17503Orientation.signs box17503_5_gram893_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram893_left := by decide +kernel

private def box17503_5_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram893_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram893_right : Option (Grid 11) := box17503_5_gram893_rightRows.map Grid.ofRows
private theorem box17503_5_gram893_right_eq : splitChild? row17503Orientation.signs box17503_5_gram893_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram893_right := by decide +kernel

private def box17503_5_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram893_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_5_gram894_run0 : Option (Grid 11) := box17503_5_gram894_run0Rows.map Grid.ofRows
private theorem box17503_5_gram894_run0_eq : (box17503_5_gram893_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_5_gram894_run0 := by decide +kernel

private theorem box17503_5_gram894_run : box17503_5_gram893_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_5_gram894_run0 :=
  box17503_5_gram894_run0_eq

private def box17503_5_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram894_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram894_left : Option (Grid 11) := box17503_5_gram894_leftRows.map Grid.ofRows
private theorem box17503_5_gram894_left_eq : splitChild? row17503Orientation.signs box17503_5_gram894_run0 0 0 1 8 (159705755286427) false = box17503_5_gram894_left := by decide +kernel

private def box17503_5_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram894_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram894_right : Option (Grid 11) := box17503_5_gram894_rightRows.map Grid.ofRows
private theorem box17503_5_gram894_right_eq : splitChild? row17503Orientation.signs box17503_5_gram894_run0 0 0 1 8 (159705755286427) true = box17503_5_gram894_right := by decide +kernel

private def box17503_5_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram894_left.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram895_run0 : Option (Grid 11) := box17503_5_gram895_run0Rows.map Grid.ofRows
private theorem box17503_5_gram895_run0_eq : (box17503_5_gram894_left.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a89184918384a1a381a0818031)) = box17503_5_gram895_run0 := by decide +kernel

private def box17503_5_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram895_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_5_gram895_run8 : Option (Grid 11) := box17503_5_gram895_run8Rows.map Grid.ofRows
private theorem box17503_5_gram895_run8_eq : (box17503_5_gram895_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a8)) = box17503_5_gram895_run8 := by decide +kernel

private def box17503_5_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram895_run8.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_5_gram895_run16 : Option (Grid 11) := box17503_5_gram895_run16Rows.map Grid.ofRows
private theorem box17503_5_gram895_run16_eq : (box17503_5_gram895_run8.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_5_gram895_run16 := by decide +kernel

private theorem box17503_5_gram895_run : box17503_5_gram894_left.bind (run row17503Orientation.signs 18 0x409890529285954354a193814381408182a053a851a850a89184918384a1a381a0818031) = box17503_5_gram895_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409890529285954354a193814381408182a053a851a850a89184918384a1a381a0818031 box17503_5_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409890529285954354a193814381408182a053a8 box17503_5_gram895_run8_eq (box17503_5_gram895_run16_eq))

def box17503_5_gram895 : Tree 11 := .close 18 0x409890529285954354a193814381408182a053a851a850a89184918384a1a381a0818031
private theorem box17503_5_gram895_checked : box17503_5_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram894_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram895_run (by decide +kernel)

private def box17503_5_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram894_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381a94182a053a891a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram896_run0 : Option (Grid 11) := box17503_5_gram896_run0Rows.map Grid.ofRows
private theorem box17503_5_gram896_run0_eq : (box17503_5_gram894_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381a94182a053a891a884a1a381a0818031)) = box17503_5_gram896_run0 := by decide +kernel

private def box17503_5_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram896_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381))).map Grid.toRows)
private def box17503_5_gram896_run8 : Option (Grid 11) := box17503_5_gram896_run8Rows.map Grid.ofRows
private theorem box17503_5_gram896_run8_eq : (box17503_5_gram896_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381)) = box17503_5_gram896_run8 := by decide +kernel

private def box17503_5_gram896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram896_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a0))).map Grid.toRows)
private def box17503_5_gram896_run16 : Option (Grid 11) := box17503_5_gram896_run16Rows.map Grid.ofRows
private theorem box17503_5_gram896_run16_eq : (box17503_5_gram896_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a0)) = box17503_5_gram896_run16 := by decide +kernel

private theorem box17503_5_gram896_run : box17503_5_gram894_right.bind (run row17503Orientation.signs 24 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381a94182a053a891a884a1a381a0818031) = box17503_5_gram896_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381a94182a053a891a884a1a381a0818031 box17503_5_gram896_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381 box17503_5_gram896_run8_eq (box17503_5_gram896_run16_eq))

def box17503_5_gram896 : Tree 11 := .close 24 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381a94182a053a891a884a1a381a0818031
private theorem box17503_5_gram896_checked : box17503_5_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram894_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram896_run (by decide +kernel)

def box17503_5_gram894 : Tree 11 := .split 2 0xa25151a8 1 8 (159705755286427) box17503_5_gram895 box17503_5_gram896
private theorem box17503_5_gram894_checked : box17503_5_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram893_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram894_run box17503_5_gram894_left_eq box17503_5_gram894_right_eq box17503_5_gram895_checked box17503_5_gram896_checked

private def box17503_5_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram893_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_5_gram897_run0 : Option (Grid 11) := box17503_5_gram897_run0Rows.map Grid.ofRows
private theorem box17503_5_gram897_run0_eq : (box17503_5_gram893_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081)) = box17503_5_gram897_run0 := by decide +kernel

private def box17503_5_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram897_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_5_gram897_run8 : Option (Grid 11) := box17503_5_gram897_run8Rows.map Grid.ofRows
private theorem box17503_5_gram897_run8_eq : (box17503_5_gram897_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_5_gram897_run8 := by decide +kernel

private theorem box17503_5_gram897_run : box17503_5_gram893_right.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a28582a0a25151a8a081) = box17503_5_gram897_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a25151a8a081 box17503_5_gram897_run0_eq (box17503_5_gram897_run8_eq)

private def box17503_5_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram897_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram897_left : Option (Grid 11) := box17503_5_gram897_leftRows.map Grid.ofRows
private theorem box17503_5_gram897_left_eq : splitChild? row17503Orientation.signs box17503_5_gram897_run8 0 0 1 8 (159705755286427) false = box17503_5_gram897_left := by decide +kernel

private def box17503_5_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram897_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram897_right : Option (Grid 11) := box17503_5_gram897_rightRows.map Grid.ofRows
private theorem box17503_5_gram897_right_eq : splitChild? row17503Orientation.signs box17503_5_gram897_run8 0 0 1 8 (159705755286427) true = box17503_5_gram897_right := by decide +kernel

private def box17503_5_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram897_left.bind (run row17503Orientation.signs 8 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a891849084918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram898_run0 : Option (Grid 11) := box17503_5_gram898_run0Rows.map Grid.ofRows
private theorem box17503_5_gram898_run0_eq : (box17503_5_gram897_left.bind (run row17503Orientation.signs 8 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a891849084918384a140a1a381a0818031)) = box17503_5_gram898_run0 := by decide +kernel

private def box17503_5_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram898_run0.bind (run row17503Orientation.signs 8 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a8))).map Grid.toRows)
private def box17503_5_gram898_run8 : Option (Grid 11) := box17503_5_gram898_run8Rows.map Grid.ofRows
private theorem box17503_5_gram898_run8_eq : (box17503_5_gram898_run0.bind (run row17503Orientation.signs 8 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a8)) = box17503_5_gram898_run8 := by decide +kernel

private def box17503_5_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram898_run8.bind (run row17503Orientation.signs 8 0x90529542504242a1908121a04298a2859285))).map Grid.toRows)
private def box17503_5_gram898_run16 : Option (Grid 11) := box17503_5_gram898_run16Rows.map Grid.ofRows
private theorem box17503_5_gram898_run16_eq : (box17503_5_gram898_run8.bind (run row17503Orientation.signs 8 0x90529542504242a1908121a04298a2859285)) = box17503_5_gram898_run16 := by decide +kernel

private def box17503_5_gram898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram898_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram898_run24 : Option (Grid 11) := box17503_5_gram898_run24Rows.map Grid.ofRows
private theorem box17503_5_gram898_run24_eq : (box17503_5_gram898_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram898_run24 := by decide +kernel

private theorem box17503_5_gram898_run : box17503_5_gram897_left.bind (run row17503Orientation.signs 25 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a891849084918384a140a1a381a0818031) = box17503_5_gram898_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a891849084918384a140a1a381a0818031 box17503_5_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a8 box17503_5_gram898_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90529542504242a1908121a04298a2859285 box17503_5_gram898_run16_eq (box17503_5_gram898_run24_eq)))

def box17503_5_gram898 : Tree 11 := .close 25 0x90529542504242a1908121a04298a2859285954354a19381438182a053a851a850a891849084918384a140a1a381a0818031
private theorem box17503_5_gram898_checked : box17503_5_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram897_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram898_run (by decide +kernel)

private def box17503_5_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram897_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram899_run0 : Option (Grid 11) := box17503_5_gram899_run0Rows.map Grid.ofRows
private theorem box17503_5_gram899_run0_eq : (box17503_5_gram897_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_5_gram899_run0 := by decide +kernel

private def box17503_5_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram899_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_5_gram899_run8 : Option (Grid 11) := box17503_5_gram899_run8Rows.map Grid.ofRows
private theorem box17503_5_gram899_run8_eq : (box17503_5_gram899_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_5_gram899_run8 := by decide +kernel

private def box17503_5_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram899_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_5_gram899_run16 : Option (Grid 11) := box17503_5_gram899_run16Rows.map Grid.ofRows
private theorem box17503_5_gram899_run16_eq : (box17503_5_gram899_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_5_gram899_run16 := by decide +kernel

private theorem box17503_5_gram899_run : box17503_5_gram897_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_5_gram899_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_5_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_5_gram899_run8_eq (box17503_5_gram899_run16_eq))

def box17503_5_gram899 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_5_gram899_checked : box17503_5_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram897_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram899_run (by decide +kernel)

def box17503_5_gram897 : Tree 11 := .split 9 0xa28582a0a28582a0a28582a0a25151a8a081 1 8 (159705755286427) box17503_5_gram898 box17503_5_gram899
private theorem box17503_5_gram897_checked : box17503_5_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram893_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram897_run box17503_5_gram897_left_eq box17503_5_gram897_right_eq box17503_5_gram898_checked box17503_5_gram899_checked

def box17503_5_gram893 : Tree 11 := .split 6 0x9031938191a4a083a381a041 8 10 (-56349978900045) box17503_5_gram894 box17503_5_gram897
private theorem box17503_5_gram893_checked : box17503_5_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram893_run box17503_5_gram893_left_eq box17503_5_gram893_right_eq box17503_5_gram894_checked box17503_5_gram897_checked

def box17503_5_gram885 : Tree 11 := .split 1 0x8031 1 10 (132957403678015) box17503_5_gram886 box17503_5_gram893
private theorem box17503_5_gram885_checked : box17503_5_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram884_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram885_run box17503_5_gram885_left_eq box17503_5_gram885_right_eq box17503_5_gram886_checked box17503_5_gram893_checked

private def box17503_5_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram884_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram900_run0 : Option (Grid 11) := box17503_5_gram900_run0Rows.map Grid.ofRows
private theorem box17503_5_gram900_run0_eq : (box17503_5_gram884_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram900_run0 := by decide +kernel

private theorem box17503_5_gram900_run : box17503_5_gram884_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram900_run0 :=
  box17503_5_gram900_run0_eq

private def box17503_5_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram900_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram900_left : Option (Grid 11) := box17503_5_gram900_leftRows.map Grid.ofRows
private theorem box17503_5_gram900_left_eq : splitChild? row17503Orientation.signs box17503_5_gram900_run0 0 0 1 10 (132957403678015) false = box17503_5_gram900_left := by decide +kernel

private def box17503_5_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram900_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram900_right : Option (Grid 11) := box17503_5_gram900_rightRows.map Grid.ofRows
private theorem box17503_5_gram900_right_eq : splitChild? row17503Orientation.signs box17503_5_gram900_run0 0 0 1 10 (132957403678015) true = box17503_5_gram900_right := by decide +kernel

private def box17503_5_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram900_left.bind (run row17503Orientation.signs 3 0x903193819183))).map Grid.toRows)
private def box17503_5_gram901_run0 : Option (Grid 11) := box17503_5_gram901_run0Rows.map Grid.ofRows
private theorem box17503_5_gram901_run0_eq : (box17503_5_gram900_left.bind (run row17503Orientation.signs 3 0x903193819183)) = box17503_5_gram901_run0 := by decide +kernel

private theorem box17503_5_gram901_run : box17503_5_gram900_left.bind (run row17503Orientation.signs 3 0x903193819183) = box17503_5_gram901_run0 :=
  box17503_5_gram901_run0_eq

private def box17503_5_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram901_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram901_left : Option (Grid 11) := box17503_5_gram901_leftRows.map Grid.ofRows
private theorem box17503_5_gram901_left_eq : splitChild? row17503Orientation.signs box17503_5_gram901_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram901_left := by decide +kernel

private def box17503_5_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram901_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram901_right : Option (Grid 11) := box17503_5_gram901_rightRows.map Grid.ofRows
private theorem box17503_5_gram901_right_eq : splitChild? row17503Orientation.signs box17503_5_gram901_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram901_right := by decide +kernel

private def box17503_5_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram901_left.bind (run row17503Orientation.signs 4 0x54a1a94191a851a8))).map Grid.toRows)
private def box17503_5_gram902_run0 : Option (Grid 11) := box17503_5_gram902_run0Rows.map Grid.ofRows
private theorem box17503_5_gram902_run0_eq : (box17503_5_gram901_left.bind (run row17503Orientation.signs 4 0x54a1a94191a851a8)) = box17503_5_gram902_run0 := by decide +kernel

private theorem box17503_5_gram902_run : box17503_5_gram901_left.bind (run row17503Orientation.signs 4 0x54a1a94191a851a8) = box17503_5_gram902_run0 :=
  box17503_5_gram902_run0_eq

private def box17503_5_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram902_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram902_left : Option (Grid 11) := box17503_5_gram902_leftRows.map Grid.ofRows
private theorem box17503_5_gram902_left_eq : splitChild? row17503Orientation.signs box17503_5_gram902_run0 0 0 1 8 (184433201313025) false = box17503_5_gram902_left := by decide +kernel

private def box17503_5_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram902_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram902_right : Option (Grid 11) := box17503_5_gram902_rightRows.map Grid.ofRows
private theorem box17503_5_gram902_right_eq : splitChild? row17503Orientation.signs box17503_5_gram902_run0 0 0 1 8 (184433201313025) true = box17503_5_gram902_right := by decide +kernel

private def box17503_5_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram902_left.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram903_run0 : Option (Grid 11) := box17503_5_gram903_run0Rows.map Grid.ofRows
private theorem box17503_5_gram903_run0_eq : (box17503_5_gram902_left.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a1a3819381a0818031)) = box17503_5_gram903_run0 := by decide +kernel

private def box17503_5_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram903_run0.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a2512150))).map Grid.toRows)
private def box17503_5_gram903_run8 : Option (Grid 11) := box17503_5_gram903_run8Rows.map Grid.ofRows
private theorem box17503_5_gram903_run8_eq : (box17503_5_gram903_run0.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a2512150)) = box17503_5_gram903_run8 := by decide +kernel

private def box17503_5_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram903_run8.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943))).map Grid.toRows)
private def box17503_5_gram903_run16 : Option (Grid 11) := box17503_5_gram903_run16Rows.map Grid.ofRows
private theorem box17503_5_gram903_run16_eq : (box17503_5_gram903_run8.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943)) = box17503_5_gram903_run16 := by decide +kernel

private def box17503_5_gram903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram903_run16.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a943))).map Grid.toRows)
private def box17503_5_gram903_run24 : Option (Grid 11) := box17503_5_gram903_run24Rows.map Grid.ofRows
private theorem box17503_5_gram903_run24_eq : (box17503_5_gram903_run16.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a943)) = box17503_5_gram903_run24 := by decide +kernel

private def box17503_5_gram903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram903_run24.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a9))).map Grid.toRows)
private def box17503_5_gram903_run32 : Option (Grid 11) := box17503_5_gram903_run32Rows.map Grid.ofRows
private theorem box17503_5_gram903_run32_eq : (box17503_5_gram903_run24.bind (run row17503Orientation.signs 8 0x9052953292a19031502121a0321021a9)) = box17503_5_gram903_run32 := by decide +kernel

private theorem box17503_5_gram903_run : box17503_5_gram902_left.bind (run row17503Orientation.signs 40 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a1a3819381a0818031) = box17503_5_gram903_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a1a3819381a0818031 box17503_5_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a2512150 box17503_5_gram903_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943 box17503_5_gram903_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a943 box17503_5_gram903_run24_eq (box17503_5_gram903_run32_eq))))

def box17503_5_gram903 : Tree 11 := .close 40 0x9052953292a19031502121a0321021a995a893a89276a285928597a491a4a94374a1725182a021a093a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a1a3819381a0818031
private theorem box17503_5_gram903_checked : box17503_5_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram902_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram903_run (by decide +kernel)

private def box17503_5_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram902_right.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a150a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram904_run0 : Option (Grid 11) := box17503_5_gram904_run0Rows.map Grid.ofRows
private theorem box17503_5_gram904_run0_eq : (box17503_5_gram902_right.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a150a1a3819381a0818031)) = box17503_5_gram904_run0 := by decide +kernel

private def box17503_5_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram904_run0.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a8))).map Grid.toRows)
private def box17503_5_gram904_run8 : Option (Grid 11) := box17503_5_gram904_run8Rows.map Grid.ofRows
private theorem box17503_5_gram904_run8_eq : (box17503_5_gram904_run0.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a8)) = box17503_5_gram904_run8 := by decide +kernel

private def box17503_5_gram904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram904_run8.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a9439543))).map Grid.toRows)
private def box17503_5_gram904_run16 : Option (Grid 11) := box17503_5_gram904_run16Rows.map Grid.ofRows
private theorem box17503_5_gram904_run16_eq : (box17503_5_gram904_run8.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a9439543)) = box17503_5_gram904_run16 := by decide +kernel

private def box17503_5_gram904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram904_run16.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1))).map Grid.toRows)
private def box17503_5_gram904_run24 : Option (Grid 11) := box17503_5_gram904_run24Rows.map Grid.ofRows
private theorem box17503_5_gram904_run24_eq : (box17503_5_gram904_run16.bind (run row17503Orientation.signs 8 0xa25121505098a2859052829595a892a1)) = box17503_5_gram904_run24 := by decide +kernel

private theorem box17503_5_gram904_run : box17503_5_gram902_right.bind (run row17503Orientation.signs 32 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a150a1a3819381a0818031) = box17503_5_gram904_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a150a1a3819381a0818031 box17503_5_gram904_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a8 box17503_5_gram904_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a9439543 box17503_5_gram904_run16_eq (box17503_5_gram904_run24_eq)))

private def box17503_5_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram904_run24 0 0 1 10 (126573451613184) false).map Grid.toRows)
private def box17503_5_gram904_left : Option (Grid 11) := box17503_5_gram904_leftRows.map Grid.ofRows
private theorem box17503_5_gram904_left_eq : splitChild? row17503Orientation.signs box17503_5_gram904_run24 0 0 1 10 (126573451613184) false = box17503_5_gram904_left := by decide +kernel

private def box17503_5_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram904_run24 0 0 1 10 (126573451613184) true).map Grid.toRows)
private def box17503_5_gram904_right : Option (Grid 11) := box17503_5_gram904_rightRows.map Grid.ofRows
private theorem box17503_5_gram904_right_eq : splitChild? row17503Orientation.signs box17503_5_gram904_run24 0 0 1 10 (126573451613184) true = box17503_5_gram904_right := by decide +kernel

private def box17503_5_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram904_left.bind (run row17503Orientation.signs 8 0x905292a190a1a271a251a941a04121a09180913093a851a8409872969276905297a184a192a190a1a081a251725121a0))).map Grid.toRows)
private def box17503_5_gram905_run0 : Option (Grid 11) := box17503_5_gram905_run0Rows.map Grid.ofRows
private theorem box17503_5_gram905_run0_eq : (box17503_5_gram904_left.bind (run row17503Orientation.signs 8 0x905292a190a1a271a251a941a04121a09180913093a851a8409872969276905297a184a192a190a1a081a251725121a0)) = box17503_5_gram905_run0 := by decide +kernel

private def box17503_5_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram905_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a251a941a04121a09180913093a851a84098729692769052))).map Grid.toRows)
private def box17503_5_gram905_run8 : Option (Grid 11) := box17503_5_gram905_run8Rows.map Grid.ofRows
private theorem box17503_5_gram905_run8_eq : (box17503_5_gram905_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a251a941a04121a09180913093a851a84098729692769052)) = box17503_5_gram905_run8 := by decide +kernel

private def box17503_5_gram905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram905_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a251a941a04121a0))).map Grid.toRows)
private def box17503_5_gram905_run16 : Option (Grid 11) := box17503_5_gram905_run16Rows.map Grid.ofRows
private theorem box17503_5_gram905_run16_eq : (box17503_5_gram905_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a251a941a04121a0)) = box17503_5_gram905_run16 := by decide +kernel

private theorem box17503_5_gram905_run : box17503_5_gram904_left.bind (run row17503Orientation.signs 24 0x905292a190a1a271a251a941a04121a09180913093a851a8409872969276905297a184a192a190a1a081a251725121a0) = box17503_5_gram905_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292a190a1a271a251a941a04121a09180913093a851a8409872969276905297a184a192a190a1a081a251725121a0 box17503_5_gram905_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a190a1a271a251a941a04121a09180913093a851a84098729692769052 box17503_5_gram905_run8_eq (box17503_5_gram905_run16_eq))

def box17503_5_gram905 : Tree 11 := .close 24 0x905292a190a1a271a251a941a04121a09180913093a851a8409872969276905297a184a192a190a1a081a251725121a0
private theorem box17503_5_gram905_checked : box17503_5_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram904_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram905_run (by decide +kernel)

private def box17503_5_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram904_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927697a1a2517251a94182a021a091a851a891a4a381a081))).map Grid.toRows)
private def box17503_5_gram906_run0 : Option (Grid 11) := box17503_5_gram906_run0Rows.map Grid.ofRows
private theorem box17503_5_gram906_run0_eq : (box17503_5_gram904_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927697a1a2517251a94182a021a091a851a891a4a381a081)) = box17503_5_gram906_run0 := by decide +kernel

private def box17503_5_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram906_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927697a1a2517251))).map Grid.toRows)
private def box17503_5_gram906_run8 : Option (Grid 11) := box17503_5_gram906_run8Rows.map Grid.ofRows
private theorem box17503_5_gram906_run8_eq : (box17503_5_gram906_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927697a1a2517251)) = box17503_5_gram906_run8 := by decide +kernel

private def box17503_5_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram906_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_5_gram906_run16 : Option (Grid 11) := box17503_5_gram906_run16Rows.map Grid.ofRows
private theorem box17503_5_gram906_run16_eq : (box17503_5_gram906_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_5_gram906_run16 := by decide +kernel

private theorem box17503_5_gram906_run : box17503_5_gram904_right.bind (run row17503Orientation.signs 17 0x321032a921a993a8a298927697a1a2517251a94182a021a091a851a891a4a381a081) = box17503_5_gram906_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a298927697a1a2517251a94182a021a091a851a891a4a381a081 box17503_5_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a298927697a1a2517251 box17503_5_gram906_run8_eq (box17503_5_gram906_run16_eq))

def box17503_5_gram906 : Tree 11 := .close 17 0x321032a921a993a8a298927697a1a2517251a94182a021a091a851a891a4a381a081
private theorem box17503_5_gram906_checked : box17503_5_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram904_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram906_run (by decide +kernel)

def box17503_5_gram904 : Tree 11 := .split 32 0xa25121505098a2859052829595a892a1a94191a491a890a8a98571a4a943954375a174a154a143817451a251215053a851a850a884a150a1a3819381a0818031 1 10 (126573451613184) box17503_5_gram905 box17503_5_gram906
private theorem box17503_5_gram904_checked : box17503_5_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram902_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram904_run box17503_5_gram904_left_eq box17503_5_gram904_right_eq box17503_5_gram905_checked box17503_5_gram906_checked

def box17503_5_gram902 : Tree 11 := .split 4 0x54a1a94191a851a8 1 8 (184433201313025) box17503_5_gram903 box17503_5_gram904
private theorem box17503_5_gram902_checked : box17503_5_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram901_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram902_run box17503_5_gram902_left_eq box17503_5_gram902_right_eq box17503_5_gram903_checked box17503_5_gram904_checked

private theorem box17503_5_gram907_run : box17503_5_gram901_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram901_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram901_right

private def box17503_5_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram901_right 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram907_left : Option (Grid 11) := box17503_5_gram907_leftRows.map Grid.ofRows
private theorem box17503_5_gram907_left_eq : splitChild? row17503Orientation.signs box17503_5_gram901_right 0 0 1 8 (184433201313025) false = box17503_5_gram907_left := by decide +kernel

private def box17503_5_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram901_right 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram907_right : Option (Grid 11) := box17503_5_gram907_rightRows.map Grid.ofRows
private theorem box17503_5_gram907_right_eq : splitChild? row17503Orientation.signs box17503_5_gram901_right 0 0 1 8 (184433201313025) true = box17503_5_gram907_right := by decide +kernel

private def box17503_5_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram907_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a854a14381a251a941215053a851a850a89184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram908_run0 : Option (Grid 11) := box17503_5_gram908_run0Rows.map Grid.ofRows
private theorem box17503_5_gram908_run0_eq : (box17503_5_gram907_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a854a14381a251a941215053a851a850a89184918384a140a1a3819381a0818031)) = box17503_5_gram908_run0 := by decide +kernel

private def box17503_5_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram908_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a854a14381a251a941215053a851a850a8))).map Grid.toRows)
private def box17503_5_gram908_run8 : Option (Grid 11) := box17503_5_gram908_run8Rows.map Grid.ofRows
private theorem box17503_5_gram908_run8_eq : (box17503_5_gram908_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a854a14381a251a941215053a851a850a8)) = box17503_5_gram908_run8 := by decide +kernel

private def box17503_5_gram908_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram908_run8.bind (run row17503Orientation.signs 7 0x8410409890529285954382a093a8))).map Grid.toRows)
private def box17503_5_gram908_run16 : Option (Grid 11) := box17503_5_gram908_run16Rows.map Grid.ofRows
private theorem box17503_5_gram908_run16_eq : (box17503_5_gram908_run8.bind (run row17503Orientation.signs 7 0x8410409890529285954382a093a8)) = box17503_5_gram908_run16 := by decide +kernel

private theorem box17503_5_gram908_run : box17503_5_gram907_left.bind (run row17503Orientation.signs 23 0x8410409890529285954382a093a854a14381a251a941215053a851a850a89184918384a140a1a3819381a0818031) = box17503_5_gram908_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8410409890529285954382a093a854a14381a251a941215053a851a850a89184918384a140a1a3819381a0818031 box17503_5_gram908_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8410409890529285954382a093a854a14381a251a941215053a851a850a8 box17503_5_gram908_run8_eq (box17503_5_gram908_run16_eq))

def box17503_5_gram908 : Tree 11 := .close 23 0x8410409890529285954382a093a854a14381a251a941215053a851a850a89184918384a140a1a3819381a0818031
private theorem box17503_5_gram908_checked : box17503_5_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram907_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram908_run (by decide +kernel)

private def box17503_5_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram907_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram909_run0 : Option (Grid 11) := box17503_5_gram909_run0Rows.map Grid.ofRows
private theorem box17503_5_gram909_run0_eq : (box17503_5_gram907_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a891a851a850a884a140a1a381a0818031)) = box17503_5_gram909_run0 := by decide +kernel

private def box17503_5_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a8))).map Grid.toRows)
private def box17503_5_gram909_run8 : Option (Grid 11) := box17503_5_gram909_run8Rows.map Grid.ofRows
private theorem box17503_5_gram909_run8_eq : (box17503_5_gram909_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a8)) = box17503_5_gram909_run8 := by decide +kernel

private def box17503_5_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a9439543))).map Grid.toRows)
private def box17503_5_gram909_run16 : Option (Grid 11) := box17503_5_gram909_run16Rows.map Grid.ofRows
private theorem box17503_5_gram909_run16_eq : (box17503_5_gram909_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a9439543)) = box17503_5_gram909_run16 := by decide +kernel

private def box17503_5_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183))).map Grid.toRows)
private def box17503_5_gram909_run24 : Option (Grid 11) := box17503_5_gram909_run24Rows.map Grid.ofRows
private theorem box17503_5_gram909_run24_eq : (box17503_5_gram909_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183)) = box17503_5_gram909_run24 := by decide +kernel

private def box17503_5_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a285))).map Grid.toRows)
private def box17503_5_gram909_run32 : Option (Grid 11) := box17503_5_gram909_run32Rows.map Grid.ofRows
private theorem box17503_5_gram909_run32_eq : (box17503_5_gram909_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a285)) = box17503_5_gram909_run32 := by decide +kernel

private def box17503_5_gram909_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041))).map Grid.toRows)
private def box17503_5_gram909_run40 : Option (Grid 11) := box17503_5_gram909_run40Rows.map Grid.ofRows
private theorem box17503_5_gram909_run40_eq : (box17503_5_gram909_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041)) = box17503_5_gram909_run40 := by decide +kernel

private def box17503_5_gram909_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a1))).map Grid.toRows)
private def box17503_5_gram909_run48 : Option (Grid 11) := box17503_5_gram909_run48Rows.map Grid.ofRows
private theorem box17503_5_gram909_run48_eq : (box17503_5_gram909_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682959285a94397a1)) = box17503_5_gram909_run48 := by decide +kernel

private def box17503_5_gram909_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram909_run48.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_5_gram909_run56 : Option (Grid 11) := box17503_5_gram909_run56Rows.map Grid.ofRows
private theorem box17503_5_gram909_run56_eq : (box17503_5_gram909_run48.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_5_gram909_run56 := by decide +kernel

private theorem box17503_5_gram909_run : box17503_5_gram907_right.bind (run row17503Orientation.signs 58 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a891a851a850a884a140a1a381a0818031) = box17503_5_gram909_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a891a851a850a884a140a1a381a0818031 box17503_5_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a8 box17503_5_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a9439543 box17503_5_gram909_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183 box17503_5_gram909_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a285 box17503_5_gram909_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041 box17503_5_gram909_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a298927682959285a94397a1 box17503_5_gram909_run48_eq (box17503_5_gram909_run56_eq)))))))

def box17503_5_gram909 : Tree 11 := .close 58 0x321032a921a993a8a298927682959285a94397a14381a251725182a021a0a3109184a041849093a84098a285905282a095a8a2859285a94182a095a8a985a28591a49183a94382a095a893a890a8a985a943954375a154a193814381a251a941215053a891a851a850a884a140a1a381a0818031
private theorem box17503_5_gram909_checked : box17503_5_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram907_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram909_run (by decide +kernel)

def box17503_5_gram907 : Tree 11 := .split 0 0x0 1 8 (184433201313025) box17503_5_gram908 box17503_5_gram909
private theorem box17503_5_gram907_checked : box17503_5_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram907_run box17503_5_gram907_left_eq box17503_5_gram907_right_eq box17503_5_gram908_checked box17503_5_gram909_checked

def box17503_5_gram901 : Tree 11 := .split 3 0x903193819183 8 10 (-56349978900045) box17503_5_gram902 box17503_5_gram907
private theorem box17503_5_gram901_checked : box17503_5_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram900_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram901_run box17503_5_gram901_left_eq box17503_5_gram901_right_eq box17503_5_gram902_checked box17503_5_gram907_checked

private def box17503_5_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram900_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371))).map Grid.toRows)
private def box17503_5_gram910_run0 : Option (Grid 11) := box17503_5_gram910_run0Rows.map Grid.ofRows
private theorem box17503_5_gram910_run0_eq : (box17503_5_gram900_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371)) = box17503_5_gram910_run0 := by decide +kernel

private theorem box17503_5_gram910_run : box17503_5_gram900_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371) = box17503_5_gram910_run0 :=
  box17503_5_gram910_run0_eq

private def box17503_5_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram910_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram910_left : Option (Grid 11) := box17503_5_gram910_leftRows.map Grid.ofRows
private theorem box17503_5_gram910_left_eq : splitChild? row17503Orientation.signs box17503_5_gram910_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram910_left := by decide +kernel

private def box17503_5_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram910_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram910_right : Option (Grid 11) := box17503_5_gram910_rightRows.map Grid.ofRows
private theorem box17503_5_gram910_right_eq : splitChild? row17503Orientation.signs box17503_5_gram910_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram910_right := by decide +kernel

private def box17503_5_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram910_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1))).map Grid.toRows)
private def box17503_5_gram911_run0 : Option (Grid 11) := box17503_5_gram911_run0Rows.map Grid.ofRows
private theorem box17503_5_gram911_run0_eq : (box17503_5_gram910_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1)) = box17503_5_gram911_run0 := by decide +kernel

private theorem box17503_5_gram911_run : box17503_5_gram910_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1) = box17503_5_gram911_run0 :=
  box17503_5_gram911_run0_eq

private def box17503_5_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram911_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram911_left : Option (Grid 11) := box17503_5_gram911_leftRows.map Grid.ofRows
private theorem box17503_5_gram911_left_eq : splitChild? row17503Orientation.signs box17503_5_gram911_run0 0 0 1 8 (184433201313025) false = box17503_5_gram911_left := by decide +kernel

private def box17503_5_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram911_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram911_right : Option (Grid 11) := box17503_5_gram911_rightRows.map Grid.ofRows
private theorem box17503_5_gram911_right_eq : splitChild? row17503Orientation.signs box17503_5_gram911_run0 0 0 1 8 (184433201313025) true = box17503_5_gram911_right := by decide +kernel

private def box17503_5_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram911_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8a985954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram912_run0 : Option (Grid 11) := box17503_5_gram912_run0Rows.map Grid.ofRows
private theorem box17503_5_gram912_run0_eq : (box17503_5_gram911_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8a985954384a150a1a3814381a0818031)) = box17503_5_gram912_run0 := by decide +kernel

private def box17503_5_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram912_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8))).map Grid.toRows)
private def box17503_5_gram912_run8 : Option (Grid 11) := box17503_5_gram912_run8Rows.map Grid.ofRows
private theorem box17503_5_gram912_run8_eq : (box17503_5_gram912_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8)) = box17503_5_gram912_run8 := by decide +kernel

private def box17503_5_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram912_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4))).map Grid.toRows)
private def box17503_5_gram912_run16 : Option (Grid 11) := box17503_5_gram912_run16Rows.map Grid.ofRows
private theorem box17503_5_gram912_run16_eq : (box17503_5_gram912_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4)) = box17503_5_gram912_run16 := by decide +kernel

private def box17503_5_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram912_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a49052))).map Grid.toRows)
private def box17503_5_gram912_run24 : Option (Grid 11) := box17503_5_gram912_run24Rows.map Grid.ofRows
private theorem box17503_5_gram912_run24_eq : (box17503_5_gram912_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a293a3919381a9419180a28591a49052)) = box17503_5_gram912_run24 := by decide +kernel

private def box17503_5_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram912_run24.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_5_gram912_run32 : Option (Grid 11) := box17503_5_gram912_run32Rows.map Grid.ofRows
private theorem box17503_5_gram912_run32_eq : (box17503_5_gram912_run24.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_5_gram912_run32 := by decide +kernel

private theorem box17503_5_gram912_run : box17503_5_gram911_left.bind (run row17503Orientation.signs 36 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8a985954384a150a1a3814381a0818031) = box17503_5_gram912_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8a985954384a150a1a3814381a0818031 box17503_5_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8 box17503_5_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4 box17503_5_gram912_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8a293a3919381a9419180a28591a49052 box17503_5_gram912_run24_eq (box17503_5_gram912_run32_eq))))

def box17503_5_gram912 : Tree 11 := .close 36 0x312032a921a993a8a293a3919381a9419180a28591a4905292a1903182a095a893a891a8a98591a4a9434381a251215095a893a851a850a8a985954384a150a1a3814381a0818031
private theorem box17503_5_gram912_checked : box17503_5_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram911_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram912_run (by decide +kernel)

private def box17503_5_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram911_right.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8a985954350a1a3814381a08184318031))).map Grid.toRows)
private def box17503_5_gram913_run0 : Option (Grid 11) := box17503_5_gram913_run0Rows.map Grid.ofRows
private theorem box17503_5_gram913_run0_eq : (box17503_5_gram911_right.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8a985954350a1a3814381a08184318031)) = box17503_5_gram913_run0 := by decide +kernel

private def box17503_5_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram913_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8))).map Grid.toRows)
private def box17503_5_gram913_run8 : Option (Grid 11) := box17503_5_gram913_run8Rows.map Grid.ofRows
private theorem box17503_5_gram913_run8_eq : (box17503_5_gram913_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8)) = box17503_5_gram913_run8 := by decide +kernel

private def box17503_5_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram913_run8.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a941903195a8))).map Grid.toRows)
private def box17503_5_gram913_run16 : Option (Grid 11) := box17503_5_gram913_run16Rows.map Grid.ofRows
private theorem box17503_5_gram913_run16_eq : (box17503_5_gram913_run8.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a941903195a8)) = box17503_5_gram913_run16 := by decide +kernel

private def box17503_5_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram913_run16.bind (run row17503Orientation.signs 1 0x3190))).map Grid.toRows)
private def box17503_5_gram913_run24 : Option (Grid 11) := box17503_5_gram913_run24Rows.map Grid.ofRows
private theorem box17503_5_gram913_run24_eq : (box17503_5_gram913_run16.bind (run row17503Orientation.signs 1 0x3190)) = box17503_5_gram913_run24 := by decide +kernel

private theorem box17503_5_gram913_run : box17503_5_gram911_right.bind (run row17503Orientation.signs 25 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8a985954350a1a3814381a08184318031) = box17503_5_gram913_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8a985954350a1a3814381a08184318031 box17503_5_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8 box17503_5_gram913_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x31909130931093a8905292a1a941903195a8 box17503_5_gram913_run16_eq (box17503_5_gram913_run24_eq)))

def box17503_5_gram913 : Tree 11 := .close 25 0x31909130931093a8905292a1a941903195a893a891a4a251a941215091a851a850a8a985954350a1a3814381a08184318031
private theorem box17503_5_gram913_checked : box17503_5_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram911_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram913_run (by decide +kernel)

def box17503_5_gram911 : Tree 11 := .split 7 0x93a854a1a94153a891a851a884a1 1 8 (184433201313025) box17503_5_gram912 box17503_5_gram913
private theorem box17503_5_gram911_checked : box17503_5_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram910_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram911_run box17503_5_gram911_left_eq box17503_5_gram911_right_eq box17503_5_gram912_checked box17503_5_gram913_checked

private def box17503_5_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram910_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a854a1a251a94153a851a884a1))).map Grid.toRows)
private def box17503_5_gram914_run0 : Option (Grid 11) := box17503_5_gram914_run0Rows.map Grid.ofRows
private theorem box17503_5_gram914_run0_eq : (box17503_5_gram910_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a854a1a251a94153a851a884a1)) = box17503_5_gram914_run0 := by decide +kernel

private def box17503_5_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram914_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_5_gram914_run8 : Option (Grid 11) := box17503_5_gram914_run8Rows.map Grid.ofRows
private theorem box17503_5_gram914_run8_eq : (box17503_5_gram914_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_5_gram914_run8 := by decide +kernel

private theorem box17503_5_gram914_run : box17503_5_gram910_right.bind (run row17503Orientation.signs 10 0x93a8a941918393a854a1a251a94153a851a884a1) = box17503_5_gram914_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a854a1a251a94153a851a884a1 box17503_5_gram914_run0_eq (box17503_5_gram914_run8_eq)

private def box17503_5_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram914_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram914_left : Option (Grid 11) := box17503_5_gram914_leftRows.map Grid.ofRows
private theorem box17503_5_gram914_left_eq : splitChild? row17503Orientation.signs box17503_5_gram914_run8 0 0 1 8 (184433201313025) false = box17503_5_gram914_left := by decide +kernel

private def box17503_5_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram914_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram914_right : Option (Grid 11) := box17503_5_gram914_rightRows.map Grid.ofRows
private theorem box17503_5_gram914_right_eq : splitChild? row17503Orientation.signs box17503_5_gram914_run8 0 0 1 8 (184433201313025) true = box17503_5_gram914_right := by decide +kernel

private def box17503_5_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram914_left.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_5_gram915_run0 : Option (Grid 11) := box17503_5_gram915_run0Rows.map Grid.ofRows
private theorem box17503_5_gram915_run0_eq : (box17503_5_gram914_left.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a3814381a08190318031)) = box17503_5_gram915_run0 := by decide +kernel

private def box17503_5_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram915_run0.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8))).map Grid.toRows)
private def box17503_5_gram915_run8 : Option (Grid 11) := box17503_5_gram915_run8Rows.map Grid.ofRows
private theorem box17503_5_gram915_run8_eq : (box17503_5_gram915_run0.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8)) = box17503_5_gram915_run8 := by decide +kernel

private def box17503_5_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram915_run8.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a1))).map Grid.toRows)
private def box17503_5_gram915_run16 : Option (Grid 11) := box17503_5_gram915_run16Rows.map Grid.ofRows
private theorem box17503_5_gram915_run16_eq : (box17503_5_gram915_run8.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a1)) = box17503_5_gram915_run16 := by decide +kernel

private def box17503_5_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram915_run16.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a94390439052))).map Grid.toRows)
private def box17503_5_gram915_run24 : Option (Grid 11) := box17503_5_gram915_run24Rows.map Grid.ofRows
private theorem box17503_5_gram915_run24_eq : (box17503_5_gram915_run16.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a94390439052)) = box17503_5_gram915_run24 := by decide +kernel

private def box17503_5_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram915_run24.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0))).map Grid.toRows)
private def box17503_5_gram915_run32 : Option (Grid 11) := box17503_5_gram915_run32Rows.map Grid.ofRows
private theorem box17503_5_gram915_run32_eq : (box17503_5_gram915_run24.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0)) = box17503_5_gram915_run32 := by decide +kernel

private def box17503_5_gram915_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram915_run32.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a8))).map Grid.toRows)
private def box17503_5_gram915_run40 : Option (Grid 11) := box17503_5_gram915_run40Rows.map Grid.ofRows
private theorem box17503_5_gram915_run40_eq : (box17503_5_gram915_run32.bind (run row17503Orientation.signs 8 0x9052504290a150a140a14251a941a041a9809140913093a890a8)) = box17503_5_gram915_run40 := by decide +kernel

private def box17503_5_gram915_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram915_run40.bind (run row17503Orientation.signs 5 0x9052504290a150a140a1))).map Grid.toRows)
private def box17503_5_gram915_run48 : Option (Grid 11) := box17503_5_gram915_run48Rows.map Grid.ofRows
private theorem box17503_5_gram915_run48_eq : (box17503_5_gram915_run40.bind (run row17503Orientation.signs 5 0x9052504290a150a140a1)) = box17503_5_gram915_run48 := by decide +kernel

private theorem box17503_5_gram915_run : box17503_5_gram914_left.bind (run row17503Orientation.signs 53 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a3814381a08190318031) = box17503_5_gram915_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a3814381a08190318031 box17503_5_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8 box17503_5_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a1 box17503_5_gram915_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a94390439052 box17503_5_gram915_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0 box17503_5_gram915_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504290a150a140a14251a941a041a9809140913093a890a8 box17503_5_gram915_run40_eq (box17503_5_gram915_run48_eq))))))

def box17503_5_gram915 : Tree 11 := .close 53 0x9052504290a150a140a14251a941a041a9809140913093a890a84298409882959285a9439052438182a0849095a8a285928591a4a9439043905282a095a893a8a9859285a943954354a14381a25182a0215093a853a851a850a8a94384a140a1a3814381a08190318031
private theorem box17503_5_gram915_checked : box17503_5_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram915_run (by decide +kernel)

private def box17503_5_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram914_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943954384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram916_run0 : Option (Grid 11) := box17503_5_gram916_run0Rows.map Grid.ofRows
private theorem box17503_5_gram916_run0_eq : (box17503_5_gram914_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943954384a150a140a1a3814381a0818031)) = box17503_5_gram916_run0 := by decide +kernel

private def box17503_5_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943))).map Grid.toRows)
private def box17503_5_gram916_run8 : Option (Grid 11) := box17503_5_gram916_run8Rows.map Grid.ofRows
private theorem box17503_5_gram916_run8_eq : (box17503_5_gram916_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943)) = box17503_5_gram916_run8 := by decide +kernel

private def box17503_5_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a943))).map Grid.toRows)
private def box17503_5_gram916_run16 : Option (Grid 11) := box17503_5_gram916_run16Rows.map Grid.ofRows
private theorem box17503_5_gram916_run16_eq : (box17503_5_gram916_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a943)) = box17503_5_gram916_run16 := by decide +kernel

private def box17503_5_gram916_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295))).map Grid.toRows)
private def box17503_5_gram916_run24 : Option (Grid 11) := box17503_5_gram916_run24Rows.map Grid.ofRows
private theorem box17503_5_gram916_run24_eq : (box17503_5_gram916_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295)) = box17503_5_gram916_run24 := by decide +kernel

private def box17503_5_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295))).map Grid.toRows)
private def box17503_5_gram916_run32 : Option (Grid 11) := box17503_5_gram916_run32Rows.map Grid.ofRows
private theorem box17503_5_gram916_run32_eq : (box17503_5_gram916_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295)) = box17503_5_gram916_run32 := by decide +kernel

private def box17503_5_gram916_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251))).map Grid.toRows)
private def box17503_5_gram916_run40 : Option (Grid 11) := box17503_5_gram916_run40Rows.map Grid.ofRows
private theorem box17503_5_gram916_run40_eq : (box17503_5_gram916_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251)) = box17503_5_gram916_run40 := by decide +kernel

private def box17503_5_gram916_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a943))).map Grid.toRows)
private def box17503_5_gram916_run48 : Option (Grid 11) := box17503_5_gram916_run48Rows.map Grid.ofRows
private theorem box17503_5_gram916_run48_eq : (box17503_5_gram916_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a943)) = box17503_5_gram916_run48 := by decide +kernel

private def box17503_5_gram916_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a943))).map Grid.toRows)
private def box17503_5_gram916_run56 : Option (Grid 11) := box17503_5_gram916_run56Rows.map Grid.ofRows
private theorem box17503_5_gram916_run56_eq : (box17503_5_gram916_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a943)) = box17503_5_gram916_run56 := by decide +kernel

private def box17503_5_gram916_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251))).map Grid.toRows)
private def box17503_5_gram916_run64 : Option (Grid 11) := box17503_5_gram916_run64Rows.map Grid.ofRows
private theorem box17503_5_gram916_run64_eq : (box17503_5_gram916_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251)) = box17503_5_gram916_run64 := by decide +kernel

private def box17503_5_gram916_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram916_run64.bind (run row17503Orientation.signs 5 0x321032a921a993a8a298))).map Grid.toRows)
private def box17503_5_gram916_run72 : Option (Grid 11) := box17503_5_gram916_run72Rows.map Grid.ofRows
private theorem box17503_5_gram916_run72_eq : (box17503_5_gram916_run64.bind (run row17503Orientation.signs 5 0x321032a921a993a8a298)) = box17503_5_gram916_run72 := by decide +kernel

private theorem box17503_5_gram916_run : box17503_5_gram914_right.bind (run row17503Orientation.signs 77 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943954384a150a140a1a3814381a0818031) = box17503_5_gram916_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943954384a150a140a1a3814381a0818031 box17503_5_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943 box17503_5_gram916_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a943 box17503_5_gram916_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295 box17503_5_gram916_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295 box17503_5_gram916_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251 box17503_5_gram916_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a943 box17503_5_gram916_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a943 box17503_5_gram916_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251 box17503_5_gram916_run64_eq (box17503_5_gram916_run72_eq)))))))))

def box17503_5_gram916 : Tree 11 := .close 77 0x321032a921a993a8a29882a521a0a380a2808295a9434381a251a04121a08490a31095a893a84098a94390524381a041849095a840989285a9439052438182a08490a28592859052a251a04182a0215095a892a8509840988295a285a9439052903195a893a892a88295928591a4a94395a893a882a5a985a9434381a251215095a893a851a850a8a943954384a150a140a1a3814381a0818031
private theorem box17503_5_gram916_checked : box17503_5_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram916_run (by decide +kernel)

def box17503_5_gram914 : Tree 11 := .split 10 0x93a8a941918393a854a1a251a94153a851a884a1 1 8 (184433201313025) box17503_5_gram915 box17503_5_gram916
private theorem box17503_5_gram914_checked : box17503_5_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram910_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram914_run box17503_5_gram914_left_eq box17503_5_gram914_right_eq box17503_5_gram915_checked box17503_5_gram916_checked

def box17503_5_gram910 : Tree 11 := .split 5 0x938191a891a451a4a371 8 10 (-56349978900045) box17503_5_gram911 box17503_5_gram914
private theorem box17503_5_gram910_checked : box17503_5_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram900_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram910_run box17503_5_gram910_left_eq box17503_5_gram910_right_eq box17503_5_gram911_checked box17503_5_gram914_checked

def box17503_5_gram900 : Tree 11 := .split 1 0x8431 1 10 (132957403678015) box17503_5_gram901 box17503_5_gram910
private theorem box17503_5_gram900_checked : box17503_5_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram884_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram900_run box17503_5_gram900_left_eq box17503_5_gram900_right_eq box17503_5_gram901_checked box17503_5_gram910_checked

def box17503_5_gram884 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram885 box17503_5_gram900
theorem box17503_5_gram884_checked : box17503_5_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram858_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram884_run box17503_5_gram884_left_eq box17503_5_gram884_right_eq box17503_5_gram885_checked box17503_5_gram900_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
