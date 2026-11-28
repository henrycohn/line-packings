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
private def box17503_9_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1141_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_9_gram1153_run0 : Option (Grid 11) := box17503_9_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1153_run0_eq : (box17503_9_gram1141_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_9_gram1153_run0 := by decide +kernel

private theorem box17503_9_gram1153_run : box17503_9_gram1141_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_9_gram1153_run0 :=
  box17503_9_gram1153_run0_eq

private def box17503_9_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1153_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1153_left : Option (Grid 11) := box17503_9_gram1153_leftRows.map Grid.ofRows
private theorem box17503_9_gram1153_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1153_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1153_left := by decide +kernel

private def box17503_9_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1153_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1153_right : Option (Grid 11) := box17503_9_gram1153_rightRows.map Grid.ofRows
private theorem box17503_9_gram1153_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1153_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1153_right := by decide +kernel

private theorem box17503_9_gram1154_run : box17503_9_gram1153_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1153_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1153_left

private def box17503_9_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1153_left 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1154_left : Option (Grid 11) := box17503_9_gram1154_leftRows.map Grid.ofRows
private theorem box17503_9_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1153_left 0 0 8 10 (-60200535394216) false = box17503_9_gram1154_left := by decide +kernel

private def box17503_9_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1153_left 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1154_right : Option (Grid 11) := box17503_9_gram1154_rightRows.map Grid.ofRows
private theorem box17503_9_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1153_left 0 0 8 10 (-60200535394216) true = box17503_9_gram1154_right := by decide +kernel

private def box17503_9_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1154_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381))).map Grid.toRows)
private def box17503_9_gram1155_run0 : Option (Grid 11) := box17503_9_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1155_run0_eq : (box17503_9_gram1154_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381)) = box17503_9_gram1155_run0 := by decide +kernel

private theorem box17503_9_gram1155_run : box17503_9_gram1154_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381) = box17503_9_gram1155_run0 :=
  box17503_9_gram1155_run0_eq

private def box17503_9_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1155_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1155_left : Option (Grid 11) := box17503_9_gram1155_leftRows.map Grid.ofRows
private theorem box17503_9_gram1155_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1155_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1155_left := by decide +kernel

private def box17503_9_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1155_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1155_right : Option (Grid 11) := box17503_9_gram1155_rightRows.map Grid.ofRows
private theorem box17503_9_gram1155_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1155_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1155_right := by decide +kernel

private def box17503_9_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1155_left.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a89384918487a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1156_run0 : Option (Grid 11) := box17503_9_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1156_run0_eq : (box17503_9_gram1155_left.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a89384918487a184a1a3814381a0818031)) = box17503_9_gram1156_run0 := by decide +kernel

private def box17503_9_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1156_run0.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a8))).map Grid.toRows)
private def box17503_9_gram1156_run8 : Option (Grid 11) := box17503_9_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1156_run8_eq : (box17503_9_gram1156_run0.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a8)) = box17503_9_gram1156_run8 := by decide +kernel

private def box17503_9_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1156_run8.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a1))).map Grid.toRows)
private def box17503_9_gram1156_run16 : Option (Grid 11) := box17503_9_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1156_run16_eq : (box17503_9_gram1156_run8.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a1)) = box17503_9_gram1156_run16 := by decide +kernel

private def box17503_9_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1156_run16.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a0))).map Grid.toRows)
private def box17503_9_gram1156_run24 : Option (Grid 11) := box17503_9_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1156_run24_eq : (box17503_9_gram1156_run16.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a0)) = box17503_9_gram1156_run24 := by decide +kernel

private def box17503_9_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1156_run24.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a0))).map Grid.toRows)
private def box17503_9_gram1156_run32 : Option (Grid 11) := box17503_9_gram1156_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1156_run32_eq : (box17503_9_gram1156_run24.bind (run row17503Orientation.signs 8 0xa9719751a921a94091879276976290527251a94121a0)) = box17503_9_gram1156_run32 := by decide +kernel

private def box17503_9_gram1156_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1156_run32.bind (run row17503Orientation.signs 3 0xa9719751a921))).map Grid.toRows)
private def box17503_9_gram1156_run40 : Option (Grid 11) := box17503_9_gram1156_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1156_run40_eq : (box17503_9_gram1156_run32.bind (run row17503Orientation.signs 3 0xa9719751a921)) = box17503_9_gram1156_run40 := by decide +kernel

private theorem box17503_9_gram1156_run : box17503_9_gram1155_left.bind (run row17503Orientation.signs 43 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a89384918487a184a1a3814381a0818031) = box17503_9_gram1156_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a89384918487a184a1a3814381a0818031 box17503_9_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a8 box17503_9_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a1 box17503_9_gram1156_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a0 box17503_9_gram1156_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa9719751a921a94091879276976290527251a94121a0 box17503_9_gram1156_run32_eq (box17503_9_gram1156_run40_eq)))))

def box17503_9_gram1156 : Tree 11 := .close 43 0xa9719751a921a94091879276976290527251a94121a072969276a285928595439381725182a021a0a2859183938182a0918375a154a143814081a2519031215053a851a850a89384918487a184a1a3814381a0818031
private theorem box17503_9_gram1156_checked : box17503_9_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1155_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1156_run (by decide +kernel)

private def box17503_9_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1155_right.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a870a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1157_run0 : Option (Grid 11) := box17503_9_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1157_run0_eq : (box17503_9_gram1155_right.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a870a890a4918484a140a1a381a0818031)) = box17503_9_gram1157_run0 := by decide +kernel

private def box17503_9_gram1157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1157_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a8))).map Grid.toRows)
private def box17503_9_gram1157_run8 : Option (Grid 11) := box17503_9_gram1157_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1157_run8_eq : (box17503_9_gram1157_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a8)) = box17503_9_gram1157_run8 := by decide +kernel

private def box17503_9_gram1157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1157_run8.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a0a28582a075a1))).map Grid.toRows)
private def box17503_9_gram1157_run16 : Option (Grid 11) := box17503_9_gram1157_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1157_run16_eq : (box17503_9_gram1157_run8.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a0a28582a075a1)) = box17503_9_gram1157_run16 := by decide +kernel

private def box17503_9_gram1157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1157_run16.bind (run row17503Orientation.signs 3 0x725121a0a285))).map Grid.toRows)
private def box17503_9_gram1157_run24 : Option (Grid 11) := box17503_9_gram1157_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1157_run24_eq : (box17503_9_gram1157_run16.bind (run row17503Orientation.signs 3 0x725121a0a285)) = box17503_9_gram1157_run24 := by decide +kernel

private theorem box17503_9_gram1157_run : box17503_9_gram1155_right.bind (run row17503Orientation.signs 27 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a870a890a4918484a140a1a381a0818031) = box17503_9_gram1157_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a870a890a4918484a140a1a381a0818031 box17503_9_gram1157_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a8 box17503_9_gram1157_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x725121a0a28582a0a28582a0a28582a0a28582a075a1 box17503_9_gram1157_run16_eq (box17503_9_gram1157_run24_eq)))

private def box17503_9_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1157_run24 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram1157_left : Option (Grid 11) := box17503_9_gram1157_leftRows.map Grid.ofRows
private theorem box17503_9_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1157_run24 0 0 1 10 (104210123774788) false = box17503_9_gram1157_left := by decide +kernel

private def box17503_9_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1157_run24 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram1157_right : Option (Grid 11) := box17503_9_gram1157_rightRows.map Grid.ofRows
private theorem box17503_9_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1157_run24 0 0 1 10 (104210123774788) true = box17503_9_gram1157_right := by decide +kernel

private def box17503_9_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1157_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276918497a184a1a0817251a94121a0))).map Grid.toRows)
private def box17503_9_gram1158_run0 : Option (Grid 11) := box17503_9_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1158_run0_eq : (box17503_9_gram1157_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276918497a184a1a0817251a94121a0)) = box17503_9_gram1158_run0 := by decide +kernel

private def box17503_9_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1158_run0.bind (run row17503Orientation.signs 4 0x8051512021a950a8))).map Grid.toRows)
private def box17503_9_gram1158_run8 : Option (Grid 11) := box17503_9_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1158_run8_eq : (box17503_9_gram1158_run0.bind (run row17503Orientation.signs 4 0x8051512021a950a8)) = box17503_9_gram1158_run8 := by decide +kernel

private theorem box17503_9_gram1158_run : box17503_9_gram1157_left.bind (run row17503Orientation.signs 12 0x8051512021a950a89276918497a184a1a0817251a94121a0) = box17503_9_gram1158_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8051512021a950a89276918497a184a1a0817251a94121a0 box17503_9_gram1158_run0_eq (box17503_9_gram1158_run8_eq)

def box17503_9_gram1158 : Tree 11 := .close 12 0x8051512021a950a89276918497a184a1a0817251a94121a0
private theorem box17503_9_gram1158_checked : box17503_9_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1157_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1158_run (by decide +kernel)

private def box17503_9_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1157_right.bind (run row17503Orientation.signs 8 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084954397a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1159_run0 : Option (Grid 11) := box17503_9_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1159_run0_eq : (box17503_9_gram1157_right.bind (run row17503Orientation.signs 8 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084954397a184a154a140a1a381a081a941)) = box17503_9_gram1159_run0 := by decide +kernel

private def box17503_9_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1159_run0.bind (run row17503Orientation.signs 8 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084))).map Grid.toRows)
private def box17503_9_gram1159_run8 : Option (Grid 11) := box17503_9_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1159_run8_eq : (box17503_9_gram1159_run0.bind (run row17503Orientation.signs 8 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084)) = box17503_9_gram1159_run8 := by decide +kernel

private def box17503_9_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1159_run8.bind (run row17503Orientation.signs 8 0x907370929762905297a192a1a2517251a941502121a021a993a8))).map Grid.toRows)
private def box17503_9_gram1159_run16 : Option (Grid 11) := box17503_9_gram1159_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1159_run16_eq : (box17503_9_gram1159_run8.bind (run row17503Orientation.signs 8 0x907370929762905297a192a1a2517251a941502121a021a993a8)) = box17503_9_gram1159_run16 := by decide +kernel

private def box17503_9_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1159_run16.bind (run row17503Orientation.signs 5 0x907370929762905297a1))).map Grid.toRows)
private def box17503_9_gram1159_run24 : Option (Grid 11) := box17503_9_gram1159_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1159_run24_eq : (box17503_9_gram1159_run16.bind (run row17503Orientation.signs 5 0x907370929762905297a1)) = box17503_9_gram1159_run24 := by decide +kernel

private theorem box17503_9_gram1159_run : box17503_9_gram1157_right.bind (run row17503Orientation.signs 29 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084954397a184a154a140a1a381a081a941) = box17503_9_gram1159_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084954397a184a154a140a1a381a081a941 box17503_9_gram1159_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084 box17503_9_gram1159_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x907370929762905297a192a1a2517251a941502121a021a993a8 box17503_9_gram1159_run16_eq (box17503_9_gram1159_run24_eq)))

def box17503_9_gram1159 : Tree 11 := .close 29 0x907370929762905297a192a1a2517251a941502121a021a993a891a851a850a872969276928591849084954397a184a154a140a1a381a081a941
private theorem box17503_9_gram1159_checked : box17503_9_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1157_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1159_run (by decide +kernel)

def box17503_9_gram1157 : Tree 11 := .split 27 0x725121a0a28582a0a28582a0a28582a0a28582a075a190a193814381a251a94153a891a851a870a890a4918484a140a1a381a0818031 1 10 (104210123774788) box17503_9_gram1158 box17503_9_gram1159
private theorem box17503_9_gram1157_checked : box17503_9_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1155_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1157_run box17503_9_gram1157_left_eq box17503_9_gram1157_right_eq box17503_9_gram1158_checked box17503_9_gram1159_checked

def box17503_9_gram1155 : Tree 11 := .split 5 0x87a575a151a8a083a381 1 8 (186321595754437) box17503_9_gram1156 box17503_9_gram1157
private theorem box17503_9_gram1155_checked : box17503_9_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1154_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1155_run box17503_9_gram1155_left_eq box17503_9_gram1155_right_eq box17503_9_gram1156_checked box17503_9_gram1157_checked

private def box17503_9_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1154_right.bind (run row17503Orientation.signs 8 0xa087708387a174a1745187a575a154a1a25151a8))).map Grid.toRows)
private def box17503_9_gram1160_run0 : Option (Grid 11) := box17503_9_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1160_run0_eq : (box17503_9_gram1154_right.bind (run row17503Orientation.signs 8 0xa087708387a174a1745187a575a154a1a25151a8)) = box17503_9_gram1160_run0 := by decide +kernel

private def box17503_9_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1160_run0.bind (run row17503Orientation.signs 2 0xa0877083))).map Grid.toRows)
private def box17503_9_gram1160_run8 : Option (Grid 11) := box17503_9_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1160_run8_eq : (box17503_9_gram1160_run0.bind (run row17503Orientation.signs 2 0xa0877083)) = box17503_9_gram1160_run8 := by decide +kernel

private theorem box17503_9_gram1160_run : box17503_9_gram1154_right.bind (run row17503Orientation.signs 10 0xa087708387a174a1745187a575a154a1a25151a8) = box17503_9_gram1160_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa087708387a174a1745187a575a154a1a25151a8 box17503_9_gram1160_run0_eq (box17503_9_gram1160_run8_eq)

private def box17503_9_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1160_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1160_left : Option (Grid 11) := box17503_9_gram1160_leftRows.map Grid.ofRows
private theorem box17503_9_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1160_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1160_left := by decide +kernel

private def box17503_9_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1160_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1160_right : Option (Grid 11) := box17503_9_gram1160_rightRows.map Grid.ofRows
private theorem box17503_9_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1160_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1160_right := by decide +kernel

private def box17503_9_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1160_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1161_run0 : Option (Grid 11) := box17503_9_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1161_run0_eq : (box17503_9_gram1160_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_9_gram1161_run0 := by decide +kernel

private def box17503_9_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1161_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a087))).map Grid.toRows)
private def box17503_9_gram1161_run8 : Option (Grid 11) := box17503_9_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1161_run8_eq : (box17503_9_gram1161_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a087)) = box17503_9_gram1161_run8 := by decide +kernel

private def box17503_9_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1161_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a19381))).map Grid.toRows)
private def box17503_9_gram1161_run16 : Option (Grid 11) := box17503_9_gram1161_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1161_run16_eq : (box17503_9_gram1161_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a19381)) = box17503_9_gram1161_run16 := by decide +kernel

private def box17503_9_gram1161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1161_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a19781))).map Grid.toRows)
private def box17503_9_gram1161_run24 : Option (Grid 11) := box17503_9_gram1161_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1161_run24_eq : (box17503_9_gram1161_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a19781)) = box17503_9_gram1161_run24 := by decide +kernel

private def box17503_9_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1161_run24.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_9_gram1161_run32 : Option (Grid 11) := box17503_9_gram1161_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1161_run32_eq : (box17503_9_gram1161_run24.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_9_gram1161_run32 := by decide +kernel

private theorem box17503_9_gram1161_run : box17503_9_gram1160_left.bind (run row17503Orientation.signs 35 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_9_gram1161_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031 box17503_9_gram1161_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a087 box17503_9_gram1161_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a19381 box17503_9_gram1161_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a28592857285954397a19781 box17503_9_gram1161_run24_eq (box17503_9_gram1161_run32_eq))))

def box17503_9_gram1161 : Tree 11 := .close 35 0x429882a742a772969276a28592857285954397a1978193814251a94182a0918375a154a193814381a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_9_gram1161_checked : box17503_9_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1160_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1161_run (by decide +kernel)

private def box17503_9_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1160_right.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1162_run0 : Option (Grid 11) := box17503_9_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1162_run0_eq : (box17503_9_gram1160_right.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031)) = box17503_9_gram1162_run0 := by decide +kernel

private def box17503_9_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1162_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1162_run8 : Option (Grid 11) := box17503_9_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1162_run8_eq : (box17503_9_gram1162_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a8)) = box17503_9_gram1162_run8 := by decide +kernel

private def box17503_9_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1162_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a1))).map Grid.toRows)
private def box17503_9_gram1162_run16 : Option (Grid 11) := box17503_9_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1162_run16_eq : (box17503_9_gram1162_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a1)) = box17503_9_gram1162_run16 := by decide +kernel

private def box17503_9_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1162_run16.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a285))).map Grid.toRows)
private def box17503_9_gram1162_run24 : Option (Grid 11) := box17503_9_gram1162_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1162_run24_eq : (box17503_9_gram1162_run16.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a17251a94182a021a093a8a285)) = box17503_9_gram1162_run24 := by decide +kernel

private def box17503_9_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1162_run24.bind (run row17503Orientation.signs 6 0x80944093905293a892769285))).map Grid.toRows)
private def box17503_9_gram1162_run32 : Option (Grid 11) := box17503_9_gram1162_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1162_run32_eq : (box17503_9_gram1162_run24.bind (run row17503Orientation.signs 6 0x80944093905293a892769285)) = box17503_9_gram1162_run32 := by decide +kernel

private theorem box17503_9_gram1162_run : box17503_9_gram1160_right.bind (run row17503Orientation.signs 38 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031) = box17503_9_gram1162_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031 box17503_9_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a8 box17503_9_gram1162_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a1 box17503_9_gram1162_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905293a892769285954397a17251a94182a021a093a8a285 box17503_9_gram1162_run24_eq (box17503_9_gram1162_run32_eq))))

def box17503_9_gram1162 : Tree 11 := .close 38 0x80944093905293a892769285954397a17251a94182a021a093a8a28591839381a94182a0a285918375a154a193814381903182a053a891a851a850a89384918484a140a1a3814381a0818031
private theorem box17503_9_gram1162_checked : box17503_9_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1160_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1162_run (by decide +kernel)

def box17503_9_gram1160 : Tree 11 := .split 10 0xa087708387a174a1745187a575a154a1a25151a8 1 8 (186321595754437) box17503_9_gram1161 box17503_9_gram1162
private theorem box17503_9_gram1160_checked : box17503_9_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1154_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1160_run box17503_9_gram1160_left_eq box17503_9_gram1160_right_eq box17503_9_gram1161_checked box17503_9_gram1162_checked

def box17503_9_gram1154 : Tree 11 := .split 0 0x0 8 10 (-60200535394216) box17503_9_gram1155 box17503_9_gram1160
private theorem box17503_9_gram1154_checked : box17503_9_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1153_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1154_run box17503_9_gram1154_left_eq box17503_9_gram1154_right_eq box17503_9_gram1155_checked box17503_9_gram1160_checked

private theorem box17503_9_gram1163_run : box17503_9_gram1153_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1153_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1153_right

private def box17503_9_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1153_right 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1163_left : Option (Grid 11) := box17503_9_gram1163_leftRows.map Grid.ofRows
private theorem box17503_9_gram1163_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1153_right 0 0 8 10 (-60200535394216) false = box17503_9_gram1163_left := by decide +kernel

private def box17503_9_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1153_right 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1163_right : Option (Grid 11) := box17503_9_gram1163_rightRows.map Grid.ofRows
private theorem box17503_9_gram1163_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1153_right 0 0 8 10 (-60200535394216) true = box17503_9_gram1163_right := by decide +kernel

private def box17503_9_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1163_left.bind (run row17503Orientation.signs 5 0x9031938191a8a083a381))).map Grid.toRows)
private def box17503_9_gram1164_run0 : Option (Grid 11) := box17503_9_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1164_run0_eq : (box17503_9_gram1163_left.bind (run row17503Orientation.signs 5 0x9031938191a8a083a381)) = box17503_9_gram1164_run0 := by decide +kernel

private theorem box17503_9_gram1164_run : box17503_9_gram1163_left.bind (run row17503Orientation.signs 5 0x9031938191a8a083a381) = box17503_9_gram1164_run0 :=
  box17503_9_gram1164_run0_eq

private def box17503_9_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1164_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1164_left : Option (Grid 11) := box17503_9_gram1164_leftRows.map Grid.ofRows
private theorem box17503_9_gram1164_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1164_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1164_left := by decide +kernel

private def box17503_9_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1164_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1164_right : Option (Grid 11) := box17503_9_gram1164_rightRows.map Grid.ofRows
private theorem box17503_9_gram1164_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1164_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1164_right := by decide +kernel

private def box17503_9_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1164_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_9_gram1165_run0 : Option (Grid 11) := box17503_9_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1165_run0_eq : (box17503_9_gram1164_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a25151a8918484a1a0818031)) = box17503_9_gram1165_run0 := by decide +kernel

private def box17503_9_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1165_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1165_run8 : Option (Grid 11) := box17503_9_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1165_run8_eq : (box17503_9_gram1165_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_9_gram1165_run8 := by decide +kernel

private theorem box17503_9_gram1165_run : box17503_9_gram1164_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a093814381a25151a8918484a1a0818031) = box17503_9_gram1165_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a093814381a25151a8918484a1a0818031 box17503_9_gram1165_run0_eq (box17503_9_gram1165_run8_eq)

private def box17503_9_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1165_run8 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1165_left : Option (Grid 11) := box17503_9_gram1165_leftRows.map Grid.ofRows
private theorem box17503_9_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1165_run8 0 0 1 10 (116784291883524) false = box17503_9_gram1165_left := by decide +kernel

private def box17503_9_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1165_run8 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1165_right : Option (Grid 11) := box17503_9_gram1165_rightRows.map Grid.ofRows
private theorem box17503_9_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1165_run8 0 0 1 10 (116784291883524) true = box17503_9_gram1165_right := by decide +kernel

private def box17503_9_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1165_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a94182a021a053a8918475a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram1166_run0 : Option (Grid 11) := box17503_9_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1166_run0_eq : (box17503_9_gram1165_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a94182a021a053a8918475a184a1a381a081)) = box17503_9_gram1166_run0 := by decide +kernel

private def box17503_9_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1166_run0.bind (run row17503Orientation.signs 7 0x92769285954397a154a17251a941))).map Grid.toRows)
private def box17503_9_gram1166_run8 : Option (Grid 11) := box17503_9_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1166_run8_eq : (box17503_9_gram1166_run0.bind (run row17503Orientation.signs 7 0x92769285954397a154a17251a941)) = box17503_9_gram1166_run8 := by decide +kernel

private theorem box17503_9_gram1166_run : box17503_9_gram1165_left.bind (run row17503Orientation.signs 15 0x92769285954397a154a17251a94182a021a053a8918475a184a1a381a081) = box17503_9_gram1166_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x92769285954397a154a17251a94182a021a053a8918475a184a1a381a081 box17503_9_gram1166_run0_eq (box17503_9_gram1166_run8_eq)

def box17503_9_gram1166 : Tree 11 := .close 15 0x92769285954397a154a17251a94182a021a053a8918475a184a1a381a081
private theorem box17503_9_gram1166_checked : box17503_9_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1165_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1166_run (by decide +kernel)

private def box17503_9_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1165_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a891a89184a94375a184a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1167_run0 : Option (Grid 11) := box17503_9_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1167_run0_eq : (box17503_9_gram1165_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a891a89184a94375a184a1a381a081a941)) = box17503_9_gram1167_run0 := by decide +kernel

private def box17503_9_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1167_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a8))).map Grid.toRows)
private def box17503_9_gram1167_run8 : Option (Grid 11) := box17503_9_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1167_run8_eq : (box17503_9_gram1167_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a8)) = box17503_9_gram1167_run8 := by decide +kernel

private def box17503_9_gram1167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1167_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a1))).map Grid.toRows)
private def box17503_9_gram1167_run16 : Option (Grid 11) := box17503_9_gram1167_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1167_run16_eq : (box17503_9_gram1167_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a1)) = box17503_9_gram1167_run16 := by decide +kernel

private def box17503_9_gram1167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1167_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_9_gram1167_run24 : Option (Grid 11) := box17503_9_gram1167_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1167_run24_eq : (box17503_9_gram1167_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_9_gram1167_run24 := by decide +kernel

private theorem box17503_9_gram1167_run : box17503_9_gram1165_right.bind (run row17503Orientation.signs 25 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a891a89184a94375a184a1a381a081a941) = box17503_9_gram1167_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a891a89184a94375a184a1a381a081a941 box17503_9_gram1167_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a8 box17503_9_gram1167_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a28592859543976297a1 box17503_9_gram1167_run16_eq (box17503_9_gram1167_run24_eq)))

def box17503_9_gram1167 : Tree 11 := .close 25 0x21a7219772969276a28592859543976297a154a192a14381725182a021a093a853a891a89184a94375a184a1a381a081a941
private theorem box17503_9_gram1167_checked : box17503_9_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1165_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1167_run (by decide +kernel)

def box17503_9_gram1165 : Tree 11 := .split 12 0xa28582a0a28582a093814381a25151a8918484a1a0818031 1 10 (116784291883524) box17503_9_gram1166 box17503_9_gram1167
private theorem box17503_9_gram1165_checked : box17503_9_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1164_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1165_run box17503_9_gram1165_left_eq box17503_9_gram1165_right_eq box17503_9_gram1166_checked box17503_9_gram1167_checked

private def box17503_9_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1164_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381a251a941215053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1168_run0 : Option (Grid 11) := box17503_9_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1168_run0_eq : (box17503_9_gram1164_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381a251a941215053a891a851a850a884a1a381a0818031)) = box17503_9_gram1168_run0 := by decide +kernel

private def box17503_9_gram1168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1168_run0.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381a251a9412150))).map Grid.toRows)
private def box17503_9_gram1168_run8 : Option (Grid 11) := box17503_9_gram1168_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1168_run8_eq : (box17503_9_gram1168_run0.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381a251a9412150)) = box17503_9_gram1168_run8 := by decide +kernel

private def box17503_9_gram1168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1168_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_9_gram1168_run16 : Option (Grid 11) := box17503_9_gram1168_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1168_run16_eq : (box17503_9_gram1168_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_9_gram1168_run16 := by decide +kernel

private theorem box17503_9_gram1168_run : box17503_9_gram1164_right.bind (run row17503Orientation.signs 17 0x93a8a943954354a193814381a251a941215053a891a851a850a884a1a381a0818031) = box17503_9_gram1168_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a943954354a193814381a251a941215053a891a851a850a884a1a381a0818031 box17503_9_gram1168_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a943954354a193814381a251a9412150 box17503_9_gram1168_run8_eq (box17503_9_gram1168_run16_eq))

private def box17503_9_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1168_run16 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1168_left : Option (Grid 11) := box17503_9_gram1168_leftRows.map Grid.ofRows
private theorem box17503_9_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1168_run16 0 0 1 10 (116784291883524) false = box17503_9_gram1168_left := by decide +kernel

private def box17503_9_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1168_run16 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1168_right : Option (Grid 11) := box17503_9_gram1168_rightRows.map Grid.ofRows
private theorem box17503_9_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1168_run16 0 0 1 10 (116784291883524) true = box17503_9_gram1168_right := by decide +kernel

private def box17503_9_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1168_left.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a8918487a3a94375a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1169_run0 : Option (Grid 11) := box17503_9_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1169_run0_eq : (box17503_9_gram1168_left.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a8918487a3a94375a184a1a381a081a25121a0)) = box17503_9_gram1169_run0 := by decide +kernel

private def box17503_9_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1169_run0.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a89184))).map Grid.toRows)
private def box17503_9_gram1169_run8 : Option (Grid 11) := box17503_9_gram1169_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1169_run8_eq : (box17503_9_gram1169_run0.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a89184)) = box17503_9_gram1169_run8 := by decide +kernel

private def box17503_9_gram1169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1169_run8.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a1))).map Grid.toRows)
private def box17503_9_gram1169_run16 : Option (Grid 11) := box17503_9_gram1169_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1169_run16_eq : (box17503_9_gram1169_run8.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a1)) = box17503_9_gram1169_run16 := by decide +kernel

private def box17503_9_gram1169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1169_run16.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a8))).map Grid.toRows)
private def box17503_9_gram1169_run24 : Option (Grid 11) := box17503_9_gram1169_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1169_run24_eq : (box17503_9_gram1169_run16.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a8)) = box17503_9_gram1169_run24 := by decide +kernel

private def box17503_9_gram1169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1169_run24.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a9439052))).map Grid.toRows)
private def box17503_9_gram1169_run32 : Option (Grid 11) := box17503_9_gram1169_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1169_run32_eq : (box17503_9_gram1169_run24.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a298409892768295a9439052)) = box17503_9_gram1169_run32 := by decide +kernel

private def box17503_9_gram1169_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1169_run32.bind (run row17503Orientation.signs 6 0x5421213051204210321032a9))).map Grid.toRows)
private def box17503_9_gram1169_run40 : Option (Grid 11) := box17503_9_gram1169_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1169_run40_eq : (box17503_9_gram1169_run32.bind (run row17503Orientation.signs 6 0x5421213051204210321032a9)) = box17503_9_gram1169_run40 := by decide +kernel

private theorem box17503_9_gram1169_run : box17503_9_gram1168_left.bind (run row17503Orientation.signs 46 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a8918487a3a94375a184a1a381a081a25121a0) = box17503_9_gram1169_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a8918487a3a94375a184a1a381a081a25121a0 box17503_9_gram1169_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a89184 box17503_9_gram1169_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a1 box17503_9_gram1169_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a8 box17503_9_gram1169_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x5421213051204210321032a921a993a8a298409892768295a9439052 box17503_9_gram1169_run32_eq (box17503_9_gram1169_run40_eq)))))

def box17503_9_gram1169 : Tree 11 := .close 46 0x5421213051204210321032a921a993a8a298409892768295a943905292a1a25172514251502182a021a097a895a893a89276a94397a187a175a154a14381a251725121a093a851a850a8918487a3a94375a184a1a381a081a25121a0
private theorem box17503_9_gram1169_checked : box17503_9_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1168_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1169_run (by decide +kernel)

private def box17503_9_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1168_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a94375a14381a25121a093a851a890a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1170_run0 : Option (Grid 11) := box17503_9_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1170_run0_eq : (box17503_9_gram1168_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a94375a14381a25121a093a851a890a891a4a94384a1a381a081)) = box17503_9_gram1170_run0 := by decide +kernel

private def box17503_9_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1170_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a94375a14381a25121a0))).map Grid.toRows)
private def box17503_9_gram1170_run8 : Option (Grid 11) := box17503_9_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1170_run8_eq : (box17503_9_gram1170_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a94375a14381a25121a0)) = box17503_9_gram1170_run8 := by decide +kernel

private def box17503_9_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1170_run8.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_9_gram1170_run16 : Option (Grid 11) := box17503_9_gram1170_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1170_run16_eq : (box17503_9_gram1170_run8.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_9_gram1170_run16 := by decide +kernel

private theorem box17503_9_gram1170_run : box17503_9_gram1168_right.bind (run row17503Orientation.signs 18 0x93a8a943a25121a093a8a94375a14381a25121a093a851a890a891a4a94384a1a381a081) = box17503_9_gram1170_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a943a25121a093a8a94375a14381a25121a093a851a890a891a4a94384a1a381a081 box17503_9_gram1170_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a943a25121a093a8a94375a14381a25121a0 box17503_9_gram1170_run8_eq (box17503_9_gram1170_run16_eq))

private def box17503_9_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1170_run16 0 0 8 10 (-66487619448584) false).map Grid.toRows)
private def box17503_9_gram1170_left : Option (Grid 11) := box17503_9_gram1170_leftRows.map Grid.ofRows
private theorem box17503_9_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1170_run16 0 0 8 10 (-66487619448584) false = box17503_9_gram1170_left := by decide +kernel

private def box17503_9_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1170_run16 0 0 8 10 (-66487619448584) true).map Grid.toRows)
private def box17503_9_gram1170_right : Option (Grid 11) := box17503_9_gram1170_rightRows.map Grid.ofRows
private theorem box17503_9_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1170_run16 0 0 8 10 (-66487619448584) true = box17503_9_gram1170_right := by decide +kernel

private def box17503_9_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1170_left.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1171_run0 : Option (Grid 11) := box17503_9_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1171_run0_eq : (box17503_9_gram1170_left.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3a94387a184a140a1a381a081a25121a0)) = box17503_9_gram1171_run0 := by decide +kernel

private def box17503_9_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1171_run0.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3))).map Grid.toRows)
private def box17503_9_gram1171_run8 : Option (Grid 11) := box17503_9_gram1171_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1171_run8_eq : (box17503_9_gram1171_run0.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3)) = box17503_9_gram1171_run8 := by decide +kernel

private def box17503_9_gram1171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1171_run8.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a251725142515021))).map Grid.toRows)
private def box17503_9_gram1171_run16 : Option (Grid 11) := box17503_9_gram1171_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1171_run16_eq : (box17503_9_gram1171_run8.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a251725142515021)) = box17503_9_gram1171_run16 := by decide +kernel

private def box17503_9_gram1171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1171_run16.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a943))).map Grid.toRows)
private def box17503_9_gram1171_run24 : Option (Grid 11) := box17503_9_gram1171_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1171_run24_eq : (box17503_9_gram1171_run16.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a943)) = box17503_9_gram1171_run24 := by decide +kernel

private def box17503_9_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1171_run24.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a8))).map Grid.toRows)
private def box17503_9_gram1171_run32 : Option (Grid 11) := box17503_9_gram1171_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1171_run32_eq : (box17503_9_gram1171_run24.bind (run row17503Orientation.signs 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a8)) = box17503_9_gram1171_run32 := by decide +kernel

private def box17503_9_gram1171_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1171_run32.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280918021808240))).map Grid.toRows)
private def box17503_9_gram1171_run40 : Option (Grid 11) := box17503_9_gram1171_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1171_run40_eq : (box17503_9_gram1171_run32.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280918021808240)) = box17503_9_gram1171_run40 := by decide +kernel

private theorem box17503_9_gram1171_run : box17503_9_gram1170_left.bind (run row17503Orientation.signs 48 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3a94387a184a140a1a381a081a25121a0) = box17503_9_gram1171_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3a94387a184a140a1a381a081a25121a0 box17503_9_gram1171_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3 box17503_9_gram1171_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a251725142515021 box17503_9_gram1171_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a943 box17503_9_gram1171_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a8 box17503_9_gram1171_run32_eq (box17503_9_gram1171_run40_eq)))))

def box17503_9_gram1171 : Tree 11 := .close 48 0xa932a941a3213290a2809180218082403240923091302130321082a932a993a892a8a29842984098927682a58295a9439043905292a14381a25172514251502121a097a895a893a891a851a850a887a3a94387a184a140a1a381a081a25121a0
private theorem box17503_9_gram1171_checked : box17503_9_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1170_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1171_run (by decide +kernel)

private def box17503_9_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1170_right.bind (run row17503Orientation.signs 8 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a851a887a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1172_run0 : Option (Grid 11) := box17503_9_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1172_run0_eq : (box17503_9_gram1170_right.bind (run row17503Orientation.signs 8 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a851a887a3a94384a1a381a081a25121a0)) = box17503_9_gram1172_run0 := by decide +kernel

private def box17503_9_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1172_run0.bind (run row17503Orientation.signs 8 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a8))).map Grid.toRows)
private def box17503_9_gram1172_run8 : Option (Grid 11) := box17503_9_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1172_run8_eq : (box17503_9_gram1172_run0.bind (run row17503Orientation.signs 8 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a8)) = box17503_9_gram1172_run8 := by decide +kernel

private def box17503_9_gram1172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1172_run8.bind (run row17503Orientation.signs 8 0xa29882a77296927682959285a94387a1))).map Grid.toRows)
private def box17503_9_gram1172_run16 : Option (Grid 11) := box17503_9_gram1172_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1172_run16_eq : (box17503_9_gram1172_run8.bind (run row17503Orientation.signs 8 0xa29882a77296927682959285a94387a1)) = box17503_9_gram1172_run16 := by decide +kernel

private theorem box17503_9_gram1172_run : box17503_9_gram1170_right.bind (run row17503Orientation.signs 24 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a851a887a3a94384a1a381a081a25121a0) = box17503_9_gram1172_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a851a887a3a94384a1a381a081a25121a0 box17503_9_gram1172_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a8 box17503_9_gram1172_run8_eq (box17503_9_gram1172_run16_eq))

def box17503_9_gram1172 : Tree 11 := .close 24 0xa29882a77296927682959285a94387a14381a251725182a021a097a895a893a851a887a3a94384a1a381a081a25121a0
private theorem box17503_9_gram1172_checked : box17503_9_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1170_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1172_run (by decide +kernel)

def box17503_9_gram1170 : Tree 11 := .split 18 0x93a8a943a25121a093a8a94375a14381a25121a093a851a890a891a4a94384a1a381a081 8 10 (-66487619448584) box17503_9_gram1171 box17503_9_gram1172
private theorem box17503_9_gram1170_checked : box17503_9_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1168_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1170_run box17503_9_gram1170_left_eq box17503_9_gram1170_right_eq box17503_9_gram1171_checked box17503_9_gram1172_checked

def box17503_9_gram1168 : Tree 11 := .split 17 0x93a8a943954354a193814381a251a941215053a891a851a850a884a1a381a0818031 1 10 (116784291883524) box17503_9_gram1169 box17503_9_gram1170
private theorem box17503_9_gram1168_checked : box17503_9_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1164_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1168_run box17503_9_gram1168_left_eq box17503_9_gram1168_right_eq box17503_9_gram1169_checked box17503_9_gram1170_checked

def box17503_9_gram1164 : Tree 11 := .split 5 0x9031938191a8a083a381 1 8 (186321595754437) box17503_9_gram1165 box17503_9_gram1168
private theorem box17503_9_gram1164_checked : box17503_9_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1163_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1164_run box17503_9_gram1164_left_eq box17503_9_gram1164_right_eq box17503_9_gram1165_checked box17503_9_gram1168_checked

private def box17503_9_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1163_right.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_9_gram1173_run0 : Option (Grid 11) := box17503_9_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1173_run0_eq : (box17503_9_gram1163_right.bind (run row17503Orientation.signs 1 0x9183)) = box17503_9_gram1173_run0 := by decide +kernel

private theorem box17503_9_gram1173_run : box17503_9_gram1163_right.bind (run row17503Orientation.signs 1 0x9183) = box17503_9_gram1173_run0 :=
  box17503_9_gram1173_run0_eq

private def box17503_9_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1173_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1173_left : Option (Grid 11) := box17503_9_gram1173_leftRows.map Grid.ofRows
private theorem box17503_9_gram1173_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1173_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1173_left := by decide +kernel

private def box17503_9_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1173_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1173_right : Option (Grid 11) := box17503_9_gram1173_rightRows.map Grid.ofRows
private theorem box17503_9_gram1173_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1173_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1173_right := by decide +kernel

private def box17503_9_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1173_left.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1174_run0 : Option (Grid 11) := box17503_9_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1174_run0_eq : (box17503_9_gram1173_left.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1174_run0 := by decide +kernel

private def box17503_9_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1174_run0.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a8))).map Grid.toRows)
private def box17503_9_gram1174_run8 : Option (Grid 11) := box17503_9_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1174_run8_eq : (box17503_9_gram1174_run0.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a8)) = box17503_9_gram1174_run8 := by decide +kernel

private def box17503_9_gram1174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1174_run8.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1))).map Grid.toRows)
private def box17503_9_gram1174_run16 : Option (Grid 11) := box17503_9_gram1174_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1174_run16_eq : (box17503_9_gram1174_run8.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1)) = box17503_9_gram1174_run16 := by decide +kernel

private def box17503_9_gram1174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1174_run16.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a28592859543))).map Grid.toRows)
private def box17503_9_gram1174_run24 : Option (Grid 11) := box17503_9_gram1174_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1174_run24_eq : (box17503_9_gram1174_run16.bind (run row17503Orientation.signs 8 0x908490a2905240a1a0418490a9404098a2859285905282a0a28592859543)) = box17503_9_gram1174_run24 := by decide +kernel

private def box17503_9_gram1174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1174_run24.bind (run row17503Orientation.signs 7 0x908490a2905240a1a0418490a940))).map Grid.toRows)
private def box17503_9_gram1174_run32 : Option (Grid 11) := box17503_9_gram1174_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1174_run32_eq : (box17503_9_gram1174_run24.bind (run row17503Orientation.signs 7 0x908490a2905240a1a0418490a940)) = box17503_9_gram1174_run32 := by decide +kernel

private theorem box17503_9_gram1174_run : box17503_9_gram1173_left.bind (run row17503Orientation.signs 39 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1174_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a850a89184918384a1a3819381a0818031 box17503_9_gram1174_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a8 box17503_9_gram1174_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1 box17503_9_gram1174_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x908490a2905240a1a0418490a9404098a2859285905282a0a28592859543 box17503_9_gram1174_run24_eq (box17503_9_gram1174_run32_eq))))

def box17503_9_gram1174 : Tree 11 := .close 39 0x908490a2905240a1a0418490a9404098a2859285905282a0a2859285954382a093a8a285a94182a09084918354a1938143814081a2519031215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1174_checked : box17503_9_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1173_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1174_run (by decide +kernel)

private def box17503_9_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1173_right.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1175_run0 : Option (Grid 11) := box17503_9_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1175_run0_eq : (box17503_9_gram1173_right.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_9_gram1175_run0 := by decide +kernel

private def box17503_9_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1175_run0.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a8))).map Grid.toRows)
private def box17503_9_gram1175_run8 : Option (Grid 11) := box17503_9_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1175_run8_eq : (box17503_9_gram1175_run0.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a8)) = box17503_9_gram1175_run8 := by decide +kernel

private def box17503_9_gram1175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1175_run8.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a1))).map Grid.toRows)
private def box17503_9_gram1175_run16 : Option (Grid 11) := box17503_9_gram1175_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1175_run16_eq : (box17503_9_gram1175_run8.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a1)) = box17503_9_gram1175_run16 := by decide +kernel

private def box17503_9_gram1175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1175_run16.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1175_run24 : Option (Grid 11) := box17503_9_gram1175_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1175_run24_eq : (box17503_9_gram1175_run16.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0)) = box17503_9_gram1175_run24 := by decide +kernel

private def box17503_9_gram1175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1175_run24.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a941))).map Grid.toRows)
private def box17503_9_gram1175_run32 : Option (Grid 11) := box17503_9_gram1175_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1175_run32_eq : (box17503_9_gram1175_run24.bind (run row17503Orientation.signs 8 0x95a893a8a28582a0a28582a0a285a941)) = box17503_9_gram1175_run32 := by decide +kernel

private theorem box17503_9_gram1175_run : box17503_9_gram1173_right.bind (run row17503Orientation.signs 40 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a850a890a4918484a140a1a381a0818031) = box17503_9_gram1175_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a850a890a4918484a140a1a381a0818031 box17503_9_gram1175_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a8 box17503_9_gram1175_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a1 box17503_9_gram1175_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0 box17503_9_gram1175_run24_eq (box17503_9_gram1175_run32_eq))))

private def box17503_9_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1175_run32 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1175_left : Option (Grid 11) := box17503_9_gram1175_leftRows.map Grid.ofRows
private theorem box17503_9_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1175_run32 0 0 1 10 (116784291883524) false = box17503_9_gram1175_left := by decide +kernel

private def box17503_9_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1175_run32 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1175_right : Option (Grid 11) := box17503_9_gram1175_rightRows.map Grid.ofRows
private theorem box17503_9_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1175_run32 0 0 1 10 (116784291883524) true = box17503_9_gram1175_right := by decide +kernel

private def box17503_9_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1175_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184918397a175a184a1a381a081a94182a0))).map Grid.toRows)
private def box17503_9_gram1176_run0 : Option (Grid 11) := box17503_9_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1176_run0_eq : (box17503_9_gram1175_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184918397a175a184a1a381a081a94182a0)) = box17503_9_gram1176_run0 := by decide +kernel

private def box17503_9_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1176_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184))).map Grid.toRows)
private def box17503_9_gram1176_run8 : Option (Grid 11) := box17503_9_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1176_run8_eq : (box17503_9_gram1176_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184)) = box17503_9_gram1176_run8 := by decide +kernel

private def box17503_9_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1176_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a0))).map Grid.toRows)
private def box17503_9_gram1176_run16 : Option (Grid 11) := box17503_9_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1176_run16_eq : (box17503_9_gram1176_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a0)) = box17503_9_gram1176_run16 := by decide +kernel

private def box17503_9_gram1176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1176_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928595439762))).map Grid.toRows)
private def box17503_9_gram1176_run24 : Option (Grid 11) := box17503_9_gram1176_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1176_run24_eq : (box17503_9_gram1176_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928595439762)) = box17503_9_gram1176_run24 := by decide +kernel

private theorem box17503_9_gram1176_run : box17503_9_gram1175_left.bind (run row17503Orientation.signs 32 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184918397a175a184a1a381a081a94182a0) = box17503_9_gram1176_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184918397a175a184a1a381a081a94182a0 box17503_9_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184 box17503_9_gram1176_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a0 box17503_9_gram1176_run16_eq (box17503_9_gram1176_run24_eq)))

def box17503_9_gram1176 : Tree 11 := .close 32 0x21a7219772969276a28592859543976297a154a192a14381a2517251a94182a021a093a853a851a87296a28592859184918397a175a184a1a381a081a94182a0
private theorem box17503_9_gram1176_checked : box17503_9_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1175_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1176_run (by decide +kernel)

private def box17503_9_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1175_right.bind (run row17503Orientation.signs 8 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a28591849183a94375a184a140a1a381a08182a0))).map Grid.toRows)
private def box17503_9_gram1177_run0 : Option (Grid 11) := box17503_9_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1177_run0_eq : (box17503_9_gram1175_right.bind (run row17503Orientation.signs 8 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a28591849183a94375a184a140a1a381a08182a0)) = box17503_9_gram1177_run0 := by decide +kernel

private def box17503_9_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1177_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a2859184))).map Grid.toRows)
private def box17503_9_gram1177_run8 : Option (Grid 11) := box17503_9_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1177_run8_eq : (box17503_9_gram1177_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a2859184)) = box17503_9_gram1177_run8 := by decide +kernel

private def box17503_9_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1177_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a892769285a943954397a154a143817251a941))).map Grid.toRows)
private def box17503_9_gram1177_run16 : Option (Grid 11) := box17503_9_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1177_run16_eq : (box17503_9_gram1177_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a892769285a943954397a154a143817251a941)) = box17503_9_gram1177_run16 := by decide +kernel

private def box17503_9_gram1177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1177_run16.bind (run row17503Orientation.signs 6 0x80944093905295a893a89276))).map Grid.toRows)
private def box17503_9_gram1177_run24 : Option (Grid 11) := box17503_9_gram1177_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1177_run24_eq : (box17503_9_gram1177_run16.bind (run row17503Orientation.signs 6 0x80944093905295a893a89276)) = box17503_9_gram1177_run24 := by decide +kernel

private theorem box17503_9_gram1177_run : box17503_9_gram1175_right.bind (run row17503Orientation.signs 30 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a28591849183a94375a184a140a1a381a08182a0) = box17503_9_gram1177_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a28591849183a94375a184a140a1a381a08182a0 box17503_9_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a2859184 box17503_9_gram1177_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905295a893a892769285a943954397a154a143817251a941 box17503_9_gram1177_run16_eq (box17503_9_gram1177_run24_eq)))

def box17503_9_gram1177 : Tree 11 := .close 30 0x80944093905295a893a892769285a943954397a154a143817251a94182a021a093a853a851a850a8a28591849183a94375a184a140a1a381a08182a0
private theorem box17503_9_gram1177_checked : box17503_9_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1175_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1177_run (by decide +kernel)

def box17503_9_gram1175 : Tree 11 := .split 40 0x95a893a8a28582a0a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a285954382a093a854a190a193814381a251a941215053a891a851a850a890a4918484a140a1a381a0818031 1 10 (116784291883524) box17503_9_gram1176 box17503_9_gram1177
private theorem box17503_9_gram1175_checked : box17503_9_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1173_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1175_run box17503_9_gram1175_left_eq box17503_9_gram1175_right_eq box17503_9_gram1176_checked box17503_9_gram1177_checked

def box17503_9_gram1173 : Tree 11 := .split 1 0x9183 1 8 (186321595754437) box17503_9_gram1174 box17503_9_gram1175
private theorem box17503_9_gram1173_checked : box17503_9_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1163_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1173_run box17503_9_gram1173_left_eq box17503_9_gram1173_right_eq box17503_9_gram1174_checked box17503_9_gram1175_checked

def box17503_9_gram1163 : Tree 11 := .split 0 0x0 8 10 (-60200535394216) box17503_9_gram1164 box17503_9_gram1173
private theorem box17503_9_gram1163_checked : box17503_9_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1153_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1163_run box17503_9_gram1163_left_eq box17503_9_gram1163_right_eq box17503_9_gram1164_checked box17503_9_gram1173_checked

def box17503_9_gram1153 : Tree 11 := .split 2 0x84318031 1 10 (110497207829156) box17503_9_gram1154 box17503_9_gram1163
theorem box17503_9_gram1153_checked : box17503_9_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1141_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1153_run box17503_9_gram1153_left_eq box17503_9_gram1153_right_eq box17503_9_gram1154_checked box17503_9_gram1163_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
