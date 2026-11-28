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
private theorem box17503_9_gram1101_run : box17503_9_gram1100_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1100_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1100_left

private def box17503_9_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1100_left 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1101_left : Option (Grid 11) := box17503_9_gram1101_leftRows.map Grid.ofRows
private theorem box17503_9_gram1101_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1100_left 0 0 8 10 (-85348871611687) false = box17503_9_gram1101_left := by decide +kernel

private def box17503_9_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1100_left 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1101_right : Option (Grid 11) := box17503_9_gram1101_rightRows.map Grid.ofRows
private theorem box17503_9_gram1101_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1100_left 0 0 8 10 (-85348871611687) true = box17503_9_gram1101_right := by decide +kernel

private def box17503_9_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1101_left.bind (run row17503Orientation.signs 8 0x403154a1438153a891a851a884a1a381))).map Grid.toRows)
private def box17503_9_gram1102_run0 : Option (Grid 11) := box17503_9_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1102_run0_eq : (box17503_9_gram1101_left.bind (run row17503Orientation.signs 8 0x403154a1438153a891a851a884a1a381)) = box17503_9_gram1102_run0 := by decide +kernel

private theorem box17503_9_gram1102_run : box17503_9_gram1101_left.bind (run row17503Orientation.signs 8 0x403154a1438153a891a851a884a1a381) = box17503_9_gram1102_run0 :=
  box17503_9_gram1102_run0_eq

private def box17503_9_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1102_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1102_left : Option (Grid 11) := box17503_9_gram1102_leftRows.map Grid.ofRows
private theorem box17503_9_gram1102_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1102_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1102_left := by decide +kernel

private def box17503_9_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1102_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1102_right : Option (Grid 11) := box17503_9_gram1102_rightRows.map Grid.ofRows
private theorem box17503_9_gram1102_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1102_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1102_right := by decide +kernel

private def box17503_9_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1102_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a075a193814381a081a25151a89184a08384a1a3818031))).map Grid.toRows)
private def box17503_9_gram1103_run0 : Option (Grid 11) := box17503_9_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1103_run0_eq : (box17503_9_gram1102_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a075a193814381a081a25151a89184a08384a1a3818031)) = box17503_9_gram1103_run0 := by decide +kernel

private def box17503_9_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1103_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a075a193814381))).map Grid.toRows)
private def box17503_9_gram1103_run8 : Option (Grid 11) := box17503_9_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1103_run8_eq : (box17503_9_gram1103_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a075a193814381)) = box17503_9_gram1103_run8 := by decide +kernel

private def box17503_9_gram1103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1103_run8.bind (run row17503Orientation.signs 1 0x7251))).map Grid.toRows)
private def box17503_9_gram1103_run16 : Option (Grid 11) := box17503_9_gram1103_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1103_run16_eq : (box17503_9_gram1103_run8.bind (run row17503Orientation.signs 1 0x7251)) = box17503_9_gram1103_run16 := by decide +kernel

private theorem box17503_9_gram1103_run : box17503_9_gram1102_left.bind (run row17503Orientation.signs 17 0x725121a0a28582a0a28582a075a193814381a081a25151a89184a08384a1a3818031) = box17503_9_gram1103_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x725121a0a28582a0a28582a075a193814381a081a25151a89184a08384a1a3818031 box17503_9_gram1103_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x725121a0a28582a0a28582a075a193814381 box17503_9_gram1103_run8_eq (box17503_9_gram1103_run16_eq))

private def box17503_9_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1103_run16 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram1103_left : Option (Grid 11) := box17503_9_gram1103_leftRows.map Grid.ofRows
private theorem box17503_9_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1103_run16 0 0 1 10 (104210123774788) false = box17503_9_gram1103_left := by decide +kernel

private def box17503_9_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1103_run16 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram1103_right : Option (Grid 11) := box17503_9_gram1103_rightRows.map Grid.ofRows
private theorem box17503_9_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1103_run16 0 0 1 10 (104210123774788) true = box17503_9_gram1103_right := by decide +kernel

private def box17503_9_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1103_left.bind (run row17503Orientation.signs 8 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a94397a184a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_9_gram1104_run0 : Option (Grid 11) := box17503_9_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1104_run0_eq : (box17503_9_gram1103_left.bind (run row17503Orientation.signs 8 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a94397a184a1a381a081a2517251a94121a0)) = box17503_9_gram1104_run0 := by decide +kernel

private def box17503_9_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1104_run0.bind (run row17503Orientation.signs 8 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a943))).map Grid.toRows)
private def box17503_9_gram1104_run8 : Option (Grid 11) := box17503_9_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1104_run8_eq : (box17503_9_gram1104_run0.bind (run row17503Orientation.signs 8 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a943)) = box17503_9_gram1104_run8 := by decide +kernel

private def box17503_9_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1104_run8.bind (run row17503Orientation.signs 8 0x943292a142a14381a2514251a941a92121a05120))).map Grid.toRows)
private def box17503_9_gram1104_run16 : Option (Grid 11) := box17503_9_gram1104_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1104_run16_eq : (box17503_9_gram1104_run8.bind (run row17503Orientation.signs 8 0x943292a142a14381a2514251a941a92121a05120)) = box17503_9_gram1104_run16 := by decide +kernel

private def box17503_9_gram1104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1104_run16.bind (run row17503Orientation.signs 2 0x943292a1))).map Grid.toRows)
private def box17503_9_gram1104_run24 : Option (Grid 11) := box17503_9_gram1104_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1104_run24_eq : (box17503_9_gram1104_run16.bind (run row17503Orientation.signs 2 0x943292a1)) = box17503_9_gram1104_run24 := by decide +kernel

private theorem box17503_9_gram1104_run : box17503_9_gram1103_left.bind (run row17503Orientation.signs 26 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a94397a184a1a381a081a2517251a94121a0) = box17503_9_gram1104_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a94397a184a1a381a081a2517251a94121a0 box17503_9_gram1104_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a943 box17503_9_gram1104_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x943292a142a14381a2514251a941a92121a05120 box17503_9_gram1104_run16_eq (box17503_9_gram1104_run24_eq)))

def box17503_9_gram1104 : Tree 11 := .close 26 0x943292a142a14381a2514251a941a92121a05120a210321021a950a8927693849184a94397a184a1a381a081a2517251a94121a0
private theorem box17503_9_gram1104_checked : box17503_9_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1103_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1104_run (by decide +kernel)

private def box17503_9_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1103_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a89276918497a184a1a081a941))).map Grid.toRows)
private def box17503_9_gram1105_run0 : Option (Grid 11) := box17503_9_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1105_run0_eq : (box17503_9_gram1103_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a89276918497a184a1a081a941)) = box17503_9_gram1105_run0 := by decide +kernel

private def box17503_9_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1105_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a0))).map Grid.toRows)
private def box17503_9_gram1105_run8 : Option (Grid 11) := box17503_9_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1105_run8_eq : (box17503_9_gram1105_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a0)) = box17503_9_gram1105_run8 := by decide +kernel

private def box17503_9_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1105_run8.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_9_gram1105_run16 : Option (Grid 11) := box17503_9_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1105_run16_eq : (box17503_9_gram1105_run8.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_9_gram1105_run16 := by decide +kernel

private theorem box17503_9_gram1105_run : box17503_9_gram1103_right.bind (run row17503Orientation.signs 19 0x21a7219772969276976297a192a1a2517251a94121a091a851a89276918497a184a1a081a941) = box17503_9_gram1105_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276976297a192a1a2517251a94121a091a851a89276918497a184a1a081a941 box17503_9_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276976297a192a1a2517251a94121a0 box17503_9_gram1105_run8_eq (box17503_9_gram1105_run16_eq))

def box17503_9_gram1105 : Tree 11 := .close 19 0x21a7219772969276976297a192a1a2517251a94121a091a851a89276918497a184a1a081a941
private theorem box17503_9_gram1105_checked : box17503_9_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1103_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1105_run (by decide +kernel)

def box17503_9_gram1103 : Tree 11 := .split 17 0x725121a0a28582a0a28582a075a193814381a081a25151a89184a08384a1a3818031 1 10 (104210123774788) box17503_9_gram1104 box17503_9_gram1105
private theorem box17503_9_gram1103_checked : box17503_9_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1102_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1103_run box17503_9_gram1103_left_eq box17503_9_gram1103_right_eq box17503_9_gram1104_checked box17503_9_gram1105_checked

private def box17503_9_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1102_right.bind (run row17503Orientation.signs 8 0x215051a850a85198a041403195a8954354a193814381a94153a891a851a8504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1106_run0 : Option (Grid 11) := box17503_9_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1106_run0_eq : (box17503_9_gram1102_right.bind (run row17503Orientation.signs 8 0x215051a850a85198a041403195a8954354a193814381a94153a891a851a8504384a140a1a3814381a0818031)) = box17503_9_gram1106_run0 := by decide +kernel

private def box17503_9_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1106_run0.bind (run row17503Orientation.signs 8 0x215051a850a85198a041403195a8954354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_9_gram1106_run8 : Option (Grid 11) := box17503_9_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1106_run8_eq : (box17503_9_gram1106_run0.bind (run row17503Orientation.signs 8 0x215051a850a85198a041403195a8954354a193814381a94153a891a8)) = box17503_9_gram1106_run8 := by decide +kernel

private def box17503_9_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1106_run8.bind (run row17503Orientation.signs 6 0x215051a850a85198a0414031))).map Grid.toRows)
private def box17503_9_gram1106_run16 : Option (Grid 11) := box17503_9_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1106_run16_eq : (box17503_9_gram1106_run8.bind (run row17503Orientation.signs 6 0x215051a850a85198a0414031)) = box17503_9_gram1106_run16 := by decide +kernel

private theorem box17503_9_gram1106_run : box17503_9_gram1102_right.bind (run row17503Orientation.signs 22 0x215051a850a85198a041403195a8954354a193814381a94153a891a851a8504384a140a1a3814381a0818031) = box17503_9_gram1106_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x215051a850a85198a041403195a8954354a193814381a94153a891a851a8504384a140a1a3814381a0818031 box17503_9_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x215051a850a85198a041403195a8954354a193814381a94153a891a8 box17503_9_gram1106_run8_eq (box17503_9_gram1106_run16_eq))

private def box17503_9_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1106_run16 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram1106_left : Option (Grid 11) := box17503_9_gram1106_leftRows.map Grid.ofRows
private theorem box17503_9_gram1106_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1106_run16 0 0 1 10 (104210123774788) false = box17503_9_gram1106_left := by decide +kernel

private def box17503_9_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1106_run16 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram1106_right : Option (Grid 11) := box17503_9_gram1106_rightRows.map Grid.ofRows
private theorem box17503_9_gram1106_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1106_run16 0 0 1 10 (104210123774788) true = box17503_9_gram1106_right := by decide +kernel

private def box17503_9_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1106_left.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a851a897a175a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1107_run0 : Option (Grid 11) := box17503_9_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1107_run0_eq : (box17503_9_gram1106_left.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a851a897a175a184a1a381a081a251a941)) = box17503_9_gram1107_run0 := by decide +kernel

private def box17503_9_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1107_run0.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a8))).map Grid.toRows)
private def box17503_9_gram1107_run8 : Option (Grid 11) := box17503_9_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1107_run8_eq : (box17503_9_gram1107_run0.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a8)) = box17503_9_gram1107_run8 := by decide +kernel

private def box17503_9_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1107_run8.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a1))).map Grid.toRows)
private def box17503_9_gram1107_run16 : Option (Grid 11) := box17503_9_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1107_run16_eq : (box17503_9_gram1107_run8.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a1)) = box17503_9_gram1107_run16 := by decide +kernel

private def box17503_9_gram1107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1107_run16.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5))).map Grid.toRows)
private def box17503_9_gram1107_run24 : Option (Grid 11) := box17503_9_gram1107_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1107_run24_eq : (box17503_9_gram1107_run16.bind (run row17503Orientation.signs 8 0x32a8a2858294825442934253824342a1321021a94298927682a5)) = box17503_9_gram1107_run24 := by decide +kernel

private def box17503_9_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1107_run24.bind (run row17503Orientation.signs 5 0x32a8a285829482544293))).map Grid.toRows)
private def box17503_9_gram1107_run32 : Option (Grid 11) := box17503_9_gram1107_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1107_run32_eq : (box17503_9_gram1107_run24.bind (run row17503Orientation.signs 5 0x32a8a285829482544293)) = box17503_9_gram1107_run32 := by decide +kernel

private theorem box17503_9_gram1107_run : box17503_9_gram1106_left.bind (run row17503Orientation.signs 37 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a851a897a175a184a1a381a081a251a941) = box17503_9_gram1107_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a851a897a175a184a1a381a081a251a941 box17503_9_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a8 box17503_9_gram1107_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a1 box17503_9_gram1107_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x32a8a2858294825442934253824342a1321021a94298927682a5 box17503_9_gram1107_run24_eq (box17503_9_gram1107_run32_eq))))

def box17503_9_gram1107 : Tree 11 := .close 37 0x32a8a2858294825442934253824342a1321021a94298927682a5829592a1a2517251425121a0927675a154a14381a251725121a095a893a853a851a897a175a184a1a381a081a251a941
private theorem box17503_9_gram1107_checked : box17503_9_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1106_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1107_run (by decide +kernel)

private def box17503_9_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1106_right.bind (run row17503Orientation.signs 8 0xa25121a097a175a1a25151a891a4a081))).map Grid.toRows)
private def box17503_9_gram1108_run0 : Option (Grid 11) := box17503_9_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1108_run0_eq : (box17503_9_gram1106_right.bind (run row17503Orientation.signs 8 0xa25121a097a175a1a25151a891a4a081)) = box17503_9_gram1108_run0 := by decide +kernel

private theorem box17503_9_gram1108_run : box17503_9_gram1106_right.bind (run row17503Orientation.signs 8 0xa25121a097a175a1a25151a891a4a081) = box17503_9_gram1108_run0 :=
  box17503_9_gram1108_run0_eq

private def box17503_9_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1108_run0 0 0 8 10 (-91635955666055) false).map Grid.toRows)
private def box17503_9_gram1108_left : Option (Grid 11) := box17503_9_gram1108_leftRows.map Grid.ofRows
private theorem box17503_9_gram1108_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1108_run0 0 0 8 10 (-91635955666055) false = box17503_9_gram1108_left := by decide +kernel

private def box17503_9_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1108_run0 0 0 8 10 (-91635955666055) true).map Grid.toRows)
private def box17503_9_gram1108_right : Option (Grid 11) := box17503_9_gram1108_rightRows.map Grid.ofRows
private theorem box17503_9_gram1108_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1108_run0 0 0 8 10 (-91635955666055) true = box17503_9_gram1108_right := by decide +kernel

private def box17503_9_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1108_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a2517251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_9_gram1109_run0 : Option (Grid 11) := box17503_9_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1109_run0_eq : (box17503_9_gram1108_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a2517251a94121a053a891a851a8a381a081)) = box17503_9_gram1109_run0 := by decide +kernel

private def box17503_9_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1109_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a251))).map Grid.toRows)
private def box17503_9_gram1109_run8 : Option (Grid 11) := box17503_9_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1109_run8_eq : (box17503_9_gram1109_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a251)) = box17503_9_gram1109_run8 := by decide +kernel

private def box17503_9_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1109_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351))).map Grid.toRows)
private def box17503_9_gram1109_run16 : Option (Grid 11) := box17503_9_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1109_run16_eq : (box17503_9_gram1109_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351)) = box17503_9_gram1109_run16 := by decide +kernel

private def box17503_9_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1109_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130))).map Grid.toRows)
private def box17503_9_gram1109_run24 : Option (Grid 11) := box17503_9_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1109_run24_eq : (box17503_9_gram1109_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2517251425132512130)) = box17503_9_gram1109_run24 := by decide +kernel

private def box17503_9_gram1109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1109_run24.bind (run row17503Orientation.signs 4 0x4296927664536592))).map Grid.toRows)
private def box17503_9_gram1109_run32 : Option (Grid 11) := box17503_9_gram1109_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1109_run32_eq : (box17503_9_gram1109_run24.bind (run row17503Orientation.signs 4 0x4296927664536592)) = box17503_9_gram1109_run32 := by decide +kernel

private theorem box17503_9_gram1109_run : box17503_9_gram1108_left.bind (run row17503Orientation.signs 36 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a2517251a94121a053a891a851a8a381a081) = box17503_9_gram1109_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a2517251a94121a053a891a851a8a381a081 box17503_9_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a251 box17503_9_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351 box17503_9_gram1109_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x4296927664536592637292a142a1a2517251425132512130 box17503_9_gram1109_run24_eq (box17503_9_gram1109_run32_eq))))

def box17503_9_gram1109 : Tree 11 := .close 36 0x4296927664536592637292a142a1a2517251425132512130321032a87296927682a5829592a14351a251725121a095a8927675a154a1a2517251a94121a053a891a851a8a381a081
private theorem box17503_9_gram1109_checked : box17503_9_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1108_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1109_run (by decide +kernel)

private def box17503_9_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1108_right.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1110_run0 : Option (Grid 11) := box17503_9_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1110_run0_eq : (box17503_9_gram1108_right.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0)) = box17503_9_gram1110_run0 := by decide +kernel

private def box17503_9_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1110_run0.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a941))).map Grid.toRows)
private def box17503_9_gram1110_run8 : Option (Grid 11) := box17503_9_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1110_run8_eq : (box17503_9_gram1110_run0.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a941)) = box17503_9_gram1110_run8 := by decide +kernel

private def box17503_9_gram1110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1110_run8.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296))).map Grid.toRows)
private def box17503_9_gram1110_run16 : Option (Grid 11) := box17503_9_gram1110_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1110_run16_eq : (box17503_9_gram1110_run8.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296)) = box17503_9_gram1110_run16 := by decide +kernel

private def box17503_9_gram1110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1110_run16.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351))).map Grid.toRows)
private def box17503_9_gram1110_run24 : Option (Grid 11) := box17503_9_gram1110_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1110_run24_eq : (box17503_9_gram1110_run16.bind (run row17503Orientation.signs 8 0x429692769273645365926372976292a142a1a2714351)) = box17503_9_gram1110_run24 := by decide +kernel

private def box17503_9_gram1110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1110_run24.bind (run row17503Orientation.signs 3 0x429692769273))).map Grid.toRows)
private def box17503_9_gram1110_run32 : Option (Grid 11) := box17503_9_gram1110_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1110_run32_eq : (box17503_9_gram1110_run24.bind (run row17503Orientation.signs 3 0x429692769273)) = box17503_9_gram1110_run32 := by decide +kernel

private theorem box17503_9_gram1110_run : box17503_9_gram1108_right.bind (run row17503Orientation.signs 35 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0) = box17503_9_gram1110_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0 box17503_9_gram1110_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a941 box17503_9_gram1110_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296 box17503_9_gram1110_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x429692769273645365926372976292a142a1a2714351 box17503_9_gram1110_run24_eq (box17503_9_gram1110_run32_eq))))

def box17503_9_gram1110 : Tree 11 := .close 35 0x429692769273645365926372976292a142a1a2714351a2517251425132512130321093a87296927675a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_9_gram1110_checked : box17503_9_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1108_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1110_run (by decide +kernel)

def box17503_9_gram1108 : Tree 11 := .split 8 0xa25121a097a175a1a25151a891a4a081 8 10 (-91635955666055) box17503_9_gram1109 box17503_9_gram1110
private theorem box17503_9_gram1108_checked : box17503_9_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1106_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1108_run box17503_9_gram1108_left_eq box17503_9_gram1108_right_eq box17503_9_gram1109_checked box17503_9_gram1110_checked

def box17503_9_gram1106 : Tree 11 := .split 22 0x215051a850a85198a041403195a8954354a193814381a94153a891a851a8504384a140a1a3814381a0818031 1 10 (104210123774788) box17503_9_gram1107 box17503_9_gram1108
private theorem box17503_9_gram1106_checked : box17503_9_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1102_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1106_run box17503_9_gram1106_left_eq box17503_9_gram1106_right_eq box17503_9_gram1107_checked box17503_9_gram1108_checked

def box17503_9_gram1102 : Tree 11 := .split 8 0x403154a1438153a891a851a884a1a381 1 8 (186321595754437) box17503_9_gram1103 box17503_9_gram1106
private theorem box17503_9_gram1102_checked : box17503_9_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1101_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1102_run box17503_9_gram1102_left_eq box17503_9_gram1102_right_eq box17503_9_gram1103_checked box17503_9_gram1106_checked

private def box17503_9_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1101_right.bind (run row17503Orientation.signs 6 0x87a575a191a851a8a083a381))).map Grid.toRows)
private def box17503_9_gram1111_run0 : Option (Grid 11) := box17503_9_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1111_run0_eq : (box17503_9_gram1101_right.bind (run row17503Orientation.signs 6 0x87a575a191a851a8a083a381)) = box17503_9_gram1111_run0 := by decide +kernel

private theorem box17503_9_gram1111_run : box17503_9_gram1101_right.bind (run row17503Orientation.signs 6 0x87a575a191a851a8a083a381) = box17503_9_gram1111_run0 :=
  box17503_9_gram1111_run0_eq

private def box17503_9_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1111_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1111_left : Option (Grid 11) := box17503_9_gram1111_leftRows.map Grid.ofRows
private theorem box17503_9_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1111_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1111_left := by decide +kernel

private def box17503_9_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1111_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1111_right : Option (Grid 11) := box17503_9_gram1111_rightRows.map Grid.ofRows
private theorem box17503_9_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1111_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1111_right := by decide +kernel

private def box17503_9_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1111_left.bind (run row17503Orientation.signs 8 0xa251425182a021a0a28582a0954375a154a193814381a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1112_run0 : Option (Grid 11) := box17503_9_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1112_run0_eq : (box17503_9_gram1111_left.bind (run row17503Orientation.signs 8 0xa251425182a021a0a28582a0954375a154a193814381a25153a851a8918484a1a381a0818031)) = box17503_9_gram1112_run0 := by decide +kernel

private def box17503_9_gram1112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1112_run0.bind (run row17503Orientation.signs 8 0xa251425182a021a0a28582a0954375a154a193814381))).map Grid.toRows)
private def box17503_9_gram1112_run8 : Option (Grid 11) := box17503_9_gram1112_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1112_run8_eq : (box17503_9_gram1112_run0.bind (run row17503Orientation.signs 8 0xa251425182a021a0a28582a0954375a154a193814381)) = box17503_9_gram1112_run8 := by decide +kernel

private def box17503_9_gram1112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1112_run8.bind (run row17503Orientation.signs 3 0xa251425182a0))).map Grid.toRows)
private def box17503_9_gram1112_run16 : Option (Grid 11) := box17503_9_gram1112_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1112_run16_eq : (box17503_9_gram1112_run8.bind (run row17503Orientation.signs 3 0xa251425182a0)) = box17503_9_gram1112_run16 := by decide +kernel

private theorem box17503_9_gram1112_run : box17503_9_gram1111_left.bind (run row17503Orientation.signs 19 0xa251425182a021a0a28582a0954375a154a193814381a25153a851a8918484a1a381a0818031) = box17503_9_gram1112_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa251425182a021a0a28582a0954375a154a193814381a25153a851a8918484a1a381a0818031 box17503_9_gram1112_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa251425182a021a0a28582a0954375a154a193814381 box17503_9_gram1112_run8_eq (box17503_9_gram1112_run16_eq))

private def box17503_9_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1112_run16 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1112_left : Option (Grid 11) := box17503_9_gram1112_leftRows.map Grid.ofRows
private theorem box17503_9_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1112_run16 0 0 8 10 (-79061787557319) false = box17503_9_gram1112_left := by decide +kernel

private def box17503_9_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1112_run16 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1112_right : Option (Grid 11) := box17503_9_gram1112_rightRows.map Grid.ofRows
private theorem box17503_9_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1112_run16 0 0 8 10 (-79061787557319) true = box17503_9_gram1112_right := by decide +kernel

private def box17503_9_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1112_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8a285918484a1))).map Grid.toRows)
private def box17503_9_gram1113_run0 : Option (Grid 11) := box17503_9_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1113_run0_eq : (box17503_9_gram1112_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8a285918484a1)) = box17503_9_gram1113_run0 := by decide +kernel

private def box17503_9_gram1113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1113_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_9_gram1113_run8 : Option (Grid 11) := box17503_9_gram1113_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1113_run8_eq : (box17503_9_gram1113_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_9_gram1113_run8 := by decide +kernel

private theorem box17503_9_gram1113_run : box17503_9_gram1112_left.bind (run row17503Orientation.signs 10 0x927697a192a17251a94121a091a8a285918484a1) = box17503_9_gram1113_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a17251a94121a091a8a285918484a1 box17503_9_gram1113_run0_eq (box17503_9_gram1113_run8_eq)

def box17503_9_gram1113 : Tree 11 := .close 10 0x927697a192a17251a94121a091a8a285918484a1
private theorem box17503_9_gram1113_checked : box17503_9_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1112_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1113_run (by decide +kernel)

private def box17503_9_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1112_right.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296a2859285918487a184a1a381a08182a0))).map Grid.toRows)
private def box17503_9_gram1114_run0 : Option (Grid 11) := box17503_9_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1114_run0_eq : (box17503_9_gram1112_right.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296a2859285918487a184a1a381a08182a0)) = box17503_9_gram1114_run0 := by decide +kernel

private def box17503_9_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1114_run0.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296))).map Grid.toRows)
private def box17503_9_gram1114_run8 : Option (Grid 11) := box17503_9_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1114_run8_eq : (box17503_9_gram1114_run0.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296)) = box17503_9_gram1114_run8 := by decide +kernel

private def box17503_9_gram1114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1114_run8.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762905275a154a192a142a193817251a941))).map Grid.toRows)
private def box17503_9_gram1114_run16 : Option (Grid 11) := box17503_9_gram1114_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1114_run16_eq : (box17503_9_gram1114_run8.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762905275a154a192a142a193817251a941)) = box17503_9_gram1114_run16 := by decide +kernel

private def box17503_9_gram1114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1114_run16.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762))).map Grid.toRows)
private def box17503_9_gram1114_run24 : Option (Grid 11) := box17503_9_gram1114_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1114_run24_eq : (box17503_9_gram1114_run16.bind (run row17503Orientation.signs 8 0x421040982197729692769785928595439762)) = box17503_9_gram1114_run24 := by decide +kernel

private def box17503_9_gram1114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1114_run24.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_9_gram1114_run32 : Option (Grid 11) := box17503_9_gram1114_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1114_run32_eq : (box17503_9_gram1114_run24.bind (run row17503Orientation.signs 1 0x4210)) = box17503_9_gram1114_run32 := by decide +kernel

private theorem box17503_9_gram1114_run : box17503_9_gram1112_right.bind (run row17503Orientation.signs 33 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296a2859285918487a184a1a381a08182a0) = box17503_9_gram1114_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296a2859285918487a184a1a381a08182a0 box17503_9_gram1114_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296 box17503_9_gram1114_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x421040982197729692769785928595439762905275a154a192a142a193817251a941 box17503_9_gram1114_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x421040982197729692769785928595439762 box17503_9_gram1114_run24_eq (box17503_9_gram1114_run32_eq))))

def box17503_9_gram1114 : Tree 11 := .close 33 0x421040982197729692769785928595439762905275a154a192a142a193817251a941752182a021a053a891a851a850a87296a2859285918487a184a1a381a08182a0
private theorem box17503_9_gram1114_checked : box17503_9_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1112_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1114_run (by decide +kernel)

def box17503_9_gram1112 : Tree 11 := .split 19 0xa251425182a021a0a28582a0954375a154a193814381a25153a851a8918484a1a381a0818031 8 10 (-79061787557319) box17503_9_gram1113 box17503_9_gram1114
private theorem box17503_9_gram1112_checked : box17503_9_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1111_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1112_run box17503_9_gram1112_left_eq box17503_9_gram1112_right_eq box17503_9_gram1113_checked box17503_9_gram1114_checked

private def box17503_9_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1111_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a891a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1115_run0 : Option (Grid 11) := box17503_9_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1115_run0_eq : (box17503_9_gram1111_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a891a851a850a884a1a3819381a0818031)) = box17503_9_gram1115_run0 := by decide +kernel

private def box17503_9_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1115_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a8))).map Grid.toRows)
private def box17503_9_gram1115_run8 : Option (Grid 11) := box17503_9_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1115_run8_eq : (box17503_9_gram1115_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a8)) = box17503_9_gram1115_run8 := by decide +kernel

private def box17503_9_gram1115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1115_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a095a8954375a1))).map Grid.toRows)
private def box17503_9_gram1115_run16 : Option (Grid 11) := box17503_9_gram1115_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1115_run16_eq : (box17503_9_gram1115_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a095a8954375a1)) = box17503_9_gram1115_run16 := by decide +kernel

private theorem box17503_9_gram1115_run : box17503_9_gram1111_right.bind (run row17503Orientation.signs 23 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a891a851a850a884a1a3819381a0818031) = box17503_9_gram1115_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a891a851a850a884a1a3819381a0818031 box17503_9_gram1115_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a8 box17503_9_gram1115_run8_eq (box17503_9_gram1115_run16_eq))

private def box17503_9_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1115_run16 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1115_left : Option (Grid 11) := box17503_9_gram1115_leftRows.map Grid.ofRows
private theorem box17503_9_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1115_run16 0 0 8 10 (-79061787557319) false = box17503_9_gram1115_left := by decide +kernel

private def box17503_9_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1115_run16 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1115_right : Option (Grid 11) := box17503_9_gram1115_rightRows.map Grid.ofRows
private theorem box17503_9_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1115_run16 0 0 8 10 (-79061787557319) true = box17503_9_gram1115_right := by decide +kernel

private def box17503_9_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1115_left.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a850a8a98584a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1116_run0 : Option (Grid 11) := box17503_9_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run0_eq : (box17503_9_gram1115_left.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a850a8a98584a140a1a381a081a25121a0)) = box17503_9_gram1116_run0 := by decide +kernel

private def box17503_9_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1116_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a8))).map Grid.toRows)
private def box17503_9_gram1116_run8 : Option (Grid 11) := box17503_9_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run8_eq : (box17503_9_gram1116_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a8)) = box17503_9_gram1116_run8 := by decide +kernel

private def box17503_9_gram1116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1116_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a1))).map Grid.toRows)
private def box17503_9_gram1116_run16 : Option (Grid 11) := box17503_9_gram1116_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run16_eq : (box17503_9_gram1116_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a1)) = box17503_9_gram1116_run16 := by decide +kernel

private def box17503_9_gram1116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1116_run16.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a092769543))).map Grid.toRows)
private def box17503_9_gram1116_run24 : Option (Grid 11) := box17503_9_gram1116_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run24_eq : (box17503_9_gram1116_run16.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a092769543)) = box17503_9_gram1116_run24 := by decide +kernel

private def box17503_9_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1116_run24.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a08490))).map Grid.toRows)
private def box17503_9_gram1116_run32 : Option (Grid 11) := box17503_9_gram1116_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run32_eq : (box17503_9_gram1116_run24.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a08490)) = box17503_9_gram1116_run32 := by decide +kernel

private def box17503_9_gram1116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1116_run32.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a89384))).map Grid.toRows)
private def box17503_9_gram1116_run40 : Option (Grid 11) := box17503_9_gram1116_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run40_eq : (box17503_9_gram1116_run32.bind (run row17503Orientation.signs 8 0x905292a1a291a251a941502121a091809130a920a21050a89384)) = box17503_9_gram1116_run40 := by decide +kernel

private def box17503_9_gram1116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1116_run40.bind (run row17503Orientation.signs 5 0x905292a1a291a251a941))).map Grid.toRows)
private def box17503_9_gram1116_run48 : Option (Grid 11) := box17503_9_gram1116_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1116_run48_eq : (box17503_9_gram1116_run40.bind (run row17503Orientation.signs 5 0x905292a1a291a251a941)) = box17503_9_gram1116_run48 := by decide +kernel

private theorem box17503_9_gram1116_run : box17503_9_gram1115_left.bind (run row17503Orientation.signs 53 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a850a8a98584a140a1a381a081a25121a0) = box17503_9_gram1116_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a850a8a98584a140a1a381a081a25121a0 box17503_9_gram1116_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a8 box17503_9_gram1116_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a1 box17503_9_gram1116_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a092769543 box17503_9_gram1116_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a08490 box17503_9_gram1116_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a291a251a941502121a091809130a920a21050a89384 box17503_9_gram1116_run40_eq (box17503_9_gram1116_run48_eq))))))

def box17503_9_gram1116 : Tree 11 := .close 53 0x905292a1a291a251a941502121a091809130a920a21050a893849184908490524381a041502121a084904098905292a1a251502121a09276954397a1a251725121a093a891a475a154a14381a251a94121a053a891a851a890a850a8a98584a140a1a381a081a25121a0
private theorem box17503_9_gram1116_checked : box17503_9_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1115_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1116_run (by decide +kernel)

private def box17503_9_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1115_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a850a8918484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1117_run0 : Option (Grid 11) := box17503_9_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1117_run0_eq : (box17503_9_gram1115_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a850a8918484a140a1a381a081a25121a0)) = box17503_9_gram1117_run0 := by decide +kernel

private def box17503_9_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1117_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a8))).map Grid.toRows)
private def box17503_9_gram1117_run8 : Option (Grid 11) := box17503_9_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1117_run8_eq : (box17503_9_gram1117_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a8)) = box17503_9_gram1117_run8 := by decide +kernel

private def box17503_9_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1117_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a89276954397a154a14381a251))).map Grid.toRows)
private def box17503_9_gram1117_run16 : Option (Grid 11) := box17503_9_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1117_run16_eq : (box17503_9_gram1117_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a093a89276954397a154a14381a251)) = box17503_9_gram1117_run16 := by decide +kernel

private def box17503_9_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1117_run16.bind (run row17503Orientation.signs 6 0x80944093905292a1a2515021))).map Grid.toRows)
private def box17503_9_gram1117_run24 : Option (Grid 11) := box17503_9_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1117_run24_eq : (box17503_9_gram1117_run16.bind (run row17503Orientation.signs 6 0x80944093905292a1a2515021)) = box17503_9_gram1117_run24 := by decide +kernel

private theorem box17503_9_gram1117_run : box17503_9_gram1115_right.bind (run row17503Orientation.signs 30 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a850a8918484a140a1a381a081a25121a0) = box17503_9_gram1117_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a850a8918484a140a1a381a081a25121a0 box17503_9_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a8 box17503_9_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905292a1a251502121a093a89276954397a154a14381a251 box17503_9_gram1117_run16_eq (box17503_9_gram1117_run24_eq)))

def box17503_9_gram1117 : Tree 11 := .close 30 0x80944093905292a1a251502121a093a89276954397a154a14381a2517251a94121a093a853a891a851a890a850a8918484a140a1a381a081a25121a0
private theorem box17503_9_gram1117_checked : box17503_9_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1115_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1117_run (by decide +kernel)

def box17503_9_gram1115 : Tree 11 := .split 23 0xa25121a0a25121a095a8954375a154a193814381a251a9419031215053a891a851a850a884a1a3819381a0818031 8 10 (-79061787557319) box17503_9_gram1116 box17503_9_gram1117
private theorem box17503_9_gram1115_checked : box17503_9_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1111_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1115_run box17503_9_gram1115_left_eq box17503_9_gram1115_right_eq box17503_9_gram1116_checked box17503_9_gram1117_checked

def box17503_9_gram1111 : Tree 11 := .split 6 0x87a575a191a851a8a083a381 1 8 (186321595754437) box17503_9_gram1112 box17503_9_gram1115
private theorem box17503_9_gram1111_checked : box17503_9_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1101_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1111_run box17503_9_gram1111_left_eq box17503_9_gram1111_right_eq box17503_9_gram1112_checked box17503_9_gram1115_checked

def box17503_9_gram1101 : Tree 11 := .split 0 0x0 8 10 (-85348871611687) box17503_9_gram1102 box17503_9_gram1111
theorem box17503_9_gram1101_checked : box17503_9_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1100_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1101_run box17503_9_gram1101_left_eq box17503_9_gram1101_right_eq box17503_9_gram1102_checked box17503_9_gram1111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
