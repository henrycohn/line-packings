module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1170_run : box17503_7_gram1169_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1169_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1169_left

private def box17503_7_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1169_left 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1170_left : Option (Grid 11) := box17503_7_gram1170_leftRows.map Grid.ofRows
private theorem box17503_7_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1169_left 0 0 1 8 (123978338667382) false = box17503_7_gram1170_left := by decide +kernel

private def box17503_7_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1169_left 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1170_right : Option (Grid 11) := box17503_7_gram1170_rightRows.map Grid.ofRows
private theorem box17503_7_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1169_left 0 0 1 8 (123978338667382) true = box17503_7_gram1170_right := by decide +kernel

private def box17503_7_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1170_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram1171_run0 : Option (Grid 11) := box17503_7_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1171_run0_eq : (box17503_7_gram1170_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram1171_run0 := by decide +kernel

private theorem box17503_7_gram1171_run : box17503_7_gram1170_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram1171_run0 :=
  box17503_7_gram1171_run0_eq

private def box17503_7_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1171_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1171_left : Option (Grid 11) := box17503_7_gram1171_leftRows.map Grid.ofRows
private theorem box17503_7_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1171_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1171_left := by decide +kernel

private def box17503_7_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1171_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1171_right : Option (Grid 11) := box17503_7_gram1171_rightRows.map Grid.ofRows
private theorem box17503_7_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1171_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1171_right := by decide +kernel

private def box17503_7_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1171_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081))).map Grid.toRows)
private def box17503_7_gram1172_run0 : Option (Grid 11) := box17503_7_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1172_run0_eq : (box17503_7_gram1171_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081)) = box17503_7_gram1172_run0 := by decide +kernel

private theorem box17503_7_gram1172_run : box17503_7_gram1171_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081) = box17503_7_gram1172_run0 :=
  box17503_7_gram1172_run0_eq

private def box17503_7_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1172_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1172_left : Option (Grid 11) := box17503_7_gram1172_leftRows.map Grid.ofRows
private theorem box17503_7_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1172_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1172_left := by decide +kernel

private def box17503_7_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1172_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1172_right : Option (Grid 11) := box17503_7_gram1172_rightRows.map Grid.ofRows
private theorem box17503_7_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1172_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1172_right := by decide +kernel

private def box17503_7_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1172_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1a25153a851a850a89084a381408184a0))).map Grid.toRows)
private def box17503_7_gram1173_run0 : Option (Grid 11) := box17503_7_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1173_run0_eq : (box17503_7_gram1172_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1a25153a851a850a89084a381408184a0)) = box17503_7_gram1173_run0 := by decide +kernel

private def box17503_7_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1173_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1))).map Grid.toRows)
private def box17503_7_gram1173_run8 : Option (Grid 11) := box17503_7_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1173_run8_eq : (box17503_7_gram1173_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1)) = box17503_7_gram1173_run8 := by decide +kernel

private def box17503_7_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1173_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a0))).map Grid.toRows)
private def box17503_7_gram1173_run16 : Option (Grid 11) := box17503_7_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1173_run16_eq : (box17503_7_gram1173_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a0)) = box17503_7_gram1173_run16 := by decide +kernel

private def box17503_7_gram1173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1173_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a28592859184))).map Grid.toRows)
private def box17503_7_gram1173_run24 : Option (Grid 11) := box17503_7_gram1173_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1173_run24_eq : (box17503_7_gram1173_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a28592859184)) = box17503_7_gram1173_run24 := by decide +kernel

private def box17503_7_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1173_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_7_gram1173_run32 : Option (Grid 11) := box17503_7_gram1173_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1173_run32_eq : (box17503_7_gram1173_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_7_gram1173_run32 := by decide +kernel

private theorem box17503_7_gram1173_run : box17503_7_gram1172_left.bind (run row17503Orientation.signs 34 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1a25153a851a850a89084a381408184a0) = box17503_7_gram1173_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1a25153a851a850a89084a381408184a0 box17503_7_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1 box17503_7_gram1173_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a0 box17503_7_gram1173_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a121a0a980a920a28592859184 box17503_7_gram1173_run24_eq (box17503_7_gram1173_run32_eq))))

def box17503_7_gram1173 : Tree 11 := .close 34 0x809490a2905292a121a0a980a920a285928591849543906292a193814381908184a082a021a0a980a285918482a082a5605254a1a25153a851a850a89084a381408184a0
private theorem box17503_7_gram1173_checked : box17503_7_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1172_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1173_run (by decide +kernel)

private def box17503_7_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1172_right.bind (run row17503Orientation.signs 8 0x43104098905292a1a98121a0a28591849543938184a082a054a143814081a25184a053a851a850a8a381a081))).map Grid.toRows)
private def box17503_7_gram1174_run0 : Option (Grid 11) := box17503_7_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1174_run0_eq : (box17503_7_gram1172_right.bind (run row17503Orientation.signs 8 0x43104098905292a1a98121a0a28591849543938184a082a054a143814081a25184a053a851a850a8a381a081)) = box17503_7_gram1174_run0 := by decide +kernel

private def box17503_7_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1174_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a98121a0a28591849543938184a082a054a14381))).map Grid.toRows)
private def box17503_7_gram1174_run8 : Option (Grid 11) := box17503_7_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1174_run8_eq : (box17503_7_gram1174_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a98121a0a28591849543938184a082a054a14381)) = box17503_7_gram1174_run8 := by decide +kernel

private def box17503_7_gram1174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1174_run8.bind (run row17503Orientation.signs 6 0x43104098905292a1a98121a0))).map Grid.toRows)
private def box17503_7_gram1174_run16 : Option (Grid 11) := box17503_7_gram1174_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1174_run16_eq : (box17503_7_gram1174_run8.bind (run row17503Orientation.signs 6 0x43104098905292a1a98121a0)) = box17503_7_gram1174_run16 := by decide +kernel

private theorem box17503_7_gram1174_run : box17503_7_gram1172_right.bind (run row17503Orientation.signs 22 0x43104098905292a1a98121a0a28591849543938184a082a054a143814081a25184a053a851a850a8a381a081) = box17503_7_gram1174_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098905292a1a98121a0a28591849543938184a082a054a143814081a25184a053a851a850a8a381a081 box17503_7_gram1174_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098905292a1a98121a0a28591849543938184a082a054a14381 box17503_7_gram1174_run8_eq (box17503_7_gram1174_run16_eq))

def box17503_7_gram1174 : Tree 11 := .close 22 0x43104098905292a1a98121a0a28591849543938184a082a054a143814081a25184a053a851a850a8a381a081
private theorem box17503_7_gram1174_checked : box17503_7_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1172_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1174_run (by decide +kernel)

def box17503_7_gram1172 : Tree 11 := .split 5 0x904191a451a440a1a081 8 10 (-83614375205029) box17503_7_gram1173 box17503_7_gram1174
private theorem box17503_7_gram1172_checked : box17503_7_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1171_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1172_run box17503_7_gram1172_left_eq box17503_7_gram1172_right_eq box17503_7_gram1173_checked box17503_7_gram1174_checked

private def box17503_7_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1171_right.bind (run row17503Orientation.signs 3 0x51a4a081a041))).map Grid.toRows)
private def box17503_7_gram1175_run0 : Option (Grid 11) := box17503_7_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1175_run0_eq : (box17503_7_gram1171_right.bind (run row17503Orientation.signs 3 0x51a4a081a041)) = box17503_7_gram1175_run0 := by decide +kernel

private theorem box17503_7_gram1175_run : box17503_7_gram1171_right.bind (run row17503Orientation.signs 3 0x51a4a081a041) = box17503_7_gram1175_run0 :=
  box17503_7_gram1175_run0_eq

private def box17503_7_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1175_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1175_left : Option (Grid 11) := box17503_7_gram1175_leftRows.map Grid.ofRows
private theorem box17503_7_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1175_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1175_left := by decide +kernel

private def box17503_7_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1175_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1175_right : Option (Grid 11) := box17503_7_gram1175_rightRows.map Grid.ofRows
private theorem box17503_7_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1175_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1175_right := by decide +kernel

private def box17503_7_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1175_left.bind (run row17503Orientation.signs 8 0x9041a28591a4a98182a0a28591a4a98182a091a454a1a9814081a25153a851a891a484a1a381))).map Grid.toRows)
private def box17503_7_gram1176_run0 : Option (Grid 11) := box17503_7_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1176_run0_eq : (box17503_7_gram1175_left.bind (run row17503Orientation.signs 8 0x9041a28591a4a98182a0a28591a4a98182a091a454a1a9814081a25153a851a891a484a1a381)) = box17503_7_gram1176_run0 := by decide +kernel

private def box17503_7_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1176_run0.bind (run row17503Orientation.signs 8 0x9041a28591a4a98182a0a28591a4a98182a091a454a1))).map Grid.toRows)
private def box17503_7_gram1176_run8 : Option (Grid 11) := box17503_7_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1176_run8_eq : (box17503_7_gram1176_run0.bind (run row17503Orientation.signs 8 0x9041a28591a4a98182a0a28591a4a98182a091a454a1)) = box17503_7_gram1176_run8 := by decide +kernel

private def box17503_7_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1176_run8.bind (run row17503Orientation.signs 3 0x9041a28591a4))).map Grid.toRows)
private def box17503_7_gram1176_run16 : Option (Grid 11) := box17503_7_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1176_run16_eq : (box17503_7_gram1176_run8.bind (run row17503Orientation.signs 3 0x9041a28591a4)) = box17503_7_gram1176_run16 := by decide +kernel

private theorem box17503_7_gram1176_run : box17503_7_gram1175_left.bind (run row17503Orientation.signs 19 0x9041a28591a4a98182a0a28591a4a98182a091a454a1a9814081a25153a851a891a484a1a381) = box17503_7_gram1176_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9041a28591a4a98182a0a28591a4a98182a091a454a1a9814081a25153a851a891a484a1a381 box17503_7_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9041a28591a4a98182a0a28591a4a98182a091a454a1 box17503_7_gram1176_run8_eq (box17503_7_gram1176_run16_eq))

private def box17503_7_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1176_run16 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1176_left : Option (Grid 11) := box17503_7_gram1176_leftRows.map Grid.ofRows
private theorem box17503_7_gram1176_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1176_run16 0 0 1 8 (111698619368893) false = box17503_7_gram1176_left := by decide +kernel

private def box17503_7_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1176_run16 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1176_right : Option (Grid 11) := box17503_7_gram1176_rightRows.map Grid.ofRows
private theorem box17503_7_gram1176_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1176_run16 0 0 1 8 (111698619368893) true = box17503_7_gram1176_right := by decide +kernel

private def box17503_7_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1176_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908121a050a89184954384a193814381a081))).map Grid.toRows)
private def box17503_7_gram1177_run0 : Option (Grid 11) := box17503_7_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1177_run0_eq : (box17503_7_gram1176_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908121a050a89184954384a193814381a081)) = box17503_7_gram1177_run0 := by decide +kernel

private def box17503_7_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1177_run0.bind (run row17503Orientation.signs 5 0x90a2905292a1a9819081))).map Grid.toRows)
private def box17503_7_gram1177_run8 : Option (Grid 11) := box17503_7_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1177_run8_eq : (box17503_7_gram1177_run0.bind (run row17503Orientation.signs 5 0x90a2905292a1a9819081)) = box17503_7_gram1177_run8 := by decide +kernel

private theorem box17503_7_gram1177_run : box17503_7_gram1176_left.bind (run row17503Orientation.signs 13 0x90a2905292a1a981908121a050a89184954384a193814381a081) = box17503_7_gram1177_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a2905292a1a981908121a050a89184954384a193814381a081 box17503_7_gram1177_run0_eq (box17503_7_gram1177_run8_eq)

def box17503_7_gram1177 : Tree 11 := .close 13 0x90a2905292a1a981908121a050a89184954384a193814381a081
private theorem box17503_7_gram1177_checked : box17503_7_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1176_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1177_run (by decide +kernel)

private def box17503_7_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1176_right.bind (run row17503Orientation.signs 8 0xa940a920a092905292a19081408121a091a850a891849084a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1178_run0 : Option (Grid 11) := box17503_7_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1178_run0_eq : (box17503_7_gram1176_right.bind (run row17503Orientation.signs 8 0xa940a920a092905292a19081408121a091a850a891849084a943954384a1a38193814381a0818031)) = box17503_7_gram1178_run0 := by decide +kernel

private def box17503_7_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1178_run0.bind (run row17503Orientation.signs 8 0xa940a920a092905292a19081408121a091a850a891849084))).map Grid.toRows)
private def box17503_7_gram1178_run8 : Option (Grid 11) := box17503_7_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1178_run8_eq : (box17503_7_gram1178_run0.bind (run row17503Orientation.signs 8 0xa940a920a092905292a19081408121a091a850a891849084)) = box17503_7_gram1178_run8 := by decide +kernel

private def box17503_7_gram1178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1178_run8.bind (run row17503Orientation.signs 4 0xa940a920a0929052))).map Grid.toRows)
private def box17503_7_gram1178_run16 : Option (Grid 11) := box17503_7_gram1178_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1178_run16_eq : (box17503_7_gram1178_run8.bind (run row17503Orientation.signs 4 0xa940a920a0929052)) = box17503_7_gram1178_run16 := by decide +kernel

private theorem box17503_7_gram1178_run : box17503_7_gram1176_right.bind (run row17503Orientation.signs 20 0xa940a920a092905292a19081408121a091a850a891849084a943954384a1a38193814381a0818031) = box17503_7_gram1178_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa940a920a092905292a19081408121a091a850a891849084a943954384a1a38193814381a0818031 box17503_7_gram1178_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a920a092905292a19081408121a091a850a891849084 box17503_7_gram1178_run8_eq (box17503_7_gram1178_run16_eq))

def box17503_7_gram1178 : Tree 11 := .close 20 0xa940a920a092905292a19081408121a091a850a891849084a943954384a1a38193814381a0818031
private theorem box17503_7_gram1178_checked : box17503_7_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1176_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1178_run (by decide +kernel)

def box17503_7_gram1176 : Tree 11 := .split 19 0x9041a28591a4a98182a0a28591a4a98182a091a454a1a9814081a25153a851a891a484a1a381 1 8 (111698619368893) box17503_7_gram1177 box17503_7_gram1178
private theorem box17503_7_gram1176_checked : box17503_7_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1175_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1176_run box17503_7_gram1176_left_eq box17503_7_gram1176_right_eq box17503_7_gram1177_checked box17503_7_gram1178_checked

private def box17503_7_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1175_right.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram1179_run0 : Option (Grid 11) := box17503_7_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1179_run0_eq : (box17503_7_gram1175_right.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081)) = box17503_7_gram1179_run0 := by decide +kernel

private def box17503_7_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1179_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a250))).map Grid.toRows)
private def box17503_7_gram1179_run8 : Option (Grid 11) := box17503_7_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1179_run8_eq : (box17503_7_gram1179_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a250)) = box17503_7_gram1179_run8 := by decide +kernel

private def box17503_7_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1179_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a2859184))).map Grid.toRows)
private def box17503_7_gram1179_run16 : Option (Grid 11) := box17503_7_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1179_run16_eq : (box17503_7_gram1179_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a2859184)) = box17503_7_gram1179_run16 := by decide +kernel

private def box17503_7_gram1179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1179_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0))).map Grid.toRows)
private def box17503_7_gram1179_run24 : Option (Grid 11) := box17503_7_gram1179_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1179_run24_eq : (box17503_7_gram1179_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a98191a4a980a920906221a0)) = box17503_7_gram1179_run24 := by decide +kernel

private def box17503_7_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1179_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_7_gram1179_run32 : Option (Grid 11) := box17503_7_gram1179_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1179_run32_eq : (box17503_7_gram1179_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_7_gram1179_run32 := by decide +kernel

private theorem box17503_7_gram1179_run : box17503_7_gram1175_right.bind (run row17503Orientation.signs 33 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081) = box17503_7_gram1179_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081 box17503_7_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a250 box17503_7_gram1179_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a2859184 box17503_7_gram1179_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a1a98191a4a980a920906221a0 box17503_7_gram1179_run24_eq (box17503_7_gram1179_run32_eq))))

def box17503_7_gram1179 : Tree 11 := .close 33 0x905292a190a1a98191a4a980a920906221a0a285928595439381908182a0a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081
private theorem box17503_7_gram1179_checked : box17503_7_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1175_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1179_run (by decide +kernel)

def box17503_7_gram1175 : Tree 11 := .split 3 0x51a4a081a041 8 10 (-83614375205029) box17503_7_gram1176 box17503_7_gram1179
private theorem box17503_7_gram1175_checked : box17503_7_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1171_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1175_run box17503_7_gram1175_left_eq box17503_7_gram1175_right_eq box17503_7_gram1176_checked box17503_7_gram1179_checked

def box17503_7_gram1171 : Tree 11 := .split 1 0x8031 1 10 (159642561373885) box17503_7_gram1172 box17503_7_gram1175
private theorem box17503_7_gram1171_checked : box17503_7_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1170_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1171_run box17503_7_gram1171_left_eq box17503_7_gram1171_right_eq box17503_7_gram1172_checked box17503_7_gram1175_checked

private def box17503_7_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1170_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram1180_run0 : Option (Grid 11) := box17503_7_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1180_run0_eq : (box17503_7_gram1170_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram1180_run0 := by decide +kernel

private theorem box17503_7_gram1180_run : box17503_7_gram1170_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram1180_run0 :=
  box17503_7_gram1180_run0_eq

private def box17503_7_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1180_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1180_left : Option (Grid 11) := box17503_7_gram1180_leftRows.map Grid.ofRows
private theorem box17503_7_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1180_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1180_left := by decide +kernel

private def box17503_7_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1180_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1180_right : Option (Grid 11) := box17503_7_gram1180_rightRows.map Grid.ofRows
private theorem box17503_7_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1180_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1180_right := by decide +kernel

private def box17503_7_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1180_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a451a4))).map Grid.toRows)
private def box17503_7_gram1181_run0 : Option (Grid 11) := box17503_7_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1181_run0_eq : (box17503_7_gram1180_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a451a4)) = box17503_7_gram1181_run0 := by decide +kernel

private theorem box17503_7_gram1181_run : box17503_7_gram1180_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a451a4) = box17503_7_gram1181_run0 :=
  box17503_7_gram1181_run0_eq

private def box17503_7_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1181_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1181_left : Option (Grid 11) := box17503_7_gram1181_leftRows.map Grid.ofRows
private theorem box17503_7_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1181_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1181_left := by decide +kernel

private def box17503_7_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1181_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1181_right : Option (Grid 11) := box17503_7_gram1181_rightRows.map Grid.ofRows
private theorem box17503_7_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1181_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1181_right := by decide +kernel

private def box17503_7_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1181_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381))).map Grid.toRows)
private def box17503_7_gram1182_run0 : Option (Grid 11) := box17503_7_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1182_run0_eq : (box17503_7_gram1181_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381)) = box17503_7_gram1182_run0 := by decide +kernel

private theorem box17503_7_gram1182_run : box17503_7_gram1181_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381) = box17503_7_gram1182_run0 :=
  box17503_7_gram1182_run0_eq

private def box17503_7_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1182_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1182_left : Option (Grid 11) := box17503_7_gram1182_leftRows.map Grid.ofRows
private theorem box17503_7_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1182_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1182_left := by decide +kernel

private def box17503_7_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1182_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1182_right : Option (Grid 11) := box17503_7_gram1182_rightRows.map Grid.ofRows
private theorem box17503_7_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1182_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1182_right := by decide +kernel

private def box17503_7_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1182_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a0a25051a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1183_run0 : Option (Grid 11) := box17503_7_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1183_run0_eq : (box17503_7_gram1182_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a0a25051a850a884a1a381a0818031)) = box17503_7_gram1183_run0 := by decide +kernel

private def box17503_7_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1183_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381))).map Grid.toRows)
private def box17503_7_gram1183_run8 : Option (Grid 11) := box17503_7_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1183_run8_eq : (box17503_7_gram1183_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381)) = box17503_7_gram1183_run8 := by decide +kernel

private def box17503_7_gram1183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1183_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a0))).map Grid.toRows)
private def box17503_7_gram1183_run16 : Option (Grid 11) := box17503_7_gram1183_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1183_run16_eq : (box17503_7_gram1183_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a0)) = box17503_7_gram1183_run16 := by decide +kernel

private theorem box17503_7_gram1183_run : box17503_7_gram1182_left.bind (run row17503Orientation.signs 24 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a0a25051a850a884a1a381a0818031) = box17503_7_gram1183_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a0a25051a850a884a1a381a0818031 box17503_7_gram1183_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381 box17503_7_gram1183_run8_eq (box17503_7_gram1183_run16_eq))

def box17503_7_gram1183 : Tree 11 := .close 24 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a0a25051a850a884a1a381a0818031
private theorem box17503_7_gram1183_checked : box17503_7_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1182_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1183_run (by decide +kernel)

private def box17503_7_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1182_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1184_run0 : Option (Grid 11) := box17503_7_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1184_run0_eq : (box17503_7_gram1182_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4a943954384a1a38193814381a0818031)) = box17503_7_gram1184_run0 := by decide +kernel

private def box17503_7_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1184_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4))).map Grid.toRows)
private def box17503_7_gram1184_run8 : Option (Grid 11) := box17503_7_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1184_run8_eq : (box17503_7_gram1184_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4)) = box17503_7_gram1184_run8 := by decide +kernel

private def box17503_7_gram1184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1184_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a09180a985905292a143819081))).map Grid.toRows)
private def box17503_7_gram1184_run16 : Option (Grid 11) := box17503_7_gram1184_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1184_run16_eq : (box17503_7_gram1184_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a09180a985905292a143819081)) = box17503_7_gram1184_run16 := by decide +kernel

private def box17503_7_gram1184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1184_run16.bind (run row17503Orientation.signs 6 0x312032a921a9a28591a4a943))).map Grid.toRows)
private def box17503_7_gram1184_run24 : Option (Grid 11) := box17503_7_gram1184_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1184_run24_eq : (box17503_7_gram1184_run16.bind (run row17503Orientation.signs 6 0x312032a921a9a28591a4a943)) = box17503_7_gram1184_run24 := by decide +kernel

private theorem box17503_7_gram1184_run : box17503_7_gram1182_right.bind (run row17503Orientation.signs 30 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4a943954384a1a38193814381a0818031) = box17503_7_gram1184_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4a943954384a1a38193814381a0818031 box17503_7_gram1184_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4 box17503_7_gram1184_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9a28591a4a943938182a09180a985905292a143819081 box17503_7_gram1184_run16_eq (box17503_7_gram1184_run24_eq)))

def box17503_7_gram1184 : Tree 11 := .close 30 0x312032a921a9a28591a4a943938182a09180a985905292a143819081a251215095a891a851a890a850a891a4a943954384a1a38193814381a0818031
private theorem box17503_7_gram1184_checked : box17503_7_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1182_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1184_run (by decide +kernel)

def box17503_7_gram1182 : Tree 11 := .split 6 0x54a153a891a851a884a1a381 1 8 (136258057965871) box17503_7_gram1183 box17503_7_gram1184
private theorem box17503_7_gram1182_checked : box17503_7_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1181_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1182_run box17503_7_gram1182_left_eq box17503_7_gram1182_right_eq box17503_7_gram1183_checked box17503_7_gram1184_checked

private def box17503_7_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1181_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_7_gram1185_run0 : Option (Grid 11) := box17503_7_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1185_run0_eq : (box17503_7_gram1181_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081)) = box17503_7_gram1185_run0 := by decide +kernel

private def box17503_7_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1185_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1185_run8 : Option (Grid 11) := box17503_7_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1185_run8_eq : (box17503_7_gram1185_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_7_gram1185_run8 := by decide +kernel

private theorem box17503_7_gram1185_run : box17503_7_gram1181_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081) = box17503_7_gram1185_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081 box17503_7_gram1185_run0_eq (box17503_7_gram1185_run8_eq)

private def box17503_7_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1185_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1185_left : Option (Grid 11) := box17503_7_gram1185_leftRows.map Grid.ofRows
private theorem box17503_7_gram1185_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1185_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1185_left := by decide +kernel

private def box17503_7_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1185_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1185_right : Option (Grid 11) := box17503_7_gram1185_rightRows.map Grid.ofRows
private theorem box17503_7_gram1185_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1185_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1185_right := by decide +kernel

private def box17503_7_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1185_left.bind (run row17503Orientation.signs 8 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a021a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1186_run0 : Option (Grid 11) := box17503_7_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1186_run0_eq : (box17503_7_gram1185_left.bind (run row17503Orientation.signs 8 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a021a053a851a8918484a1a381a0818031)) = box17503_7_gram1186_run0 := by decide +kernel

private def box17503_7_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1186_run0.bind (run row17503Orientation.signs 8 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a0))).map Grid.toRows)
private def box17503_7_gram1186_run8 : Option (Grid 11) := box17503_7_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1186_run8_eq : (box17503_7_gram1186_run0.bind (run row17503Orientation.signs 8 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a0)) = box17503_7_gram1186_run8 := by decide +kernel

private def box17503_7_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1186_run8.bind (run row17503Orientation.signs 8 0xa14242a02130321032a921a993a84298))).map Grid.toRows)
private def box17503_7_gram1186_run16 : Option (Grid 11) := box17503_7_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1186_run16_eq : (box17503_7_gram1186_run8.bind (run row17503Orientation.signs 8 0xa14242a02130321032a921a993a84298)) = box17503_7_gram1186_run16 := by decide +kernel

private theorem box17503_7_gram1186_run : box17503_7_gram1185_left.bind (run row17503Orientation.signs 24 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a021a053a851a8918484a1a381a0818031) = box17503_7_gram1186_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a021a053a851a8918484a1a381a0818031 box17503_7_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a0 box17503_7_gram1186_run8_eq (box17503_7_gram1186_run16_eq))

def box17503_7_gram1186 : Tree 11 := .close 24 0xa14242a02130321032a921a993a84298a2859285a943954354a19381438182a021a053a851a8918484a1a381a0818031
private theorem box17503_7_gram1186_checked : box17503_7_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1185_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1186_run (by decide +kernel)

private def box17503_7_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1185_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a943954390a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1187_run0 : Option (Grid 11) := box17503_7_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1187_run0_eq : (box17503_7_gram1185_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a943954390a140a1a981a38193814381a0818031)) = box17503_7_gram1187_run0 := by decide +kernel

private def box17503_7_gram1187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1187_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a9439543))).map Grid.toRows)
private def box17503_7_gram1187_run8 : Option (Grid 11) := box17503_7_gram1187_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1187_run8_eq : (box17503_7_gram1187_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a9439543)) = box17503_7_gram1187_run8 := by decide +kernel

private def box17503_7_gram1187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1187_run8.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a0))).map Grid.toRows)
private def box17503_7_gram1187_run16 : Option (Grid 11) := box17503_7_gram1187_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1187_run16_eq : (box17503_7_gram1187_run8.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a0)) = box17503_7_gram1187_run16 := by decide +kernel

private def box17503_7_gram1187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1187_run16.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a2859543))).map Grid.toRows)
private def box17503_7_gram1187_run24 : Option (Grid 11) := box17503_7_gram1187_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1187_run24_eq : (box17503_7_gram1187_run16.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180a985a2859543)) = box17503_7_gram1187_run24 := by decide +kernel

private def box17503_7_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1187_run24.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_7_gram1187_run32 : Option (Grid 11) := box17503_7_gram1187_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1187_run32_eq : (box17503_7_gram1187_run24.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_7_gram1187_run32 := by decide +kernel

private theorem box17503_7_gram1187_run : box17503_7_gram1185_right.bind (run row17503Orientation.signs 33 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a943954390a140a1a981a38193814381a0818031) = box17503_7_gram1187_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a943954390a140a1a981a38193814381a0818031 box17503_7_gram1187_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a9439543 box17503_7_gram1187_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a0 box17503_7_gram1187_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2905292a19081a9419180a985a2859543 box17503_7_gram1187_run24_eq (box17503_7_gram1187_run32_eq))))

def box17503_7_gram1187 : Tree 11 := .close 33 0x90a2905292a19081a9419180a985a285954391a2905254a192a19381908182a021a053a891a851a850a891a49084a943954390a140a1a981a38193814381a0818031
private theorem box17503_7_gram1187_checked : box17503_7_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1185_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1187_run (by decide +kernel)

def box17503_7_gram1185 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081 1 8 (136258057965871) box17503_7_gram1186 box17503_7_gram1187
private theorem box17503_7_gram1185_checked : box17503_7_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1181_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1185_run box17503_7_gram1185_left_eq box17503_7_gram1185_right_eq box17503_7_gram1186_checked box17503_7_gram1187_checked

def box17503_7_gram1181 : Tree 11 := .split 6 0x903191a4a981938191a451a4 8 10 (-83614375205029) box17503_7_gram1182 box17503_7_gram1185
private theorem box17503_7_gram1181_checked : box17503_7_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1180_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1181_run box17503_7_gram1181_left_eq box17503_7_gram1181_right_eq box17503_7_gram1182_checked box17503_7_gram1185_checked

private def box17503_7_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1180_right.bind (run row17503Orientation.signs 6 0x91a451a4a981938191a4a031))).map Grid.toRows)
private def box17503_7_gram1188_run0 : Option (Grid 11) := box17503_7_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1188_run0_eq : (box17503_7_gram1180_right.bind (run row17503Orientation.signs 6 0x91a451a4a981938191a4a031)) = box17503_7_gram1188_run0 := by decide +kernel

private theorem box17503_7_gram1188_run : box17503_7_gram1180_right.bind (run row17503Orientation.signs 6 0x91a451a4a981938191a4a031) = box17503_7_gram1188_run0 :=
  box17503_7_gram1188_run0_eq

private def box17503_7_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1188_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1188_left : Option (Grid 11) := box17503_7_gram1188_leftRows.map Grid.ofRows
private theorem box17503_7_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1188_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1188_left := by decide +kernel

private def box17503_7_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1188_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1188_right : Option (Grid 11) := box17503_7_gram1188_rightRows.map Grid.ofRows
private theorem box17503_7_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1188_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1188_right := by decide +kernel

private def box17503_7_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1188_left.bind (run row17503Orientation.signs 8 0x54a191a4a9419031503153a891a851a891a484a150a1a981a381a081))).map Grid.toRows)
private def box17503_7_gram1189_run0 : Option (Grid 11) := box17503_7_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1189_run0_eq : (box17503_7_gram1188_left.bind (run row17503Orientation.signs 8 0x54a191a4a9419031503153a891a851a891a484a150a1a981a381a081)) = box17503_7_gram1189_run0 := by decide +kernel

private def box17503_7_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1189_run0.bind (run row17503Orientation.signs 6 0x54a191a4a9419031503153a8))).map Grid.toRows)
private def box17503_7_gram1189_run8 : Option (Grid 11) := box17503_7_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1189_run8_eq : (box17503_7_gram1189_run0.bind (run row17503Orientation.signs 6 0x54a191a4a9419031503153a8)) = box17503_7_gram1189_run8 := by decide +kernel

private theorem box17503_7_gram1189_run : box17503_7_gram1188_left.bind (run row17503Orientation.signs 14 0x54a191a4a9419031503153a891a851a891a484a150a1a981a381a081) = box17503_7_gram1189_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x54a191a4a9419031503153a891a851a891a484a150a1a981a381a081 box17503_7_gram1189_run0_eq (box17503_7_gram1189_run8_eq)

private def box17503_7_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1189_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1189_left : Option (Grid 11) := box17503_7_gram1189_leftRows.map Grid.ofRows
private theorem box17503_7_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1189_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1189_left := by decide +kernel

private def box17503_7_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1189_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1189_right : Option (Grid 11) := box17503_7_gram1189_rightRows.map Grid.ofRows
private theorem box17503_7_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1189_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1189_right := by decide +kernel

private def box17503_7_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1189_left.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1190_run0 : Option (Grid 11) := box17503_7_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1190_run0_eq : (box17503_7_gram1189_left.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a495a3a94384a1a38193814381a0818031)) = box17503_7_gram1190_run0 := by decide +kernel

private def box17503_7_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1190_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a4))).map Grid.toRows)
private def box17503_7_gram1190_run8 : Option (Grid 11) := box17503_7_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1190_run8_eq : (box17503_7_gram1190_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a4)) = box17503_7_gram1190_run8 := by decide +kernel

private def box17503_7_gram1190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1190_run8.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081))).map Grid.toRows)
private def box17503_7_gram1190_run16 : Option (Grid 11) := box17503_7_gram1190_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1190_run16_eq : (box17503_7_gram1190_run8.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081)) = box17503_7_gram1190_run16 := by decide +kernel

private def box17503_7_gram1190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1190_run16.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985))).map Grid.toRows)
private def box17503_7_gram1190_run24 : Option (Grid 11) := box17503_7_gram1190_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1190_run24_eq : (box17503_7_gram1190_run16.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985)) = box17503_7_gram1190_run24 := by decide +kernel

private def box17503_7_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1190_run24.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1))).map Grid.toRows)
private def box17503_7_gram1190_run32 : Option (Grid 11) := box17503_7_gram1190_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1190_run32_eq : (box17503_7_gram1190_run24.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a4a94392a1)) = box17503_7_gram1190_run32 := by decide +kernel

private theorem box17503_7_gram1190_run : box17503_7_gram1189_left.bind (run row17503Orientation.signs 40 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a495a3a94384a1a38193814381a0818031) = box17503_7_gram1190_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a495a3a94384a1a38193814381a0818031 box17503_7_gram1190_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a4 box17503_7_gram1190_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081 box17503_7_gram1190_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985 box17503_7_gram1190_run24_eq (box17503_7_gram1190_run32_eq))))

def box17503_7_gram1190 : Tree 11 := .close 40 0x321032a921988295a28591a4a94392a1938182a091802130321032a995a8a985a28591a4a943905292a1938143819081a25182a0a250215095a851a850a891a495a3a94384a1a38193814381a0818031
private theorem box17503_7_gram1190_checked : box17503_7_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1189_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1190_run (by decide +kernel)

private def box17503_7_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1189_right.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1191_run0 : Option (Grid 11) := box17503_7_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1191_run0_eq : (box17503_7_gram1189_right.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183a94387a184a1a38193814381a0818031)) = box17503_7_gram1191_run0 := by decide +kernel

private def box17503_7_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1191_run0.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183))).map Grid.toRows)
private def box17503_7_gram1191_run8 : Option (Grid 11) := box17503_7_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1191_run8_eq : (box17503_7_gram1191_run0.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183)) = box17503_7_gram1191_run8 := by decide +kernel

private def box17503_7_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1191_run8.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a8))).map Grid.toRows)
private def box17503_7_gram1191_run16 : Option (Grid 11) := box17503_7_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1191_run16_eq : (box17503_7_gram1191_run8.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a8)) = box17503_7_gram1191_run16 := by decide +kernel

private def box17503_7_gram1191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1191_run16.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198))).map Grid.toRows)
private def box17503_7_gram1191_run24 : Option (Grid 11) := box17503_7_gram1191_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1191_run24_eq : (box17503_7_gram1191_run16.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198)) = box17503_7_gram1191_run24 := by decide +kernel

private def box17503_7_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1191_run24.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a193814381))).map Grid.toRows)
private def box17503_7_gram1191_run32 : Option (Grid 11) := box17503_7_gram1191_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1191_run32_eq : (box17503_7_gram1191_run24.bind (run row17503Orientation.signs 8 0x932191802130321032a921a991a492a3a253a943905292a193814381)) = box17503_7_gram1191_run32 := by decide +kernel

private def box17503_7_gram1191_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1191_run32.bind (run row17503Orientation.signs 6 0x932191802130321032a921a9))).map Grid.toRows)
private def box17503_7_gram1191_run40 : Option (Grid 11) := box17503_7_gram1191_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1191_run40_eq : (box17503_7_gram1191_run32.bind (run row17503Orientation.signs 6 0x932191802130321032a921a9)) = box17503_7_gram1191_run40 := by decide +kernel

private theorem box17503_7_gram1191_run : box17503_7_gram1189_right.bind (run row17503Orientation.signs 46 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183a94387a184a1a38193814381a0818031) = box17503_7_gram1191_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183a94387a184a1a38193814381a0818031 box17503_7_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183 box17503_7_gram1191_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a8 box17503_7_gram1191_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198 box17503_7_gram1191_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x932191802130321032a921a991a492a3a253a943905292a193814381 box17503_7_gram1191_run32_eq (box17503_7_gram1191_run40_eq)))))

def box17503_7_gram1191 : Tree 11 := .close 46 0x932191802130321032a921a991a492a3a253a943905292a1938143819081a2512150321095a853a891a85198a98591a4a94384914381a371215095a891a851a850a891a451a495a354a37183a94387a184a1a38193814381a0818031
private theorem box17503_7_gram1191_checked : box17503_7_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1189_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1191_run (by decide +kernel)

def box17503_7_gram1189 : Tree 11 := .split 14 0x54a191a4a9419031503153a891a851a891a484a150a1a981a381a081 1 8 (136258057965871) box17503_7_gram1190 box17503_7_gram1191
private theorem box17503_7_gram1189_checked : box17503_7_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1188_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1189_run box17503_7_gram1189_left_eq box17503_7_gram1189_right_eq box17503_7_gram1190_checked box17503_7_gram1191_checked

private def box17503_7_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1188_right.bind (run row17503Orientation.signs 8 0x84a154a184a053a891a851a840a1a381a081))).map Grid.toRows)
private def box17503_7_gram1192_run0 : Option (Grid 11) := box17503_7_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1192_run0_eq : (box17503_7_gram1188_right.bind (run row17503Orientation.signs 8 0x84a154a184a053a891a851a840a1a381a081)) = box17503_7_gram1192_run0 := by decide +kernel

private def box17503_7_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1192_run0.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_7_gram1192_run8 : Option (Grid 11) := box17503_7_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1192_run8_eq : (box17503_7_gram1192_run0.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_7_gram1192_run8 := by decide +kernel

private theorem box17503_7_gram1192_run : box17503_7_gram1188_right.bind (run row17503Orientation.signs 9 0x84a154a184a053a891a851a840a1a381a081) = box17503_7_gram1192_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a154a184a053a891a851a840a1a381a081 box17503_7_gram1192_run0_eq (box17503_7_gram1192_run8_eq)

private def box17503_7_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1192_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1192_left : Option (Grid 11) := box17503_7_gram1192_leftRows.map Grid.ofRows
private theorem box17503_7_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1192_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1192_left := by decide +kernel

private def box17503_7_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1192_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1192_right : Option (Grid 11) := box17503_7_gram1192_rightRows.map Grid.ofRows
private theorem box17503_7_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1192_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1192_right := by decide +kernel

private def box17503_7_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1192_left.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1193_run0 : Option (Grid 11) := box17503_7_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1193_run0_eq : (box17503_7_gram1192_left.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a850a8a94384a1a38193814381a0818031)) = box17503_7_gram1193_run0 := by decide +kernel

private def box17503_7_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1193_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a8))).map Grid.toRows)
private def box17503_7_gram1193_run8 : Option (Grid 11) := box17503_7_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1193_run8_eq : (box17503_7_gram1193_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a8)) = box17503_7_gram1193_run8 := by decide +kernel

private def box17503_7_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1193_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285))).map Grid.toRows)
private def box17503_7_gram1193_run16 : Option (Grid 11) := box17503_7_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1193_run16_eq : (box17503_7_gram1193_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285)) = box17503_7_gram1193_run16 := by decide +kernel

private def box17503_7_gram1193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1193_run16.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943))).map Grid.toRows)
private def box17503_7_gram1193_run24 : Option (Grid 11) := box17503_7_gram1193_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1193_run24_eq : (box17503_7_gram1193_run16.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a4a943)) = box17503_7_gram1193_run24 := by decide +kernel

private def box17503_7_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1193_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram1193_run32 : Option (Grid 11) := box17503_7_gram1193_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1193_run32_eq : (box17503_7_gram1193_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram1193_run32 := by decide +kernel

private theorem box17503_7_gram1193_run : box17503_7_gram1192_left.bind (run row17503Orientation.signs 33 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a850a8a94384a1a38193814381a0818031) = box17503_7_gram1193_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a850a8a94384a1a38193814381a0818031 box17503_7_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a8 box17503_7_gram1193_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285 box17503_7_gram1193_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a993a821988295a285928591a4a943 box17503_7_gram1193_run24_eq (box17503_7_gram1193_run32_eq))))

def box17503_7_gram1193 : Tree 11 := .close 33 0x321032a993a821988295a285928591a4a94391a282a0213032a995a893a8a985a285a943954354a1438182a0a25093a851a850a8a94384a1a38193814381a0818031
private theorem box17503_7_gram1193_checked : box17503_7_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1192_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1193_run (by decide +kernel)

private def box17503_7_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1192_right.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1194_run0 : Option (Grid 11) := box17503_7_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1194_run0_eq : (box17503_7_gram1192_right.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8a943954384a1a38193814381a0818031)) = box17503_7_gram1194_run0 := by decide +kernel

private def box17503_7_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1194_run0.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram1194_run8 : Option (Grid 11) := box17503_7_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1194_run8_eq : (box17503_7_gram1194_run0.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8)) = box17503_7_gram1194_run8 := by decide +kernel

private def box17503_7_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1194_run8.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a193814381))).map Grid.toRows)
private def box17503_7_gram1194_run16 : Option (Grid 11) := box17503_7_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1194_run16_eq : (box17503_7_gram1194_run8.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a193814381)) = box17503_7_gram1194_run16 := by decide +kernel

private def box17503_7_gram1194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1194_run16.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0))).map Grid.toRows)
private def box17503_7_gram1194_run24 : Option (Grid 11) := box17503_7_gram1194_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1194_run24_eq : (box17503_7_gram1194_run16.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a0)) = box17503_7_gram1194_run24 := by decide +kernel

private theorem box17503_7_gram1194_run : box17503_7_gram1192_right.bind (run row17503Orientation.signs 32 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8a943954384a1a38193814381a0818031) = box17503_7_gram1194_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8a943954384a1a38193814381a0818031 box17503_7_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8 box17503_7_gram1194_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a821988295a285928591a482a0918095a8a985a943905292a193814381 box17503_7_gram1194_run16_eq (box17503_7_gram1194_run24_eq)))

def box17503_7_gram1194 : Tree 11 := .close 32 0x312032a821988295a285928591a482a0918095a8a985a943905292a1938143819081a2519031215095a891a851a850a8a943954384a1a38193814381a0818031
private theorem box17503_7_gram1194_checked : box17503_7_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1192_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1194_run (by decide +kernel)

def box17503_7_gram1192 : Tree 11 := .split 9 0x84a154a184a053a891a851a840a1a381a081 1 8 (136258057965871) box17503_7_gram1193 box17503_7_gram1194
private theorem box17503_7_gram1192_checked : box17503_7_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1192_run box17503_7_gram1192_left_eq box17503_7_gram1192_right_eq box17503_7_gram1193_checked box17503_7_gram1194_checked

def box17503_7_gram1188 : Tree 11 := .split 6 0x91a451a4a981938191a4a031 8 10 (-83614375205029) box17503_7_gram1189 box17503_7_gram1192
private theorem box17503_7_gram1188_checked : box17503_7_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1180_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1188_run box17503_7_gram1188_left_eq box17503_7_gram1188_right_eq box17503_7_gram1189_checked box17503_7_gram1192_checked

def box17503_7_gram1180 : Tree 11 := .split 1 0x8031 1 10 (159642561373885) box17503_7_gram1181 box17503_7_gram1188
private theorem box17503_7_gram1180_checked : box17503_7_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1170_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1180_run box17503_7_gram1180_left_eq box17503_7_gram1180_right_eq box17503_7_gram1181_checked box17503_7_gram1188_checked

def box17503_7_gram1170 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram1171 box17503_7_gram1180
theorem box17503_7_gram1170_checked : box17503_7_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1169_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1170_run box17503_7_gram1170_left_eq box17503_7_gram1170_right_eq box17503_7_gram1171_checked box17503_7_gram1180_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
