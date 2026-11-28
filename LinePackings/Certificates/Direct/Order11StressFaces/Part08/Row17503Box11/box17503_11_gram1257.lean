module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1256_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_11_gram1257_run0 : Option (Grid 11) := box17503_11_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1257_run0_eq : (box17503_11_gram1256_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_11_gram1257_run0 := by decide +kernel

private theorem box17503_11_gram1257_run : box17503_11_gram1256_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_11_gram1257_run0 :=
  box17503_11_gram1257_run0_eq

private def box17503_11_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1257_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1257_left : Option (Grid 11) := box17503_11_gram1257_leftRows.map Grid.ofRows
private theorem box17503_11_gram1257_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1257_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1257_left := by decide +kernel

private def box17503_11_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1257_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1257_right : Option (Grid 11) := box17503_11_gram1257_rightRows.map Grid.ofRows
private theorem box17503_11_gram1257_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1257_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1257_right := by decide +kernel

private def box17503_11_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1257_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_11_gram1258_run0 : Option (Grid 11) := box17503_11_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1258_run0_eq : (box17503_11_gram1257_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_11_gram1258_run0 := by decide +kernel

private theorem box17503_11_gram1258_run : box17503_11_gram1257_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_11_gram1258_run0 :=
  box17503_11_gram1258_run0_eq

private def box17503_11_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1258_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1258_left : Option (Grid 11) := box17503_11_gram1258_leftRows.map Grid.ofRows
private theorem box17503_11_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1258_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1258_left := by decide +kernel

private def box17503_11_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1258_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1258_right : Option (Grid 11) := box17503_11_gram1258_rightRows.map Grid.ofRows
private theorem box17503_11_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1258_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1258_right := by decide +kernel

private def box17503_11_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1258_left.bind (run row17503Orientation.signs 8 0xa25121a0a081a25151a8a083a3818031))).map Grid.toRows)
private def box17503_11_gram1259_run0 : Option (Grid 11) := box17503_11_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1259_run0_eq : (box17503_11_gram1258_left.bind (run row17503Orientation.signs 8 0xa25121a0a081a25151a8a083a3818031)) = box17503_11_gram1259_run0 := by decide +kernel

private theorem box17503_11_gram1259_run : box17503_11_gram1258_left.bind (run row17503Orientation.signs 8 0xa25121a0a081a25151a8a083a3818031) = box17503_11_gram1259_run0 :=
  box17503_11_gram1259_run0_eq

private def box17503_11_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1259_run0 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1259_left : Option (Grid 11) := box17503_11_gram1259_leftRows.map Grid.ofRows
private theorem box17503_11_gram1259_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1259_run0 0 0 1 10 (105803749436502) false = box17503_11_gram1259_left := by decide +kernel

private def box17503_11_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1259_run0 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1259_right : Option (Grid 11) := box17503_11_gram1259_rightRows.map Grid.ofRows
private theorem box17503_11_gram1259_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1259_run0 0 0 1 10 (105803749436502) true = box17503_11_gram1259_right := by decide +kernel

private def box17503_11_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1259_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1260_run0 : Option (Grid 11) := box17503_11_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1260_run0_eq : (box17503_11_gram1259_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0)) = box17503_11_gram1260_run0 := by decide +kernel

private def box17503_11_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1260_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a1a2517251a941))).map Grid.toRows)
private def box17503_11_gram1260_run8 : Option (Grid 11) := box17503_11_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1260_run8_eq : (box17503_11_gram1260_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a1a2517251a941)) = box17503_11_gram1260_run8 := by decide +kernel

private theorem box17503_11_gram1260_run : box17503_11_gram1259_left.bind (run row17503Orientation.signs 15 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0) = box17503_11_gram1260_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0 box17503_11_gram1260_run0_eq (box17503_11_gram1260_run8_eq)

def box17503_11_gram1260 : Tree 11 := .close 15 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0
private theorem box17503_11_gram1260_checked : box17503_11_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1259_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1260_run (by decide +kernel)

private def box17503_11_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1259_right.bind (run row17503Orientation.signs 8 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a851a850a891a484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1261_run0 : Option (Grid 11) := box17503_11_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1261_run0_eq : (box17503_11_gram1259_right.bind (run row17503Orientation.signs 8 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a851a850a891a484a1a381a081a25121a0)) = box17503_11_gram1261_run0 := by decide +kernel

private def box17503_11_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1261_run0.bind (run row17503Orientation.signs 8 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a8))).map Grid.toRows)
private def box17503_11_gram1261_run8 : Option (Grid 11) := box17503_11_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1261_run8_eq : (box17503_11_gram1261_run0.bind (run row17503Orientation.signs 8 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a8)) = box17503_11_gram1261_run8 := by decide +kernel

private def box17503_11_gram1261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1261_run8.bind (run row17503Orientation.signs 8 0x502121a0927692a1a251725121a0954397a175a1))).map Grid.toRows)
private def box17503_11_gram1261_run16 : Option (Grid 11) := box17503_11_gram1261_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1261_run16_eq : (box17503_11_gram1261_run8.bind (run row17503Orientation.signs 8 0x502121a0927692a1a251725121a0954397a175a1)) = box17503_11_gram1261_run16 := by decide +kernel

private def box17503_11_gram1261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1261_run16.bind (run row17503Orientation.signs 2 0x502121a0))).map Grid.toRows)
private def box17503_11_gram1261_run24 : Option (Grid 11) := box17503_11_gram1261_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1261_run24_eq : (box17503_11_gram1261_run16.bind (run row17503Orientation.signs 2 0x502121a0)) = box17503_11_gram1261_run24 := by decide +kernel

private theorem box17503_11_gram1261_run : box17503_11_gram1259_right.bind (run row17503Orientation.signs 26 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a851a850a891a484a1a381a081a25121a0) = box17503_11_gram1261_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a851a850a891a484a1a381a081a25121a0 box17503_11_gram1261_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a8 box17503_11_gram1261_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x502121a0927692a1a251725121a0954397a175a1 box17503_11_gram1261_run16_eq (box17503_11_gram1261_run24_eq)))

private def box17503_11_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1261_run24 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1261_left : Option (Grid 11) := box17503_11_gram1261_leftRows.map Grid.ofRows
private theorem box17503_11_gram1261_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1261_run24 0 0 8 10 (-93327434065064) false = box17503_11_gram1261_left := by decide +kernel

private def box17503_11_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1261_run24 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1261_right : Option (Grid 11) := box17503_11_gram1261_rightRows.map Grid.ofRows
private theorem box17503_11_gram1261_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1261_run24 0 0 8 10 (-93327434065064) true = box17503_11_gram1261_right := by decide +kernel

private def box17503_11_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1261_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a0918091a851a891849084905284a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1262_run0 : Option (Grid 11) := box17503_11_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1262_run0_eq : (box17503_11_gram1261_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a0918091a851a891849084905284a140a1a381a081)) = box17503_11_gram1262_run0 := by decide +kernel

private def box17503_11_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1262_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a0918091a8))).map Grid.toRows)
private def box17503_11_gram1262_run8 : Option (Grid 11) := box17503_11_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1262_run8_eq : (box17503_11_gram1262_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a0918091a8)) = box17503_11_gram1262_run8 := by decide +kernel

private def box17503_11_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1262_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_11_gram1262_run16 : Option (Grid 11) := box17503_11_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1262_run16_eq : (box17503_11_gram1262_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_11_gram1262_run16 := by decide +kernel

private theorem box17503_11_gram1262_run : box17503_11_gram1261_left.bind (run row17503Orientation.signs 20 0x321032a921a993a8927697a1a2517251a94121a0918091a851a891849084905284a140a1a381a081) = box17503_11_gram1262_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8927697a1a2517251a94121a0918091a851a891849084905284a140a1a381a081 box17503_11_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8927697a1a2517251a94121a0918091a8 box17503_11_gram1262_run8_eq (box17503_11_gram1262_run16_eq))

def box17503_11_gram1262 : Tree 11 := .close 20 0x321032a921a993a8927697a1a2517251a94121a0918091a851a891849084905284a140a1a381a081
private theorem box17503_11_gram1262_checked : box17503_11_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1261_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1262_run (by decide +kernel)

private def box17503_11_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1261_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a94121a0918091a851a89084905284a140a1a081))).map Grid.toRows)
private def box17503_11_gram1263_run0 : Option (Grid 11) := box17503_11_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1263_run0_eq : (box17503_11_gram1261_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a94121a0918091a851a89084905284a140a1a081)) = box17503_11_gram1263_run0 := by decide +kernel

private def box17503_11_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1263_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a94121a0))).map Grid.toRows)
private def box17503_11_gram1263_run8 : Option (Grid 11) := box17503_11_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1263_run8_eq : (box17503_11_gram1263_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a94121a0)) = box17503_11_gram1263_run8 := by decide +kernel

private theorem box17503_11_gram1263_run : box17503_11_gram1261_right.bind (run row17503Orientation.signs 16 0x809490a2a092905292a1a251a94121a0918091a851a89084905284a140a1a081) = box17503_11_gram1263_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2a092905292a1a251a94121a0918091a851a89084905284a140a1a081 box17503_11_gram1263_run0_eq (box17503_11_gram1263_run8_eq)

def box17503_11_gram1263 : Tree 11 := .close 16 0x809490a2a092905292a1a251a94121a0918091a851a89084905284a140a1a081
private theorem box17503_11_gram1263_checked : box17503_11_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1261_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1263_run (by decide +kernel)

def box17503_11_gram1261 : Tree 11 := .split 26 0x502121a0927692a1a251725121a0954397a175a154a193814381a251a94121a053a891a851a850a891a484a1a381a081a25121a0 8 10 (-93327434065064) box17503_11_gram1262 box17503_11_gram1263
private theorem box17503_11_gram1261_checked : box17503_11_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1259_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1261_run box17503_11_gram1261_left_eq box17503_11_gram1261_right_eq box17503_11_gram1262_checked box17503_11_gram1263_checked

def box17503_11_gram1259 : Tree 11 := .split 8 0xa25121a0a081a25151a8a083a3818031 1 10 (105803749436502) box17503_11_gram1260 box17503_11_gram1261
private theorem box17503_11_gram1259_checked : box17503_11_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1258_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1259_run box17503_11_gram1259_left_eq box17503_11_gram1259_right_eq box17503_11_gram1260_checked box17503_11_gram1261_checked

private def box17503_11_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1258_right.bind (run row17503Orientation.signs 8 0x5198403195a8954354a193814381a94153a891a851a884a184318031))).map Grid.toRows)
private def box17503_11_gram1264_run0 : Option (Grid 11) := box17503_11_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1264_run0_eq : (box17503_11_gram1258_right.bind (run row17503Orientation.signs 8 0x5198403195a8954354a193814381a94153a891a851a884a184318031)) = box17503_11_gram1264_run0 := by decide +kernel

private def box17503_11_gram1264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1264_run0.bind (run row17503Orientation.signs 6 0x5198403195a8954354a19381))).map Grid.toRows)
private def box17503_11_gram1264_run8 : Option (Grid 11) := box17503_11_gram1264_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1264_run8_eq : (box17503_11_gram1264_run0.bind (run row17503Orientation.signs 6 0x5198403195a8954354a19381)) = box17503_11_gram1264_run8 := by decide +kernel

private theorem box17503_11_gram1264_run : box17503_11_gram1258_right.bind (run row17503Orientation.signs 14 0x5198403195a8954354a193814381a94153a891a851a884a184318031) = box17503_11_gram1264_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5198403195a8954354a193814381a94153a891a851a884a184318031 box17503_11_gram1264_run0_eq (box17503_11_gram1264_run8_eq)

private def box17503_11_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1264_run8 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1264_left : Option (Grid 11) := box17503_11_gram1264_leftRows.map Grid.ofRows
private theorem box17503_11_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1264_run8 0 0 1 10 (105803749436502) false = box17503_11_gram1264_left := by decide +kernel

private def box17503_11_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1264_run8 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1264_right : Option (Grid 11) := box17503_11_gram1264_rightRows.map Grid.ofRows
private theorem box17503_11_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1264_run8 0 0 1 10 (105803749436502) true = box17503_11_gram1264_right := by decide +kernel

private def box17503_11_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1264_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a154a1a251215051a850a897a1a081a041))).map Grid.toRows)
private def box17503_11_gram1265_run0 : Option (Grid 11) := box17503_11_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1265_run0_eq : (box17503_11_gram1264_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a154a1a251215051a850a897a1a081a041)) = box17503_11_gram1265_run0 := by decide +kernel

private def box17503_11_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1265_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a075a1))).map Grid.toRows)
private def box17503_11_gram1265_run8 : Option (Grid 11) := box17503_11_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1265_run8_eq : (box17503_11_gram1265_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a075a1)) = box17503_11_gram1265_run8 := by decide +kernel

private theorem box17503_11_gram1265_run : box17503_11_gram1264_left.bind (run row17503Orientation.signs 13 0xa25121a0a25121a075a154a1a251215051a850a897a1a081a041) = box17503_11_gram1265_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a075a154a1a251215051a850a897a1a081a041 box17503_11_gram1265_run0_eq (box17503_11_gram1265_run8_eq)

private def box17503_11_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1265_run8 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1265_left : Option (Grid 11) := box17503_11_gram1265_leftRows.map Grid.ofRows
private theorem box17503_11_gram1265_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1265_run8 0 0 8 10 (-93327434065064) false = box17503_11_gram1265_left := by decide +kernel

private def box17503_11_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1265_run8 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1265_right : Option (Grid 11) := box17503_11_gram1265_rightRows.map Grid.ofRows
private theorem box17503_11_gram1265_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1265_run8 0 0 8 10 (-93327434065064) true = box17503_11_gram1265_right := by decide +kernel

private def box17503_11_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1265_left.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a891a851a890a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1266_run0 : Option (Grid 11) := box17503_11_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1266_run0_eq : (box17503_11_gram1265_left.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a891a851a890a884a1a381a081a25121a0)) = box17503_11_gram1266_run0 := by decide +kernel

private def box17503_11_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1266_run0.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a8))).map Grid.toRows)
private def box17503_11_gram1266_run8 : Option (Grid 11) := box17503_11_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1266_run8_eq : (box17503_11_gram1266_run0.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a8)) = box17503_11_gram1266_run8 := by decide +kernel

private def box17503_11_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1266_run8.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8))).map Grid.toRows)
private def box17503_11_gram1266_run16 : Option (Grid 11) := box17503_11_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1266_run16_eq : (box17503_11_gram1266_run8.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8)) = box17503_11_gram1266_run16 := by decide +kernel

private def box17503_11_gram1266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1266_run16.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a251))).map Grid.toRows)
private def box17503_11_gram1266_run24 : Option (Grid 11) := box17503_11_gram1266_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1266_run24_eq : (box17503_11_gram1266_run16.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a251)) = box17503_11_gram1266_run24 := by decide +kernel

private def box17503_11_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1266_run24.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098))).map Grid.toRows)
private def box17503_11_gram1266_run32 : Option (Grid 11) := box17503_11_gram1266_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1266_run32_eq : (box17503_11_gram1266_run24.bind (run row17503Orientation.signs 8 0x532132808240823021305120321082a932a921a9429850984098)) = box17503_11_gram1266_run32 := by decide +kernel

private def box17503_11_gram1266_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1266_run32.bind (run row17503Orientation.signs 5 0x53213280824082302130))).map Grid.toRows)
private def box17503_11_gram1266_run40 : Option (Grid 11) := box17503_11_gram1266_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1266_run40_eq : (box17503_11_gram1266_run32.bind (run row17503Orientation.signs 5 0x53213280824082302130)) = box17503_11_gram1266_run40 := by decide +kernel

private theorem box17503_11_gram1266_run : box17503_11_gram1265_left.bind (run row17503Orientation.signs 45 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a891a851a890a884a1a381a081a25121a0) = box17503_11_gram1266_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a891a851a890a884a1a381a081a25121a0 box17503_11_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a8 box17503_11_gram1266_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8 box17503_11_gram1266_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a251 box17503_11_gram1266_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x532132808240823021305120321082a932a921a9429850984098 box17503_11_gram1266_run32_eq (box17503_11_gram1266_run40_eq)))))

def box17503_11_gram1266 : Tree 11 := .close 45 0x532132808240823021305120321082a932a921a9429850984098927682a582959084905292a142a1a25172514251403150212130321095a893a8927675a1435172513251a94121a053a891a851a890a884a1a381a081a25121a0
private theorem box17503_11_gram1266_checked : box17503_11_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1265_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1266_run (by decide +kernel)

private def box17503_11_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1265_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a053a891a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1267_run0 : Option (Grid 11) := box17503_11_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1267_run0_eq : (box17503_11_gram1265_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a053a891a851a8918487a384a1a381a081)) = box17503_11_gram1267_run0 := by decide +kernel

private def box17503_11_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1267_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a0))).map Grid.toRows)
private def box17503_11_gram1267_run8 : Option (Grid 11) := box17503_11_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1267_run8_eq : (box17503_11_gram1267_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a0)) = box17503_11_gram1267_run8 := by decide +kernel

private def box17503_11_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1267_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a89276a2517251))).map Grid.toRows)
private def box17503_11_gram1267_run16 : Option (Grid 11) := box17503_11_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1267_run16_eq : (box17503_11_gram1267_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a89276a2517251)) = box17503_11_gram1267_run16 := by decide +kernel

private theorem box17503_11_gram1267_run : box17503_11_gram1265_right.bind (run row17503Orientation.signs 23 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a053a891a851a8918487a384a1a381a081) = box17503_11_gram1267_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a053a891a851a8918487a384a1a381a081 box17503_11_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a0 box17503_11_gram1267_run8_eq (box17503_11_gram1267_run16_eq))

def box17503_11_gram1267 : Tree 11 := .close 23 0x321032a921a993a89276a25172512130321097a887a175a13251a94121a053a891a851a8918487a384a1a381a081
private theorem box17503_11_gram1267_checked : box17503_11_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1265_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1267_run (by decide +kernel)

def box17503_11_gram1265 : Tree 11 := .split 13 0xa25121a0a25121a075a154a1a251215051a850a897a1a081a041 8 10 (-93327434065064) box17503_11_gram1266 box17503_11_gram1267
private theorem box17503_11_gram1265_checked : box17503_11_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1264_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1265_run box17503_11_gram1265_left_eq box17503_11_gram1265_right_eq box17503_11_gram1266_checked box17503_11_gram1267_checked

private def box17503_11_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1264_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403197a1438151a891a484a154a140a1a081))).map Grid.toRows)
private def box17503_11_gram1268_run0 : Option (Grid 11) := box17503_11_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1268_run0_eq : (box17503_11_gram1264_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403197a1438151a891a484a154a140a1a081)) = box17503_11_gram1268_run0 := by decide +kernel

private def box17503_11_gram1268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1268_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a251a0414031))).map Grid.toRows)
private def box17503_11_gram1268_run8 : Option (Grid 11) := box17503_11_gram1268_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1268_run8_eq : (box17503_11_gram1268_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a251a0414031)) = box17503_11_gram1268_run8 := by decide +kernel

private theorem box17503_11_gram1268_run : box17503_11_gram1264_right.bind (run row17503Orientation.signs 15 0xa25121a0a25121a0a251a041403197a1438151a891a484a154a140a1a081) = box17503_11_gram1268_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a251a041403197a1438151a891a484a154a140a1a081 box17503_11_gram1268_run0_eq (box17503_11_gram1268_run8_eq)

private def box17503_11_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1268_run8 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1268_left : Option (Grid 11) := box17503_11_gram1268_leftRows.map Grid.ofRows
private theorem box17503_11_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1268_run8 0 0 8 10 (-93327434065064) false = box17503_11_gram1268_left := by decide +kernel

private def box17503_11_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1268_run8 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1268_right : Option (Grid 11) := box17503_11_gram1268_rightRows.map Grid.ofRows
private theorem box17503_11_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1268_run8 0 0 8 10 (-93327434065064) true = box17503_11_gram1268_right := by decide +kernel

private def box17503_11_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1268_left.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351a251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram1269_run0 : Option (Grid 11) := box17503_11_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1269_run0_eq : (box17503_11_gram1268_left.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351a251a94121a053a891a851a8a381a081)) = box17503_11_gram1269_run0 := by decide +kernel

private def box17503_11_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1269_run0.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351))).map Grid.toRows)
private def box17503_11_gram1269_run8 : Option (Grid 11) := box17503_11_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1269_run8_eq : (box17503_11_gram1269_run0.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351)) = box17503_11_gram1269_run8 := by decide +kernel

private def box17503_11_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1269_run8.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251))).map Grid.toRows)
private def box17503_11_gram1269_run16 : Option (Grid 11) := box17503_11_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1269_run16_eq : (box17503_11_gram1269_run8.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251)) = box17503_11_gram1269_run16 := by decide +kernel

private def box17503_11_gram1269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1269_run16.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341))).map Grid.toRows)
private def box17503_11_gram1269_run24 : Option (Grid 11) := box17503_11_gram1269_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1269_run24_eq : (box17503_11_gram1269_run16.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341)) = box17503_11_gram1269_run24 := by decide +kernel

private def box17503_11_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1269_run24.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a285605282315021213032105043))).map Grid.toRows)
private def box17503_11_gram1269_run32 : Option (Grid 11) := box17503_11_gram1269_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1269_run32_eq : (box17503_11_gram1269_run24.bind (run row17503Orientation.signs 8 0x2176619464517251652121306120321032a8a285605282315021213032105043)) = box17503_11_gram1269_run32 := by decide +kernel

private def box17503_11_gram1269_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1269_run32.bind (run row17503Orientation.signs 8 0x21766194645172516521213061203210))).map Grid.toRows)
private def box17503_11_gram1269_run40 : Option (Grid 11) := box17503_11_gram1269_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1269_run40_eq : (box17503_11_gram1269_run32.bind (run row17503Orientation.signs 8 0x21766194645172516521213061203210)) = box17503_11_gram1269_run40 := by decide +kernel

private theorem box17503_11_gram1269_run : box17503_11_gram1268_left.bind (run row17503Orientation.signs 48 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351a251a94121a053a891a851a8a381a081) = box17503_11_gram1269_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351a251a94121a053a891a851a8a381a081 box17503_11_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351 box17503_11_gram1269_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251 box17503_11_gram1269_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341 box17503_11_gram1269_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619464517251652121306120321032a8a285605282315021213032105043 box17503_11_gram1269_run32_eq (box17503_11_gram1269_run40_eq)))))

def box17503_11_gram1269 : Tree 11 := .close 48 0x2176619464517251652121306120321032a8a28560528231502121303210504332512130321032a882a5a285a251a341403121a065988295619492a14351a251a041403121a064a995a875a154a14351a251a94121a053a891a851a8a381a081
private theorem box17503_11_gram1269_checked : box17503_11_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1268_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1269_run (by decide +kernel)

private def box17503_11_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1268_right.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a053a891a851a850a8a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1270_run0 : Option (Grid 11) := box17503_11_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run0_eq : (box17503_11_gram1268_right.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a053a891a851a850a8a381a081a25121a0)) = box17503_11_gram1270_run0 := by decide +kernel

private def box17503_11_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1270_run0.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a0))).map Grid.toRows)
private def box17503_11_gram1270_run8 : Option (Grid 11) := box17503_11_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run8_eq : (box17503_11_gram1270_run0.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a0)) = box17503_11_gram1270_run8 := by decide +kernel

private def box17503_11_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1270_run8.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130))).map Grid.toRows)
private def box17503_11_gram1270_run16 : Option (Grid 11) := box17503_11_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run16_eq : (box17503_11_gram1270_run8.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130)) = box17503_11_gram1270_run16 := by decide +kernel

private def box17503_11_gram1270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1270_run16.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a25172514251))).map Grid.toRows)
private def box17503_11_gram1270_run24 : Option (Grid 11) := box17503_11_gram1270_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run24_eq : (box17503_11_gram1270_run16.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a25172514251)) = box17503_11_gram1270_run24 := by decide +kernel

private def box17503_11_gram1270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1270_run24.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296))).map Grid.toRows)
private def box17503_11_gram1270_run32 : Option (Grid 11) := box17503_11_gram1270_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run32_eq : (box17503_11_gram1270_run24.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296)) = box17503_11_gram1270_run32 := by decide +kernel

private def box17503_11_gram1270_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1270_run32.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1))).map Grid.toRows)
private def box17503_11_gram1270_run40 : Option (Grid 11) := box17503_11_gram1270_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run40_eq : (box17503_11_gram1270_run32.bind (run row17503Orientation.signs 8 0x3264635432546493429364536592439293726372976292a142a1)) = box17503_11_gram1270_run40 := by decide +kernel

private def box17503_11_gram1270_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1270_run40.bind (run row17503Orientation.signs 5 0x32646354325464934293))).map Grid.toRows)
private def box17503_11_gram1270_run48 : Option (Grid 11) := box17503_11_gram1270_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1270_run48_eq : (box17503_11_gram1270_run40.bind (run row17503Orientation.signs 5 0x32646354325464934293)) = box17503_11_gram1270_run48 := by decide +kernel

private theorem box17503_11_gram1270_run : box17503_11_gram1268_right.bind (run row17503Orientation.signs 53 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a053a891a851a850a8a381a081a25121a0) = box17503_11_gram1270_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a053a891a851a850a8a381a081a25121a0 box17503_11_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a0 box17503_11_gram1270_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130 box17503_11_gram1270_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a25172514251 box17503_11_gram1270_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296 box17503_11_gram1270_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x3264635432546493429364536592439293726372976292a142a1 box17503_11_gram1270_run40_eq (box17503_11_gram1270_run48_eq))))))

def box17503_11_gram1270 : Tree 11 := .close 53 0x3264635432546493429364536592439293726372976292a142a1a271a2517251a9419180213032107296927690439762905292a1a2517251425132514031502121303210435132512130321095a893a875a154a13251a94121a053a891a851a850a8a381a081a25121a0
private theorem box17503_11_gram1270_checked : box17503_11_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1268_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1270_run (by decide +kernel)

def box17503_11_gram1268 : Tree 11 := .split 15 0xa25121a0a25121a0a251a041403197a1438151a891a484a154a140a1a081 8 10 (-93327434065064) box17503_11_gram1269 box17503_11_gram1270
private theorem box17503_11_gram1268_checked : box17503_11_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1264_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1268_run box17503_11_gram1268_left_eq box17503_11_gram1268_right_eq box17503_11_gram1269_checked box17503_11_gram1270_checked

def box17503_11_gram1264 : Tree 11 := .split 14 0x5198403195a8954354a193814381a94153a891a851a884a184318031 1 10 (105803749436502) box17503_11_gram1265 box17503_11_gram1268
private theorem box17503_11_gram1264_checked : box17503_11_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1258_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1264_run box17503_11_gram1264_left_eq box17503_11_gram1264_right_eq box17503_11_gram1265_checked box17503_11_gram1268_checked

def box17503_11_gram1258 : Tree 11 := .split 3 0x9031938191a8 1 8 (187267179800668) box17503_11_gram1259 box17503_11_gram1264
private theorem box17503_11_gram1258_checked : box17503_11_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1257_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1258_run box17503_11_gram1258_left_eq box17503_11_gram1258_right_eq box17503_11_gram1259_checked box17503_11_gram1264_checked

private def box17503_11_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1257_right.bind (run row17503Orientation.signs 8 0xa041403154a1438153a891a851a884a1))).map Grid.toRows)
private def box17503_11_gram1271_run0 : Option (Grid 11) := box17503_11_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1271_run0_eq : (box17503_11_gram1257_right.bind (run row17503Orientation.signs 8 0xa041403154a1438153a891a851a884a1)) = box17503_11_gram1271_run0 := by decide +kernel

private theorem box17503_11_gram1271_run : box17503_11_gram1257_right.bind (run row17503Orientation.signs 8 0xa041403154a1438153a891a851a884a1) = box17503_11_gram1271_run0 :=
  box17503_11_gram1271_run0_eq

private def box17503_11_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1271_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1271_left : Option (Grid 11) := box17503_11_gram1271_leftRows.map Grid.ofRows
private theorem box17503_11_gram1271_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1271_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1271_left := by decide +kernel

private def box17503_11_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1271_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1271_right : Option (Grid 11) := box17503_11_gram1271_rightRows.map Grid.ofRows
private theorem box17503_11_gram1271_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1271_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1271_right := by decide +kernel

private def box17503_11_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1271_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram1272_run0 : Option (Grid 11) := box17503_11_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1272_run0_eq : (box17503_11_gram1271_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031)) = box17503_11_gram1272_run0 := by decide +kernel

private def box17503_11_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1272_run0.bind (run row17503Orientation.signs 5 0x21a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1272_run8 : Option (Grid 11) := box17503_11_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1272_run8_eq : (box17503_11_gram1272_run0.bind (run row17503Orientation.signs 5 0x21a0a28582a0a28582a0)) = box17503_11_gram1272_run8 := by decide +kernel

private theorem box17503_11_gram1272_run : box17503_11_gram1271_left.bind (run row17503Orientation.signs 13 0x21a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031) = box17503_11_gram1272_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031 box17503_11_gram1272_run0_eq (box17503_11_gram1272_run8_eq)

private def box17503_11_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1272_run8 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1272_left : Option (Grid 11) := box17503_11_gram1272_leftRows.map Grid.ofRows
private theorem box17503_11_gram1272_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1272_run8 0 0 1 10 (105803749436502) false = box17503_11_gram1272_left := by decide +kernel

private def box17503_11_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1272_run8 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1272_right : Option (Grid 11) := box17503_11_gram1272_rightRows.map Grid.ofRows
private theorem box17503_11_gram1272_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1272_run8 0 0 1 10 (105803749436502) true = box17503_11_gram1272_right := by decide +kernel

private def box17503_11_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1272_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a941918475a184a1))).map Grid.toRows)
private def box17503_11_gram1273_run0 : Option (Grid 11) := box17503_11_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1273_run0_eq : (box17503_11_gram1272_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a941918475a184a1)) = box17503_11_gram1273_run0 := by decide +kernel

private theorem box17503_11_gram1273_run : box17503_11_gram1272_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a941918475a184a1) = box17503_11_gram1273_run0 :=
  box17503_11_gram1273_run0_eq

def box17503_11_gram1273 : Tree 11 := .close 8 0x927697a192a17251a941918475a184a1
private theorem box17503_11_gram1273_checked : box17503_11_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1272_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1273_run (by decide +kernel)

private def box17503_11_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1272_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a94182a021a091a851a87296918475a184a192a1a081a941))).map Grid.toRows)
private def box17503_11_gram1274_run0 : Option (Grid 11) := box17503_11_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1274_run0_eq : (box17503_11_gram1272_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a94182a021a091a851a87296918475a184a192a1a081a941)) = box17503_11_gram1274_run0 := by decide +kernel

private def box17503_11_gram1274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1274_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a94182a021a091a8))).map Grid.toRows)
private def box17503_11_gram1274_run8 : Option (Grid 11) := box17503_11_gram1274_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1274_run8_eq : (box17503_11_gram1274_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a94182a021a091a8)) = box17503_11_gram1274_run8 := by decide +kernel

private def box17503_11_gram1274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1274_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_11_gram1274_run16 : Option (Grid 11) := box17503_11_gram1274_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1274_run16_eq : (box17503_11_gram1274_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_11_gram1274_run16 := by decide +kernel

private theorem box17503_11_gram1274_run : box17503_11_gram1272_right.bind (run row17503Orientation.signs 21 0x21a7219772969276a285976297a192a17251a94182a021a091a851a87296918475a184a192a1a081a941) = box17503_11_gram1274_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976297a192a17251a94182a021a091a851a87296918475a184a192a1a081a941 box17503_11_gram1274_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976297a192a17251a94182a021a091a8 box17503_11_gram1274_run8_eq (box17503_11_gram1274_run16_eq))

def box17503_11_gram1274 : Tree 11 := .close 21 0x21a7219772969276a285976297a192a17251a94182a021a091a851a87296918475a184a192a1a081a941
private theorem box17503_11_gram1274_checked : box17503_11_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1272_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1274_run (by decide +kernel)

def box17503_11_gram1272 : Tree 11 := .split 13 0x21a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031 1 10 (105803749436502) box17503_11_gram1273 box17503_11_gram1274
private theorem box17503_11_gram1272_checked : box17503_11_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1271_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1272_run box17503_11_gram1272_left_eq box17503_11_gram1272_right_eq box17503_11_gram1273_checked box17503_11_gram1274_checked

private def box17503_11_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1271_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8a083504340a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1275_run0 : Option (Grid 11) := box17503_11_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1275_run0_eq : (box17503_11_gram1271_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8a083504340a1a38193814381a0818031)) = box17503_11_gram1275_run0 := by decide +kernel

private def box17503_11_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1275_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8))).map Grid.toRows)
private def box17503_11_gram1275_run8 : Option (Grid 11) := box17503_11_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1275_run8_eq : (box17503_11_gram1275_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8)) = box17503_11_gram1275_run8 := by decide +kernel

private def box17503_11_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1275_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_11_gram1275_run16 : Option (Grid 11) := box17503_11_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1275_run16_eq : (box17503_11_gram1275_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0)) = box17503_11_gram1275_run16 := by decide +kernel

private def box17503_11_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1275_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_11_gram1275_run24 : Option (Grid 11) := box17503_11_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1275_run24_eq : (box17503_11_gram1275_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0)) = box17503_11_gram1275_run24 := by decide +kernel

private def box17503_11_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1275_run24.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_11_gram1275_run32 : Option (Grid 11) := box17503_11_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1275_run32_eq : (box17503_11_gram1275_run24.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_11_gram1275_run32 := by decide +kernel

private theorem box17503_11_gram1275_run : box17503_11_gram1271_right.bind (run row17503Orientation.signs 36 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8a083504340a1a38193814381a0818031) = box17503_11_gram1275_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8a083504340a1a38193814381a0818031 box17503_11_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8 box17503_11_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0 box17503_11_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0 box17503_11_gram1275_run24_eq (box17503_11_gram1275_run32_eq))))

private def box17503_11_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1275_run32 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1275_left : Option (Grid 11) := box17503_11_gram1275_leftRows.map Grid.ofRows
private theorem box17503_11_gram1275_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1275_run32 0 0 1 10 (105803749436502) false = box17503_11_gram1275_left := by decide +kernel

private def box17503_11_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1275_run32 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1275_right : Option (Grid 11) := box17503_11_gram1275_rightRows.map Grid.ofRows
private theorem box17503_11_gram1275_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1275_run32 0 0 1 10 (105803749436502) true = box17503_11_gram1275_right := by decide +kernel

private def box17503_11_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1275_left.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a89184908475a184a140a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram1276_run0 : Option (Grid 11) := box17503_11_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1276_run0_eq : (box17503_11_gram1275_left.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a89184908475a184a140a1a381a081a251a94121a0)) = box17503_11_gram1276_run0 := by decide +kernel

private def box17503_11_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1276_run0.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a891849084))).map Grid.toRows)
private def box17503_11_gram1276_run8 : Option (Grid 11) := box17503_11_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1276_run8_eq : (box17503_11_gram1276_run0.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a891849084)) = box17503_11_gram1276_run8 := by decide +kernel

private def box17503_11_gram1276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1276_run8.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251))).map Grid.toRows)
private def box17503_11_gram1276_run16 : Option (Grid 11) := box17503_11_gram1276_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1276_run16_eq : (box17503_11_gram1276_run8.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251)) = box17503_11_gram1276_run16 := by decide +kernel

private def box17503_11_gram1276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1276_run16.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276))).map Grid.toRows)
private def box17503_11_gram1276_run24 : Option (Grid 11) := box17503_11_gram1276_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1276_run24_eq : (box17503_11_gram1276_run16.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276)) = box17503_11_gram1276_run24 := by decide +kernel

private def box17503_11_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1276_run24.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1))).map Grid.toRows)
private def box17503_11_gram1276_run32 : Option (Grid 11) := box17503_11_gram1276_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1276_run32_eq : (box17503_11_gram1276_run24.bind (run row17503Orientation.signs 8 0x5421429092402130421021a9409892763294905292a142a1)) = box17503_11_gram1276_run32 := by decide +kernel

private def box17503_11_gram1276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1276_run32.bind (run row17503Orientation.signs 4 0x5421429092402130))).map Grid.toRows)
private def box17503_11_gram1276_run40 : Option (Grid 11) := box17503_11_gram1276_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1276_run40_eq : (box17503_11_gram1276_run32.bind (run row17503Orientation.signs 4 0x5421429092402130)) = box17503_11_gram1276_run40 := by decide +kernel

private theorem box17503_11_gram1276_run : box17503_11_gram1275_left.bind (run row17503Orientation.signs 44 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a89184908475a184a140a1a381a081a251a94121a0) = box17503_11_gram1276_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a89184908475a184a140a1a381a081a251a94121a0 box17503_11_gram1276_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a891849084 box17503_11_gram1276_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251 box17503_11_gram1276_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276 box17503_11_gram1276_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x5421429092402130421021a9409892763294905292a142a1 box17503_11_gram1276_run32_eq (box17503_11_gram1276_run40_eq)))))

def box17503_11_gram1276 : Tree 11 := .close 44 0x5421429092402130421021a9409892763294905292a142a1a271a25172514251502121a072969276954397a175a154a192a14381a2517251a94121a093a853a851a850a89184908475a184a140a1a381a081a251a94121a0
private theorem box17503_11_gram1276_checked : box17503_11_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1275_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1276_run (by decide +kernel)

private def box17503_11_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1275_right.bind (run row17503Orientation.signs 8 0x97a175a1a251a94121a091a851a891a4a081))).map Grid.toRows)
private def box17503_11_gram1277_run0 : Option (Grid 11) := box17503_11_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1277_run0_eq : (box17503_11_gram1275_right.bind (run row17503Orientation.signs 8 0x97a175a1a251a94121a091a851a891a4a081)) = box17503_11_gram1277_run0 := by decide +kernel

private def box17503_11_gram1277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1277_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_11_gram1277_run8 : Option (Grid 11) := box17503_11_gram1277_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1277_run8_eq : (box17503_11_gram1277_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_11_gram1277_run8 := by decide +kernel

private theorem box17503_11_gram1277_run : box17503_11_gram1275_right.bind (run row17503Orientation.signs 9 0x97a175a1a251a94121a091a851a891a4a081) = box17503_11_gram1277_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a175a1a251a94121a091a851a891a4a081 box17503_11_gram1277_run0_eq (box17503_11_gram1277_run8_eq)

private def box17503_11_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1277_run8 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1277_left : Option (Grid 11) := box17503_11_gram1277_leftRows.map Grid.ofRows
private theorem box17503_11_gram1277_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1277_run8 0 0 8 10 (-80851118693625) false = box17503_11_gram1277_left := by decide +kernel

private def box17503_11_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1277_run8 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1277_right : Option (Grid 11) := box17503_11_gram1277_rightRows.map Grid.ofRows
private theorem box17503_11_gram1277_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1277_run8 0 0 8 10 (-80851118693625) true = box17503_11_gram1277_right := by decide +kernel

private def box17503_11_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1277_left.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a053a891a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1278_run0 : Option (Grid 11) := box17503_11_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1278_run0_eq : (box17503_11_gram1277_left.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a053a891a851a884a1a381a081a25121a0)) = box17503_11_gram1278_run0 := by decide +kernel

private def box17503_11_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1278_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a0))).map Grid.toRows)
private def box17503_11_gram1278_run8 : Option (Grid 11) := box17503_11_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1278_run8_eq : (box17503_11_gram1278_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a0)) = box17503_11_gram1278_run8 := by decide +kernel

private def box17503_11_gram1278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1278_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a5829592a14351a25172514251325121303210))).map Grid.toRows)
private def box17503_11_gram1278_run16 : Option (Grid 11) := box17503_11_gram1278_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1278_run16_eq : (box17503_11_gram1278_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a5829592a14351a25172514251325121303210)) = box17503_11_gram1278_run16 := by decide +kernel

private def box17503_11_gram1278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1278_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a58295))).map Grid.toRows)
private def box17503_11_gram1278_run24 : Option (Grid 11) := box17503_11_gram1278_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1278_run24_eq : (box17503_11_gram1278_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924342a1213032104298927682a58295)) = box17503_11_gram1278_run24 := by decide +kernel

private def box17503_11_gram1278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1278_run24.bind (run row17503Orientation.signs 4 0x3210325421544293))).map Grid.toRows)
private def box17503_11_gram1278_run32 : Option (Grid 11) := box17503_11_gram1278_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1278_run32_eq : (box17503_11_gram1278_run24.bind (run row17503Orientation.signs 4 0x3210325421544293)) = box17503_11_gram1278_run32 := by decide +kernel

private theorem box17503_11_gram1278_run : box17503_11_gram1277_left.bind (run row17503Orientation.signs 36 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a053a891a851a884a1a381a081a25121a0) = box17503_11_gram1278_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a053a891a851a884a1a381a081a25121a0 box17503_11_gram1278_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a0 box17503_11_gram1278_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x3210325421544293924342a1213032104298927682a5829592a14351a25172514251325121303210 box17503_11_gram1278_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x3210325421544293924342a1213032104298927682a58295 box17503_11_gram1278_run24_eq (box17503_11_gram1278_run32_eq))))

def box17503_11_gram1278 : Tree 11 := .close 36 0x3210325421544293924342a1213032104298927682a5829592a14351a2517251425132512130321095a893a8954375a154a13251a94121a053a891a851a884a1a381a081a25121a0
private theorem box17503_11_gram1278_checked : box17503_11_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1277_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1278_run (by decide +kernel)

private def box17503_11_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1277_right.bind (run row17503Orientation.signs 8 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a851a850a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1279_run0 : Option (Grid 11) := box17503_11_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1279_run0_eq : (box17503_11_gram1277_right.bind (run row17503Orientation.signs 8 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a851a850a8918484a1a381a081a25121a0)) = box17503_11_gram1279_run0 := by decide +kernel

private def box17503_11_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1279_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a8))).map Grid.toRows)
private def box17503_11_gram1279_run8 : Option (Grid 11) := box17503_11_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1279_run8_eq : (box17503_11_gram1279_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a8)) = box17503_11_gram1279_run8 := by decide +kernel

private def box17503_11_gram1279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1279_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121305120321032a921a993a8))).map Grid.toRows)
private def box17503_11_gram1279_run16 : Option (Grid 11) := box17503_11_gram1279_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1279_run16_eq : (box17503_11_gram1279_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121305120321032a921a993a8)) = box17503_11_gram1279_run16 := by decide +kernel

private def box17503_11_gram1279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1279_run16.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_11_gram1279_run24 : Option (Grid 11) := box17503_11_gram1279_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1279_run24_eq : (box17503_11_gram1279_run16.bind (run row17503Orientation.signs 1 0xa291)) = box17503_11_gram1279_run24 := by decide +kernel

private theorem box17503_11_gram1279_run : box17503_11_gram1277_right.bind (run row17503Orientation.signs 25 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a851a850a8918484a1a381a081a25121a0) = box17503_11_gram1279_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a851a850a8918484a1a381a081a25121a0 box17503_11_gram1279_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a8 box17503_11_gram1279_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a251a92121305120321032a921a993a8 box17503_11_gram1279_run16_eq (box17503_11_gram1279_run24_eq)))

def box17503_11_gram1279 : Tree 11 := .close 25 0xa291a251a92121305120321032a921a993a89276a94397a14381a251725121a093a851a850a8918484a1a381a081a25121a0
private theorem box17503_11_gram1279_checked : box17503_11_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1277_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1279_run (by decide +kernel)

def box17503_11_gram1277 : Tree 11 := .split 9 0x97a175a1a251a94121a091a851a891a4a081 8 10 (-80851118693625) box17503_11_gram1278 box17503_11_gram1279
private theorem box17503_11_gram1277_checked : box17503_11_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1275_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1277_run box17503_11_gram1277_left_eq box17503_11_gram1277_right_eq box17503_11_gram1278_checked box17503_11_gram1279_checked

def box17503_11_gram1275 : Tree 11 := .split 36 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a081a25190414031215091a851a850a8a083504340a1a38193814381a0818031 1 10 (105803749436502) box17503_11_gram1276 box17503_11_gram1277
private theorem box17503_11_gram1275_checked : box17503_11_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1271_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1275_run box17503_11_gram1275_left_eq box17503_11_gram1275_right_eq box17503_11_gram1276_checked box17503_11_gram1277_checked

def box17503_11_gram1271 : Tree 11 := .split 8 0xa041403154a1438153a891a851a884a1 1 8 (187267179800668) box17503_11_gram1272 box17503_11_gram1275
private theorem box17503_11_gram1271_checked : box17503_11_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1257_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1271_run box17503_11_gram1271_left_eq box17503_11_gram1271_right_eq box17503_11_gram1272_checked box17503_11_gram1275_checked

def box17503_11_gram1257 : Tree 11 := .split 1 0xa371 8 10 (-87089276379344) box17503_11_gram1258 box17503_11_gram1271
theorem box17503_11_gram1257_checked : box17503_11_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1256_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1257_run box17503_11_gram1257_left_eq box17503_11_gram1257_right_eq box17503_11_gram1258_checked box17503_11_gram1271_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
