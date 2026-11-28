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
private theorem box17503_6_gram1159_run : box17503_6_gram1158_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1158_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1158_left

private def box17503_6_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1158_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1159_left : Option (Grid 11) := box17503_6_gram1159_leftRows.map Grid.ofRows
private theorem box17503_6_gram1159_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1158_left 0 0 1 8 (172583114980650) false = box17503_6_gram1159_left := by decide +kernel

private def box17503_6_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1158_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1159_right : Option (Grid 11) := box17503_6_gram1159_rightRows.map Grid.ofRows
private theorem box17503_6_gram1159_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1158_left 0 0 1 8 (172583114980650) true = box17503_6_gram1159_right := by decide +kernel

private def box17503_6_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1159_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1160_run0 : Option (Grid 11) := box17503_6_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1160_run0_eq : (box17503_6_gram1159_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1160_run0 := by decide +kernel

private theorem box17503_6_gram1160_run : box17503_6_gram1159_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1160_run0 :=
  box17503_6_gram1160_run0_eq

private def box17503_6_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1160_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1160_left : Option (Grid 11) := box17503_6_gram1160_leftRows.map Grid.ofRows
private theorem box17503_6_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1160_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1160_left := by decide +kernel

private def box17503_6_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1160_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1160_right : Option (Grid 11) := box17503_6_gram1160_rightRows.map Grid.ofRows
private theorem box17503_6_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1160_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1160_right := by decide +kernel

private def box17503_6_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1160_left.bind (run row17503Orientation.signs 2 0x51a484a1))).map Grid.toRows)
private def box17503_6_gram1161_run0 : Option (Grid 11) := box17503_6_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1161_run0_eq : (box17503_6_gram1160_left.bind (run row17503Orientation.signs 2 0x51a484a1)) = box17503_6_gram1161_run0 := by decide +kernel

private theorem box17503_6_gram1161_run : box17503_6_gram1160_left.bind (run row17503Orientation.signs 2 0x51a484a1) = box17503_6_gram1161_run0 :=
  box17503_6_gram1161_run0_eq

private def box17503_6_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1161_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1161_left : Option (Grid 11) := box17503_6_gram1161_leftRows.map Grid.ofRows
private theorem box17503_6_gram1161_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1161_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram1161_left := by decide +kernel

private def box17503_6_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1161_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1161_right : Option (Grid 11) := box17503_6_gram1161_rightRows.map Grid.ofRows
private theorem box17503_6_gram1161_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1161_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram1161_right := by decide +kernel

private def box17503_6_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1161_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a193814381a941503153a891a851a891a4a381))).map Grid.toRows)
private def box17503_6_gram1162_run0 : Option (Grid 11) := box17503_6_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1162_run0_eq : (box17503_6_gram1161_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a193814381a941503153a891a851a891a4a381)) = box17503_6_gram1162_run0 := by decide +kernel

private def box17503_6_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1162_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a19381))).map Grid.toRows)
private def box17503_6_gram1162_run8 : Option (Grid 11) := box17503_6_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1162_run8_eq : (box17503_6_gram1162_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a19381)) = box17503_6_gram1162_run8 := by decide +kernel

private def box17503_6_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1162_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381))).map Grid.toRows)
private def box17503_6_gram1162_run16 : Option (Grid 11) := box17503_6_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1162_run16_eq : (box17503_6_gram1162_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381)) = box17503_6_gram1162_run16 := by decide +kernel

private def box17503_6_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1162_run16.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251))).map Grid.toRows)
private def box17503_6_gram1162_run24 : Option (Grid 11) := box17503_6_gram1162_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1162_run24_eq : (box17503_6_gram1162_run16.bind (run row17503Orientation.signs 8 0x905292a1a2519031213050983295905292a19381a251)) = box17503_6_gram1162_run24 := by decide +kernel

private def box17503_6_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1162_run24.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_6_gram1162_run32 : Option (Grid 11) := box17503_6_gram1162_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1162_run32_eq : (box17503_6_gram1162_run24.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_6_gram1162_run32 := by decide +kernel

private theorem box17503_6_gram1162_run : box17503_6_gram1161_left.bind (run row17503Orientation.signs 35 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a193814381a941503153a891a851a891a4a381) = box17503_6_gram1162_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a193814381a941503153a891a851a891a4a381 box17503_6_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a19381 box17503_6_gram1162_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381 box17503_6_gram1162_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a2519031213050983295905292a19381a251 box17503_6_gram1162_run24_eq (box17503_6_gram1162_run32_eq))))

def box17503_6_gram1162 : Tree 11 := .close 35 0x905292a1a2519031213050983295905292a19381a251a941903195a853a891a451a4a3919381a94191a491a8a98595a8954354a193814381a941503153a891a851a891a4a381
private theorem box17503_6_gram1162_checked : box17503_6_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1161_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1162_run (by decide +kernel)

private def box17503_6_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1161_right.bind (run row17503Orientation.signs 8 0x91a454a1a94151a454a153a891a851a8a381))).map Grid.toRows)
private def box17503_6_gram1163_run0 : Option (Grid 11) := box17503_6_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1163_run0_eq : (box17503_6_gram1161_right.bind (run row17503Orientation.signs 8 0x91a454a1a94151a454a153a891a851a8a381)) = box17503_6_gram1163_run0 := by decide +kernel

private def box17503_6_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1163_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram1163_run8 : Option (Grid 11) := box17503_6_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1163_run8_eq : (box17503_6_gram1163_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram1163_run8 := by decide +kernel

private theorem box17503_6_gram1163_run : box17503_6_gram1161_right.bind (run row17503Orientation.signs 9 0x91a454a1a94151a454a153a891a851a8a381) = box17503_6_gram1163_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a454a1a94151a454a153a891a851a8a381 box17503_6_gram1163_run0_eq (box17503_6_gram1163_run8_eq)

private def box17503_6_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1163_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1163_left : Option (Grid 11) := box17503_6_gram1163_leftRows.map Grid.ofRows
private theorem box17503_6_gram1163_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1163_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1163_left := by decide +kernel

private def box17503_6_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1163_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1163_right : Option (Grid 11) := box17503_6_gram1163_rightRows.map Grid.ofRows
private theorem box17503_6_gram1163_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1163_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1163_right := by decide +kernel

private def box17503_6_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1163_left.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a8a985a943954393814381a25151a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1164_run0 : Option (Grid 11) := box17503_6_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1164_run0_eq : (box17503_6_gram1163_left.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a8a985a943954393814381a25151a884a1a381a0818031)) = box17503_6_gram1164_run0 := by decide +kernel

private def box17503_6_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1164_run0.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a8a985a9439543))).map Grid.toRows)
private def box17503_6_gram1164_run8 : Option (Grid 11) := box17503_6_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1164_run8_eq : (box17503_6_gram1164_run0.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a8a985a9439543)) = box17503_6_gram1164_run8 := by decide +kernel

private def box17503_6_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1164_run8.bind (run row17503Orientation.signs 4 0x312032a821988295))).map Grid.toRows)
private def box17503_6_gram1164_run16 : Option (Grid 11) := box17503_6_gram1164_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1164_run16_eq : (box17503_6_gram1164_run8.bind (run row17503Orientation.signs 4 0x312032a821988295)) = box17503_6_gram1164_run16 := by decide +kernel

private theorem box17503_6_gram1164_run : box17503_6_gram1163_left.bind (run row17503Orientation.signs 20 0x312032a821988295a285928591a482a095a8a985a943954393814381a25151a884a1a381a0818031) = box17503_6_gram1164_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a821988295a285928591a482a095a8a985a943954393814381a25151a884a1a381a0818031 box17503_6_gram1164_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a821988295a285928591a482a095a8a985a9439543 box17503_6_gram1164_run8_eq (box17503_6_gram1164_run16_eq))

def box17503_6_gram1164 : Tree 11 := .close 20 0x312032a821988295a285928591a482a095a8a985a943954393814381a25151a884a1a381a0818031
private theorem box17503_6_gram1164_checked : box17503_6_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1163_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1164_run (by decide +kernel)

private def box17503_6_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1163_right.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943954350a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_6_gram1165_run0 : Option (Grid 11) := box17503_6_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1165_run0_eq : (box17503_6_gram1163_right.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943954350a1a38193814381a08184318031)) = box17503_6_gram1165_run0 := by decide +kernel

private def box17503_6_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1165_run0.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943))).map Grid.toRows)
private def box17503_6_gram1165_run8 : Option (Grid 11) := box17503_6_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1165_run8_eq : (box17503_6_gram1165_run0.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943)) = box17503_6_gram1165_run8 := by decide +kernel

private def box17503_6_gram1165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1165_run8.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a94190312150))).map Grid.toRows)
private def box17503_6_gram1165_run16 : Option (Grid 11) := box17503_6_gram1165_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1165_run16_eq : (box17503_6_gram1165_run8.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a94190312150)) = box17503_6_gram1165_run16 := by decide +kernel

private def box17503_6_gram1165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1165_run16.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251))).map Grid.toRows)
private def box17503_6_gram1165_run24 : Option (Grid 11) := box17503_6_gram1165_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1165_run24_eq : (box17503_6_gram1165_run16.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251)) = box17503_6_gram1165_run24 := by decide +kernel

private def box17503_6_gram1165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1165_run24.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a8))).map Grid.toRows)
private def box17503_6_gram1165_run32 : Option (Grid 11) := box17503_6_gram1165_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1165_run32_eq : (box17503_6_gram1165_run24.bind (run row17503Orientation.signs 8 0x321021a9329591a4a293a3919381a251a941923191802130321095a8)) = box17503_6_gram1165_run32 := by decide +kernel

private def box17503_6_gram1165_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1165_run32.bind (run row17503Orientation.signs 6 0x321021a9329591a4a293a391))).map Grid.toRows)
private def box17503_6_gram1165_run40 : Option (Grid 11) := box17503_6_gram1165_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1165_run40_eq : (box17503_6_gram1165_run32.bind (run row17503Orientation.signs 6 0x321021a9329591a4a293a391)) = box17503_6_gram1165_run40 := by decide +kernel

private theorem box17503_6_gram1165_run : box17503_6_gram1163_right.bind (run row17503Orientation.signs 46 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943954350a1a38193814381a08184318031) = box17503_6_gram1165_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943954350a1a38193814381a08184318031 box17503_6_gram1165_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943 box17503_6_gram1165_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a94190312150 box17503_6_gram1165_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251 box17503_6_gram1165_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a9329591a4a293a3919381a251a941923191802130321095a8 box17503_6_gram1165_run32_eq (box17503_6_gram1165_run40_eq)))))

def box17503_6_gram1165 : Tree 11 := .close 46 0x321021a9329591a4a293a3919381a251a941923191802130321095a85198329591a4905292a193819081a251a94195a891a8a98591a4a9419031215095a853a891a851a850a8a98591a4a943954350a1a38193814381a08184318031
private theorem box17503_6_gram1165_checked : box17503_6_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1163_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1165_run (by decide +kernel)

def box17503_6_gram1163 : Tree 11 := .split 9 0x91a454a1a94151a454a153a891a851a8a381 1 8 (160261277774816) box17503_6_gram1164 box17503_6_gram1165
private theorem box17503_6_gram1163_checked : box17503_6_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1161_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1163_run box17503_6_gram1163_left_eq box17503_6_gram1163_right_eq box17503_6_gram1164_checked box17503_6_gram1165_checked

def box17503_6_gram1161 : Tree 11 := .split 2 0x51a484a1 8 10 (-82749342637074) box17503_6_gram1162 box17503_6_gram1163
private theorem box17503_6_gram1161_checked : box17503_6_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1160_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1161_run box17503_6_gram1161_left_eq box17503_6_gram1161_right_eq box17503_6_gram1162_checked box17503_6_gram1163_checked

private def box17503_6_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1160_right.bind (run row17503Orientation.signs 8 0x95a89543504354a19381a94153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1))).map Grid.toRows)
private def box17503_6_gram1166_run0 : Option (Grid 11) := box17503_6_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1166_run0_eq : (box17503_6_gram1160_right.bind (run row17503Orientation.signs 8 0x95a89543504354a19381a94153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1)) = box17503_6_gram1166_run0 := by decide +kernel

private def box17503_6_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1166_run0.bind (run row17503Orientation.signs 8 0x95a89543504354a19381a94153a8519891a451a454a14381a371a941))).map Grid.toRows)
private def box17503_6_gram1166_run8 : Option (Grid 11) := box17503_6_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1166_run8_eq : (box17503_6_gram1166_run0.bind (run row17503Orientation.signs 8 0x95a89543504354a19381a94153a8519891a451a454a14381a371a941)) = box17503_6_gram1166_run8 := by decide +kernel

private def box17503_6_gram1166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1166_run8.bind (run row17503Orientation.signs 6 0x95a89543504354a19381a941))).map Grid.toRows)
private def box17503_6_gram1166_run16 : Option (Grid 11) := box17503_6_gram1166_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1166_run16_eq : (box17503_6_gram1166_run8.bind (run row17503Orientation.signs 6 0x95a89543504354a19381a941)) = box17503_6_gram1166_run16 := by decide +kernel

private theorem box17503_6_gram1166_run : box17503_6_gram1160_right.bind (run row17503Orientation.signs 22 0x95a89543504354a19381a94153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1) = box17503_6_gram1166_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x95a89543504354a19381a94153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1 box17503_6_gram1166_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x95a89543504354a19381a94153a8519891a451a454a14381a371a941 box17503_6_gram1166_run8_eq (box17503_6_gram1166_run16_eq))

private def box17503_6_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1166_run16 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1166_left : Option (Grid 11) := box17503_6_gram1166_leftRows.map Grid.ofRows
private theorem box17503_6_gram1166_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1166_run16 0 0 8 10 (-82749342637074) false = box17503_6_gram1166_left := by decide +kernel

private def box17503_6_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1166_run16 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1166_right : Option (Grid 11) := box17503_6_gram1166_rightRows.map Grid.ofRows
private theorem box17503_6_gram1166_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1166_run16 0 0 8 10 (-82749342637074) true = box17503_6_gram1166_right := by decide +kernel

private def box17503_6_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1166_left.bind (run row17503Orientation.signs 8 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1a251a941215091a851a850a8a985a081))).map Grid.toRows)
private def box17503_6_gram1167_run0 : Option (Grid 11) := box17503_6_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1167_run0_eq : (box17503_6_gram1166_left.bind (run row17503Orientation.signs 8 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1a251a941215091a851a850a8a985a081)) = box17503_6_gram1167_run0 := by decide +kernel

private def box17503_6_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1167_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1))).map Grid.toRows)
private def box17503_6_gram1167_run8 : Option (Grid 11) := box17503_6_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1167_run8_eq : (box17503_6_gram1167_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1)) = box17503_6_gram1167_run8 := by decide +kernel

private def box17503_6_gram1167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1167_run8.bind (run row17503Orientation.signs 6 0x321032a882a521a582a3a293))).map Grid.toRows)
private def box17503_6_gram1167_run16 : Option (Grid 11) := box17503_6_gram1167_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1167_run16_eq : (box17503_6_gram1167_run8.bind (run row17503Orientation.signs 6 0x321032a882a521a582a3a293)) = box17503_6_gram1167_run16 := by decide +kernel

private theorem box17503_6_gram1167_run : box17503_6_gram1166_left.bind (run row17503Orientation.signs 22 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1a251a941215091a851a850a8a985a081) = box17503_6_gram1167_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1a251a941215091a851a850a8a985a081 box17503_6_gram1167_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1 box17503_6_gram1167_run8_eq (box17503_6_gram1167_run16_eq))

def box17503_6_gram1167 : Tree 11 := .close 22 0x321032a882a521a582a3a293a3919381a9412150321091a451a454a1a251a941215091a851a850a8a985a081
private theorem box17503_6_gram1167_checked : box17503_6_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1166_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1167_run (by decide +kernel)

private def box17503_6_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1166_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a454a1a3919381a94191a491a851a8a985))).map Grid.toRows)
private def box17503_6_gram1168_run0 : Option (Grid 11) := box17503_6_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1168_run0_eq : (box17503_6_gram1166_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a454a1a3919381a94191a491a851a8a985)) = box17503_6_gram1168_run0 := by decide +kernel

private def box17503_6_gram1168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1168_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a4))).map Grid.toRows)
private def box17503_6_gram1168_run8 : Option (Grid 11) := box17503_6_gram1168_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1168_run8_eq : (box17503_6_gram1168_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a4)) = box17503_6_gram1168_run8 := by decide +kernel

private def box17503_6_gram1168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1168_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a893a85098329591a4905292a1))).map Grid.toRows)
private def box17503_6_gram1168_run16 : Option (Grid 11) := box17503_6_gram1168_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1168_run16_eq : (box17503_6_gram1168_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a893a85098329591a4905292a1)) = box17503_6_gram1168_run16 := by decide +kernel

private def box17503_6_gram1168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1168_run16.bind (run row17503Orientation.signs 4 0x905292a1a2519031))).map Grid.toRows)
private def box17503_6_gram1168_run24 : Option (Grid 11) := box17503_6_gram1168_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1168_run24_eq : (box17503_6_gram1168_run16.bind (run row17503Orientation.signs 4 0x905292a1a2519031)) = box17503_6_gram1168_run24 := by decide +kernel

private theorem box17503_6_gram1168_run : box17503_6_gram1166_right.bind (run row17503Orientation.signs 28 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a454a1a3919381a94191a491a851a8a985) = box17503_6_gram1168_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a454a1a3919381a94191a491a851a8a985 box17503_6_gram1168_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a4 box17503_6_gram1168_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a2519031213095a893a85098329591a4905292a1 box17503_6_gram1168_run16_eq (box17503_6_gram1168_run24_eq)))

def box17503_6_gram1168 : Tree 11 := .close 28 0x905292a1a2519031213095a893a85098329591a4905292a1a251a941903195a893a853a891a451a454a1a3919381a94191a491a851a8a985
private theorem box17503_6_gram1168_checked : box17503_6_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1166_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1168_run (by decide +kernel)

def box17503_6_gram1166 : Tree 11 := .split 22 0x95a89543504354a19381a94153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1 8 10 (-82749342637074) box17503_6_gram1167 box17503_6_gram1168
private theorem box17503_6_gram1166_checked : box17503_6_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1160_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1166_run box17503_6_gram1166_left_eq box17503_6_gram1166_right_eq box17503_6_gram1167_checked box17503_6_gram1168_checked

def box17503_6_gram1160 : Tree 11 := .split 1 0x8031 1 10 (159067640473903) box17503_6_gram1161 box17503_6_gram1166
private theorem box17503_6_gram1160_checked : box17503_6_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1159_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1160_run box17503_6_gram1160_left_eq box17503_6_gram1160_right_eq box17503_6_gram1161_checked box17503_6_gram1166_checked

private def box17503_6_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1159_right.bind (run row17503Orientation.signs 8 0x50a891a4503153a8519851a495a39381a941a31053a891a891a4a381a0818031))).map Grid.toRows)
private def box17503_6_gram1169_run0 : Option (Grid 11) := box17503_6_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1169_run0_eq : (box17503_6_gram1159_right.bind (run row17503Orientation.signs 8 0x50a891a4503153a8519851a495a39381a941a31053a891a891a4a381a0818031)) = box17503_6_gram1169_run0 := by decide +kernel

private def box17503_6_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1169_run0.bind (run row17503Orientation.signs 8 0x50a891a4503153a8519851a495a39381))).map Grid.toRows)
private def box17503_6_gram1169_run8 : Option (Grid 11) := box17503_6_gram1169_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1169_run8_eq : (box17503_6_gram1169_run0.bind (run row17503Orientation.signs 8 0x50a891a4503153a8519851a495a39381)) = box17503_6_gram1169_run8 := by decide +kernel

private theorem box17503_6_gram1169_run : box17503_6_gram1159_right.bind (run row17503Orientation.signs 16 0x50a891a4503153a8519851a495a39381a941a31053a891a891a4a381a0818031) = box17503_6_gram1169_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x50a891a4503153a8519851a495a39381a941a31053a891a891a4a381a0818031 box17503_6_gram1169_run0_eq (box17503_6_gram1169_run8_eq)

private def box17503_6_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1169_run8 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1169_left : Option (Grid 11) := box17503_6_gram1169_leftRows.map Grid.ofRows
private theorem box17503_6_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1169_run8 0 0 1 10 (159067640473903) false = box17503_6_gram1169_left := by decide +kernel

private def box17503_6_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1169_run8 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1169_right : Option (Grid 11) := box17503_6_gram1169_rightRows.map Grid.ofRows
private theorem box17503_6_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1169_run8 0 0 1 10 (159067640473903) true = box17503_6_gram1169_right := by decide +kernel

private def box17503_6_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1169_left.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a861a891a451a487a184a154a140a1a941))).map Grid.toRows)
private def box17503_6_gram1170_run0 : Option (Grid 11) := box17503_6_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run0_eq : (box17503_6_gram1169_left.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a861a891a451a487a184a154a140a1a941)) = box17503_6_gram1170_run0 := by decide +kernel

private def box17503_6_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run0.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a8))).map Grid.toRows)
private def box17503_6_gram1170_run8 : Option (Grid 11) := box17503_6_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run8_eq : (box17503_6_gram1170_run0.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a8)) = box17503_6_gram1170_run8 := by decide +kernel

private def box17503_6_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run8.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4))).map Grid.toRows)
private def box17503_6_gram1170_run16 : Option (Grid 11) := box17503_6_gram1170_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run16_eq : (box17503_6_gram1170_run8.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4)) = box17503_6_gram1170_run16 := by decide +kernel

private def box17503_6_gram1170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run16.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a28561946052))).map Grid.toRows)
private def box17503_6_gram1170_run24 : Option (Grid 11) := box17503_6_gram1170_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run24_eq : (box17503_6_gram1170_run16.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a28561946052)) = box17503_6_gram1170_run24 := by decide +kernel

private def box17503_6_gram1170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run24.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a251))).map Grid.toRows)
private def box17503_6_gram1170_run32 : Option (Grid 11) := box17503_6_gram1170_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run32_eq : (box17503_6_gram1170_run24.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a251)) = box17503_6_gram1170_run32 := by decide +kernel

private def box17503_6_gram1170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run32.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120))).map Grid.toRows)
private def box17503_6_gram1170_run40 : Option (Grid 11) := box17503_6_gram1170_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run40_eq : (box17503_6_gram1170_run32.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120)) = box17503_6_gram1170_run40 := by decide +kernel

private def box17503_6_gram1170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run40.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a1))).map Grid.toRows)
private def box17503_6_gram1170_run48 : Option (Grid 11) := box17503_6_gram1170_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run48_eq : (box17503_6_gram1170_run40.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a1)) = box17503_6_gram1170_run48 := by decide +kernel

private def box17503_6_gram1170_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run48.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a18671))).map Grid.toRows)
private def box17503_6_gram1170_run56 : Option (Grid 11) := box17503_6_gram1170_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run56_eq : (box17503_6_gram1170_run48.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a18671)) = box17503_6_gram1170_run56 := by decide +kernel

private def box17503_6_gram1170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run56.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a251))).map Grid.toRows)
private def box17503_6_gram1170_run64 : Option (Grid 11) := box17503_6_gram1170_run64Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run64_eq : (box17503_6_gram1170_run56.bind (run row17503Orientation.signs 8 0x312032a8219482a392a1a25142512130321032a8429692a1a251)) = box17503_6_gram1170_run64 := by decide +kernel

private def box17503_6_gram1170_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1170_run64.bind (run row17503Orientation.signs 5 0x312032a8219482a392a1))).map Grid.toRows)
private def box17503_6_gram1170_run72 : Option (Grid 11) := box17503_6_gram1170_run72Rows.map Grid.ofRows
private theorem box17503_6_gram1170_run72_eq : (box17503_6_gram1170_run64.bind (run row17503Orientation.signs 5 0x312032a8219482a392a1)) = box17503_6_gram1170_run72 := by decide +kernel

private theorem box17503_6_gram1170_run : box17503_6_gram1169_left.bind (run row17503Orientation.signs 77 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a861a891a451a487a184a154a140a1a941) = box17503_6_gram1170_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a861a891a451a487a184a154a140a1a941 box17503_6_gram1170_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a8 box17503_6_gram1170_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4 box17503_6_gram1170_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a28561946052 box17503_6_gram1170_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a251 box17503_6_gram1170_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120 box17503_6_gram1170_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a1 box17503_6_gram1170_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a18671 box17503_6_gram1170_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a8219482a392a1a25142512130321032a8429692a1a251 box17503_6_gram1170_run64_eq (box17503_6_gram1170_run72_eq)))))))))

def box17503_6_gram1170 : Tree 11 := .close 77 0x312032a8219482a392a1a25142512130321032a8429692a1a2516480213032a882959243605292a1867165984296a285619442516480829554a192a186714351a2856194605264806120321093a865988295605292a18671a2512150612095a865985198a285619460528671a94164a995a86598829591a451a4619454a192a1a251a941215064a995a861a891a451a487a184a154a140a1a941
private theorem box17503_6_gram1170_checked : box17503_6_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1169_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1170_run (by decide +kernel)

private def box17503_6_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1169_right.bind (run row17503Orientation.signs 8 0x321021a932a882a592a3a2939381a251a9412150a31091a850a8a19891a451a454a1a081a941))).map Grid.toRows)
private def box17503_6_gram1171_run0 : Option (Grid 11) := box17503_6_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1171_run0_eq : (box17503_6_gram1169_right.bind (run row17503Orientation.signs 8 0x321021a932a882a592a3a2939381a251a9412150a31091a850a8a19891a451a454a1a081a941)) = box17503_6_gram1171_run0 := by decide +kernel

private def box17503_6_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1171_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a592a3a2939381a251a9412150a310))).map Grid.toRows)
private def box17503_6_gram1171_run8 : Option (Grid 11) := box17503_6_gram1171_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1171_run8_eq : (box17503_6_gram1171_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a592a3a2939381a251a9412150a310)) = box17503_6_gram1171_run8 := by decide +kernel

private def box17503_6_gram1171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1171_run8.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_6_gram1171_run16 : Option (Grid 11) := box17503_6_gram1171_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1171_run16_eq : (box17503_6_gram1171_run8.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_6_gram1171_run16 := by decide +kernel

private theorem box17503_6_gram1171_run : box17503_6_gram1169_right.bind (run row17503Orientation.signs 19 0x321021a932a882a592a3a2939381a251a9412150a31091a850a8a19891a451a454a1a081a941) = box17503_6_gram1171_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321021a932a882a592a3a2939381a251a9412150a31091a850a8a19891a451a454a1a081a941 box17503_6_gram1171_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a932a882a592a3a2939381a251a9412150a310 box17503_6_gram1171_run8_eq (box17503_6_gram1171_run16_eq))

def box17503_6_gram1171 : Tree 11 := .close 19 0x321021a932a882a592a3a2939381a251a9412150a31091a850a8a19891a451a454a1a081a941
private theorem box17503_6_gram1171_checked : box17503_6_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1169_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1171_run (by decide +kernel)

def box17503_6_gram1169 : Tree 11 := .split 16 0x50a891a4503153a8519851a495a39381a941a31053a891a891a4a381a0818031 1 10 (159067640473903) box17503_6_gram1170 box17503_6_gram1171
private theorem box17503_6_gram1169_checked : box17503_6_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1159_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1169_run box17503_6_gram1169_left_eq box17503_6_gram1169_right_eq box17503_6_gram1170_checked box17503_6_gram1171_checked

def box17503_6_gram1159 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram1160 box17503_6_gram1169
theorem box17503_6_gram1159_checked : box17503_6_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1158_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1159_run box17503_6_gram1159_left_eq box17503_6_gram1159_right_eq box17503_6_gram1160_checked box17503_6_gram1169_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
