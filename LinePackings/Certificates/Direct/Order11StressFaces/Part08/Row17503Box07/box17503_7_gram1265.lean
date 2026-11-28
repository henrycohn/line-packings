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
private def box17503_7_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1264_left.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_7_gram1265_run0 : Option (Grid 11) := box17503_7_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1265_run0_eq : (box17503_7_gram1264_left.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_7_gram1265_run0 := by decide +kernel

private theorem box17503_7_gram1265_run : box17503_7_gram1264_left.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_7_gram1265_run0 :=
  box17503_7_gram1265_run0_eq

private def box17503_7_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1265_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1265_left : Option (Grid 11) := box17503_7_gram1265_leftRows.map Grid.ofRows
private theorem box17503_7_gram1265_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1265_run0 0 0 1 8 (173097215861337) false = box17503_7_gram1265_left := by decide +kernel

private def box17503_7_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1265_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1265_right : Option (Grid 11) := box17503_7_gram1265_rightRows.map Grid.ofRows
private theorem box17503_7_gram1265_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1265_run0 0 0 1 8 (173097215861337) true = box17503_7_gram1265_right := by decide +kernel

private def box17503_7_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1265_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram1266_run0 : Option (Grid 11) := box17503_7_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1266_run0_eq : (box17503_7_gram1265_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram1266_run0 := by decide +kernel

private theorem box17503_7_gram1266_run : box17503_7_gram1265_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram1266_run0 :=
  box17503_7_gram1266_run0_eq

private def box17503_7_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1266_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1266_left : Option (Grid 11) := box17503_7_gram1266_leftRows.map Grid.ofRows
private theorem box17503_7_gram1266_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1266_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1266_left := by decide +kernel

private def box17503_7_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1266_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1266_right : Option (Grid 11) := box17503_7_gram1266_rightRows.map Grid.ofRows
private theorem box17503_7_gram1266_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1266_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1266_right := by decide +kernel

private def box17503_7_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1266_left.bind (run row17503Orientation.signs 2 0x51a484a1))).map Grid.toRows)
private def box17503_7_gram1267_run0 : Option (Grid 11) := box17503_7_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1267_run0_eq : (box17503_7_gram1266_left.bind (run row17503Orientation.signs 2 0x51a484a1)) = box17503_7_gram1267_run0 := by decide +kernel

private theorem box17503_7_gram1267_run : box17503_7_gram1266_left.bind (run row17503Orientation.signs 2 0x51a484a1) = box17503_7_gram1267_run0 :=
  box17503_7_gram1267_run0_eq

private def box17503_7_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1267_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1267_left : Option (Grid 11) := box17503_7_gram1267_leftRows.map Grid.ofRows
private theorem box17503_7_gram1267_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1267_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1267_left := by decide +kernel

private def box17503_7_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1267_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1267_right : Option (Grid 11) := box17503_7_gram1267_rightRows.map Grid.ofRows
private theorem box17503_7_gram1267_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1267_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1267_right := by decide +kernel

private def box17503_7_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1267_left.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a193814381a941503153a891a851a8a381))).map Grid.toRows)
private def box17503_7_gram1268_run0 : Option (Grid 11) := box17503_7_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1268_run0_eq : (box17503_7_gram1267_left.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a193814381a941503153a891a851a8a381)) = box17503_7_gram1268_run0 := by decide +kernel

private def box17503_7_gram1268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1268_run0.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a1))).map Grid.toRows)
private def box17503_7_gram1268_run8 : Option (Grid 11) := box17503_7_gram1268_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1268_run8_eq : (box17503_7_gram1268_run0.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a1)) = box17503_7_gram1268_run8 := by decide +kernel

private def box17503_7_gram1268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1268_run8.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251))).map Grid.toRows)
private def box17503_7_gram1268_run16 : Option (Grid 11) := box17503_7_gram1268_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1268_run16_eq : (box17503_7_gram1268_run8.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251)) = box17503_7_gram1268_run16 := by decide +kernel

private def box17503_7_gram1268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1268_run16.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295))).map Grid.toRows)
private def box17503_7_gram1268_run24 : Option (Grid 11) := box17503_7_gram1268_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1268_run24_eq : (box17503_7_gram1268_run16.bind (run row17503Orientation.signs 8 0x5098a285905250988295905292a1a285903164a995a88295)) = box17503_7_gram1268_run24 := by decide +kernel

private def box17503_7_gram1268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1268_run24.bind (run row17503Orientation.signs 4 0x5098a28590525098))).map Grid.toRows)
private def box17503_7_gram1268_run32 : Option (Grid 11) := box17503_7_gram1268_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1268_run32_eq : (box17503_7_gram1268_run24.bind (run row17503Orientation.signs 4 0x5098a28590525098)) = box17503_7_gram1268_run32 := by decide +kernel

private theorem box17503_7_gram1268_run : box17503_7_gram1267_left.bind (run row17503Orientation.signs 36 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a193814381a941503153a891a851a8a381) = box17503_7_gram1268_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a193814381a941503153a891a851a8a381 box17503_7_gram1268_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a1 box17503_7_gram1268_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251 box17503_7_gram1268_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5098a285905250988295905292a1a285903164a995a88295 box17503_7_gram1268_run24_eq (box17503_7_gram1268_run32_eq))))

private def box17503_7_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1268_run32 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1268_left : Option (Grid 11) := box17503_7_gram1268_leftRows.map Grid.ofRows
private theorem box17503_7_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1268_run32 0 0 1 8 (160817496562848) false = box17503_7_gram1268_left := by decide +kernel

private def box17503_7_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1268_run32 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1268_right : Option (Grid 11) := box17503_7_gram1268_rightRows.map Grid.ofRows
private theorem box17503_7_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1268_run32 0 0 1 8 (160817496562848) true = box17503_7_gram1268_right := by decide +kernel

private def box17503_7_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1268_left.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a86598519850987183905287a192a1a38190818031))).map Grid.toRows)
private def box17503_7_gram1269_run0 : Option (Grid 11) := box17503_7_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1269_run0_eq : (box17503_7_gram1268_left.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a86598519850987183905287a192a1a38190818031)) = box17503_7_gram1269_run0 := by decide +kernel

private def box17503_7_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1269_run0.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a865985198))).map Grid.toRows)
private def box17503_7_gram1269_run8 : Option (Grid 11) := box17503_7_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1269_run8_eq : (box17503_7_gram1269_run0.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a865985198)) = box17503_7_gram1269_run8 := by decide +kernel

private def box17503_7_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1269_run8.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a1))).map Grid.toRows)
private def box17503_7_gram1269_run16 : Option (Grid 11) := box17503_7_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1269_run16_eq : (box17503_7_gram1269_run8.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a1)) = box17503_7_gram1269_run16 := by decide +kernel

private def box17503_7_gram1269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1269_run16.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198))).map Grid.toRows)
private def box17503_7_gram1269_run24 : Option (Grid 11) := box17503_7_gram1269_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1269_run24_eq : (box17503_7_gram1269_run16.bind (run row17503Orientation.signs 8 0x905292a19081a2717261a251918021306120321032a85198)) = box17503_7_gram1269_run24 := by decide +kernel

private def box17503_7_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1269_run24.bind (run row17503Orientation.signs 4 0x905292a19081a271))).map Grid.toRows)
private def box17503_7_gram1269_run32 : Option (Grid 11) := box17503_7_gram1269_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1269_run32_eq : (box17503_7_gram1269_run24.bind (run row17503Orientation.signs 4 0x905292a19081a271)) = box17503_7_gram1269_run32 := by decide +kernel

private theorem box17503_7_gram1269_run : box17503_7_gram1268_left.bind (run row17503Orientation.signs 36 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a86598519850987183905287a192a1a38190818031) = box17503_7_gram1269_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a86598519850987183905287a192a1a38190818031 box17503_7_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a865985198 box17503_7_gram1269_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a1 box17503_7_gram1269_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a19081a2717261a251918021306120321032a85198 box17503_7_gram1269_run24_eq (box17503_7_gram1269_run32_eq))))

def box17503_7_gram1269 : Tree 11 := .close 36 0x905292a19081a2717261a251918021306120321032a85198729682a5829591a461949052605297a192a1a251a9419180215051a86598519850987183905287a192a1a38190818031
private theorem box17503_7_gram1269_checked : box17503_7_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1268_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1269_run (by decide +kernel)

private def box17503_7_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1268_right.bind (run row17503Orientation.signs 8 0x312021a932a882a592a3a2939381a251a941215091a851a850a85198a381a0818031))).map Grid.toRows)
private def box17503_7_gram1270_run0 : Option (Grid 11) := box17503_7_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1270_run0_eq : (box17503_7_gram1268_right.bind (run row17503Orientation.signs 8 0x312021a932a882a592a3a2939381a251a941215091a851a850a85198a381a0818031)) = box17503_7_gram1270_run0 := by decide +kernel

private def box17503_7_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1270_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a592a3a2939381a251a941))).map Grid.toRows)
private def box17503_7_gram1270_run8 : Option (Grid 11) := box17503_7_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1270_run8_eq : (box17503_7_gram1270_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a592a3a2939381a251a941)) = box17503_7_gram1270_run8 := by decide +kernel

private def box17503_7_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1270_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_7_gram1270_run16 : Option (Grid 11) := box17503_7_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1270_run16_eq : (box17503_7_gram1270_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_7_gram1270_run16 := by decide +kernel

private theorem box17503_7_gram1270_run : box17503_7_gram1268_right.bind (run row17503Orientation.signs 17 0x312021a932a882a592a3a2939381a251a941215091a851a850a85198a381a0818031) = box17503_7_gram1270_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a932a882a592a3a2939381a251a941215091a851a850a85198a381a0818031 box17503_7_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a882a592a3a2939381a251a941 box17503_7_gram1270_run8_eq (box17503_7_gram1270_run16_eq))

def box17503_7_gram1270 : Tree 11 := .close 17 0x312021a932a882a592a3a2939381a251a941215091a851a850a85198a381a0818031
private theorem box17503_7_gram1270_checked : box17503_7_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1268_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1270_run (by decide +kernel)

def box17503_7_gram1268 : Tree 11 := .split 36 0x5098a285905250988295905292a1a285903164a995a88295a251a94195a891a451a454a192a1a251a94191a491a8a98595a851a4954354a193814381a941503153a891a851a8a381 1 8 (160817496562848) box17503_7_gram1269 box17503_7_gram1270
private theorem box17503_7_gram1268_checked : box17503_7_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1267_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1268_run box17503_7_gram1268_left_eq box17503_7_gram1268_right_eq box17503_7_gram1269_checked box17503_7_gram1270_checked

private def box17503_7_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1267_right.bind (run row17503Orientation.signs 8 0x903191a454a19381a94153a851a8a381))).map Grid.toRows)
private def box17503_7_gram1271_run0 : Option (Grid 11) := box17503_7_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1271_run0_eq : (box17503_7_gram1267_right.bind (run row17503Orientation.signs 8 0x903191a454a19381a94153a851a8a381)) = box17503_7_gram1271_run0 := by decide +kernel

private theorem box17503_7_gram1271_run : box17503_7_gram1267_right.bind (run row17503Orientation.signs 8 0x903191a454a19381a94153a851a8a381) = box17503_7_gram1271_run0 :=
  box17503_7_gram1271_run0_eq

private def box17503_7_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1271_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1271_left : Option (Grid 11) := box17503_7_gram1271_leftRows.map Grid.ofRows
private theorem box17503_7_gram1271_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1271_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1271_left := by decide +kernel

private def box17503_7_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1271_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1271_right : Option (Grid 11) := box17503_7_gram1271_rightRows.map Grid.ofRows
private theorem box17503_7_gram1271_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1271_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1271_right := by decide +kernel

private def box17503_7_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1271_left.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1272_run0 : Option (Grid 11) := box17503_7_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1272_run0_eq : (box17503_7_gram1271_left.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943954384a140a1a38193814381a0818031)) = box17503_7_gram1272_run0 := by decide +kernel

private def box17503_7_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1272_run0.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943))).map Grid.toRows)
private def box17503_7_gram1272_run8 : Option (Grid 11) := box17503_7_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1272_run8_eq : (box17503_7_gram1272_run0.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943)) = box17503_7_gram1272_run8 := by decide +kernel

private def box17503_7_gram1272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1272_run8.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381))).map Grid.toRows)
private def box17503_7_gram1272_run16 : Option (Grid 11) := box17503_7_gram1272_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1272_run16_eq : (box17503_7_gram1272_run8.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381)) = box17503_7_gram1272_run16 := by decide +kernel

private def box17503_7_gram1272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1272_run16.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0))).map Grid.toRows)
private def box17503_7_gram1272_run24 : Option (Grid 11) := box17503_7_gram1272_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1272_run24_eq : (box17503_7_gram1272_run16.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0)) = box17503_7_gram1272_run24 := by decide +kernel

private def box17503_7_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1272_run24.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a28091802130))).map Grid.toRows)
private def box17503_7_gram1272_run32 : Option (Grid 11) := box17503_7_gram1272_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1272_run32_eq : (box17503_7_gram1272_run24.bind (run row17503Orientation.signs 8 0x8064409364538692659260929052605292a19381438190818490a28091802130)) = box17503_7_gram1272_run32 := by decide +kernel

private def box17503_7_gram1272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1272_run32.bind (run row17503Orientation.signs 8 0x80644093645386926592609290526052))).map Grid.toRows)
private def box17503_7_gram1272_run40 : Option (Grid 11) := box17503_7_gram1272_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1272_run40_eq : (box17503_7_gram1272_run32.bind (run row17503Orientation.signs 8 0x80644093645386926592609290526052)) = box17503_7_gram1272_run40 := by decide +kernel

private theorem box17503_7_gram1272_run : box17503_7_gram1271_left.bind (run row17503Orientation.signs 48 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943954384a140a1a38193814381a0818031) = box17503_7_gram1272_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943954384a140a1a38193814381a0818031 box17503_7_gram1272_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943 box17503_7_gram1272_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381 box17503_7_gram1272_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0 box17503_7_gram1272_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x8064409364538692659260929052605292a19381438190818490a28091802130 box17503_7_gram1272_run32_eq (box17503_7_gram1272_run40_eq)))))

def box17503_7_gram1272 : Tree 11 := .close 48 0x8064409364538692659260929052605292a19381438190818490a2809180213032a88295a28591a4905292a1908182a0321095a8a98591a4a94354a193814381a251215095a853a851a850a891a4a943954384a140a1a38193814381a0818031
private theorem box17503_7_gram1272_checked : box17503_7_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1271_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1272_run (by decide +kernel)

private def box17503_7_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1271_right.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943954350a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_7_gram1273_run0 : Option (Grid 11) := box17503_7_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run0_eq : (box17503_7_gram1271_right.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943954350a1a38193814381a08184318031)) = box17503_7_gram1273_run0 := by decide +kernel

private def box17503_7_gram1273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1273_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943))).map Grid.toRows)
private def box17503_7_gram1273_run8 : Option (Grid 11) := box17503_7_gram1273_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run8_eq : (box17503_7_gram1273_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943)) = box17503_7_gram1273_run8 := by decide +kernel

private def box17503_7_gram1273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1273_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4))).map Grid.toRows)
private def box17503_7_gram1273_run16 : Option (Grid 11) := box17503_7_gram1273_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run16_eq : (box17503_7_gram1273_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4)) = box17503_7_gram1273_run16 := by decide +kernel

private def box17503_7_gram1273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1273_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081))).map Grid.toRows)
private def box17503_7_gram1273_run24 : Option (Grid 11) := box17503_7_gram1273_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run24_eq : (box17503_7_gram1273_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081)) = box17503_7_gram1273_run24 := by decide +kernel

private def box17503_7_gram1273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1273_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a9419180))).map Grid.toRows)
private def box17503_7_gram1273_run32 : Option (Grid 11) := box17503_7_gram1273_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run32_eq : (box17503_7_gram1273_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a9419180)) = box17503_7_gram1273_run32 := by decide +kernel

private def box17503_7_gram1273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1273_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213051983295))).map Grid.toRows)
private def box17503_7_gram1273_run40 : Option (Grid 11) := box17503_7_gram1273_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run40_eq : (box17503_7_gram1273_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213051983295)) = box17503_7_gram1273_run40 := by decide +kernel

private def box17503_7_gram1273_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1273_run40.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_7_gram1273_run48 : Option (Grid 11) := box17503_7_gram1273_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1273_run48_eq : (box17503_7_gram1273_run40.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_7_gram1273_run48 := by decide +kernel

private theorem box17503_7_gram1273_run : box17503_7_gram1271_right.bind (run row17503Orientation.signs 51 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943954350a1a38193814381a08184318031) = box17503_7_gram1273_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943954350a1a38193814381a08184318031 box17503_7_gram1273_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943 box17503_7_gram1273_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4 box17503_7_gram1273_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081 box17503_7_gram1273_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a9419180 box17503_7_gram1273_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a2939381a251a9419180213051983295 box17503_7_gram1273_run40_eq (box17503_7_gram1273_run48_eq))))))

def box17503_7_gram1273 : Tree 11 := .close 51 0x321032a921a9a2939381a251a941918021305198329591a4905292a193819081a251a94191802150321095a8519891a4905292a19081a251a941215095a891a8a98591a451a4a94195a853a891a851a850a891a4a943954350a1a38193814381a08184318031
private theorem box17503_7_gram1273_checked : box17503_7_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1271_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1273_run (by decide +kernel)

def box17503_7_gram1271 : Tree 11 := .split 8 0x903191a454a19381a94153a851a8a381 1 8 (160817496562848) box17503_7_gram1272 box17503_7_gram1273
private theorem box17503_7_gram1271_checked : box17503_7_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1267_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1271_run box17503_7_gram1271_left_eq box17503_7_gram1271_right_eq box17503_7_gram1272_checked box17503_7_gram1273_checked

def box17503_7_gram1267 : Tree 11 := .split 2 0x51a484a1 8 10 (-83614375205029) box17503_7_gram1268 box17503_7_gram1271
private theorem box17503_7_gram1267_checked : box17503_7_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1266_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1267_run box17503_7_gram1267_left_eq box17503_7_gram1267_right_eq box17503_7_gram1268_checked box17503_7_gram1271_checked

private def box17503_7_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1266_right.bind (run row17503Orientation.signs 8 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4718387a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_7_gram1274_run0 : Option (Grid 11) := box17503_7_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1274_run0_eq : (box17503_7_gram1266_right.bind (run row17503Orientation.signs 8 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4718387a184a140a1a381a081a941a031)) = box17503_7_gram1274_run0 := by decide +kernel

private def box17503_7_gram1274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1274_run0.bind (run row17503Orientation.signs 8 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4))).map Grid.toRows)
private def box17503_7_gram1274_run8 : Option (Grid 11) := box17503_7_gram1274_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1274_run8_eq : (box17503_7_gram1274_run0.bind (run row17503Orientation.signs 8 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4)) = box17503_7_gram1274_run8 := by decide +kernel

private def box17503_7_gram1274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1274_run8.bind (run row17503Orientation.signs 8 0x95a8a94191a451a495a3504354a19381))).map Grid.toRows)
private def box17503_7_gram1274_run16 : Option (Grid 11) := box17503_7_gram1274_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1274_run16_eq : (box17503_7_gram1274_run8.bind (run row17503Orientation.signs 8 0x95a8a94191a451a495a3504354a19381)) = box17503_7_gram1274_run16 := by decide +kernel

private theorem box17503_7_gram1274_run : box17503_7_gram1266_right.bind (run row17503Orientation.signs 24 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4718387a184a140a1a381a081a941a031) = box17503_7_gram1274_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4718387a184a140a1a381a081a941a031 box17503_7_gram1274_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4 box17503_7_gram1274_run8_eq (box17503_7_gram1274_run16_eq))

private def box17503_7_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1274_run16 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1274_left : Option (Grid 11) := box17503_7_gram1274_leftRows.map Grid.ofRows
private theorem box17503_7_gram1274_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1274_run16 0 0 8 10 (-83614375205029) false = box17503_7_gram1274_left := by decide +kernel

private def box17503_7_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1274_run16 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1274_right : Option (Grid 11) := box17503_7_gram1274_rightRows.map Grid.ofRows
private theorem box17503_7_gram1274_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1274_run16 0 0 8 10 (-83614375205029) true = box17503_7_gram1274_right := by decide +kernel

private def box17503_7_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1274_left.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a850a886a7a98591a487a184a1a981a081))).map Grid.toRows)
private def box17503_7_gram1275_run0 : Option (Grid 11) := box17503_7_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1275_run0_eq : (box17503_7_gram1274_left.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a850a886a7a98591a487a184a1a981a081)) = box17503_7_gram1275_run0 := by decide +kernel

private def box17503_7_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1275_run0.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a8))).map Grid.toRows)
private def box17503_7_gram1275_run8 : Option (Grid 11) := box17503_7_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1275_run8_eq : (box17503_7_gram1275_run0.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a8)) = box17503_7_gram1275_run8 := by decide +kernel

private def box17503_7_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1275_run8.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a4))).map Grid.toRows)
private def box17503_7_gram1275_run16 : Option (Grid 11) := box17503_7_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1275_run16_eq : (box17503_7_gram1275_run8.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a4)) = box17503_7_gram1275_run16 := by decide +kernel

private def box17503_7_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1275_run16.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a3914391))).map Grid.toRows)
private def box17503_7_gram1275_run24 : Option (Grid 11) := box17503_7_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1275_run24_eq : (box17503_7_gram1275_run16.bind (run row17503Orientation.signs 8 0x428082404230842032a8429682a592a3a2938491a3914391)) = box17503_7_gram1275_run24 := by decide +kernel

private def box17503_7_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1275_run24.bind (run row17503Orientation.signs 4 0x4280824042308420))).map Grid.toRows)
private def box17503_7_gram1275_run32 : Option (Grid 11) := box17503_7_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1275_run32_eq : (box17503_7_gram1275_run24.bind (run row17503Orientation.signs 4 0x4280824042308420)) = box17503_7_gram1275_run32 := by decide +kernel

private theorem box17503_7_gram1275_run : box17503_7_gram1274_left.bind (run row17503Orientation.signs 36 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a850a886a7a98591a487a184a1a981a081) = box17503_7_gram1275_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a850a886a7a98591a487a184a1a981a081 box17503_7_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a8 box17503_7_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a4 box17503_7_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x428082404230842032a8429682a592a3a2938491a3914391 box17503_7_gram1275_run24_eq (box17503_7_gram1275_run32_eq))))

def box17503_7_gram1275 : Tree 11 := .close 36 0x428082404230842032a8429682a592a3a2938491a39143919381a2514251a94164802150321091a451a46084605254a1a941215091a851a850a886a7a98591a487a184a1a981a081
private theorem box17503_7_gram1275_checked : box17503_7_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1274_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1275_run (by decide +kernel)

private def box17503_7_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1274_right.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a94191a451a454a1a94191a851a850a8a985))).map Grid.toRows)
private def box17503_7_gram1276_run0 : Option (Grid 11) := box17503_7_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1276_run0_eq : (box17503_7_gram1274_right.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a94191a451a454a1a94191a851a850a8a985)) = box17503_7_gram1276_run0 := by decide +kernel

private def box17503_7_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_run0.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a941))).map Grid.toRows)
private def box17503_7_gram1276_run8 : Option (Grid 11) := box17503_7_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1276_run8_eq : (box17503_7_gram1276_run0.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a941)) = box17503_7_gram1276_run8 := by decide +kernel

private def box17503_7_gram1276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_run8.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a48295))).map Grid.toRows)
private def box17503_7_gram1276_run16 : Option (Grid 11) := box17503_7_gram1276_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1276_run16_eq : (box17503_7_gram1276_run8.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a48295)) = box17503_7_gram1276_run16 := by decide +kernel

private def box17503_7_gram1276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_run16.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a4))).map Grid.toRows)
private def box17503_7_gram1276_run24 : Option (Grid 11) := box17503_7_gram1276_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1276_run24_eq : (box17503_7_gram1276_run16.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a4)) = box17503_7_gram1276_run24 := by decide +kernel

private def box17503_7_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_run24.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a4))).map Grid.toRows)
private def box17503_7_gram1276_run32 : Option (Grid 11) := box17503_7_gram1276_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1276_run32_eq : (box17503_7_gram1276_run24.bind (run row17503Orientation.signs 8 0x829592a1a2858295605292a195a8a2856194829591a4)) = box17503_7_gram1276_run32 := by decide +kernel

private def box17503_7_gram1276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_run32.bind (run row17503Orientation.signs 3 0x829592a1a285))).map Grid.toRows)
private def box17503_7_gram1276_run40 : Option (Grid 11) := box17503_7_gram1276_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1276_run40_eq : (box17503_7_gram1276_run32.bind (run row17503Orientation.signs 3 0x829592a1a285)) = box17503_7_gram1276_run40 := by decide +kernel

private theorem box17503_7_gram1276_run : box17503_7_gram1274_right.bind (run row17503Orientation.signs 43 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a94191a451a454a1a94191a851a850a8a985) = box17503_7_gram1276_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a94191a451a454a1a94191a851a850a8a985 box17503_7_gram1276_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a941 box17503_7_gram1276_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a48295 box17503_7_gram1276_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a4 box17503_7_gram1276_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x829592a1a2858295605292a195a8a2856194829591a4 box17503_7_gram1276_run32_eq (box17503_7_gram1276_run40_eq)))))

private def box17503_7_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1276_run40 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1276_left : Option (Grid 11) := box17503_7_gram1276_leftRows.map Grid.ofRows
private theorem box17503_7_gram1276_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1276_run40 0 0 1 8 (160817496562848) false = box17503_7_gram1276_left := by decide +kernel

private def box17503_7_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1276_run40 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1276_right : Option (Grid 11) := box17503_7_gram1276_rightRows.map Grid.ofRows
private theorem box17503_7_gram1276_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1276_run40 0 0 1 8 (160817496562848) true = box17503_7_gram1276_right := by decide +kernel

private def box17503_7_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_left.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3a94384a1a38193814381a08186718031))).map Grid.toRows)
private def box17503_7_gram1277_run0 : Option (Grid 11) := box17503_7_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1277_run0_eq : (box17503_7_gram1276_left.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3a94384a1a38193814381a08186718031)) = box17503_7_gram1277_run0 := by decide +kernel

private def box17503_7_gram1277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1277_run0.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3))).map Grid.toRows)
private def box17503_7_gram1277_run8 : Option (Grid 11) := box17503_7_gram1277_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1277_run8_eq : (box17503_7_gram1277_run0.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3)) = box17503_7_gram1277_run8 := by decide +kernel

private def box17503_7_gram1277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1277_run8.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285905292a193819081a251425164802150))).map Grid.toRows)
private def box17503_7_gram1277_run16 : Option (Grid 11) := box17503_7_gram1277_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1277_run16_eq : (box17503_7_gram1277_run8.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285905292a193819081a251425164802150)) = box17503_7_gram1277_run16 := by decide +kernel

private def box17503_7_gram1277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1277_run16.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285))).map Grid.toRows)
private def box17503_7_gram1277_run24 : Option (Grid 11) := box17503_7_gram1277_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1277_run24_eq : (box17503_7_gram1277_run16.bind (run row17503Orientation.signs 8 0x829092808240923032a8429682a58295a285)) = box17503_7_gram1277_run24 := by decide +kernel

private def box17503_7_gram1277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1277_run24.bind (run row17503Orientation.signs 1 0x8290))).map Grid.toRows)
private def box17503_7_gram1277_run32 : Option (Grid 11) := box17503_7_gram1277_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1277_run32_eq : (box17503_7_gram1277_run24.bind (run row17503Orientation.signs 1 0x8290)) = box17503_7_gram1277_run32 := by decide +kernel

private theorem box17503_7_gram1277_run : box17503_7_gram1276_left.bind (run row17503Orientation.signs 33 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3a94384a1a38193814381a08186718031) = box17503_7_gram1277_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3a94384a1a38193814381a08186718031 box17503_7_gram1277_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3 box17503_7_gram1277_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x829092808240923032a8429682a58295a285905292a193819081a251425164802150 box17503_7_gram1277_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x829092808240923032a8429682a58295a285 box17503_7_gram1277_run24_eq (box17503_7_gram1277_run32_eq))))

def box17503_7_gram1277 : Tree 11 := .close 33 0x829092808240923032a8429682a58295a285905292a193819081a25142516480215095a851a850a851988295a28591a492a3a94384a1a38193814381a08186718031
private theorem box17503_7_gram1277_checked : box17503_7_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1276_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1277_run (by decide +kernel)

private def box17503_7_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1276_right.bind (run row17503Orientation.signs 8 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7a697829592a387a1a9819781a3819381))).map Grid.toRows)
private def box17503_7_gram1278_run0 : Option (Grid 11) := box17503_7_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1278_run0_eq : (box17503_7_gram1276_right.bind (run row17503Orientation.signs 8 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7a697829592a387a1a9819781a3819381)) = box17503_7_gram1278_run0 := by decide +kernel

private def box17503_7_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1278_run0.bind (run row17503Orientation.signs 8 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7))).map Grid.toRows)
private def box17503_7_gram1278_run8 : Option (Grid 11) := box17503_7_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1278_run8_eq : (box17503_7_gram1278_run0.bind (run row17503Orientation.signs 8 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7)) = box17503_7_gram1278_run8 := by decide +kernel

private def box17503_7_gram1278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1278_run8.bind (run row17503Orientation.signs 8 0x6094608440936092905284919381438192519231))).map Grid.toRows)
private def box17503_7_gram1278_run16 : Option (Grid 11) := box17503_7_gram1278_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1278_run16_eq : (box17503_7_gram1278_run8.bind (run row17503Orientation.signs 8 0x6094608440936092905284919381438192519231)) = box17503_7_gram1278_run16 := by decide +kernel

private def box17503_7_gram1278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1278_run16.bind (run row17503Orientation.signs 2 0x60946084))).map Grid.toRows)
private def box17503_7_gram1278_run24 : Option (Grid 11) := box17503_7_gram1278_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1278_run24_eq : (box17503_7_gram1278_run16.bind (run row17503Orientation.signs 2 0x60946084)) = box17503_7_gram1278_run24 := by decide +kernel

private theorem box17503_7_gram1278_run : box17503_7_gram1276_right.bind (run row17503Orientation.signs 26 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7a697829592a387a1a9819781a3819381) = box17503_7_gram1278_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7a697829592a387a1a9819781a3819381 box17503_7_gram1278_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7 box17503_7_gram1278_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x6094608440936092905284919381438192519231 box17503_7_gram1278_run16_eq (box17503_7_gram1278_run24_eq)))

def box17503_7_gram1278 : Tree 11 := .close 26 0x609460844093609290528491938143819251923190316480213095a832a891a851a886a7a697829592a387a1a9819781a3819381
private theorem box17503_7_gram1278_checked : box17503_7_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1276_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1278_run (by decide +kernel)

def box17503_7_gram1276 : Tree 11 := .split 43 0x829592a1a2858295605292a195a8a2856194829591a492a18491a251a941903195a8a28591a451a46598829554a192a1a28551a4829554a192a1a251a94164a995a891a4a94191a451a454a1a94191a851a850a8a985 1 8 (160817496562848) box17503_7_gram1277 box17503_7_gram1278
private theorem box17503_7_gram1276_checked : box17503_7_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1274_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1276_run box17503_7_gram1276_left_eq box17503_7_gram1276_right_eq box17503_7_gram1277_checked box17503_7_gram1278_checked

def box17503_7_gram1274 : Tree 11 := .split 24 0x95a8a94191a451a495a3504354a193814381a371a94153a891a851a891a451a4718387a184a140a1a381a081a941a031 8 10 (-83614375205029) box17503_7_gram1275 box17503_7_gram1276
private theorem box17503_7_gram1274_checked : box17503_7_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1266_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1274_run box17503_7_gram1274_left_eq box17503_7_gram1274_right_eq box17503_7_gram1275_checked box17503_7_gram1276_checked

def box17503_7_gram1266 : Tree 11 := .split 1 0x8031 1 10 (159642561373885) box17503_7_gram1267 box17503_7_gram1274
private theorem box17503_7_gram1266_checked : box17503_7_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1265_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1266_run box17503_7_gram1266_left_eq box17503_7_gram1266_right_eq box17503_7_gram1267_checked box17503_7_gram1274_checked

private def box17503_7_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1265_right.bind (run row17503Orientation.signs 8 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a495a39381a941a31053a891a8a381a081))).map Grid.toRows)
private def box17503_7_gram1279_run0 : Option (Grid 11) := box17503_7_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1279_run0_eq : (box17503_7_gram1265_right.bind (run row17503Orientation.signs 8 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a495a39381a941a31053a891a8a381a081)) = box17503_7_gram1279_run0 := by decide +kernel

private def box17503_7_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1279_run0.bind (run row17503Orientation.signs 8 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a4))).map Grid.toRows)
private def box17503_7_gram1279_run8 : Option (Grid 11) := box17503_7_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1279_run8_eq : (box17503_7_gram1279_run0.bind (run row17503Orientation.signs 8 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a4)) = box17503_7_gram1279_run8 := by decide +kernel

private def box17503_7_gram1279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1279_run8.bind (run row17503Orientation.signs 8 0x321021506194503164a995a891a451a454a1))).map Grid.toRows)
private def box17503_7_gram1279_run16 : Option (Grid 11) := box17503_7_gram1279_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1279_run16_eq : (box17503_7_gram1279_run8.bind (run row17503Orientation.signs 8 0x321021506194503164a995a891a451a454a1)) = box17503_7_gram1279_run16 := by decide +kernel

private def box17503_7_gram1279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1279_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram1279_run24 : Option (Grid 11) := box17503_7_gram1279_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1279_run24_eq : (box17503_7_gram1279_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram1279_run24 := by decide +kernel

private theorem box17503_7_gram1279_run : box17503_7_gram1265_right.bind (run row17503Orientation.signs 25 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a495a39381a941a31053a891a8a381a081) = box17503_7_gram1279_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a495a39381a941a31053a891a8a381a081 box17503_7_gram1279_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a4 box17503_7_gram1279_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321021506194503164a995a891a451a454a1 box17503_7_gram1279_run16_eq (box17503_7_gram1279_run24_eq)))

private def box17503_7_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1279_run24 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1279_left : Option (Grid 11) := box17503_7_gram1279_leftRows.map Grid.ofRows
private theorem box17503_7_gram1279_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1279_run24 0 0 1 10 (159642561373885) false = box17503_7_gram1279_left := by decide +kernel

private def box17503_7_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1279_run24 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1279_right : Option (Grid 11) := box17503_7_gram1279_rightRows.map Grid.ofRows
private theorem box17503_7_gram1279_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1279_run24 0 0 1 10 (159642561373885) true = box17503_7_gram1279_right := by decide +kernel

private def box17503_7_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1279_left.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8829591a451a492a387a154a1a251a941))).map Grid.toRows)
private def box17503_7_gram1280_run0 : Option (Grid 11) := box17503_7_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run0_eq : (box17503_7_gram1279_left.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8829591a451a492a387a154a1a251a941)) = box17503_7_gram1280_run0 := by decide +kernel

private def box17503_7_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1280_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8))).map Grid.toRows)
private def box17503_7_gram1280_run8 : Option (Grid 11) := box17503_7_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run8_eq : (box17503_7_gram1280_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8)) = box17503_7_gram1280_run8 := by decide +kernel

private def box17503_7_gram1280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1280_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a285))).map Grid.toRows)
private def box17503_7_gram1280_run16 : Option (Grid 11) := box17503_7_gram1280_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run16_eq : (box17503_7_gram1280_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a285)) = box17503_7_gram1280_run16 := by decide +kernel

private def box17503_7_gram1280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1280_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031))).map Grid.toRows)
private def box17503_7_gram1280_run24 : Option (Grid 11) := box17503_7_gram1280_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run24_eq : (box17503_7_gram1280_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031)) = box17503_7_gram1280_run24 := by decide +kernel

private def box17503_7_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1280_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295))).map Grid.toRows)
private def box17503_7_gram1280_run32 : Option (Grid 11) := box17503_7_gram1280_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run32_eq : (box17503_7_gram1280_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295)) = box17503_7_gram1280_run32 := by decide +kernel

private def box17503_7_gram1280_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1280_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451))).map Grid.toRows)
private def box17503_7_gram1280_run40 : Option (Grid 11) := box17503_7_gram1280_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run40_eq : (box17503_7_gram1280_run32.bind (run row17503Orientation.signs 8 0xa251a2412130321021a932a8429692a16451)) = box17503_7_gram1280_run40 := by decide +kernel

private def box17503_7_gram1280_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1280_run40.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_7_gram1280_run48 : Option (Grid 11) := box17503_7_gram1280_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1280_run48_eq : (box17503_7_gram1280_run40.bind (run row17503Orientation.signs 1 0xa251)) = box17503_7_gram1280_run48 := by decide +kernel

private theorem box17503_7_gram1280_run : box17503_7_gram1279_left.bind (run row17503Orientation.signs 49 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8829591a451a492a387a154a1a251a941) = box17503_7_gram1280_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8829591a451a492a387a154a1a251a941 box17503_7_gram1280_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8 box17503_7_gram1280_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a285 box17503_7_gram1280_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031 box17503_7_gram1280_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295 box17503_7_gram1280_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa251a2412130321021a932a8429692a16451 box17503_7_gram1280_run40_eq (box17503_7_gram1280_run48_eq))))))

def box17503_7_gram1280 : Tree 11 := .close 49 0xa251a2412130321021a932a8429692a16451a251652121306120321032a882a58295a2856194924360524351a25142515031213095a832a86598519842968295a28592a38671a251a941215064a995a893a8829591a451a492a387a154a1a251a941
private theorem box17503_7_gram1280_checked : box17503_7_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1279_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1280_run (by decide +kernel)

private def box17503_7_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1279_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a29392a19381a251a9412150a31091a850a891a451a4a081))).map Grid.toRows)
private def box17503_7_gram1281_run0 : Option (Grid 11) := box17503_7_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1281_run0_eq : (box17503_7_gram1279_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a29392a19381a251a9412150a31091a850a891a451a4a081)) = box17503_7_gram1281_run0 := by decide +kernel

private def box17503_7_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1281_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a29392a19381a251))).map Grid.toRows)
private def box17503_7_gram1281_run8 : Option (Grid 11) := box17503_7_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1281_run8_eq : (box17503_7_gram1281_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a5a29392a19381a251)) = box17503_7_gram1281_run8 := by decide +kernel

private theorem box17503_7_gram1281_run : box17503_7_gram1279_right.bind (run row17503Orientation.signs 16 0x321021a932a882a5a29392a19381a251a9412150a31091a850a891a451a4a081) = box17503_7_gram1281_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321021a932a882a5a29392a19381a251a9412150a31091a850a891a451a4a081 box17503_7_gram1281_run0_eq (box17503_7_gram1281_run8_eq)

def box17503_7_gram1281 : Tree 11 := .close 16 0x321021a932a882a5a29392a19381a251a9412150a31091a850a891a451a4a081
private theorem box17503_7_gram1281_checked : box17503_7_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1279_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1281_run (by decide +kernel)

def box17503_7_gram1279 : Tree 11 := .split 25 0x321021506194503164a995a891a451a454a19381a94191a451a454a153a8519851a495a39381a941a31053a891a8a381a081 1 10 (159642561373885) box17503_7_gram1280 box17503_7_gram1281
private theorem box17503_7_gram1279_checked : box17503_7_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1265_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1279_run box17503_7_gram1279_left_eq box17503_7_gram1279_right_eq box17503_7_gram1280_checked box17503_7_gram1281_checked

def box17503_7_gram1265 : Tree 11 := .split 2 0x91a891a4 1 8 (173097215861337) box17503_7_gram1266 box17503_7_gram1279
theorem box17503_7_gram1265_checked : box17503_7_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1264_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1265_run box17503_7_gram1265_left_eq box17503_7_gram1265_right_eq box17503_7_gram1266_checked box17503_7_gram1279_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
