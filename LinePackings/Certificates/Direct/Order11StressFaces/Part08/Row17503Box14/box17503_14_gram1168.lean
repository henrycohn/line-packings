module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1144_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_14_gram1168_run0 : Option (Grid 11) := box17503_14_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1168_run0_eq : (box17503_14_gram1144_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_14_gram1168_run0 := by decide +kernel

private theorem box17503_14_gram1168_run : box17503_14_gram1144_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_14_gram1168_run0 :=
  box17503_14_gram1168_run0_eq

private def box17503_14_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1168_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1168_left : Option (Grid 11) := box17503_14_gram1168_leftRows.map Grid.ofRows
private theorem box17503_14_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1168_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1168_left := by decide +kernel

private def box17503_14_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1168_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1168_right : Option (Grid 11) := box17503_14_gram1168_rightRows.map Grid.ofRows
private theorem box17503_14_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1168_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1168_right := by decide +kernel

private def box17503_14_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1168_left.bind (run row17503Orientation.signs 7 0x90a1a941903191a887a184a1a081))).map Grid.toRows)
private def box17503_14_gram1169_run0 : Option (Grid 11) := box17503_14_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1169_run0_eq : (box17503_14_gram1168_left.bind (run row17503Orientation.signs 7 0x90a1a941903191a887a184a1a081)) = box17503_14_gram1169_run0 := by decide +kernel

private theorem box17503_14_gram1169_run : box17503_14_gram1168_left.bind (run row17503Orientation.signs 7 0x90a1a941903191a887a184a1a081) = box17503_14_gram1169_run0 :=
  box17503_14_gram1169_run0_eq

private def box17503_14_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1169_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1169_left : Option (Grid 11) := box17503_14_gram1169_leftRows.map Grid.ofRows
private theorem box17503_14_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1169_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1169_left := by decide +kernel

private def box17503_14_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1169_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1169_right : Option (Grid 11) := box17503_14_gram1169_rightRows.map Grid.ofRows
private theorem box17503_14_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1169_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1169_right := by decide +kernel

private def box17503_14_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1169_left.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031))).map Grid.toRows)
private def box17503_14_gram1170_run0 : Option (Grid 11) := box17503_14_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1170_run0_eq : (box17503_14_gram1169_left.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031)) = box17503_14_gram1170_run0 := by decide +kernel

private def box17503_14_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1170_run0.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a8))).map Grid.toRows)
private def box17503_14_gram1170_run8 : Option (Grid 11) := box17503_14_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1170_run8_eq : (box17503_14_gram1170_run0.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a15198954354a1438153a8)) = box17503_14_gram1170_run8 := by decide +kernel

private def box17503_14_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1170_run8.bind (run row17503Orientation.signs 3 0x95a8954354a1))).map Grid.toRows)
private def box17503_14_gram1170_run16 : Option (Grid 11) := box17503_14_gram1170_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1170_run16_eq : (box17503_14_gram1170_run8.bind (run row17503Orientation.signs 3 0x95a8954354a1)) = box17503_14_gram1170_run16 := by decide +kernel

private theorem box17503_14_gram1170_run : box17503_14_gram1169_left.bind (run row17503Orientation.signs 19 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031) = box17503_14_gram1170_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031 box17503_14_gram1170_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x95a8954354a15198954354a15198954354a1438153a8 box17503_14_gram1170_run8_eq (box17503_14_gram1170_run16_eq))

private def box17503_14_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1170_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1170_left : Option (Grid 11) := box17503_14_gram1170_leftRows.map Grid.ofRows
private theorem box17503_14_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1170_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1170_left := by decide +kernel

private def box17503_14_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1170_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1170_right : Option (Grid 11) := box17503_14_gram1170_rightRows.map Grid.ofRows
private theorem box17503_14_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1170_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1170_right := by decide +kernel

private def box17503_14_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1170_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251a03164a951a897a184a174a1a381a941))).map Grid.toRows)
private def box17503_14_gram1171_run0 : Option (Grid 11) := box17503_14_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1171_run0_eq : (box17503_14_gram1170_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251a03164a951a897a184a174a1a381a941)) = box17503_14_gram1171_run0 := by decide +kernel

private def box17503_14_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1171_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251))).map Grid.toRows)
private def box17503_14_gram1171_run8 : Option (Grid 11) := box17503_14_gram1171_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1171_run8_eq : (box17503_14_gram1171_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251)) = box17503_14_gram1171_run8 := by decide +kernel

private def box17503_14_gram1171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1171_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a072967183))).map Grid.toRows)
private def box17503_14_gram1171_run16 : Option (Grid 11) := box17503_14_gram1171_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1171_run16_eq : (box17503_14_gram1171_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a072967183)) = box17503_14_gram1171_run16 := by decide +kernel

private def box17503_14_gram1171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1171_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a032104276))).map Grid.toRows)
private def box17503_14_gram1171_run24 : Option (Grid 11) := box17503_14_gram1171_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1171_run24_eq : (box17503_14_gram1171_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a032104276)) = box17503_14_gram1171_run24 := by decide +kernel

private def box17503_14_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1171_run24.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276))).map Grid.toRows)
private def box17503_14_gram1171_run32 : Option (Grid 11) := box17503_14_gram1171_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1171_run32_eq : (box17503_14_gram1171_run24.bind (run row17503Orientation.signs 8 0x21a77296a28521a442939243824342a1321021a992764276)) = box17503_14_gram1171_run32 := by decide +kernel

private def box17503_14_gram1171_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1171_run32.bind (run row17503Orientation.signs 4 0x21a77296a28521a4))).map Grid.toRows)
private def box17503_14_gram1171_run40 : Option (Grid 11) := box17503_14_gram1171_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1171_run40_eq : (box17503_14_gram1171_run32.bind (run row17503Orientation.signs 4 0x21a77296a28521a4)) = box17503_14_gram1171_run40 := by decide +kernel

private theorem box17503_14_gram1171_run : box17503_14_gram1170_left.bind (run row17503Orientation.signs 44 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251a03164a951a897a184a174a1a381a941) = box17503_14_gram1171_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251a03164a951a897a184a174a1a381a941 box17503_14_gram1171_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251 box17503_14_gram1171_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a072967183 box17503_14_gram1171_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a032104276 box17503_14_gram1171_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28521a442939243824342a1321021a992764276 box17503_14_gram1171_run32_eq (box17503_14_gram1171_run40_eq)))))

def box17503_14_gram1171 : Tree 11 := .close 44 0x21a77296a28521a442939243824342a1321021a992764276a285824342a1a251725121a03210427697a175a1a2517251425121a07296718392a1a25121a087a575a14381a081a251a03164a951a897a184a174a1a381a941
private theorem box17503_14_gram1171_checked : box17503_14_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1170_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1171_run (by decide +kernel)

private def box17503_14_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1170_right.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8519891a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1172_run0 : Option (Grid 11) := box17503_14_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1172_run0_eq : (box17503_14_gram1170_right.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8519891a4718387a184a140a1a381a081)) = box17503_14_gram1172_run0 := by decide +kernel

private def box17503_14_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1172_run0.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8))).map Grid.toRows)
private def box17503_14_gram1172_run8 : Option (Grid 11) := box17503_14_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1172_run8_eq : (box17503_14_gram1172_run0.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8)) = box17503_14_gram1172_run8 := by decide +kernel

private def box17503_14_gram1172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1172_run8.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a1))).map Grid.toRows)
private def box17503_14_gram1172_run16 : Option (Grid 11) := box17503_14_gram1172_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1172_run16_eq : (box17503_14_gram1172_run8.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a1)) = box17503_14_gram1172_run16 := by decide +kernel

private def box17503_14_gram1172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1172_run16.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571))).map Grid.toRows)
private def box17503_14_gram1172_run24 : Option (Grid 11) := box17503_14_gram1172_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1172_run24_eq : (box17503_14_gram1172_run16.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571)) = box17503_14_gram1172_run24 := by decide +kernel

private def box17503_14_gram1172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1172_run24.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480))).map Grid.toRows)
private def box17503_14_gram1172_run32 : Option (Grid 11) := box17503_14_gram1172_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1172_run32_eq : (box17503_14_gram1172_run24.bind (run row17503Orientation.signs 8 0x907670a5a0855062605297a160a1a671657161306194a674605265716480)) = box17503_14_gram1172_run32 := by decide +kernel

private def box17503_14_gram1172_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1172_run32.bind (run row17503Orientation.signs 7 0x907670a5a0855062605297a160a1))).map Grid.toRows)
private def box17503_14_gram1172_run40 : Option (Grid 11) := box17503_14_gram1172_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1172_run40_eq : (box17503_14_gram1172_run32.bind (run row17503Orientation.signs 7 0x907670a5a0855062605297a160a1)) = box17503_14_gram1172_run40 := by decide +kernel

private theorem box17503_14_gram1172_run : box17503_14_gram1170_right.bind (run row17503Orientation.signs 47 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8519891a4718387a184a140a1a381a081) = box17503_14_gram1172_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8519891a4718387a184a140a1a381a081 box17503_14_gram1172_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8 box17503_14_gram1172_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a1 box17503_14_gram1172_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571 box17503_14_gram1172_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x907670a5a0855062605297a160a1a671657161306194a674605265716480 box17503_14_gram1172_run32_eq (box17503_14_gram1172_run40_eq)))))

def box17503_14_gram1172 : Tree 11 := .close 47 0x907670a5a0855062605297a160a1a671657161306194a674605265716480638061205043605274a154a186716571519861945043403164a995a875a154a143819081a941a03153a891a861a851a8519891a4718387a184a140a1a381a081
private theorem box17503_14_gram1172_checked : box17503_14_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1170_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1172_run (by decide +kernel)

def box17503_14_gram1170 : Tree 11 := .split 19 0x95a8954354a15198954354a15198954354a1438153a851a87483718384a1a381938143818031 1 10 (120531725100087) box17503_14_gram1171 box17503_14_gram1172
private theorem box17503_14_gram1170_checked : box17503_14_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1169_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1170_run box17503_14_gram1170_left_eq box17503_14_gram1170_right_eq box17503_14_gram1171_checked box17503_14_gram1172_checked

private def box17503_14_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1169_right.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a8718387a184a140a1a381a081908184318031))).map Grid.toRows)
private def box17503_14_gram1173_run0 : Option (Grid 11) := box17503_14_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run0_eq : (box17503_14_gram1169_right.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a8718387a184a140a1a381a081908184318031)) = box17503_14_gram1173_run0 := by decide +kernel

private def box17503_14_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1173_run0.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a87183))).map Grid.toRows)
private def box17503_14_gram1173_run8 : Option (Grid 11) := box17503_14_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run8_eq : (box17503_14_gram1173_run0.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a87183)) = box17503_14_gram1173_run8 := by decide +kernel

private def box17503_14_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1173_run8.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a85198))).map Grid.toRows)
private def box17503_14_gram1173_run16 : Option (Grid 11) := box17503_14_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run16_eq : (box17503_14_gram1173_run8.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a85198)) = box17503_14_gram1173_run16 := by decide +kernel

private def box17503_14_gram1173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1173_run16.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194))).map Grid.toRows)
private def box17503_14_gram1173_run24 : Option (Grid 11) := box17503_14_gram1173_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run24_eq : (box17503_14_gram1173_run16.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194)) = box17503_14_gram1173_run24 := by decide +kernel

private def box17503_14_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1173_run24.bind (run row17503Orientation.signs 8 0x80618641618084608630631040866194608460526571869064806120619460528671657164806194605264806120))).map Grid.toRows)
private def box17503_14_gram1173_run32 : Option (Grid 11) := box17503_14_gram1173_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run32_eq : (box17503_14_gram1173_run24.bind (run row17503Orientation.signs 8 0x80618641618084608630631040866194608460526571869064806120619460528671657164806194605264806120)) = box17503_14_gram1173_run32 := by decide +kernel

private def box17503_14_gram1173_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1173_run32.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194))).map Grid.toRows)
private def box17503_14_gram1173_run40 : Option (Grid 11) := box17503_14_gram1173_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run40_eq : (box17503_14_gram1173_run32.bind (run row17503Orientation.signs 8 0x806186416180846086306310408661946084605265718690648061206194)) = box17503_14_gram1173_run40 := by decide +kernel

private def box17503_14_gram1173_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1173_run40.bind (run row17503Orientation.signs 7 0x8061864161808460863063104086))).map Grid.toRows)
private def box17503_14_gram1173_run48 : Option (Grid 11) := box17503_14_gram1173_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1173_run48_eq : (box17503_14_gram1173_run40.bind (run row17503Orientation.signs 7 0x8061864161808460863063104086)) = box17503_14_gram1173_run48 := by decide +kernel

private theorem box17503_14_gram1173_run : box17503_14_gram1169_right.bind (run row17503Orientation.signs 55 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a8718387a184a140a1a381a081908184318031) = box17503_14_gram1173_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a8718387a184a140a1a381a081908184318031 box17503_14_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a87183 box17503_14_gram1173_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a85198 box17503_14_gram1173_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194 box17503_14_gram1173_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x80618641618084608630631040866194608460526571869064806120619460528671657164806194605264806120 box17503_14_gram1173_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x806186416180846086306310408661946084605265718690648061206194 box17503_14_gram1173_run40_eq (box17503_14_gram1173_run48_eq))))))

def box17503_14_gram1173 : Tree 11 := .close 55 0x806186416180846086306310408661946084605265718690648061206194605286716571648061946052648061205043605275a154a18671657151986194504375a154a1403164a961a995a8519895a393814381a94153a891a890a8718387a184a140a1a381a081908184318031
private theorem box17503_14_gram1173_checked : box17503_14_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1169_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1173_run (by decide +kernel)

def box17503_14_gram1169 : Tree 11 := .split 7 0x90a1a941903191a887a184a1a081 1 8 (164730420639040) box17503_14_gram1170 box17503_14_gram1173
private theorem box17503_14_gram1169_checked : box17503_14_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1168_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1169_run box17503_14_gram1169_left_eq box17503_14_gram1169_right_eq box17503_14_gram1170_checked box17503_14_gram1173_checked

private def box17503_14_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1168_right.bind (run row17503Orientation.signs 2 0x75a891a8))).map Grid.toRows)
private def box17503_14_gram1174_run0 : Option (Grid 11) := box17503_14_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1174_run0_eq : (box17503_14_gram1168_right.bind (run row17503Orientation.signs 2 0x75a891a8)) = box17503_14_gram1174_run0 := by decide +kernel

private theorem box17503_14_gram1174_run : box17503_14_gram1168_right.bind (run row17503Orientation.signs 2 0x75a891a8) = box17503_14_gram1174_run0 :=
  box17503_14_gram1174_run0_eq

private def box17503_14_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1174_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1174_left : Option (Grid 11) := box17503_14_gram1174_leftRows.map Grid.ofRows
private theorem box17503_14_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1174_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1174_left := by decide +kernel

private def box17503_14_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1174_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1174_right : Option (Grid 11) := box17503_14_gram1174_rightRows.map Grid.ofRows
private theorem box17503_14_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1174_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1174_right := by decide +kernel

private def box17503_14_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1174_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a081a25151a8a0839083a38193818031))).map Grid.toRows)
private def box17503_14_gram1175_run0 : Option (Grid 11) := box17503_14_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1175_run0_eq : (box17503_14_gram1174_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a081a25151a8a0839083a38193818031)) = box17503_14_gram1175_run0 := by decide +kernel

private def box17503_14_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1175_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1175_run8 : Option (Grid 11) := box17503_14_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1175_run8_eq : (box17503_14_gram1175_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram1175_run8 := by decide +kernel

private theorem box17503_14_gram1175_run : box17503_14_gram1174_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a081a25151a8a0839083a38193818031) = box17503_14_gram1175_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a081a25151a8a0839083a38193818031 box17503_14_gram1175_run0_eq (box17503_14_gram1175_run8_eq)

private def box17503_14_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1175_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1175_left : Option (Grid 11) := box17503_14_gram1175_leftRows.map Grid.ofRows
private theorem box17503_14_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1175_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1175_left := by decide +kernel

private def box17503_14_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1175_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1175_right : Option (Grid 11) := box17503_14_gram1175_rightRows.map Grid.ofRows
private theorem box17503_14_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1175_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1175_right := by decide +kernel

private def box17503_14_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1175_left.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a94182a053a850a89184908484a140a1a081))).map Grid.toRows)
private def box17503_14_gram1176_run0 : Option (Grid 11) := box17503_14_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1176_run0_eq : (box17503_14_gram1175_left.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a94182a053a850a89184908484a140a1a081)) = box17503_14_gram1176_run0 := by decide +kernel

private def box17503_14_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1176_run0.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a941))).map Grid.toRows)
private def box17503_14_gram1176_run8 : Option (Grid 11) := box17503_14_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1176_run8_eq : (box17503_14_gram1176_run0.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a941)) = box17503_14_gram1176_run8 := by decide +kernel

private def box17503_14_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1176_run8.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a94191809052))).map Grid.toRows)
private def box17503_14_gram1176_run16 : Option (Grid 11) := box17503_14_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1176_run16_eq : (box17503_14_gram1176_run8.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a94191809052)) = box17503_14_gram1176_run16 := by decide +kernel

private def box17503_14_gram1176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1176_run16.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a041849091804098))).map Grid.toRows)
private def box17503_14_gram1176_run24 : Option (Grid 11) := box17503_14_gram1176_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1176_run24_eq : (box17503_14_gram1176_run16.bind (run row17503Orientation.signs 8 0xa21021a9a098a984918490a2a941a041849091804098)) = box17503_14_gram1176_run24 := by decide +kernel

private def box17503_14_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1176_run24.bind (run row17503Orientation.signs 3 0xa21021a9a098))).map Grid.toRows)
private def box17503_14_gram1176_run32 : Option (Grid 11) := box17503_14_gram1176_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1176_run32_eq : (box17503_14_gram1176_run24.bind (run row17503Orientation.signs 3 0xa21021a9a098)) = box17503_14_gram1176_run32 := by decide +kernel

private theorem box17503_14_gram1176_run : box17503_14_gram1175_left.bind (run row17503Orientation.signs 35 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a94182a053a850a89184908484a140a1a081) = box17503_14_gram1176_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a94182a053a850a89184908484a140a1a081 box17503_14_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a941 box17503_14_gram1176_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a94191809052 box17503_14_gram1176_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9a098a984918490a2a941a041849091804098 box17503_14_gram1176_run24_eq (box17503_14_gram1176_run32_eq))))

def box17503_14_gram1176 : Tree 11 := .close 35 0xa21021a9a098a984918490a2a941a04184909180409890a2a9419180905292a1a9419180905292a121a0a285a943954354a14381a94182a053a850a89184908484a140a1a081
private theorem box17503_14_gram1176_checked : box17503_14_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1175_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1176_run (by decide +kernel)

private def box17503_14_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1175_right.bind (run row17503Orientation.signs 8 0x87a5718375a1a94191a851a891a487a3718387a1a381))).map Grid.toRows)
private def box17503_14_gram1177_run0 : Option (Grid 11) := box17503_14_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1177_run0_eq : (box17503_14_gram1175_right.bind (run row17503Orientation.signs 8 0x87a5718375a1a94191a851a891a487a3718387a1a381)) = box17503_14_gram1177_run0 := by decide +kernel

private def box17503_14_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1177_run0.bind (run row17503Orientation.signs 3 0x87a5718375a1))).map Grid.toRows)
private def box17503_14_gram1177_run8 : Option (Grid 11) := box17503_14_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1177_run8_eq : (box17503_14_gram1177_run0.bind (run row17503Orientation.signs 3 0x87a5718375a1)) = box17503_14_gram1177_run8 := by decide +kernel

private theorem box17503_14_gram1177_run : box17503_14_gram1175_right.bind (run row17503Orientation.signs 11 0x87a5718375a1a94191a851a891a487a3718387a1a381) = box17503_14_gram1177_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a5718375a1a94191a851a891a487a3718387a1a381 box17503_14_gram1177_run0_eq (box17503_14_gram1177_run8_eq)

private def box17503_14_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1177_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1177_left : Option (Grid 11) := box17503_14_gram1177_leftRows.map Grid.ofRows
private theorem box17503_14_gram1177_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1177_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1177_left := by decide +kernel

private def box17503_14_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1177_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1177_right : Option (Grid 11) := box17503_14_gram1177_rightRows.map Grid.ofRows
private theorem box17503_14_gram1177_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1177_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1177_right := by decide +kernel

private def box17503_14_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1177_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8a285718387a175a1a381a081))).map Grid.toRows)
private def box17503_14_gram1178_run0 : Option (Grid 11) := box17503_14_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1178_run0_eq : (box17503_14_gram1177_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8a285718387a175a1a381a081)) = box17503_14_gram1178_run0 := by decide +kernel

private def box17503_14_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1178_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_14_gram1178_run8 : Option (Grid 11) := box17503_14_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1178_run8_eq : (box17503_14_gram1178_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a0)) = box17503_14_gram1178_run8 := by decide +kernel

private def box17503_14_gram1178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1178_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_14_gram1178_run16 : Option (Grid 11) := box17503_14_gram1178_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1178_run16_eq : (box17503_14_gram1178_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_14_gram1178_run16 := by decide +kernel

private theorem box17503_14_gram1178_run : box17503_14_gram1177_left.bind (run row17503Orientation.signs 18 0x321032a921a9927697a19381a2517251a94121a091a851a8a285718387a175a1a381a081) = box17503_14_gram1178_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a19381a2517251a94121a091a851a8a285718387a175a1a381a081 box17503_14_gram1178_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a19381a2517251a94121a0 box17503_14_gram1178_run8_eq (box17503_14_gram1178_run16_eq))

def box17503_14_gram1178 : Tree 11 := .close 18 0x321032a921a9927697a19381a2517251a94121a091a851a8a285718387a175a1a381a081
private theorem box17503_14_gram1178_checked : box17503_14_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1177_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1178_run (by decide +kernel)

private def box17503_14_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1177_right.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a2859184718387a175a184a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1179_run0 : Option (Grid 11) := box17503_14_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1179_run0_eq : (box17503_14_gram1177_right.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a2859184718387a175a184a1a381a08182a0)) = box17503_14_gram1179_run0 := by decide +kernel

private def box17503_14_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1179_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a285))).map Grid.toRows)
private def box17503_14_gram1179_run8 : Option (Grid 11) := box17503_14_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1179_run8_eq : (box17503_14_gram1179_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a285)) = box17503_14_gram1179_run8 := by decide +kernel

private def box17503_14_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1179_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a187a192a1))).map Grid.toRows)
private def box17503_14_gram1179_run16 : Option (Grid 11) := box17503_14_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1179_run16_eq : (box17503_14_gram1179_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a2857183a94397a187a192a1)) = box17503_14_gram1179_run16 := by decide +kernel

private def box17503_14_gram1179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1179_run16.bind (run row17503Orientation.signs 4 0x321032a921a921a7))).map Grid.toRows)
private def box17503_14_gram1179_run24 : Option (Grid 11) := box17503_14_gram1179_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1179_run24_eq : (box17503_14_gram1179_run16.bind (run row17503Orientation.signs 4 0x321032a921a921a7)) = box17503_14_gram1179_run24 := by decide +kernel

private theorem box17503_14_gram1179_run : box17503_14_gram1177_right.bind (run row17503Orientation.signs 28 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a2859184718387a175a184a1a381a08182a0) = box17503_14_gram1179_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a2859184718387a175a184a1a381a08182a0 box17503_14_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a285 box17503_14_gram1179_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a921a772969276a2857183a94397a187a192a1 box17503_14_gram1179_run16_eq (box17503_14_gram1179_run24_eq)))

def box17503_14_gram1179 : Tree 11 := .close 28 0x321032a921a921a772969276a2857183a94397a187a192a193814381a251725182a021a051a8a2859184718387a175a184a1a381a08182a0
private theorem box17503_14_gram1179_checked : box17503_14_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1177_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1179_run (by decide +kernel)

def box17503_14_gram1177 : Tree 11 := .split 11 0x87a5718375a1a94191a851a891a487a3718387a1a381 8 10 (-108203419743135) box17503_14_gram1178 box17503_14_gram1179
private theorem box17503_14_gram1177_checked : box17503_14_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1175_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1177_run box17503_14_gram1177_left_eq box17503_14_gram1177_right_eq box17503_14_gram1178_checked box17503_14_gram1179_checked

def box17503_14_gram1175 : Tree 11 := .split 12 0xa28582a0a28582a0a081a25151a8a0839083a38193818031 1 10 (120531725100087) box17503_14_gram1176 box17503_14_gram1177
private theorem box17503_14_gram1175_checked : box17503_14_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1174_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1175_run box17503_14_gram1175_left_eq box17503_14_gram1175_right_eq box17503_14_gram1176_checked box17503_14_gram1177_checked

private def box17503_14_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1174_right.bind (run row17503Orientation.signs 8 0x7451954375a154a143819081903153a891a851a8718387a184a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1180_run0 : Option (Grid 11) := box17503_14_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1180_run0_eq : (box17503_14_gram1174_right.bind (run row17503Orientation.signs 8 0x7451954375a154a143819081903153a891a851a8718387a184a1a38193818031)) = box17503_14_gram1180_run0 := by decide +kernel

private def box17503_14_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1180_run0.bind (run row17503Orientation.signs 8 0x7451954375a154a143819081903153a8))).map Grid.toRows)
private def box17503_14_gram1180_run8 : Option (Grid 11) := box17503_14_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1180_run8_eq : (box17503_14_gram1180_run0.bind (run row17503Orientation.signs 8 0x7451954375a154a143819081903153a8)) = box17503_14_gram1180_run8 := by decide +kernel

private theorem box17503_14_gram1180_run : box17503_14_gram1174_right.bind (run row17503Orientation.signs 16 0x7451954375a154a143819081903153a891a851a8718387a184a1a38193818031) = box17503_14_gram1180_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x7451954375a154a143819081903153a891a851a8718387a184a1a38193818031 box17503_14_gram1180_run0_eq (box17503_14_gram1180_run8_eq)

private def box17503_14_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1180_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1180_left : Option (Grid 11) := box17503_14_gram1180_leftRows.map Grid.ofRows
private theorem box17503_14_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1180_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1180_left := by decide +kernel

private def box17503_14_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1180_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1180_right : Option (Grid 11) := box17503_14_gram1180_rightRows.map Grid.ofRows
private theorem box17503_14_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1180_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1180_right := by decide +kernel

private def box17503_14_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1180_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a251a03151a8a381))).map Grid.toRows)
private def box17503_14_gram1181_run0 : Option (Grid 11) := box17503_14_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1181_run0_eq : (box17503_14_gram1180_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a251a03151a8a381)) = box17503_14_gram1181_run0 := by decide +kernel

private def box17503_14_gram1181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1181_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1181_run8 : Option (Grid 11) := box17503_14_gram1181_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1181_run8_eq : (box17503_14_gram1181_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1181_run8 := by decide +kernel

private theorem box17503_14_gram1181_run : box17503_14_gram1180_left.bind (run row17503Orientation.signs 9 0xa25121a0a25121a0a081a251a03151a8a381) = box17503_14_gram1181_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a081a251a03151a8a381 box17503_14_gram1181_run0_eq (box17503_14_gram1181_run8_eq)

private def box17503_14_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1181_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1181_left : Option (Grid 11) := box17503_14_gram1181_leftRows.map Grid.ofRows
private theorem box17503_14_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1181_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1181_left := by decide +kernel

private def box17503_14_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1181_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1181_right : Option (Grid 11) := box17503_14_gram1181_rightRows.map Grid.ofRows
private theorem box17503_14_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1181_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1181_right := by decide +kernel

private def box17503_14_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1181_left.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a851a850a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1182_run0 : Option (Grid 11) := box17503_14_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run0_eq : (box17503_14_gram1181_left.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a851a850a8718387a184a140a1a381a081)) = box17503_14_gram1182_run0 := by decide +kernel

private def box17503_14_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1182_run0.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a8))).map Grid.toRows)
private def box17503_14_gram1182_run8 : Option (Grid 11) := box17503_14_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run8_eq : (box17503_14_gram1182_run0.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a8)) = box17503_14_gram1182_run8 := by decide +kernel

private def box17503_14_gram1182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1182_run8.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a1))).map Grid.toRows)
private def box17503_14_gram1182_run16 : Option (Grid 11) := box17503_14_gram1182_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run16_eq : (box17503_14_gram1182_run8.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a1)) = box17503_14_gram1182_run16 := by decide +kernel

private def box17503_14_gram1182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1182_run16.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a2517251425132515021))).map Grid.toRows)
private def box17503_14_gram1182_run24 : Option (Grid 11) := box17503_14_gram1182_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run24_eq : (box17503_14_gram1182_run16.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a2517251425132515021)) = box17503_14_gram1182_run24 := by decide +kernel

private def box17503_14_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1182_run24.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052))).map Grid.toRows)
private def box17503_14_gram1182_run32 : Option (Grid 11) := box17503_14_gram1182_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run32_eq : (box17503_14_gram1182_run24.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052)) = box17503_14_gram1182_run32 := by decide +kernel

private def box17503_14_gram1182_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1182_run32.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a9))).map Grid.toRows)
private def box17503_14_gram1182_run40 : Option (Grid 11) := box17503_14_gram1182_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run40_eq : (box17503_14_gram1182_run32.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a9)) = box17503_14_gram1182_run40 := by decide +kernel

private def box17503_14_gram1182_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1182_run40.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a16571))).map Grid.toRows)
private def box17503_14_gram1182_run48 : Option (Grid 11) := box17503_14_gram1182_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1182_run48_eq : (box17503_14_gram1182_run40.bind (run row17503Orientation.signs 8 0x8064869264926092605292a142a16571)) = box17503_14_gram1182_run48 := by decide +kernel

private theorem box17503_14_gram1182_run : box17503_14_gram1181_left.bind (run row17503Orientation.signs 56 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a851a850a8718387a184a140a1a381a081) = box17503_14_gram1182_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a851a850a8718387a184a140a1a381a081 box17503_14_gram1182_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a8 box17503_14_gram1182_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a1 box17503_14_gram1182_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a2517251425132515021 box17503_14_gram1182_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052 box17503_14_gram1182_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x8064869264926092605292a142a165716451a251a241652121306120321082a9 box17503_14_gram1182_run40_eq (box17503_14_gram1182_run48_eq))))))

def box17503_14_gram1182 : Tree 11 := .close 56 0x8064869264926092605292a142a165716451a251a241652121306120321082a99276427682a582956194504365929052605292a14351a25172514251325150212130321064a995a8729697a175a174a154a192a1a2513251a94121a053a891a851a850a8718387a184a140a1a381a081
private theorem box17503_14_gram1182_checked : box17503_14_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1181_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1182_run (by decide +kernel)

private def box17503_14_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1181_right.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a053a891a851a887a3a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1183_run0 : Option (Grid 11) := box17503_14_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1183_run0_eq : (box17503_14_gram1181_right.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a053a891a851a887a3a381a081a25121a0)) = box17503_14_gram1183_run0 := by decide +kernel

private def box17503_14_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1183_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a0))).map Grid.toRows)
private def box17503_14_gram1183_run8 : Option (Grid 11) := box17503_14_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1183_run8_eq : (box17503_14_gram1183_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a0)) = box17503_14_gram1183_run8 := by decide +kernel

private def box17503_14_gram1183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1183_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130))).map Grid.toRows)
private def box17503_14_gram1183_run16 : Option (Grid 11) := box17503_14_gram1183_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1183_run16_eq : (box17503_14_gram1183_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130)) = box17503_14_gram1183_run16 := by decide +kernel

private def box17503_14_gram1183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1183_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a9))).map Grid.toRows)
private def box17503_14_gram1183_run24 : Option (Grid 11) := box17503_14_gram1183_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1183_run24_eq : (box17503_14_gram1183_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a2919381a271a251325153212130321021a9)) = box17503_14_gram1183_run24 := by decide +kernel

private def box17503_14_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1183_run24.bind (run row17503Orientation.signs 4 0x9352953292a1a291))).map Grid.toRows)
private def box17503_14_gram1183_run32 : Option (Grid 11) := box17503_14_gram1183_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1183_run32_eq : (box17503_14_gram1183_run24.bind (run row17503Orientation.signs 4 0x9352953292a1a291)) = box17503_14_gram1183_run32 := by decide +kernel

private theorem box17503_14_gram1183_run : box17503_14_gram1181_right.bind (run row17503Orientation.signs 36 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a053a891a851a887a3a381a081a25121a0) = box17503_14_gram1183_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a053a891a851a887a3a381a081a25121a0 box17503_14_gram1183_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a0 box17503_14_gram1183_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130 box17503_14_gram1183_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9352953292a1a2919381a271a251325153212130321021a9 box17503_14_gram1183_run24_eq (box17503_14_gram1183_run32_eq))))

def box17503_14_gram1183 : Tree 11 := .close 36 0x9352953292a1a2919381a271a251325153212130321021a97296927697a192a1a251725132512130321095a8718387a175a13251a94121a053a891a851a887a3a381a081a25121a0
private theorem box17503_14_gram1183_checked : box17503_14_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1181_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1183_run (by decide +kernel)

def box17503_14_gram1181 : Tree 11 := .split 9 0xa25121a0a25121a0a081a251a03151a8a381 8 10 (-108203419743135) box17503_14_gram1182 box17503_14_gram1183
private theorem box17503_14_gram1181_checked : box17503_14_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1180_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1181_run box17503_14_gram1181_left_eq box17503_14_gram1181_right_eq box17503_14_gram1182_checked box17503_14_gram1183_checked

private def box17503_14_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1180_right.bind (run row17503Orientation.signs 8 0x54a1403164a95198a94195a891a891a4718387a1a941))).map Grid.toRows)
private def box17503_14_gram1184_run0 : Option (Grid 11) := box17503_14_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1184_run0_eq : (box17503_14_gram1180_right.bind (run row17503Orientation.signs 8 0x54a1403164a95198a94195a891a891a4718387a1a941)) = box17503_14_gram1184_run0 := by decide +kernel

private def box17503_14_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1184_run0.bind (run row17503Orientation.signs 3 0x54a1403164a9))).map Grid.toRows)
private def box17503_14_gram1184_run8 : Option (Grid 11) := box17503_14_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1184_run8_eq : (box17503_14_gram1184_run0.bind (run row17503Orientation.signs 3 0x54a1403164a9)) = box17503_14_gram1184_run8 := by decide +kernel

private theorem box17503_14_gram1184_run : box17503_14_gram1180_right.bind (run row17503Orientation.signs 11 0x54a1403164a95198a94195a891a891a4718387a1a941) = box17503_14_gram1184_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x54a1403164a95198a94195a891a891a4718387a1a941 box17503_14_gram1184_run0_eq (box17503_14_gram1184_run8_eq)

private def box17503_14_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1184_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1184_left : Option (Grid 11) := box17503_14_gram1184_leftRows.map Grid.ofRows
private theorem box17503_14_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1184_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1184_left := by decide +kernel

private def box17503_14_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1184_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1184_right : Option (Grid 11) := box17503_14_gram1184_rightRows.map Grid.ofRows
private theorem box17503_14_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1184_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1184_right := by decide +kernel

private def box17503_14_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1184_left.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a886a7718387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1185_run0 : Option (Grid 11) := box17503_14_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1185_run0_eq : (box17503_14_gram1184_left.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a886a7718387a184a170a140a1a381a081)) = box17503_14_gram1185_run0 := by decide +kernel

private def box17503_14_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1185_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a8))).map Grid.toRows)
private def box17503_14_gram1185_run8 : Option (Grid 11) := box17503_14_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1185_run8_eq : (box17503_14_gram1185_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a8)) = box17503_14_gram1185_run8 := by decide +kernel

private def box17503_14_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1185_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a1))).map Grid.toRows)
private def box17503_14_gram1185_run16 : Option (Grid 11) := box17503_14_gram1185_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1185_run16_eq : (box17503_14_gram1185_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a1)) = box17503_14_gram1185_run16 := by decide +kernel

private def box17503_14_gram1185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1185_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a16571))).map Grid.toRows)
private def box17503_14_gram1185_run24 : Option (Grid 11) := box17503_14_gram1185_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1185_run24_eq : (box17503_14_gram1185_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164802150612061945043605275a16571)) = box17503_14_gram1185_run24 := by decide +kernel

private def box17503_14_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1185_run24.bind (run row17503Orientation.signs 8 0x6052608165718690612050989076619460526571))).map Grid.toRows)
private def box17503_14_gram1185_run32 : Option (Grid 11) := box17503_14_gram1185_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1185_run32_eq : (box17503_14_gram1185_run24.bind (run row17503Orientation.signs 8 0x6052608165718690612050989076619460526571)) = box17503_14_gram1185_run32 := by decide +kernel

private def box17503_14_gram1185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1185_run32.bind (run row17503Orientation.signs 2 0x60526081))).map Grid.toRows)
private def box17503_14_gram1185_run40 : Option (Grid 11) := box17503_14_gram1185_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1185_run40_eq : (box17503_14_gram1185_run32.bind (run row17503Orientation.signs 2 0x60526081)) = box17503_14_gram1185_run40 := by decide +kernel

private theorem box17503_14_gram1185_run : box17503_14_gram1184_left.bind (run row17503Orientation.signs 42 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a886a7718387a184a170a140a1a381a081) = box17503_14_gram1185_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a886a7718387a184a170a140a1a381a081 box17503_14_gram1185_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a8 box17503_14_gram1185_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a1 box17503_14_gram1185_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x605260816571869061205098907661946052657164802150612061945043605275a16571 box17503_14_gram1185_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x6052608165718690612050989076619460526571 box17503_14_gram1185_run32_eq (box17503_14_gram1185_run40_eq)))))

def box17503_14_gram1185 : Tree 11 := .close 42 0x605260816571869061205098907661946052657164802150612061945043605275a165714351403164a951986194504397a175a154a14351a94195a853a891a861a851a886a7718387a184a170a140a1a381a081
private theorem box17503_14_gram1185_checked : box17503_14_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1185_run (by decide +kernel)

private def box17503_14_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1184_right.bind (run row17503Orientation.signs 8 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251a03153a891a861a851a886a784a1a381))).map Grid.toRows)
private def box17503_14_gram1186_run0 : Option (Grid 11) := box17503_14_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1186_run0_eq : (box17503_14_gram1184_right.bind (run row17503Orientation.signs 8 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251a03153a891a861a851a886a784a1a381)) = box17503_14_gram1186_run0 := by decide +kernel

private def box17503_14_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1186_run0.bind (run row17503Orientation.signs 8 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251))).map Grid.toRows)
private def box17503_14_gram1186_run8 : Option (Grid 11) := box17503_14_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1186_run8_eq : (box17503_14_gram1186_run0.bind (run row17503Orientation.signs 8 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251)) = box17503_14_gram1186_run8 := by decide +kernel

private def box17503_14_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1186_run8.bind (run row17503Orientation.signs 8 0xa210217661946152a2517251648021303210718360526571325121a087a5))).map Grid.toRows)
private def box17503_14_gram1186_run16 : Option (Grid 11) := box17503_14_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1186_run16_eq : (box17503_14_gram1186_run8.bind (run row17503Orientation.signs 8 0xa210217661946152a2517251648021303210718360526571325121a087a5)) = box17503_14_gram1186_run16 := by decide +kernel

private def box17503_14_gram1186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1186_run16.bind (run row17503Orientation.signs 7 0xa210217661946152a25172516480))).map Grid.toRows)
private def box17503_14_gram1186_run24 : Option (Grid 11) := box17503_14_gram1186_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1186_run24_eq : (box17503_14_gram1186_run16.bind (run row17503Orientation.signs 7 0xa210217661946152a25172516480)) = box17503_14_gram1186_run24 := by decide +kernel

private theorem box17503_14_gram1186_run : box17503_14_gram1184_right.bind (run row17503Orientation.signs 31 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251a03153a891a861a851a886a784a1a381) = box17503_14_gram1186_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251a03153a891a861a851a886a784a1a381 box17503_14_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251 box17503_14_gram1186_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa210217661946152a2517251648021303210718360526571325121a087a5 box17503_14_gram1186_run16_eq (box17503_14_gram1186_run24_eq)))

def box17503_14_gram1186 : Tree 11 := .close 31 0xa210217661946152a2517251648021303210718360526571325121a087a56194504375a154a140a14381a081a251a03153a891a861a851a886a784a1a381
private theorem box17503_14_gram1186_checked : box17503_14_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1186_run (by decide +kernel)

def box17503_14_gram1184 : Tree 11 := .split 11 0x54a1403164a95198a94195a891a891a4718387a1a941 8 10 (-108203419743135) box17503_14_gram1185 box17503_14_gram1186
private theorem box17503_14_gram1184_checked : box17503_14_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1180_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1184_run box17503_14_gram1184_left_eq box17503_14_gram1184_right_eq box17503_14_gram1185_checked box17503_14_gram1186_checked

def box17503_14_gram1180 : Tree 11 := .split 16 0x7451954375a154a143819081903153a891a851a8718387a184a1a38193818031 1 10 (120531725100087) box17503_14_gram1181 box17503_14_gram1184
private theorem box17503_14_gram1180_checked : box17503_14_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1174_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1180_run box17503_14_gram1180_left_eq box17503_14_gram1180_right_eq box17503_14_gram1181_checked box17503_14_gram1184_checked

def box17503_14_gram1174 : Tree 11 := .split 2 0x75a891a8 1 8 (164730420639040) box17503_14_gram1175 box17503_14_gram1180
private theorem box17503_14_gram1174_checked : box17503_14_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1168_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1174_run box17503_14_gram1174_left_eq box17503_14_gram1174_right_eq box17503_14_gram1175_checked box17503_14_gram1180_checked

def box17503_14_gram1168 : Tree 11 := .split 2 0x91a451a4 8 10 (-114367572421611) box17503_14_gram1169 box17503_14_gram1174
theorem box17503_14_gram1168_checked : box17503_14_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1144_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1168_run box17503_14_gram1168_left_eq box17503_14_gram1168_right_eq box17503_14_gram1169_checked box17503_14_gram1174_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
