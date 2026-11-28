module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1101_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_14_gram1135_run0 : Option (Grid 12) := box27686_14_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1135_run0_eq : (box27686_14_gram1101_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_14_gram1135_run0 := by decide +kernel

private theorem box27686_14_gram1135_run : box27686_14_gram1101_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_14_gram1135_run0 :=
  box27686_14_gram1135_run0_eq

private def box27686_14_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1135_run0 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram1135_left : Option (Grid 12) := box27686_14_gram1135_leftRows.map Grid.ofRows
private theorem box27686_14_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1135_run0 0 0 1 7 (-90676120585679) false = box27686_14_gram1135_left := by decide +kernel

private def box27686_14_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1135_run0 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram1135_right : Option (Grid 12) := box27686_14_gram1135_rightRows.map Grid.ofRows
private theorem box27686_14_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1135_run0 0 0 1 7 (-90676120585679) true = box27686_14_gram1135_right := by decide +kernel

private def box27686_14_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1135_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_14_gram1136_run0 : Option (Grid 12) := box27686_14_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1136_run0_eq : (box27686_14_gram1135_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_14_gram1136_run0 := by decide +kernel

private theorem box27686_14_gram1136_run : box27686_14_gram1135_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_14_gram1136_run0 :=
  box27686_14_gram1136_run0_eq

def box27686_14_gram1136 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_14_gram1136_checked : box27686_14_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1135_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1136_run (by decide +kernel)

private def box27686_14_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1135_right.bind (run row27686Orientation.signs 2 0x43718731))).map Grid.toRows)
private def box27686_14_gram1137_run0 : Option (Grid 12) := box27686_14_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1137_run0_eq : (box27686_14_gram1135_right.bind (run row27686Orientation.signs 2 0x43718731)) = box27686_14_gram1137_run0 := by decide +kernel

private theorem box27686_14_gram1137_run : box27686_14_gram1135_right.bind (run row27686Orientation.signs 2 0x43718731) = box27686_14_gram1137_run0 :=
  box27686_14_gram1137_run0_eq

private def box27686_14_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1137_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram1137_left : Option (Grid 12) := box27686_14_gram1137_leftRows.map Grid.ofRows
private theorem box27686_14_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1137_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1137_left := by decide +kernel

private def box27686_14_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1137_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram1137_right : Option (Grid 12) := box27686_14_gram1137_rightRows.map Grid.ofRows
private theorem box27686_14_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1137_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1137_right := by decide +kernel

private def box27686_14_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1137_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471))).map Grid.toRows)
private def box27686_14_gram1138_run0 : Option (Grid 12) := box27686_14_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1138_run0_eq : (box27686_14_gram1137_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471)) = box27686_14_gram1138_run0 := by decide +kernel

private theorem box27686_14_gram1138_run : box27686_14_gram1137_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471) = box27686_14_gram1138_run0 :=
  box27686_14_gram1138_run0_eq

private def box27686_14_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1138_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram1138_left : Option (Grid 12) := box27686_14_gram1138_leftRows.map Grid.ofRows
private theorem box27686_14_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1138_run0 0 0 3 7 (98866445962621) false = box27686_14_gram1138_left := by decide +kernel

private def box27686_14_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1138_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram1138_right : Option (Grid 12) := box27686_14_gram1138_rightRows.map Grid.ofRows
private theorem box27686_14_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1138_run0 0 0 3 7 (98866445962621) true = box27686_14_gram1138_right := by decide +kernel

private def box27686_14_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1138_left.bind (run row27686Orientation.signs 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_14_gram1139_run0 : Option (Grid 12) := box27686_14_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1139_run0_eq : (box27686_14_gram1138_left.bind (run row27686Orientation.signs 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_14_gram1139_run0 := by decide +kernel

private theorem box27686_14_gram1139_run : box27686_14_gram1138_left.bind (run row27686Orientation.signs 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_14_gram1139_run0 :=
  box27686_14_gram1139_run0_eq

private def box27686_14_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1139_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram1139_left : Option (Grid 12) := box27686_14_gram1139_leftRows.map Grid.ofRows
private theorem box27686_14_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1139_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram1139_left := by decide +kernel

private def box27686_14_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1139_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram1139_right : Option (Grid 12) := box27686_14_gram1139_rightRows.map Grid.ofRows
private theorem box27686_14_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1139_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram1139_right := by decide +kernel

private def box27686_14_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1139_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_14_gram1140_run0 : Option (Grid 12) := box27686_14_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1140_run0_eq : (box27686_14_gram1139_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_14_gram1140_run0 := by decide +kernel

private theorem box27686_14_gram1140_run : box27686_14_gram1139_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_14_gram1140_run0 :=
  box27686_14_gram1140_run0_eq

def box27686_14_gram1140 : Tree 12 := .close 2 0x71a57531
private theorem box27686_14_gram1140_checked : box27686_14_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1139_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1140_run (by decide +kernel)

private def box27686_14_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1139_right.bind (run row27686Orientation.signs 32 0x63728490984080737653637287a187a084a080737653637287a0807387a02130807387a03270807353717051403187a0849381938073914375a1a4714371703187a09840))).map Grid.toRows)
private def box27686_14_gram1141_run0 : Option (Grid 12) := box27686_14_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1141_run0_eq : (box27686_14_gram1139_right.bind (run row27686Orientation.signs 32 0x63728490984080737653637287a187a084a080737653637287a0807387a02130807387a03270807353717051403187a0849381938073914375a1a4714371703187a09840)) = box27686_14_gram1141_run0 := by decide +kernel

private def box27686_14_gram1141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1141_run0.bind (run row27686Orientation.signs 2 0x63728490))).map Grid.toRows)
private def box27686_14_gram1141_run32 : Option (Grid 12) := box27686_14_gram1141_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1141_run32_eq : (box27686_14_gram1141_run0.bind (run row27686Orientation.signs 2 0x63728490)) = box27686_14_gram1141_run32 := by decide +kernel

private theorem box27686_14_gram1141_run : box27686_14_gram1139_right.bind (run row27686Orientation.signs 34 0x63728490984080737653637287a187a084a080737653637287a0807387a02130807387a03270807353717051403187a0849381938073914375a1a4714371703187a09840) = box27686_14_gram1141_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63728490984080737653637287a187a084a080737653637287a0807387a02130807387a03270807353717051403187a0849381938073914375a1a4714371703187a09840 box27686_14_gram1141_run0_eq (box27686_14_gram1141_run32_eq)

private def box27686_14_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1141_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1141_left : Option (Grid 12) := box27686_14_gram1141_leftRows.map Grid.ofRows
private theorem box27686_14_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1141_run32 0 0 1 10 (125440880142127) false = box27686_14_gram1141_left := by decide +kernel

private def box27686_14_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1141_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1141_right : Option (Grid 12) := box27686_14_gram1141_rightRows.map Grid.ofRows
private theorem box27686_14_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1141_run32 0 0 1 10 (125440880142127) true = box27686_14_gram1141_right := by decide +kernel

private def box27686_14_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1141_left.bind (run row27686Orientation.signs 10 0xa8408430431040a880a4a084807387a1a471a051))).map Grid.toRows)
private def box27686_14_gram1142_run0 : Option (Grid 12) := box27686_14_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1142_run0_eq : (box27686_14_gram1141_left.bind (run row27686Orientation.signs 10 0xa8408430431040a880a4a084807387a1a471a051)) = box27686_14_gram1142_run0 := by decide +kernel

private theorem box27686_14_gram1142_run : box27686_14_gram1141_left.bind (run row27686Orientation.signs 10 0xa8408430431040a880a4a084807387a1a471a051) = box27686_14_gram1142_run0 :=
  box27686_14_gram1142_run0_eq

def box27686_14_gram1142 : Tree 12 := .close 10 0xa8408430431040a880a4a084807387a1a471a051
private theorem box27686_14_gram1142_checked : box27686_14_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1141_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1142_run (by decide +kernel)

private def box27686_14_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1141_right.bind (run row27686Orientation.signs 32 0x98b69675867585a495a385739571a351874185415431762187a084a0a4908490a980974090a861a58073a65376539143635254715371435198a087a0a980a940a37597835273a073807387a175a154a1a471a351a051))).map Grid.toRows)
private def box27686_14_gram1143_run0 : Option (Grid 12) := box27686_14_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1143_run0_eq : (box27686_14_gram1141_right.bind (run row27686Orientation.signs 32 0x98b69675867585a495a385739571a351874185415431762187a084a0a4908490a980974090a861a58073a65376539143635254715371435198a087a0a980a940a37597835273a073807387a175a154a1a471a351a051)) = box27686_14_gram1143_run0 := by decide +kernel

private def box27686_14_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1143_run0.bind (run row27686Orientation.signs 11 0x98b69675867585a495a385739571a351874185415431))).map Grid.toRows)
private def box27686_14_gram1143_run32 : Option (Grid 12) := box27686_14_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1143_run32_eq : (box27686_14_gram1143_run0.bind (run row27686Orientation.signs 11 0x98b69675867585a495a385739571a351874185415431)) = box27686_14_gram1143_run32 := by decide +kernel

private theorem box27686_14_gram1143_run : box27686_14_gram1141_right.bind (run row27686Orientation.signs 43 0x98b69675867585a495a385739571a351874185415431762187a084a0a4908490a980974090a861a58073a65376539143635254715371435198a087a0a980a940a37597835273a073807387a175a154a1a471a351a051) = box27686_14_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69675867585a495a385739571a351874185415431762187a084a0a4908490a980974090a861a58073a65376539143635254715371435198a087a0a980a940a37597835273a073807387a175a154a1a471a351a051 box27686_14_gram1143_run0_eq (box27686_14_gram1143_run32_eq)

def box27686_14_gram1143 : Tree 12 := .close 43 0x98b69675867585a495a385739571a351874185415431762187a084a0a4908490a980974090a861a58073a65376539143635254715371435198a087a0a980a940a37597835273a073807387a175a154a1a471a351a051
private theorem box27686_14_gram1143_checked : box27686_14_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1141_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1143_run (by decide +kernel)

def box27686_14_gram1141 : Tree 12 := .split 34 0x63728490984080737653637287a187a084a080737653637287a0807387a02130807387a03270807353717051403187a0849381938073914375a1a4714371703187a09840 1 10 (125440880142127) box27686_14_gram1142 box27686_14_gram1143
private theorem box27686_14_gram1141_checked : box27686_14_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1139_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1141_run box27686_14_gram1141_left_eq box27686_14_gram1141_right_eq box27686_14_gram1142_checked box27686_14_gram1143_checked

def box27686_14_gram1139 : Tree 12 := .split 19 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-79087867400196) box27686_14_gram1140 box27686_14_gram1141
private theorem box27686_14_gram1139_checked : box27686_14_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1139_run box27686_14_gram1139_left_eq box27686_14_gram1139_right_eq box27686_14_gram1140_checked box27686_14_gram1141_checked

private def box27686_14_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1138_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_14_gram1144_run0 : Option (Grid 12) := box27686_14_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1144_run0_eq : (box27686_14_gram1138_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_14_gram1144_run0 := by decide +kernel

private theorem box27686_14_gram1144_run : box27686_14_gram1138_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_14_gram1144_run0 :=
  box27686_14_gram1144_run0_eq

def box27686_14_gram1144 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_14_gram1144_checked : box27686_14_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1138_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1144_run (by decide +kernel)

def box27686_14_gram1138 : Tree 12 := .split 10 0xa0514031507353714351705184a775a154a1a471 3 7 (98866445962621) box27686_14_gram1139 box27686_14_gram1144
private theorem box27686_14_gram1138_checked : box27686_14_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1137_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1138_run box27686_14_gram1138_left_eq box27686_14_gram1138_right_eq box27686_14_gram1139_checked box27686_14_gram1144_checked

private def box27686_14_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1137_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5))).map Grid.toRows)
private def box27686_14_gram1145_run0 : Option (Grid 12) := box27686_14_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1145_run0_eq : (box27686_14_gram1137_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5)) = box27686_14_gram1145_run0 := by decide +kernel

private theorem box27686_14_gram1145_run : box27686_14_gram1137_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5) = box27686_14_gram1145_run0 :=
  box27686_14_gram1145_run0_eq

def box27686_14_gram1145 : Tree 12 := .close 4 0xa17575a1753171a5
private theorem box27686_14_gram1145_checked : box27686_14_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1137_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1145_run (by decide +kernel)

def box27686_14_gram1137 : Tree 12 := .split 2 0x43718731 1 10 (137029133327610) box27686_14_gram1138 box27686_14_gram1145
private theorem box27686_14_gram1137_checked : box27686_14_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1135_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1137_run box27686_14_gram1137_left_eq box27686_14_gram1137_right_eq box27686_14_gram1138_checked box27686_14_gram1145_checked

def box27686_14_gram1135 : Tree 12 := .split 2 0x32717531 1 7 (-90676120585679) box27686_14_gram1136 box27686_14_gram1137
theorem box27686_14_gram1135_checked : box27686_14_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1101_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1135_run box27686_14_gram1135_left_eq box27686_14_gram1135_right_eq box27686_14_gram1136_checked box27686_14_gram1137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
