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
private def box17503_5_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1147_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram1165_run0 : Option (Grid 11) := box17503_5_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1165_run0_eq : (box17503_5_gram1147_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram1165_run0 := by decide +kernel

private theorem box17503_5_gram1165_run : box17503_5_gram1147_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram1165_run0 :=
  box17503_5_gram1165_run0_eq

private def box17503_5_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1165_run0 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram1165_left : Option (Grid 11) := box17503_5_gram1165_leftRows.map Grid.ofRows
private theorem box17503_5_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1165_run0 0 0 8 10 (-18046266511060) false = box17503_5_gram1165_left := by decide +kernel

private def box17503_5_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1165_run0 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram1165_right : Option (Grid 11) := box17503_5_gram1165_rightRows.map Grid.ofRows
private theorem box17503_5_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1165_run0 0 0 8 10 (-18046266511060) true = box17503_5_gram1165_right := by decide +kernel

private theorem box17503_5_gram1166_run : box17503_5_gram1165_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1165_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1165_left

private def box17503_5_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1165_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1166_left : Option (Grid 11) := box17503_5_gram1166_leftRows.map Grid.ofRows
private theorem box17503_5_gram1166_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1165_left 0 0 1 8 (122614586246532) false = box17503_5_gram1166_left := by decide +kernel

private def box17503_5_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1165_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1166_right : Option (Grid 11) := box17503_5_gram1166_rightRows.map Grid.ofRows
private theorem box17503_5_gram1166_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1165_left 0 0 1 8 (122614586246532) true = box17503_5_gram1166_right := by decide +kernel

private def box17503_5_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1166_left.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081904184a082a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_5_gram1167_run0 : Option (Grid 11) := box17503_5_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1167_run0_eq : (box17503_5_gram1166_left.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081904184a082a0918484a140a1a0818031)) = box17503_5_gram1167_run0 := by decide +kernel

private def box17503_5_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1167_run0.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081))).map Grid.toRows)
private def box17503_5_gram1167_run8 : Option (Grid 11) := box17503_5_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1167_run8_eq : (box17503_5_gram1167_run0.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081)) = box17503_5_gram1167_run8 := by decide +kernel

private def box17503_5_gram1167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1167_run8.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381))).map Grid.toRows)
private def box17503_5_gram1167_run16 : Option (Grid 11) := box17503_5_gram1167_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1167_run16_eq : (box17503_5_gram1167_run8.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381)) = box17503_5_gram1167_run16 := by decide +kernel

private def box17503_5_gram1167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1167_run16.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a2908192314031))).map Grid.toRows)
private def box17503_5_gram1167_run24 : Option (Grid 11) := box17503_5_gram1167_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1167_run24_eq : (box17503_5_gram1167_run16.bind (run row17503Orientation.signs 8 0x40988094905292439582923195803240431050a8429850a2908192314031)) = box17503_5_gram1167_run24 := by decide +kernel

private def box17503_5_gram1167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1167_run24.bind (run row17503Orientation.signs 7 0x4098809490529243958292319580))).map Grid.toRows)
private def box17503_5_gram1167_run32 : Option (Grid 11) := box17503_5_gram1167_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1167_run32_eq : (box17503_5_gram1167_run24.bind (run row17503Orientation.signs 7 0x4098809490529243958292319580)) = box17503_5_gram1167_run32 := by decide +kernel

private theorem box17503_5_gram1167_run : box17503_5_gram1166_left.bind (run row17503Orientation.signs 39 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081904184a082a0918484a140a1a0818031) = box17503_5_gram1167_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081904184a082a0918484a140a1a0818031 box17503_5_gram1167_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081 box17503_5_gram1167_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381 box17503_5_gram1167_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905292439582923195803240431050a8429850a2908192314031 box17503_5_gram1167_run24_eq (box17503_5_gram1167_run32_eq))))

def box17503_5_gram1167 : Tree 11 := .close 39 0x40988094905292439582923195803240431050a8429850a290819231403142a021a032804310a28582a0a2859381403182a04310a2859184908443814081904184a082a0918484a140a1a0818031
private theorem box17503_5_gram1167_checked : box17503_5_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1166_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1167_run (by decide +kernel)

private def box17503_5_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1166_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031))).map Grid.toRows)
private def box17503_5_gram1168_run0 : Option (Grid 11) := box17503_5_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1168_run0_eq : (box17503_5_gram1166_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031)) = box17503_5_gram1168_run0 := by decide +kernel

private theorem box17503_5_gram1168_run : box17503_5_gram1166_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031) = box17503_5_gram1168_run0 :=
  box17503_5_gram1168_run0_eq

private def box17503_5_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1168_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1168_left : Option (Grid 11) := box17503_5_gram1168_leftRows.map Grid.ofRows
private theorem box17503_5_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1168_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1168_left := by decide +kernel

private def box17503_5_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1168_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1168_right : Option (Grid 11) := box17503_5_gram1168_rightRows.map Grid.ofRows
private theorem box17503_5_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1168_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1168_right := by decide +kernel

private def box17503_5_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1168_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28550a1904182a051a851a4918484a154a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram1169_run0 : Option (Grid 11) := box17503_5_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1169_run0_eq : (box17503_5_gram1168_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28550a1904182a051a851a4918484a154a140a1a381a081)) = box17503_5_gram1169_run0 := by decide +kernel

private def box17503_5_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1169_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28550a1904182a0))).map Grid.toRows)
private def box17503_5_gram1169_run8 : Option (Grid 11) := box17503_5_gram1169_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1169_run8_eq : (box17503_5_gram1169_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28550a1904182a0)) = box17503_5_gram1169_run8 := by decide +kernel

private def box17503_5_gram1169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1169_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_5_gram1169_run16 : Option (Grid 11) := box17503_5_gram1169_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1169_run16_eq : (box17503_5_gram1169_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_5_gram1169_run16 := by decide +kernel

private theorem box17503_5_gram1169_run : box17503_5_gram1168_left.bind (run row17503Orientation.signs 17 0x82a0a28582a0a28582a0a28550a1904182a051a851a4918484a154a140a1a381a081) = box17503_5_gram1169_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a0a28582a0a28582a0a28550a1904182a051a851a4918484a154a140a1a381a081 box17503_5_gram1169_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a28582a0a28550a1904182a0 box17503_5_gram1169_run8_eq (box17503_5_gram1169_run16_eq))

private def box17503_5_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1169_run16 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1169_left : Option (Grid 11) := box17503_5_gram1169_leftRows.map Grid.ofRows
private theorem box17503_5_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1169_run16 0 0 8 10 (-30814170640722) false = box17503_5_gram1169_left := by decide +kernel

private def box17503_5_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1169_run16 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1169_right : Option (Grid 11) := box17503_5_gram1169_rightRows.map Grid.ofRows
private theorem box17503_5_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1169_run16 0 0 8 10 (-30814170640722) true = box17503_5_gram1169_right := by decide +kernel

private def box17503_5_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1169_left.bind (run row17503Orientation.signs 3 0x54a153a8a285))).map Grid.toRows)
private def box17503_5_gram1170_run0 : Option (Grid 11) := box17503_5_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1170_run0_eq : (box17503_5_gram1169_left.bind (run row17503Orientation.signs 3 0x54a153a8a285)) = box17503_5_gram1170_run0 := by decide +kernel

private theorem box17503_5_gram1170_run : box17503_5_gram1169_left.bind (run row17503Orientation.signs 3 0x54a153a8a285) = box17503_5_gram1170_run0 :=
  box17503_5_gram1170_run0_eq

private def box17503_5_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1170_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1170_left : Option (Grid 11) := box17503_5_gram1170_leftRows.map Grid.ofRows
private theorem box17503_5_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1170_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1170_left := by decide +kernel

private def box17503_5_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1170_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1170_right : Option (Grid 11) := box17503_5_gram1170_rightRows.map Grid.ofRows
private theorem box17503_5_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1170_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1170_right := by decide +kernel

private def box17503_5_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1170_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a9819381438182a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1171_run0 : Option (Grid 11) := box17503_5_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1171_run0_eq : (box17503_5_gram1170_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a9819381438182a0918484a1a381a0818031)) = box17503_5_gram1171_run0 := by decide +kernel

private def box17503_5_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1171_run0.bind (run row17503Orientation.signs 7 0x82a992a8a298a28592a3a943a981))).map Grid.toRows)
private def box17503_5_gram1171_run8 : Option (Grid 11) := box17503_5_gram1171_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1171_run8_eq : (box17503_5_gram1171_run0.bind (run row17503Orientation.signs 7 0x82a992a8a298a28592a3a943a981)) = box17503_5_gram1171_run8 := by decide +kernel

private theorem box17503_5_gram1171_run : box17503_5_gram1170_left.bind (run row17503Orientation.signs 15 0x82a992a8a298a28592a3a943a9819381438182a0918484a1a381a0818031) = box17503_5_gram1171_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a992a8a298a28592a3a943a9819381438182a0918484a1a381a0818031 box17503_5_gram1171_run0_eq (box17503_5_gram1171_run8_eq)

def box17503_5_gram1171 : Tree 11 := .close 15 0x82a992a8a298a28592a3a943a9819381438182a0918484a1a381a0818031
private theorem box17503_5_gram1171_checked : box17503_5_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1170_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1171_run (by decide +kernel)

private def box17503_5_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1170_right.bind (run row17503Orientation.signs 8 0x8094905292a850a892a3a9439543a981a38193814381))).map Grid.toRows)
private def box17503_5_gram1172_run0 : Option (Grid 11) := box17503_5_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1172_run0_eq : (box17503_5_gram1170_right.bind (run row17503Orientation.signs 8 0x8094905292a850a892a3a9439543a981a38193814381)) = box17503_5_gram1172_run0 := by decide +kernel

private def box17503_5_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1172_run0.bind (run row17503Orientation.signs 3 0x8094905292a8))).map Grid.toRows)
private def box17503_5_gram1172_run8 : Option (Grid 11) := box17503_5_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1172_run8_eq : (box17503_5_gram1172_run0.bind (run row17503Orientation.signs 3 0x8094905292a8)) = box17503_5_gram1172_run8 := by decide +kernel

private theorem box17503_5_gram1172_run : box17503_5_gram1170_right.bind (run row17503Orientation.signs 11 0x8094905292a850a892a3a9439543a981a38193814381) = box17503_5_gram1172_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8094905292a850a892a3a9439543a981a38193814381 box17503_5_gram1172_run0_eq (box17503_5_gram1172_run8_eq)

def box17503_5_gram1172 : Tree 11 := .close 11 0x8094905292a850a892a3a9439543a981a38193814381
private theorem box17503_5_gram1172_checked : box17503_5_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1170_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1172_run (by decide +kernel)

def box17503_5_gram1170 : Tree 11 := .split 3 0x54a153a8a285 1 8 (134978309259830) box17503_5_gram1171 box17503_5_gram1172
private theorem box17503_5_gram1170_checked : box17503_5_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1169_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1170_run box17503_5_gram1170_left_eq box17503_5_gram1170_right_eq box17503_5_gram1171_checked box17503_5_gram1172_checked

private def box17503_5_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1169_right.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a851a850a8a285918484a140a1a081a380))).map Grid.toRows)
private def box17503_5_gram1173_run0 : Option (Grid 11) := box17503_5_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1173_run0_eq : (box17503_5_gram1169_right.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a851a850a8a285918484a140a1a081a380)) = box17503_5_gram1173_run0 := by decide +kernel

private def box17503_5_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1173_run0.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a8))).map Grid.toRows)
private def box17503_5_gram1173_run8 : Option (Grid 11) := box17503_5_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1173_run8_eq : (box17503_5_gram1173_run0.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a8)) = box17503_5_gram1173_run8 := by decide +kernel

private def box17503_5_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1173_run8.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a28592859543))).map Grid.toRows)
private def box17503_5_gram1173_run16 : Option (Grid 11) := box17503_5_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1173_run16_eq : (box17503_5_gram1173_run8.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a28592859543)) = box17503_5_gram1173_run16 := by decide +kernel

private def box17503_5_gram1173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1173_run16.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a980928595439052))).map Grid.toRows)
private def box17503_5_gram1173_run24 : Option (Grid 11) := box17503_5_gram1173_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1173_run24_eq : (box17503_5_gram1173_run16.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a980928595439052)) = box17503_5_gram1173_run24 := by decide +kernel

private def box17503_5_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1173_run24.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a98032404310))).map Grid.toRows)
private def box17503_5_gram1173_run32 : Option (Grid 11) := box17503_5_gram1173_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1173_run32_eq : (box17503_5_gram1173_run24.bind (run row17503Orientation.signs 8 0x931093a891a490a4a943905240a1a981a0419231a98032404310)) = box17503_5_gram1173_run32 := by decide +kernel

private def box17503_5_gram1173_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1173_run32.bind (run row17503Orientation.signs 5 0x931093a891a490a4a943))).map Grid.toRows)
private def box17503_5_gram1173_run40 : Option (Grid 11) := box17503_5_gram1173_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1173_run40_eq : (box17503_5_gram1173_run32.bind (run row17503Orientation.signs 5 0x931093a891a490a4a943)) = box17503_5_gram1173_run40 := by decide +kernel

private theorem box17503_5_gram1173_run : box17503_5_gram1169_right.bind (run row17503Orientation.signs 45 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a851a850a8a285918484a140a1a081a380) = box17503_5_gram1173_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a851a850a8a285918484a140a1a081a380 box17503_5_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a8 box17503_5_gram1173_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a28592859543 box17503_5_gram1173_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a980928595439052 box17503_5_gram1173_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a891a490a4a943905240a1a981a0419231a98032404310 box17503_5_gram1173_run32_eq (box17503_5_gram1173_run40_eq)))))

def box17503_5_gram1173 : Tree 11 := .close 45 0x931093a891a490a4a943905240a1a981a0419231a9803240431095a8409891a49052a98092859543905242a021a053a832a84298a2859285954354a1a9819381438182a0a310431053a851a850a8a285918484a140a1a081a380
private theorem box17503_5_gram1173_checked : box17503_5_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1169_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1173_run (by decide +kernel)

def box17503_5_gram1169 : Tree 11 := .split 17 0x82a0a28582a0a28582a0a28550a1904182a051a851a4918484a154a140a1a381a081 8 10 (-30814170640722) box17503_5_gram1170 box17503_5_gram1173
private theorem box17503_5_gram1169_checked : box17503_5_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1168_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1169_run box17503_5_gram1169_left_eq box17503_5_gram1169_right_eq box17503_5_gram1170_checked box17503_5_gram1173_checked

private def box17503_5_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1168_right.bind (run row17503Orientation.signs 4 0x51a454a182a0a041))).map Grid.toRows)
private def box17503_5_gram1174_run0 : Option (Grid 11) := box17503_5_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1174_run0_eq : (box17503_5_gram1168_right.bind (run row17503Orientation.signs 4 0x51a454a182a0a041)) = box17503_5_gram1174_run0 := by decide +kernel

private theorem box17503_5_gram1174_run : box17503_5_gram1168_right.bind (run row17503Orientation.signs 4 0x51a454a182a0a041) = box17503_5_gram1174_run0 :=
  box17503_5_gram1174_run0_eq

private def box17503_5_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1174_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1174_left : Option (Grid 11) := box17503_5_gram1174_leftRows.map Grid.ofRows
private theorem box17503_5_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1174_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram1174_left := by decide +kernel

private def box17503_5_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1174_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1174_right : Option (Grid 11) := box17503_5_gram1174_rightRows.map Grid.ofRows
private theorem box17503_5_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1174_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram1174_right := by decide +kernel

private def box17503_5_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1174_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a051a8a285))).map Grid.toRows)
private def box17503_5_gram1175_run0 : Option (Grid 11) := box17503_5_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1175_run0_eq : (box17503_5_gram1174_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a051a8a285)) = box17503_5_gram1175_run0 := by decide +kernel

private theorem box17503_5_gram1175_run : box17503_5_gram1174_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a051a8a285) = box17503_5_gram1175_run0 :=
  box17503_5_gram1175_run0_eq

private def box17503_5_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1175_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1175_left : Option (Grid 11) := box17503_5_gram1175_leftRows.map Grid.ofRows
private theorem box17503_5_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1175_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1175_left := by decide +kernel

private def box17503_5_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1175_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1175_right : Option (Grid 11) := box17503_5_gram1175_rightRows.map Grid.ofRows
private theorem box17503_5_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1175_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1175_right := by decide +kernel

private def box17503_5_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1175_left.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1176_run0 : Option (Grid 11) := box17503_5_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1176_run0_eq : (box17503_5_gram1175_left.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031)) = box17503_5_gram1176_run0 := by decide +kernel

private def box17503_5_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1176_run0.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a28592a3a943a981))).map Grid.toRows)
private def box17503_5_gram1176_run8 : Option (Grid 11) := box17503_5_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1176_run8_eq : (box17503_5_gram1176_run0.bind (run row17503Orientation.signs 8 0x832082a932a993a892a8a28592a3a943a981)) = box17503_5_gram1176_run8 := by decide +kernel

private def box17503_5_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1176_run8.bind (run row17503Orientation.signs 1 0x8320))).map Grid.toRows)
private def box17503_5_gram1176_run16 : Option (Grid 11) := box17503_5_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1176_run16_eq : (box17503_5_gram1176_run8.bind (run row17503Orientation.signs 1 0x8320)) = box17503_5_gram1176_run16 := by decide +kernel

private theorem box17503_5_gram1176_run : box17503_5_gram1175_left.bind (run row17503Orientation.signs 17 0x832082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031) = box17503_5_gram1176_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x832082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031 box17503_5_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x832082a932a993a892a8a28592a3a943a981 box17503_5_gram1176_run8_eq (box17503_5_gram1176_run16_eq))

def box17503_5_gram1176 : Tree 11 := .close 17 0x832082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031
private theorem box17503_5_gram1176_checked : box17503_5_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1175_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1176_run (by decide +kernel)

private def box17503_5_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1175_right.bind (run row17503Orientation.signs 8 0x4098905292a8a285928590a495a3a943938143814081a94182a053a891a850a8918484a150a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1177_run0 : Option (Grid 11) := box17503_5_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1177_run0_eq : (box17503_5_gram1175_right.bind (run row17503Orientation.signs 8 0x4098905292a8a285928590a495a3a943938143814081a94182a053a891a850a8918484a150a1a381a0818031)) = box17503_5_gram1177_run0 := by decide +kernel

private def box17503_5_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1177_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928590a495a3a943938143814081a94182a053a8))).map Grid.toRows)
private def box17503_5_gram1177_run8 : Option (Grid 11) := box17503_5_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1177_run8_eq : (box17503_5_gram1177_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928590a495a3a943938143814081a94182a053a8)) = box17503_5_gram1177_run8 := by decide +kernel

private def box17503_5_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1177_run8.bind (run row17503Orientation.signs 6 0x4098905292a8a285928590a4))).map Grid.toRows)
private def box17503_5_gram1177_run16 : Option (Grid 11) := box17503_5_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1177_run16_eq : (box17503_5_gram1177_run8.bind (run row17503Orientation.signs 6 0x4098905292a8a285928590a4)) = box17503_5_gram1177_run16 := by decide +kernel

private theorem box17503_5_gram1177_run : box17503_5_gram1175_right.bind (run row17503Orientation.signs 22 0x4098905292a8a285928590a495a3a943938143814081a94182a053a891a850a8918484a150a1a381a0818031) = box17503_5_gram1177_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x4098905292a8a285928590a495a3a943938143814081a94182a053a891a850a8918484a150a1a381a0818031 box17503_5_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x4098905292a8a285928590a495a3a943938143814081a94182a053a8 box17503_5_gram1177_run8_eq (box17503_5_gram1177_run16_eq))

def box17503_5_gram1177 : Tree 11 := .close 22 0x4098905292a8a285928590a495a3a943938143814081a94182a053a891a850a8918484a150a1a381a0818031
private theorem box17503_5_gram1177_checked : box17503_5_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1175_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1177_run (by decide +kernel)

def box17503_5_gram1175 : Tree 11 := .split 6 0xa28582a0a28582a051a8a285 1 8 (134978309259830) box17503_5_gram1176 box17503_5_gram1177
private theorem box17503_5_gram1175_checked : box17503_5_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1174_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1175_run box17503_5_gram1175_left_eq box17503_5_gram1175_right_eq box17503_5_gram1176_checked box17503_5_gram1177_checked

private def box17503_5_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1174_right.bind (run row17503Orientation.signs 8 0xa28582a0a28553a850a1904182a0a31051a8918484a1a081))).map Grid.toRows)
private def box17503_5_gram1178_run0 : Option (Grid 11) := box17503_5_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1178_run0_eq : (box17503_5_gram1174_right.bind (run row17503Orientation.signs 8 0xa28582a0a28553a850a1904182a0a31051a8918484a1a081)) = box17503_5_gram1178_run0 := by decide +kernel

private def box17503_5_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1178_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28553a8))).map Grid.toRows)
private def box17503_5_gram1178_run8 : Option (Grid 11) := box17503_5_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1178_run8_eq : (box17503_5_gram1178_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28553a8)) = box17503_5_gram1178_run8 := by decide +kernel

private theorem box17503_5_gram1178_run : box17503_5_gram1174_right.bind (run row17503Orientation.signs 12 0xa28582a0a28553a850a1904182a0a31051a8918484a1a081) = box17503_5_gram1178_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28553a850a1904182a0a31051a8918484a1a081 box17503_5_gram1178_run0_eq (box17503_5_gram1178_run8_eq)

private def box17503_5_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1178_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1178_left : Option (Grid 11) := box17503_5_gram1178_leftRows.map Grid.ofRows
private theorem box17503_5_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1178_run8 0 0 1 8 (134978309259830) false = box17503_5_gram1178_left := by decide +kernel

private def box17503_5_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1178_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1178_right : Option (Grid 11) := box17503_5_gram1178_rightRows.map Grid.ofRows
private theorem box17503_5_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1178_run8 0 0 1 8 (134978309259830) true = box17503_5_gram1178_right := by decide +kernel

private def box17503_5_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1178_left.bind (run row17503Orientation.signs 8 0x9052923132a09580213032a993a890a850a8a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1179_run0 : Option (Grid 11) := box17503_5_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1179_run0_eq : (box17503_5_gram1178_left.bind (run row17503Orientation.signs 8 0x9052923132a09580213032a993a890a850a8a943a981a38193814381a0818031)) = box17503_5_gram1179_run0 := by decide +kernel

private def box17503_5_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1179_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580213032a993a890a8))).map Grid.toRows)
private def box17503_5_gram1179_run8 : Option (Grid 11) := box17503_5_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1179_run8_eq : (box17503_5_gram1179_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580213032a993a890a8)) = box17503_5_gram1179_run8 := by decide +kernel

private theorem box17503_5_gram1179_run : box17503_5_gram1178_left.bind (run row17503Orientation.signs 16 0x9052923132a09580213032a993a890a850a8a943a981a38193814381a0818031) = box17503_5_gram1179_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9052923132a09580213032a993a890a850a8a943a981a38193814381a0818031 box17503_5_gram1179_run0_eq (box17503_5_gram1179_run8_eq)

def box17503_5_gram1179 : Tree 11 := .close 16 0x9052923132a09580213032a993a890a850a8a943a981a38193814381a0818031
private theorem box17503_5_gram1179_checked : box17503_5_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1178_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1179_run (by decide +kernel)

private def box17503_5_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1178_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8928595a3a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1180_run0 : Option (Grid 11) := box17503_5_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1180_run0_eq : (box17503_5_gram1178_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8928595a3a943a981a38193814381a0818031)) = box17503_5_gram1180_run0 := by decide +kernel

private def box17503_5_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1180_run0.bind (run row17503Orientation.signs 5 0x905292a890a850a89285))).map Grid.toRows)
private def box17503_5_gram1180_run8 : Option (Grid 11) := box17503_5_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1180_run8_eq : (box17503_5_gram1180_run0.bind (run row17503Orientation.signs 5 0x905292a890a850a89285)) = box17503_5_gram1180_run8 := by decide +kernel

private theorem box17503_5_gram1180_run : box17503_5_gram1178_right.bind (run row17503Orientation.signs 13 0x905292a890a850a8928595a3a943a981a38193814381a0818031) = box17503_5_gram1180_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a890a850a8928595a3a943a981a38193814381a0818031 box17503_5_gram1180_run0_eq (box17503_5_gram1180_run8_eq)

def box17503_5_gram1180 : Tree 11 := .close 13 0x905292a890a850a8928595a3a943a981a38193814381a0818031
private theorem box17503_5_gram1180_checked : box17503_5_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1178_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1180_run (by decide +kernel)

def box17503_5_gram1178 : Tree 11 := .split 12 0xa28582a0a28553a850a1904182a0a31051a8918484a1a081 1 8 (134978309259830) box17503_5_gram1179 box17503_5_gram1180
private theorem box17503_5_gram1178_checked : box17503_5_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1174_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1178_run box17503_5_gram1178_left_eq box17503_5_gram1178_right_eq box17503_5_gram1179_checked box17503_5_gram1180_checked

def box17503_5_gram1174 : Tree 11 := .split 4 0x51a454a182a0a041 8 10 (-30814170640722) box17503_5_gram1175 box17503_5_gram1178
private theorem box17503_5_gram1174_checked : box17503_5_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1168_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1174_run box17503_5_gram1174_left_eq box17503_5_gram1174_right_eq box17503_5_gram1175_checked box17503_5_gram1178_checked

def box17503_5_gram1168 : Tree 11 := .split 4 0x51a451a8a0818031 1 10 (184029020196662) box17503_5_gram1169 box17503_5_gram1174
private theorem box17503_5_gram1168_checked : box17503_5_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1166_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1168_run box17503_5_gram1168_left_eq box17503_5_gram1168_right_eq box17503_5_gram1169_checked box17503_5_gram1174_checked

def box17503_5_gram1166 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram1167 box17503_5_gram1168
private theorem box17503_5_gram1166_checked : box17503_5_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1165_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1166_run box17503_5_gram1166_left_eq box17503_5_gram1166_right_eq box17503_5_gram1167_checked box17503_5_gram1168_checked

private def box17503_5_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1165_right.bind (run row17503Orientation.signs 2 0x84a0a083))).map Grid.toRows)
private def box17503_5_gram1181_run0 : Option (Grid 11) := box17503_5_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1181_run0_eq : (box17503_5_gram1165_right.bind (run row17503Orientation.signs 2 0x84a0a083)) = box17503_5_gram1181_run0 := by decide +kernel

private theorem box17503_5_gram1181_run : box17503_5_gram1165_right.bind (run row17503Orientation.signs 2 0x84a0a083) = box17503_5_gram1181_run0 :=
  box17503_5_gram1181_run0_eq

private def box17503_5_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1181_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1181_left : Option (Grid 11) := box17503_5_gram1181_leftRows.map Grid.ofRows
private theorem box17503_5_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1181_run0 0 0 1 8 (122614586246532) false = box17503_5_gram1181_left := by decide +kernel

private def box17503_5_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1181_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1181_right : Option (Grid 11) := box17503_5_gram1181_rightRows.map Grid.ofRows
private theorem box17503_5_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1181_run0 0 0 1 8 (122614586246532) true = box17503_5_gram1181_right := by decide +kernel

private def box17503_5_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1181_left.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a4938491844381408184a051a850a8a08140818031))).map Grid.toRows)
private def box17503_5_gram1182_run0 : Option (Grid 11) := box17503_5_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1182_run0_eq : (box17503_5_gram1181_left.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a4938491844381408184a051a850a8a08140818031)) = box17503_5_gram1182_run0 := by decide +kernel

private def box17503_5_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1182_run0.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a493849184))).map Grid.toRows)
private def box17503_5_gram1182_run8 : Option (Grid 11) := box17503_5_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1182_run8_eq : (box17503_5_gram1182_run0.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a493849184)) = box17503_5_gram1182_run8 := by decide +kernel

private def box17503_5_gram1182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1182_run8.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a34190314031))).map Grid.toRows)
private def box17503_5_gram1182_run16 : Option (Grid 11) := box17503_5_gram1182_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1182_run16_eq : (box17503_5_gram1182_run8.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a34190314031)) = box17503_5_gram1182_run16 := by decide +kernel

private def box17503_5_gram1182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1182_run16.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a34184314031))).map Grid.toRows)
private def box17503_5_gram1182_run24 : Option (Grid 11) := box17503_5_gram1182_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1182_run24_eq : (box17503_5_gram1182_run16.bind (run row17503Orientation.signs 8 0x8094905292319580324090a842a550a49184a293a9434251a34184314031)) = box17503_5_gram1182_run24 := by decide +kernel

private def box17503_5_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1182_run24.bind (run row17503Orientation.signs 7 0x8094905292319580324090a842a5))).map Grid.toRows)
private def box17503_5_gram1182_run32 : Option (Grid 11) := box17503_5_gram1182_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1182_run32_eq : (box17503_5_gram1182_run24.bind (run row17503Orientation.signs 7 0x8094905292319580324090a842a5)) = box17503_5_gram1182_run32 := by decide +kernel

private theorem box17503_5_gram1182_run : box17503_5_gram1181_left.bind (run row17503Orientation.signs 39 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a4938491844381408184a051a850a8a08140818031) = box17503_5_gram1182_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a4938491844381408184a051a850a8a08140818031 box17503_5_gram1182_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a493849184 box17503_5_gram1182_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a34190314031 box17503_5_gram1182_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292319580324090a842a550a49184a293a9434251a34184314031 box17503_5_gram1182_run24_eq (box17503_5_gram1182_run32_eq))))

def box17503_5_gram1182 : Tree 11 := .close 39 0x8094905292319580324090a842a550a49184a293a9434251a3418431403154a0431093a8a9434381a341903140314310a941403184a0431051a4938491844381408184a051a850a8a08140818031
private theorem box17503_5_gram1182_checked : box17503_5_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1181_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1182_run (by decide +kernel)

private def box17503_5_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1181_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031))).map Grid.toRows)
private def box17503_5_gram1183_run0 : Option (Grid 11) := box17503_5_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1183_run0_eq : (box17503_5_gram1181_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031)) = box17503_5_gram1183_run0 := by decide +kernel

private theorem box17503_5_gram1183_run : box17503_5_gram1181_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031) = box17503_5_gram1183_run0 :=
  box17503_5_gram1183_run0_eq

private def box17503_5_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1183_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1183_left : Option (Grid 11) := box17503_5_gram1183_leftRows.map Grid.ofRows
private theorem box17503_5_gram1183_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1183_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1183_left := by decide +kernel

private def box17503_5_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1183_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1183_right : Option (Grid 11) := box17503_5_gram1183_rightRows.map Grid.ofRows
private theorem box17503_5_gram1183_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1183_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1183_right := by decide +kernel

private def box17503_5_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1183_left.bind (run row17503Orientation.signs 8 0x51a454a151a4918454a19381438184a082a0431051a851a440a1a081))).map Grid.toRows)
private def box17503_5_gram1184_run0 : Option (Grid 11) := box17503_5_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1184_run0_eq : (box17503_5_gram1183_left.bind (run row17503Orientation.signs 8 0x51a454a151a4918454a19381438184a082a0431051a851a440a1a081)) = box17503_5_gram1184_run0 := by decide +kernel

private def box17503_5_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1184_run0.bind (run row17503Orientation.signs 6 0x51a454a151a4918454a19381))).map Grid.toRows)
private def box17503_5_gram1184_run8 : Option (Grid 11) := box17503_5_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1184_run8_eq : (box17503_5_gram1184_run0.bind (run row17503Orientation.signs 6 0x51a454a151a4918454a19381)) = box17503_5_gram1184_run8 := by decide +kernel

private theorem box17503_5_gram1184_run : box17503_5_gram1183_left.bind (run row17503Orientation.signs 14 0x51a454a151a4918454a19381438184a082a0431051a851a440a1a081) = box17503_5_gram1184_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a454a151a4918454a19381438184a082a0431051a851a440a1a081 box17503_5_gram1184_run0_eq (box17503_5_gram1184_run8_eq)

private def box17503_5_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1184_run8 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1184_left : Option (Grid 11) := box17503_5_gram1184_leftRows.map Grid.ofRows
private theorem box17503_5_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1184_run8 0 0 8 10 (-5278362381398) false = box17503_5_gram1184_left := by decide +kernel

private def box17503_5_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1184_run8 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1184_right : Option (Grid 11) := box17503_5_gram1184_rightRows.map Grid.ofRows
private theorem box17503_5_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1184_run8 0 0 8 10 (-5278362381398) true = box17503_5_gram1184_right := by decide +kernel

private def box17503_5_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1184_left.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a150a182a093a853a851a8a285a981a380))).map Grid.toRows)
private def box17503_5_gram1185_run0 : Option (Grid 11) := box17503_5_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1185_run0_eq : (box17503_5_gram1184_left.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a150a182a093a853a851a8a285a981a380)) = box17503_5_gram1185_run0 := by decide +kernel

private def box17503_5_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1185_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a1))).map Grid.toRows)
private def box17503_5_gram1185_run8 : Option (Grid 11) := box17503_5_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1185_run8_eq : (box17503_5_gram1185_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a1)) = box17503_5_gram1185_run8 := by decide +kernel

private def box17503_5_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1185_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285))).map Grid.toRows)
private def box17503_5_gram1185_run16 : Option (Grid 11) := box17503_5_gram1185_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1185_run16_eq : (box17503_5_gram1185_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a285)) = box17503_5_gram1185_run16 := by decide +kernel

private theorem box17503_5_gram1185_run : box17503_5_gram1184_left.bind (run row17503Orientation.signs 24 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a150a182a093a853a851a8a285a981a380) = box17503_5_gram1185_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a150a182a093a853a851a8a285a981a380 box17503_5_gram1185_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a1 box17503_5_gram1185_run8_eq (box17503_5_gram1185_run16_eq))

def box17503_5_gram1185 : Tree 11 := .close 24 0x409880949052923121a032404298a285958282a042a050a8a2859285954354a150a182a093a853a851a8a285a981a380
private theorem box17503_5_gram1185_checked : box17503_5_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1185_run (by decide +kernel)

private def box17503_5_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1184_right.bind (run row17503Orientation.signs 8 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184a251a94184a0a380431051a840a1a081))).map Grid.toRows)
private def box17503_5_gram1186_run0 : Option (Grid 11) := box17503_5_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1186_run0_eq : (box17503_5_gram1184_right.bind (run row17503Orientation.signs 8 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184a251a94184a0a380431051a840a1a081)) = box17503_5_gram1186_run0 := by decide +kernel

private def box17503_5_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1186_run0.bind (run row17503Orientation.signs 8 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184))).map Grid.toRows)
private def box17503_5_gram1186_run8 : Option (Grid 11) := box17503_5_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1186_run8_eq : (box17503_5_gram1186_run0.bind (run row17503Orientation.signs 8 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184)) = box17503_5_gram1186_run8 := by decide +kernel

private def box17503_5_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1186_run8.bind (run row17503Orientation.signs 8 0x90626032321021939231324093a890a84298))).map Grid.toRows)
private def box17503_5_gram1186_run16 : Option (Grid 11) := box17503_5_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1186_run16_eq : (box17503_5_gram1186_run8.bind (run row17503Orientation.signs 8 0x90626032321021939231324093a890a84298)) = box17503_5_gram1186_run16 := by decide +kernel

private def box17503_5_gram1186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1186_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_5_gram1186_run24 : Option (Grid 11) := box17503_5_gram1186_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1186_run24_eq : (box17503_5_gram1186_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_5_gram1186_run24 := by decide +kernel

private theorem box17503_5_gram1186_run : box17503_5_gram1184_right.bind (run row17503Orientation.signs 25 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184a251a94184a0a380431051a840a1a081) = box17503_5_gram1186_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184a251a94184a0a380431051a840a1a081 box17503_5_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184 box17503_5_gram1186_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90626032321021939231324093a890a84298 box17503_5_gram1186_run16_eq (box17503_5_gram1186_run24_eq)))

def box17503_5_gram1186 : Tree 11 := .close 25 0x90626032321021939231324093a890a842983285a9434251923182a093a853a89184a251a94184a0a380431051a840a1a081
private theorem box17503_5_gram1186_checked : box17503_5_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1186_run (by decide +kernel)

def box17503_5_gram1184 : Tree 11 := .split 14 0x51a454a151a4918454a19381438184a082a0431051a851a440a1a081 8 10 (-5278362381398) box17503_5_gram1185 box17503_5_gram1186
private theorem box17503_5_gram1184_checked : box17503_5_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1183_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1184_run box17503_5_gram1184_left_eq box17503_5_gram1184_right_eq box17503_5_gram1185_checked box17503_5_gram1186_checked

private def box17503_5_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1183_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a8918484a1a041))).map Grid.toRows)
private def box17503_5_gram1187_run0 : Option (Grid 11) := box17503_5_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1187_run0_eq : (box17503_5_gram1183_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a8918484a1a041)) = box17503_5_gram1187_run0 := by decide +kernel

private theorem box17503_5_gram1187_run : box17503_5_gram1183_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a8918484a1a041) = box17503_5_gram1187_run0 :=
  box17503_5_gram1187_run0_eq

private def box17503_5_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1187_run0 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1187_left : Option (Grid 11) := box17503_5_gram1187_leftRows.map Grid.ofRows
private theorem box17503_5_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1187_run0 0 0 8 10 (-5278362381398) false = box17503_5_gram1187_left := by decide +kernel

private def box17503_5_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1187_run0 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1187_right : Option (Grid 11) := box17503_5_gram1187_rightRows.map Grid.ofRows
private theorem box17503_5_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1187_run0 0 0 8 10 (-5278362381398) true = box17503_5_gram1187_right := by decide +kernel

private def box17503_5_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1187_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_5_gram1188_run0 : Option (Grid 11) := box17503_5_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1188_run0_eq : (box17503_5_gram1187_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_5_gram1188_run0 := by decide +kernel

private theorem box17503_5_gram1188_run : box17503_5_gram1187_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0) = box17503_5_gram1188_run0 :=
  box17503_5_gram1188_run0_eq

private def box17503_5_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1188_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1188_left : Option (Grid 11) := box17503_5_gram1188_leftRows.map Grid.ofRows
private theorem box17503_5_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1188_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1188_left := by decide +kernel

private def box17503_5_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1188_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1188_right : Option (Grid 11) := box17503_5_gram1188_rightRows.map Grid.ofRows
private theorem box17503_5_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1188_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1188_right := by decide +kernel

private def box17503_5_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1188_left.bind (run row17503Orientation.signs 8 0x312032a993a821a8a29892a3a943a981a38193814381))).map Grid.toRows)
private def box17503_5_gram1189_run0 : Option (Grid 11) := box17503_5_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1189_run0_eq : (box17503_5_gram1188_left.bind (run row17503Orientation.signs 8 0x312032a993a821a8a29892a3a943a981a38193814381)) = box17503_5_gram1189_run0 := by decide +kernel

private def box17503_5_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1189_run0.bind (run row17503Orientation.signs 3 0x312032a993a8))).map Grid.toRows)
private def box17503_5_gram1189_run8 : Option (Grid 11) := box17503_5_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1189_run8_eq : (box17503_5_gram1189_run0.bind (run row17503Orientation.signs 3 0x312032a993a8)) = box17503_5_gram1189_run8 := by decide +kernel

private theorem box17503_5_gram1189_run : box17503_5_gram1188_left.bind (run row17503Orientation.signs 11 0x312032a993a821a8a29892a3a943a981a38193814381) = box17503_5_gram1189_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x312032a993a821a8a29892a3a943a981a38193814381 box17503_5_gram1189_run0_eq (box17503_5_gram1189_run8_eq)

def box17503_5_gram1189 : Tree 11 := .close 11 0x312032a993a821a8a29892a3a943a981a38193814381
private theorem box17503_5_gram1189_checked : box17503_5_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1188_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1189_run (by decide +kernel)

private def box17503_5_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1188_right.bind (run row17503Orientation.signs 8 0x312032a993a821a8a29892a3a943a981a38193814381))).map Grid.toRows)
private def box17503_5_gram1190_run0 : Option (Grid 11) := box17503_5_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1190_run0_eq : (box17503_5_gram1188_right.bind (run row17503Orientation.signs 8 0x312032a993a821a8a29892a3a943a981a38193814381)) = box17503_5_gram1190_run0 := by decide +kernel

private def box17503_5_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1190_run0.bind (run row17503Orientation.signs 3 0x312032a993a8))).map Grid.toRows)
private def box17503_5_gram1190_run8 : Option (Grid 11) := box17503_5_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1190_run8_eq : (box17503_5_gram1190_run0.bind (run row17503Orientation.signs 3 0x312032a993a8)) = box17503_5_gram1190_run8 := by decide +kernel

private theorem box17503_5_gram1190_run : box17503_5_gram1188_right.bind (run row17503Orientation.signs 11 0x312032a993a821a8a29892a3a943a981a38193814381) = box17503_5_gram1190_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x312032a993a821a8a29892a3a943a981a38193814381 box17503_5_gram1190_run0_eq (box17503_5_gram1190_run8_eq)

def box17503_5_gram1190 : Tree 11 := .close 11 0x312032a993a821a8a29892a3a943a981a38193814381
private theorem box17503_5_gram1190_checked : box17503_5_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1188_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1190_run (by decide +kernel)

def box17503_5_gram1188 : Tree 11 := .split 6 0xa28582a0a28582a0a28582a0 1 8 (134978309259830) box17503_5_gram1189 box17503_5_gram1190
private theorem box17503_5_gram1188_checked : box17503_5_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1187_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1188_run box17503_5_gram1188_left_eq box17503_5_gram1188_right_eq box17503_5_gram1189_checked box17503_5_gram1190_checked

private def box17503_5_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1187_right.bind (run row17503Orientation.signs 8 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1a251a941a380431051a8a28540a1a081))).map Grid.toRows)
private def box17503_5_gram1191_run0 : Option (Grid 11) := box17503_5_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1191_run0_eq : (box17503_5_gram1187_right.bind (run row17503Orientation.signs 8 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1a251a941a380431051a8a28540a1a081)) = box17503_5_gram1191_run0 := by decide +kernel

private def box17503_5_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1191_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1))).map Grid.toRows)
private def box17503_5_gram1191_run8 : Option (Grid 11) := box17503_5_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1191_run8_eq : (box17503_5_gram1191_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1)) = box17503_5_gram1191_run8 := by decide +kernel

private def box17503_5_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1191_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321021a5a29332a093a891a890a8))).map Grid.toRows)
private def box17503_5_gram1191_run16 : Option (Grid 11) := box17503_5_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1191_run16_eq : (box17503_5_gram1191_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321021a5a29332a093a891a890a8)) = box17503_5_gram1191_run16 := by decide +kernel

private def box17503_5_gram1191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1191_run16.bind (run row17503Orientation.signs 3 0x906260329231))).map Grid.toRows)
private def box17503_5_gram1191_run24 : Option (Grid 11) := box17503_5_gram1191_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1191_run24_eq : (box17503_5_gram1191_run16.bind (run row17503Orientation.signs 3 0x906260329231)) = box17503_5_gram1191_run24 := by decide +kernel

private theorem box17503_5_gram1191_run : box17503_5_gram1187_right.bind (run row17503Orientation.signs 27 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1a251a941a380431051a8a28540a1a081) = box17503_5_gram1191_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1a251a941a380431051a8a28540a1a081 box17503_5_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1 box17503_5_gram1191_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9062603292312130321021a5a29332a093a891a890a8 box17503_5_gram1191_run16_eq (box17503_5_gram1191_run24_eq)))

def box17503_5_gram1191 : Tree 11 := .close 27 0x9062603292312130321021a5a29332a093a891a890a83285a943a25182a093a853a851a454a1a251a941a380431051a8a28540a1a081
private theorem box17503_5_gram1191_checked : box17503_5_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1187_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1191_run (by decide +kernel)

def box17503_5_gram1187 : Tree 11 := .split 8 0x51a454a151a454a151a8918484a1a041 8 10 (-5278362381398) box17503_5_gram1188 box17503_5_gram1191
private theorem box17503_5_gram1187_checked : box17503_5_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1183_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1187_run box17503_5_gram1187_left_eq box17503_5_gram1187_right_eq box17503_5_gram1188_checked box17503_5_gram1191_checked

def box17503_5_gram1183 : Tree 11 := .split 6 0x9031918484a19381a0818031 1 10 (184029020196662) box17503_5_gram1184 box17503_5_gram1187
private theorem box17503_5_gram1183_checked : box17503_5_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1181_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1183_run box17503_5_gram1183_left_eq box17503_5_gram1183_right_eq box17503_5_gram1184_checked box17503_5_gram1187_checked

def box17503_5_gram1181 : Tree 11 := .split 2 0x84a0a083 1 8 (122614586246532) box17503_5_gram1182 box17503_5_gram1183
private theorem box17503_5_gram1181_checked : box17503_5_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1165_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1181_run box17503_5_gram1181_left_eq box17503_5_gram1181_right_eq box17503_5_gram1182_checked box17503_5_gram1183_checked

def box17503_5_gram1165 : Tree 11 := .split 1 0xa041 8 10 (-18046266511060) box17503_5_gram1166 box17503_5_gram1181
theorem box17503_5_gram1165_checked : box17503_5_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1147_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1165_run box17503_5_gram1165_left_eq box17503_5_gram1165_right_eq box17503_5_gram1166_checked box17503_5_gram1181_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
