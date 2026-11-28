module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram86_left.bind (run row36647Orientation.signs 7 0x615221a6615221a6619491549564))).map Grid.toRows)
private def box36647_8_gram87_run0 : Option (Grid 11) := box36647_8_gram87_run0Rows.map Grid.ofRows
private theorem box36647_8_gram87_run0_eq : (box36647_8_gram86_left.bind (run row36647Orientation.signs 7 0x615221a6615221a6619491549564)) = box36647_8_gram87_run0 := by decide +kernel

private theorem box36647_8_gram87_run : box36647_8_gram86_left.bind (run row36647Orientation.signs 7 0x615221a6615221a6619491549564) = box36647_8_gram87_run0 :=
  box36647_8_gram87_run0_eq

private def box36647_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram87_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram87_left : Option (Grid 11) := box36647_8_gram87_leftRows.map Grid.ofRows
private theorem box36647_8_gram87_left_eq : splitChild? row36647Orientation.signs box36647_8_gram87_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram87_left := by decide +kernel

private def box36647_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram87_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram87_right : Option (Grid 11) := box36647_8_gram87_rightRows.map Grid.ofRows
private theorem box36647_8_gram87_right_eq : splitChild? row36647Orientation.signs box36647_8_gram87_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram87_right := by decide +kernel

private def box36647_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram87_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564))).map Grid.toRows)
private def box36647_8_gram88_run0 : Option (Grid 11) := box36647_8_gram88_run0Rows.map Grid.ofRows
private theorem box36647_8_gram88_run0_eq : (box36647_8_gram87_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564)) = box36647_8_gram88_run0 := by decide +kernel

private theorem box36647_8_gram88_run : box36647_8_gram87_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564) = box36647_8_gram88_run0 :=
  box36647_8_gram88_run0_eq

private def box36647_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram88_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram88_left : Option (Grid 11) := box36647_8_gram88_leftRows.map Grid.ofRows
private theorem box36647_8_gram88_left_eq : splitChild? row36647Orientation.signs box36647_8_gram88_run0 0 0 5 6 (71858036567557) false = box36647_8_gram88_left := by decide +kernel

private def box36647_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram88_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram88_right : Option (Grid 11) := box36647_8_gram88_rightRows.map Grid.ofRows
private theorem box36647_8_gram88_right_eq : splitChild? row36647Orientation.signs box36647_8_gram88_run0 0 0 5 6 (71858036567557) true = box36647_8_gram88_right := by decide +kernel

private def box36647_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram88_left.bind (run row36647Orientation.signs 8 0x32103120321031206152a265216561546152))).map Grid.toRows)
private def box36647_8_gram89_run0 : Option (Grid 11) := box36647_8_gram89_run0Rows.map Grid.ofRows
private theorem box36647_8_gram89_run0_eq : (box36647_8_gram88_left.bind (run row36647Orientation.signs 8 0x32103120321031206152a265216561546152)) = box36647_8_gram89_run0 := by decide +kernel

private def box36647_8_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram89_run0.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_8_gram89_run8 : Option (Grid 11) := box36647_8_gram89_run8Rows.map Grid.ofRows
private theorem box36647_8_gram89_run8_eq : (box36647_8_gram89_run0.bind (run row36647Orientation.signs 1 0x3210)) = box36647_8_gram89_run8 := by decide +kernel

private theorem box36647_8_gram89_run : box36647_8_gram88_left.bind (run row36647Orientation.signs 9 0x32103120321031206152a265216561546152) = box36647_8_gram89_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x32103120321031206152a265216561546152 box36647_8_gram89_run0_eq (box36647_8_gram89_run8_eq)

private def box36647_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram89_run8 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram89_left : Option (Grid 11) := box36647_8_gram89_leftRows.map Grid.ofRows
private theorem box36647_8_gram89_left_eq : splitChild? row36647Orientation.signs box36647_8_gram89_run8 0 0 4 5 (59235188271882) false = box36647_8_gram89_left := by decide +kernel

private def box36647_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram89_run8 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram89_right : Option (Grid 11) := box36647_8_gram89_rightRows.map Grid.ofRows
private theorem box36647_8_gram89_right_eq : splitChild? row36647Orientation.signs box36647_8_gram89_run8 0 0 4 5 (59235188271882) true = box36647_8_gram89_right := by decide +kernel

private def box36647_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram89_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_8_gram90_run0 : Option (Grid 11) := box36647_8_gram90_run0Rows.map Grid.ofRows
private theorem box36647_8_gram90_run0_eq : (box36647_8_gram89_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_8_gram90_run0 := by decide +kernel

private theorem box36647_8_gram90_run : box36647_8_gram89_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_8_gram90_run0 :=
  box36647_8_gram90_run0_eq

private def box36647_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram90_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram90_left : Option (Grid 11) := box36647_8_gram90_leftRows.map Grid.ofRows
private theorem box36647_8_gram90_left_eq : splitChild? row36647Orientation.signs box36647_8_gram90_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram90_left := by decide +kernel

private def box36647_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram90_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram90_right : Option (Grid 11) := box36647_8_gram90_rightRows.map Grid.ofRows
private theorem box36647_8_gram90_right_eq : splitChild? row36647Orientation.signs box36647_8_gram90_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram90_right := by decide +kernel

private def box36647_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram90_left.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254405150217495a4652165869495646154))).map Grid.toRows)
private def box36647_8_gram91_run0 : Option (Grid 11) := box36647_8_gram91_run0Rows.map Grid.ofRows
private theorem box36647_8_gram91_run0_eq : (box36647_8_gram90_left.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254405150217495a4652165869495646154)) = box36647_8_gram91_run0 := by decide +kernel

private def box36647_8_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram91_run0.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254))).map Grid.toRows)
private def box36647_8_gram91_run8 : Option (Grid 11) := box36647_8_gram91_run8Rows.map Grid.ofRows
private theorem box36647_8_gram91_run8_eq : (box36647_8_gram91_run0.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254)) = box36647_8_gram91_run8 := by decide +kernel

private def box36647_8_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram91_run8.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254))).map Grid.toRows)
private def box36647_8_gram91_run16 : Option (Grid 11) := box36647_8_gram91_run16Rows.map Grid.ofRows
private theorem box36647_8_gram91_run16_eq : (box36647_8_gram91_run8.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254)) = box36647_8_gram91_run16 := by decide +kernel

private def box36647_8_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram91_run16.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654))).map Grid.toRows)
private def box36647_8_gram91_run24 : Option (Grid 11) := box36647_8_gram91_run24Rows.map Grid.ofRows
private theorem box36647_8_gram91_run24_eq : (box36647_8_gram91_run16.bind (run row36647Orientation.signs 8 0x7210708380728041715470838273407287427083827374928742804182a681a68654)) = box36647_8_gram91_run24 := by decide +kernel

private def box36647_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram91_run24.bind (run row36647Orientation.signs 8 0x721070838072804171547083827340728742))).map Grid.toRows)
private def box36647_8_gram91_run32 : Option (Grid 11) := box36647_8_gram91_run32Rows.map Grid.ofRows
private theorem box36647_8_gram91_run32_eq : (box36647_8_gram91_run24.bind (run row36647Orientation.signs 8 0x721070838072804171547083827340728742)) = box36647_8_gram91_run32 := by decide +kernel

private def box36647_8_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram91_run32.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_8_gram91_run40 : Option (Grid 11) := box36647_8_gram91_run40Rows.map Grid.ofRows
private theorem box36647_8_gram91_run40_eq : (box36647_8_gram91_run32.bind (run row36647Orientation.signs 1 0x7210)) = box36647_8_gram91_run40 := by decide +kernel

private theorem box36647_8_gram91_run : box36647_8_gram90_left.bind (run row36647Orientation.signs 41 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254405150217495a4652165869495646154) = box36647_8_gram91_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254405150217495a4652165869495646154 box36647_8_gram91_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254 box36647_8_gram91_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254 box36647_8_gram91_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x7210708380728041715470838273407287427083827374928742804182a681a68654 box36647_8_gram91_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x721070838072804171547083827340728742 box36647_8_gram91_run32_eq (box36647_8_gram91_run40_eq)))))

def box36647_8_gram91 : Tree 11 := .close 41 0x7210708380728041715470838273407287427083827374928742804182a681a68654725482737492874285a682a686547254749285a686547254749285a686a49254405150217495a4652165869495646154
private theorem box36647_8_gram91_checked : box36647_8_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram91_run (by decide +kernel)

private def box36647_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram90_right.bind (run row36647Orientation.signs 8 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154405150217495a4654265216595646154))).map Grid.toRows)
private def box36647_8_gram92_run0 : Option (Grid 11) := box36647_8_gram92_run0Rows.map Grid.ofRows
private theorem box36647_8_gram92_run0_eq : (box36647_8_gram90_right.bind (run row36647Orientation.signs 8 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154405150217495a4654265216595646154)) = box36647_8_gram92_run0 := by decide +kernel

private def box36647_8_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram92_run0.bind (run row36647Orientation.signs 8 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154))).map Grid.toRows)
private def box36647_8_gram92_run8 : Option (Grid 11) := box36647_8_gram92_run8Rows.map Grid.ofRows
private theorem box36647_8_gram92_run8_eq : (box36647_8_gram92_run0.bind (run row36647Orientation.signs 8 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154)) = box36647_8_gram92_run8 := by decide +kernel

private def box36647_8_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram92_run8.bind (run row36647Orientation.signs 8 0x807380929072984287429041702172547154708382738792749240529842804182a982a6))).map Grid.toRows)
private def box36647_8_gram92_run16 : Option (Grid 11) := box36647_8_gram92_run16Rows.map Grid.ofRows
private theorem box36647_8_gram92_run16_eq : (box36647_8_gram92_run8.bind (run row36647Orientation.signs 8 0x807380929072984287429041702172547154708382738792749240529842804182a982a6)) = box36647_8_gram92_run16 := by decide +kernel

private def box36647_8_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram92_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874290417021725471547083))).map Grid.toRows)
private def box36647_8_gram92_run24 : Option (Grid 11) := box36647_8_gram92_run24Rows.map Grid.ofRows
private theorem box36647_8_gram92_run24_eq : (box36647_8_gram92_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874290417021725471547083)) = box36647_8_gram92_run24 := by decide +kernel

private def box36647_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram92_run24.bind (run row36647Orientation.signs 2 0x80738092))).map Grid.toRows)
private def box36647_8_gram92_run32 : Option (Grid 11) := box36647_8_gram92_run32Rows.map Grid.ofRows
private theorem box36647_8_gram92_run32_eq : (box36647_8_gram92_run24.bind (run row36647Orientation.signs 2 0x80738092)) = box36647_8_gram92_run32 := by decide +kernel

private theorem box36647_8_gram92_run : box36647_8_gram90_right.bind (run row36647Orientation.signs 34 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154405150217495a4654265216595646154) = box36647_8_gram92_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154405150217495a4654265216595646154 box36647_8_gram92_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154 box36647_8_gram92_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x807380929072984287429041702172547154708382738792749240529842804182a982a6 box36647_8_gram92_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8073809290729842874290417021725471547083 box36647_8_gram92_run24_eq (box36647_8_gram92_run32_eq))))

def box36647_8_gram92 : Tree 11 := .close 34 0x807380929072984287429041702172547154708382738792749240529842804182a982a681a686a4a96498649264925472549154405150217495a4654265216595646154
private theorem box36647_8_gram92_checked : box36647_8_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram92_run (by decide +kernel)

def box36647_8_gram90 : Tree 11 := .split 2 0x42654251 4 6 (-185463671228635) box36647_8_gram91 box36647_8_gram92
private theorem box36647_8_gram90_checked : box36647_8_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram90_run box36647_8_gram90_left_eq box36647_8_gram90_right_eq box36647_8_gram91_checked box36647_8_gram92_checked

private def box36647_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram89_right.bind (run row36647Orientation.signs 3 0xa46542654251))).map Grid.toRows)
private def box36647_8_gram93_run0 : Option (Grid 11) := box36647_8_gram93_run0Rows.map Grid.ofRows
private theorem box36647_8_gram93_run0_eq : (box36647_8_gram89_right.bind (run row36647Orientation.signs 3 0xa46542654251)) = box36647_8_gram93_run0 := by decide +kernel

private theorem box36647_8_gram93_run : box36647_8_gram89_right.bind (run row36647Orientation.signs 3 0xa46542654251) = box36647_8_gram93_run0 :=
  box36647_8_gram93_run0_eq

private def box36647_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram93_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram93_left : Option (Grid 11) := box36647_8_gram93_leftRows.map Grid.ofRows
private theorem box36647_8_gram93_left_eq : splitChild? row36647Orientation.signs box36647_8_gram93_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram93_left := by decide +kernel

private def box36647_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram93_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram93_right : Option (Grid 11) := box36647_8_gram93_rightRows.map Grid.ofRows
private theorem box36647_8_gram93_right_eq : splitChild? row36647Orientation.signs box36647_8_gram93_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram93_right := by decide +kernel

private def box36647_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram93_left.bind (run row36647Orientation.signs 8 0x7254749272547492405186a4925450217495a4652165869495646154))).map Grid.toRows)
private def box36647_8_gram94_run0 : Option (Grid 11) := box36647_8_gram94_run0Rows.map Grid.ofRows
private theorem box36647_8_gram94_run0_eq : (box36647_8_gram93_left.bind (run row36647Orientation.signs 8 0x7254749272547492405186a4925450217495a4652165869495646154)) = box36647_8_gram94_run0 := by decide +kernel

private def box36647_8_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram94_run0.bind (run row36647Orientation.signs 6 0x7254749272547492405186a4))).map Grid.toRows)
private def box36647_8_gram94_run8 : Option (Grid 11) := box36647_8_gram94_run8Rows.map Grid.ofRows
private theorem box36647_8_gram94_run8_eq : (box36647_8_gram94_run0.bind (run row36647Orientation.signs 6 0x7254749272547492405186a4)) = box36647_8_gram94_run8 := by decide +kernel

private theorem box36647_8_gram94_run : box36647_8_gram93_left.bind (run row36647Orientation.signs 14 0x7254749272547492405186a4925450217495a4652165869495646154) = box36647_8_gram94_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x7254749272547492405186a4925450217495a4652165869495646154 box36647_8_gram94_run0_eq (box36647_8_gram94_run8_eq)

private def box36647_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram94_run8 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram94_left : Option (Grid 11) := box36647_8_gram94_leftRows.map Grid.ofRows
private theorem box36647_8_gram94_left_eq : splitChild? row36647Orientation.signs box36647_8_gram94_run8 0 0 5 6 (59235188271882) false = box36647_8_gram94_left := by decide +kernel

private def box36647_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram94_run8 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram94_right : Option (Grid 11) := box36647_8_gram94_rightRows.map Grid.ofRows
private theorem box36647_8_gram94_right_eq : splitChild? row36647Orientation.signs box36647_8_gram94_run8 0 0 5 6 (59235188271882) true = box36647_8_gram94_right := by decide +kernel

private def box36647_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram94_left.bind (run row36647Orientation.signs 8 0x7210725471547083749287428041925472544051502182a681a6a26542652165956461546152))).map Grid.toRows)
private def box36647_8_gram95_run0 : Option (Grid 11) := box36647_8_gram95_run0Rows.map Grid.ofRows
private theorem box36647_8_gram95_run0_eq : (box36647_8_gram94_left.bind (run row36647Orientation.signs 8 0x7210725471547083749287428041925472544051502182a681a6a26542652165956461546152)) = box36647_8_gram95_run0 := by decide +kernel

private def box36647_8_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram95_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725440515021))).map Grid.toRows)
private def box36647_8_gram95_run8 : Option (Grid 11) := box36647_8_gram95_run8Rows.map Grid.ofRows
private theorem box36647_8_gram95_run8_eq : (box36647_8_gram95_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725440515021)) = box36647_8_gram95_run8 := by decide +kernel

private def box36647_8_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram95_run8.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_8_gram95_run16 : Option (Grid 11) := box36647_8_gram95_run16Rows.map Grid.ofRows
private theorem box36647_8_gram95_run16_eq : (box36647_8_gram95_run8.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_8_gram95_run16 := by decide +kernel

private theorem box36647_8_gram95_run : box36647_8_gram94_left.bind (run row36647Orientation.signs 19 0x7210725471547083749287428041925472544051502182a681a6a26542652165956461546152) = box36647_8_gram95_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x7210725471547083749287428041925472544051502182a681a6a26542652165956461546152 box36647_8_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x72107254715470837492874280419254725440515021 box36647_8_gram95_run8_eq (box36647_8_gram95_run16_eq))

def box36647_8_gram95 : Tree 11 := .close 19 0x7210725471547083749287428041925472544051502182a681a6a26542652165956461546152
private theorem box36647_8_gram95_checked : box36647_8_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram95_run (by decide +kernel)

private def box36647_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram94_right.bind (run row36647Orientation.signs 8 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a16571652165765472547154615474926152))).map Grid.toRows)
private def box36647_8_gram96_run0 : Option (Grid 11) := box36647_8_gram96_run0Rows.map Grid.ofRows
private theorem box36647_8_gram96_run0_eq : (box36647_8_gram94_right.bind (run row36647Orientation.signs 8 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a16571652165765472547154615474926152)) = box36647_8_gram96_run0 := by decide +kernel

private def box36647_8_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram96_run0.bind (run row36647Orientation.signs 8 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a165))).map Grid.toRows)
private def box36647_8_gram96_run8 : Option (Grid 11) := box36647_8_gram96_run8Rows.map Grid.ofRows
private theorem box36647_8_gram96_run8_eq : (box36647_8_gram96_run0.bind (run row36647Orientation.signs 8 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a165)) = box36647_8_gram96_run8 := by decide +kernel

private def box36647_8_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram96_run8.bind (run row36647Orientation.signs 8 0x8073874280417021712040a87254708382738073a06260528742504240518041))).map Grid.toRows)
private def box36647_8_gram96_run16 : Option (Grid 11) := box36647_8_gram96_run16Rows.map Grid.ofRows
private theorem box36647_8_gram96_run16_eq : (box36647_8_gram96_run8.bind (run row36647Orientation.signs 8 0x8073874280417021712040a87254708382738073a06260528742504240518041)) = box36647_8_gram96_run16 := by decide +kernel

private def box36647_8_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram96_run16.bind (run row36647Orientation.signs 8 0x8073874280417021712040a872547083))).map Grid.toRows)
private def box36647_8_gram96_run24 : Option (Grid 11) := box36647_8_gram96_run24Rows.map Grid.ofRows
private theorem box36647_8_gram96_run24_eq : (box36647_8_gram96_run16.bind (run row36647Orientation.signs 8 0x8073874280417021712040a872547083)) = box36647_8_gram96_run24 := by decide +kernel

private theorem box36647_8_gram96_run : box36647_8_gram94_right.bind (run row36647Orientation.signs 32 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a16571652165765472547154615474926152) = box36647_8_gram96_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a16571652165765472547154615474926152 box36647_8_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a165 box36647_8_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x8073874280417021712040a87254708382738073a06260528742504240518041 box36647_8_gram96_run16_eq (box36647_8_gram96_run24_eq)))

def box36647_8_gram96 : Tree 11 := .close 32 0x8073874280417021712040a87254708382738073a062605287425042405180417021502182a681a6a465a2654265a16571652165765472547154615474926152
private theorem box36647_8_gram96_checked : box36647_8_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram96_run (by decide +kernel)

def box36647_8_gram94 : Tree 11 := .split 14 0x7254749272547492405186a4925450217495a4652165869495646154 5 6 (59235188271882) box36647_8_gram95 box36647_8_gram96
private theorem box36647_8_gram94_checked : box36647_8_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram93_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram94_run box36647_8_gram94_left_eq box36647_8_gram94_right_eq box36647_8_gram95_checked box36647_8_gram96_checked

private def box36647_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram93_right.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051502174954265216586a495646154a462))).map Grid.toRows)
private def box36647_8_gram97_run0 : Option (Grid 11) := box36647_8_gram97_run0Rows.map Grid.ofRows
private theorem box36647_8_gram97_run0_eq : (box36647_8_gram93_right.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051502174954265216586a495646154a462)) = box36647_8_gram97_run0 := by decide +kernel

private def box36647_8_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram97_run0.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051))).map Grid.toRows)
private def box36647_8_gram97_run8 : Option (Grid 11) := box36647_8_gram97_run8Rows.map Grid.ofRows
private theorem box36647_8_gram97_run8_eq : (box36647_8_gram97_run0.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051)) = box36647_8_gram97_run8 := by decide +kernel

private def box36647_8_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram97_run8.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a9649864926491649254))).map Grid.toRows)
private def box36647_8_gram97_run16 : Option (Grid 11) := box36647_8_gram97_run16Rows.map Grid.ofRows
private theorem box36647_8_gram97_run16_eq : (box36647_8_gram97_run8.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a9649864926491649254)) = box36647_8_gram97_run16 := by decide +kernel

private def box36647_8_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram97_run16.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6))).map Grid.toRows)
private def box36647_8_gram97_run24 : Option (Grid 11) := box36647_8_gram97_run24Rows.map Grid.ofRows
private theorem box36647_8_gram97_run24_eq : (box36647_8_gram97_run16.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984290a140519041502182a982a6)) = box36647_8_gram97_run24 := by decide +kernel

private def box36647_8_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram97_run24.bind (run row36647Orientation.signs 6 0x407550747054708387927492))).map Grid.toRows)
private def box36647_8_gram97_run32 : Option (Grid 11) := box36647_8_gram97_run32Rows.map Grid.ofRows
private theorem box36647_8_gram97_run32_eq : (box36647_8_gram97_run24.bind (run row36647Orientation.signs 6 0x407550747054708387927492)) = box36647_8_gram97_run32 := by decide +kernel

private theorem box36647_8_gram97_run : box36647_8_gram93_right.bind (run row36647Orientation.signs 38 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051502174954265216586a495646154a462) = box36647_8_gram97_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051502174954265216586a495646154a462 box36647_8_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051 box36647_8_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a9649864926491649254 box36647_8_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x4075507470547083879274928092984290a140519041502182a982a6 box36647_8_gram97_run24_eq (box36647_8_gram97_run32_eq))))

def box36647_8_gram97 : Tree 11 := .close 38 0x4075507470547083879274928092984290a140519041502182a982a6a265a1652165a964986492649164925472549154a4526152a052654250424051502174954265216586a495646154a462
private theorem box36647_8_gram97_checked : box36647_8_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram97_run (by decide +kernel)

def box36647_8_gram93 : Tree 11 := .split 3 0xa46542654251 4 6 (-185463671228635) box36647_8_gram94 box36647_8_gram97
private theorem box36647_8_gram93_checked : box36647_8_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram93_run box36647_8_gram93_left_eq box36647_8_gram93_right_eq box36647_8_gram94_checked box36647_8_gram97_checked

def box36647_8_gram89 : Tree 11 := .split 9 0x32103120321031206152a265216561546152 4 5 (59235188271882) box36647_8_gram90 box36647_8_gram93
private theorem box36647_8_gram89_checked : box36647_8_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram88_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram89_run box36647_8_gram89_left_eq box36647_8_gram89_right_eq box36647_8_gram90_checked box36647_8_gram93_checked

private def box36647_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram88_right.bind (run row36647Orientation.signs 3 0x425121656152))).map Grid.toRows)
private def box36647_8_gram98_run0 : Option (Grid 11) := box36647_8_gram98_run0Rows.map Grid.ofRows
private theorem box36647_8_gram98_run0_eq : (box36647_8_gram88_right.bind (run row36647Orientation.signs 3 0x425121656152)) = box36647_8_gram98_run0 := by decide +kernel

private theorem box36647_8_gram98_run : box36647_8_gram88_right.bind (run row36647Orientation.signs 3 0x425121656152) = box36647_8_gram98_run0 :=
  box36647_8_gram98_run0_eq

private def box36647_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram98_run0 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram98_left : Option (Grid 11) := box36647_8_gram98_leftRows.map Grid.ofRows
private theorem box36647_8_gram98_left_eq : splitChild? row36647Orientation.signs box36647_8_gram98_run0 0 0 5 6 (84480884863232) false = box36647_8_gram98_left := by decide +kernel

private def box36647_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram98_run0 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram98_right : Option (Grid 11) := box36647_8_gram98_rightRows.map Grid.ofRows
private theorem box36647_8_gram98_right_eq : splitChild? row36647Orientation.signs box36647_8_gram98_run0 0 0 5 6 (84480884863232) true = box36647_8_gram98_right := by decide +kernel

private def box36647_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram98_left.bind (run row36647Orientation.signs 3 0xa26521656152))).map Grid.toRows)
private def box36647_8_gram99_run0 : Option (Grid 11) := box36647_8_gram99_run0Rows.map Grid.ofRows
private theorem box36647_8_gram99_run0_eq : (box36647_8_gram98_left.bind (run row36647Orientation.signs 3 0xa26521656152)) = box36647_8_gram99_run0 := by decide +kernel

private theorem box36647_8_gram99_run : box36647_8_gram98_left.bind (run row36647Orientation.signs 3 0xa26521656152) = box36647_8_gram99_run0 :=
  box36647_8_gram99_run0_eq

private def box36647_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram99_run0 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram99_left : Option (Grid 11) := box36647_8_gram99_leftRows.map Grid.ofRows
private theorem box36647_8_gram99_left_eq : splitChild? row36647Orientation.signs box36647_8_gram99_run0 0 0 4 5 (59235188271882) false = box36647_8_gram99_left := by decide +kernel

private def box36647_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram99_run0 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram99_right : Option (Grid 11) := box36647_8_gram99_rightRows.map Grid.ofRows
private theorem box36647_8_gram99_right_eq : splitChild? row36647Orientation.signs box36647_8_gram99_run0 0 0 4 5 (59235188271882) true = box36647_8_gram99_right := by decide +kernel

private def box36647_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram99_left.bind (run row36647Orientation.signs 6 0x405150214265216561544251))).map Grid.toRows)
private def box36647_8_gram100_run0 : Option (Grid 11) := box36647_8_gram100_run0Rows.map Grid.ofRows
private theorem box36647_8_gram100_run0_eq : (box36647_8_gram99_left.bind (run row36647Orientation.signs 6 0x405150214265216561544251)) = box36647_8_gram100_run0 := by decide +kernel

private theorem box36647_8_gram100_run : box36647_8_gram99_left.bind (run row36647Orientation.signs 6 0x405150214265216561544251) = box36647_8_gram100_run0 :=
  box36647_8_gram100_run0_eq

private def box36647_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram100_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram100_left : Option (Grid 11) := box36647_8_gram100_leftRows.map Grid.ofRows
private theorem box36647_8_gram100_left_eq : splitChild? row36647Orientation.signs box36647_8_gram100_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram100_left := by decide +kernel

private def box36647_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram100_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram100_right : Option (Grid 11) := box36647_8_gram100_rightRows.map Grid.ofRows
private theorem box36647_8_gram100_right_eq : splitChild? row36647Orientation.signs box36647_8_gram100_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram100_right := by decide +kernel

private def box36647_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram100_left.bind (run row36647Orientation.signs 8 0x9764765474927451712092547254715470838742804182a681a67495a165869495646154))).map Grid.toRows)
private def box36647_8_gram101_run0 : Option (Grid 11) := box36647_8_gram101_run0Rows.map Grid.ofRows
private theorem box36647_8_gram101_run0_eq : (box36647_8_gram100_left.bind (run row36647Orientation.signs 8 0x9764765474927451712092547254715470838742804182a681a67495a165869495646154)) = box36647_8_gram101_run0 := by decide +kernel

private def box36647_8_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram101_run0.bind (run row36647Orientation.signs 8 0x9764765474927451712092547254715470838742))).map Grid.toRows)
private def box36647_8_gram101_run8 : Option (Grid 11) := box36647_8_gram101_run8Rows.map Grid.ofRows
private theorem box36647_8_gram101_run8_eq : (box36647_8_gram101_run0.bind (run row36647Orientation.signs 8 0x9764765474927451712092547254715470838742)) = box36647_8_gram101_run8 := by decide +kernel

private def box36647_8_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram101_run8.bind (run row36647Orientation.signs 2 0x97647654))).map Grid.toRows)
private def box36647_8_gram101_run16 : Option (Grid 11) := box36647_8_gram101_run16Rows.map Grid.ofRows
private theorem box36647_8_gram101_run16_eq : (box36647_8_gram101_run8.bind (run row36647Orientation.signs 2 0x97647654)) = box36647_8_gram101_run16 := by decide +kernel

private theorem box36647_8_gram101_run : box36647_8_gram100_left.bind (run row36647Orientation.signs 18 0x9764765474927451712092547254715470838742804182a681a67495a165869495646154) = box36647_8_gram101_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x9764765474927451712092547254715470838742804182a681a67495a165869495646154 box36647_8_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x9764765474927451712092547254715470838742 box36647_8_gram101_run8_eq (box36647_8_gram101_run16_eq))

def box36647_8_gram101 : Tree 11 := .close 18 0x9764765474927451712092547254715470838742804182a681a67495a165869495646154
private theorem box36647_8_gram101_checked : box36647_8_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram100_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram101_run (by decide +kernel)

private def box36647_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram100_right.bind (run row36647Orientation.signs 5 0x65212165615454626541))).map Grid.toRows)
private def box36647_8_gram102_run0 : Option (Grid 11) := box36647_8_gram102_run0Rows.map Grid.ofRows
private theorem box36647_8_gram102_run0_eq : (box36647_8_gram100_right.bind (run row36647Orientation.signs 5 0x65212165615454626541)) = box36647_8_gram102_run0 := by decide +kernel

private theorem box36647_8_gram102_run : box36647_8_gram100_right.bind (run row36647Orientation.signs 5 0x65212165615454626541) = box36647_8_gram102_run0 :=
  box36647_8_gram102_run0_eq

def box36647_8_gram102 : Tree 11 := .close 5 0x65212165615454626541
private theorem box36647_8_gram102_checked : box36647_8_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram102_run (by decide +kernel)

def box36647_8_gram100 : Tree 11 := .split 6 0x405150214265216561544251 4 6 (-185463671228635) box36647_8_gram101 box36647_8_gram102
private theorem box36647_8_gram100_checked : box36647_8_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram100_run box36647_8_gram100_left_eq box36647_8_gram100_right_eq box36647_8_gram101_checked box36647_8_gram102_checked

private def box36647_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram99_right.bind (run row36647Orientation.signs 7 0xa452405150214265216561544251))).map Grid.toRows)
private def box36647_8_gram103_run0 : Option (Grid 11) := box36647_8_gram103_run0Rows.map Grid.ofRows
private theorem box36647_8_gram103_run0_eq : (box36647_8_gram99_right.bind (run row36647Orientation.signs 7 0xa452405150214265216561544251)) = box36647_8_gram103_run0 := by decide +kernel

private theorem box36647_8_gram103_run : box36647_8_gram99_right.bind (run row36647Orientation.signs 7 0xa452405150214265216561544251) = box36647_8_gram103_run0 :=
  box36647_8_gram103_run0_eq

private def box36647_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram103_run0 0 0 4 6 (-186327887771336) false).map Grid.toRows)
private def box36647_8_gram103_left : Option (Grid 11) := box36647_8_gram103_leftRows.map Grid.ofRows
private theorem box36647_8_gram103_left_eq : splitChild? row36647Orientation.signs box36647_8_gram103_run0 0 0 4 6 (-186327887771336) false = box36647_8_gram103_left := by decide +kernel

private def box36647_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram103_run0 0 0 4 6 (-186327887771336) true).map Grid.toRows)
private def box36647_8_gram103_right : Option (Grid 11) := box36647_8_gram103_rightRows.map Grid.ofRows
private theorem box36647_8_gram103_right_eq : splitChild? row36647Orientation.signs box36647_8_gram103_run0 0 0 4 6 (-186327887771336) true = box36647_8_gram103_right := by decide +kernel

private def box36647_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram103_left.bind (run row36647Orientation.signs 8 0x407174514051704150212170745071204075725471547054708387428041502182a642a681a67495a165216586a4869495646154))).map Grid.toRows)
private def box36647_8_gram104_run0 : Option (Grid 11) := box36647_8_gram104_run0Rows.map Grid.ofRows
private theorem box36647_8_gram104_run0_eq : (box36647_8_gram103_left.bind (run row36647Orientation.signs 8 0x407174514051704150212170745071204075725471547054708387428041502182a642a681a67495a165216586a4869495646154)) = box36647_8_gram104_run0 := by decide +kernel

private def box36647_8_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram104_run0.bind (run row36647Orientation.signs 8 0x407174514051704150212170745071204075725471547054708387428041502182a642a6))).map Grid.toRows)
private def box36647_8_gram104_run8 : Option (Grid 11) := box36647_8_gram104_run8Rows.map Grid.ofRows
private theorem box36647_8_gram104_run8_eq : (box36647_8_gram104_run0.bind (run row36647Orientation.signs 8 0x407174514051704150212170745071204075725471547054708387428041502182a642a6)) = box36647_8_gram104_run8 := by decide +kernel

private def box36647_8_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram104_run8.bind (run row36647Orientation.signs 8 0x4071745140517041502121707450712040757254))).map Grid.toRows)
private def box36647_8_gram104_run16 : Option (Grid 11) := box36647_8_gram104_run16Rows.map Grid.ofRows
private theorem box36647_8_gram104_run16_eq : (box36647_8_gram104_run8.bind (run row36647Orientation.signs 8 0x4071745140517041502121707450712040757254)) = box36647_8_gram104_run16 := by decide +kernel

private def box36647_8_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram104_run16.bind (run row36647Orientation.signs 2 0x40717451))).map Grid.toRows)
private def box36647_8_gram104_run24 : Option (Grid 11) := box36647_8_gram104_run24Rows.map Grid.ofRows
private theorem box36647_8_gram104_run24_eq : (box36647_8_gram104_run16.bind (run row36647Orientation.signs 2 0x40717451)) = box36647_8_gram104_run24 := by decide +kernel

private theorem box36647_8_gram104_run : box36647_8_gram103_left.bind (run row36647Orientation.signs 26 0x407174514051704150212170745071204075725471547054708387428041502182a642a681a67495a165216586a4869495646154) = box36647_8_gram104_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x407174514051704150212170745071204075725471547054708387428041502182a642a681a67495a165216586a4869495646154 box36647_8_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x407174514051704150212170745071204075725471547054708387428041502182a642a6 box36647_8_gram104_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x4071745140517041502121707450712040757254 box36647_8_gram104_run16_eq (box36647_8_gram104_run24_eq)))

def box36647_8_gram104 : Tree 11 := .close 26 0x407174514051704150212170745071204075725471547054708387428041502182a642a681a67495a165216586a4869495646154
private theorem box36647_8_gram104_checked : box36647_8_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram104_run (by decide +kernel)

private def box36647_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram103_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_8_gram105_run0 : Option (Grid 11) := box36647_8_gram105_run0Rows.map Grid.ofRows
private theorem box36647_8_gram105_run0_eq : (box36647_8_gram103_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_8_gram105_run0 := by decide +kernel

private theorem box36647_8_gram105_run : box36647_8_gram103_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_8_gram105_run0 :=
  box36647_8_gram105_run0_eq

def box36647_8_gram105 : Tree 11 := .close 1 0x6541
private theorem box36647_8_gram105_checked : box36647_8_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram103_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram105_run (by decide +kernel)

def box36647_8_gram103 : Tree 11 := .split 7 0xa452405150214265216561544251 4 6 (-186327887771336) box36647_8_gram104 box36647_8_gram105
private theorem box36647_8_gram103_checked : box36647_8_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram103_run box36647_8_gram103_left_eq box36647_8_gram103_right_eq box36647_8_gram104_checked box36647_8_gram105_checked

def box36647_8_gram99 : Tree 11 := .split 3 0xa26521656152 4 5 (59235188271882) box36647_8_gram100 box36647_8_gram103
private theorem box36647_8_gram99_checked : box36647_8_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram98_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram99_run box36647_8_gram99_left_eq box36647_8_gram99_right_eq box36647_8_gram100_checked box36647_8_gram103_checked

private def box36647_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram98_right.bind (run row36647Orientation.signs 8 0x321042a6a4523120321042a6a452312042a62154a45242a6a465a2656152))).map Grid.toRows)
private def box36647_8_gram106_run0 : Option (Grid 11) := box36647_8_gram106_run0Rows.map Grid.ofRows
private theorem box36647_8_gram106_run0_eq : (box36647_8_gram98_right.bind (run row36647Orientation.signs 8 0x321042a6a4523120321042a6a452312042a62154a45242a6a465a2656152)) = box36647_8_gram106_run0 := by decide +kernel

private def box36647_8_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram106_run0.bind (run row36647Orientation.signs 7 0x321042a6a4523120321042a6a452))).map Grid.toRows)
private def box36647_8_gram106_run8 : Option (Grid 11) := box36647_8_gram106_run8Rows.map Grid.ofRows
private theorem box36647_8_gram106_run8_eq : (box36647_8_gram106_run0.bind (run row36647Orientation.signs 7 0x321042a6a4523120321042a6a452)) = box36647_8_gram106_run8 := by decide +kernel

private theorem box36647_8_gram106_run : box36647_8_gram98_right.bind (run row36647Orientation.signs 15 0x321042a6a4523120321042a6a452312042a62154a45242a6a465a2656152) = box36647_8_gram106_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x321042a6a4523120321042a6a452312042a62154a45242a6a465a2656152 box36647_8_gram106_run0_eq (box36647_8_gram106_run8_eq)

private def box36647_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram106_run8 0 0 4 5 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram106_left : Option (Grid 11) := box36647_8_gram106_leftRows.map Grid.ofRows
private theorem box36647_8_gram106_left_eq : splitChild? row36647Orientation.signs box36647_8_gram106_run8 0 0 4 5 (59235188271882) false = box36647_8_gram106_left := by decide +kernel

private def box36647_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram106_run8 0 0 4 5 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram106_right : Option (Grid 11) := box36647_8_gram106_rightRows.map Grid.ofRows
private theorem box36647_8_gram106_right_eq : splitChild? row36647Orientation.signs box36647_8_gram106_run8 0 0 4 5 (59235188271882) true = box36647_8_gram106_right := by decide +kernel

private def box36647_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram106_left.bind (run row36647Orientation.signs 3 0x216561544251))).map Grid.toRows)
private def box36647_8_gram107_run0 : Option (Grid 11) := box36647_8_gram107_run0Rows.map Grid.ofRows
private theorem box36647_8_gram107_run0_eq : (box36647_8_gram106_left.bind (run row36647Orientation.signs 3 0x216561544251)) = box36647_8_gram107_run0 := by decide +kernel

private theorem box36647_8_gram107_run : box36647_8_gram106_left.bind (run row36647Orientation.signs 3 0x216561544251) = box36647_8_gram107_run0 :=
  box36647_8_gram107_run0_eq

private def box36647_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram107_run0 0 0 4 6 (-187344157529966) false).map Grid.toRows)
private def box36647_8_gram107_left : Option (Grid 11) := box36647_8_gram107_leftRows.map Grid.ofRows
private theorem box36647_8_gram107_left_eq : splitChild? row36647Orientation.signs box36647_8_gram107_run0 0 0 4 6 (-187344157529966) false = box36647_8_gram107_left := by decide +kernel

private def box36647_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram107_run0 0 0 4 6 (-187344157529966) true).map Grid.toRows)
private def box36647_8_gram107_right : Option (Grid 11) := box36647_8_gram107_rightRows.map Grid.ofRows
private theorem box36647_8_gram107_right_eq : splitChild? row36647Orientation.signs box36647_8_gram107_run0 0 0 4 6 (-187344157529966) true = box36647_8_gram107_right := by decide +kernel

private def box36647_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram107_left.bind (run row36647Orientation.signs 8 0x72107254715470547083874240518041502182a642a681a621a67495a165869495646154a45240515021))).map Grid.toRows)
private def box36647_8_gram108_run0 : Option (Grid 11) := box36647_8_gram108_run0Rows.map Grid.ofRows
private theorem box36647_8_gram108_run0_eq : (box36647_8_gram107_left.bind (run row36647Orientation.signs 8 0x72107254715470547083874240518041502182a642a681a621a67495a165869495646154a45240515021)) = box36647_8_gram108_run0 := by decide +kernel

private def box36647_8_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram108_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083874240518041502182a642a681a621a6))).map Grid.toRows)
private def box36647_8_gram108_run8 : Option (Grid 11) := box36647_8_gram108_run8Rows.map Grid.ofRows
private theorem box36647_8_gram108_run8_eq : (box36647_8_gram108_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083874240518041502182a642a681a621a6)) = box36647_8_gram108_run8 := by decide +kernel

private def box36647_8_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram108_run8.bind (run row36647Orientation.signs 5 0x72107254715470547083))).map Grid.toRows)
private def box36647_8_gram108_run16 : Option (Grid 11) := box36647_8_gram108_run16Rows.map Grid.ofRows
private theorem box36647_8_gram108_run16_eq : (box36647_8_gram108_run8.bind (run row36647Orientation.signs 5 0x72107254715470547083)) = box36647_8_gram108_run16 := by decide +kernel

private theorem box36647_8_gram108_run : box36647_8_gram107_left.bind (run row36647Orientation.signs 21 0x72107254715470547083874240518041502182a642a681a621a67495a165869495646154a45240515021) = box36647_8_gram108_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72107254715470547083874240518041502182a642a681a621a67495a165869495646154a45240515021 box36647_8_gram108_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470547083874240518041502182a642a681a621a6 box36647_8_gram108_run8_eq (box36647_8_gram108_run16_eq))

def box36647_8_gram108 : Tree 11 := .close 21 0x72107254715470547083874240518041502182a642a681a621a67495a165869495646154a45240515021
private theorem box36647_8_gram108_checked : box36647_8_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram108_run (by decide +kernel)

private def box36647_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram107_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_8_gram109_run0 : Option (Grid 11) := box36647_8_gram109_run0Rows.map Grid.ofRows
private theorem box36647_8_gram109_run0_eq : (box36647_8_gram107_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_8_gram109_run0 := by decide +kernel

private theorem box36647_8_gram109_run : box36647_8_gram107_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_8_gram109_run0 :=
  box36647_8_gram109_run0_eq

def box36647_8_gram109 : Tree 11 := .close 1 0x6541
private theorem box36647_8_gram109_checked : box36647_8_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram107_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram109_run (by decide +kernel)

def box36647_8_gram107 : Tree 11 := .split 3 0x216561544251 4 6 (-187344157529966) box36647_8_gram108 box36647_8_gram109
private theorem box36647_8_gram107_checked : box36647_8_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram106_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram107_run box36647_8_gram107_left_eq box36647_8_gram107_right_eq box36647_8_gram108_checked box36647_8_gram109_checked

private def box36647_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram106_right.bind (run row36647Orientation.signs 8 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a67495956492542154a452645242a69564a45264524251))).map Grid.toRows)
private def box36647_8_gram110_run0 : Option (Grid 11) := box36647_8_gram110_run0Rows.map Grid.ofRows
private theorem box36647_8_gram110_run0_eq : (box36647_8_gram106_right.bind (run row36647Orientation.signs 8 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a67495956492542154a452645242a69564a45264524251)) = box36647_8_gram110_run0 := by decide +kernel

private def box36647_8_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram110_run0.bind (run row36647Orientation.signs 8 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a6749595649254))).map Grid.toRows)
private def box36647_8_gram110_run8 : Option (Grid 11) := box36647_8_gram110_run8Rows.map Grid.ofRows
private theorem box36647_8_gram110_run8_eq : (box36647_8_gram110_run0.bind (run row36647Orientation.signs 8 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a6749595649254)) = box36647_8_gram110_run8 := by decide +kernel

private def box36647_8_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram110_run8.bind (run row36647Orientation.signs 8 0x6497749676947654749264527432324043a842a6925472547492a452))).map Grid.toRows)
private def box36647_8_gram110_run16 : Option (Grid 11) := box36647_8_gram110_run16Rows.map Grid.ofRows
private theorem box36647_8_gram110_run16_eq : (box36647_8_gram110_run8.bind (run row36647Orientation.signs 8 0x6497749676947654749264527432324043a842a6925472547492a452)) = box36647_8_gram110_run16 := by decide +kernel

private def box36647_8_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram110_run16.bind (run row36647Orientation.signs 6 0x649774967694765474926452))).map Grid.toRows)
private def box36647_8_gram110_run24 : Option (Grid 11) := box36647_8_gram110_run24Rows.map Grid.ofRows
private theorem box36647_8_gram110_run24_eq : (box36647_8_gram110_run16.bind (run row36647Orientation.signs 6 0x649774967694765474926452)) = box36647_8_gram110_run24 := by decide +kernel

private theorem box36647_8_gram110_run : box36647_8_gram106_right.bind (run row36647Orientation.signs 30 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a67495956492542154a452645242a69564a45264524251) = box36647_8_gram110_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a67495956492542154a452645242a69564a45264524251 box36647_8_gram110_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a6749595649254 box36647_8_gram110_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x6497749676947654749264527432324043a842a6925472547492a452 box36647_8_gram110_run16_eq (box36647_8_gram110_run24_eq)))

def box36647_8_gram110 : Tree 11 := .close 30 0x6497749676947654749264527432324043a842a6925472547492a452a3424051502143a842a67495956492542154a452645242a69564a45264524251
private theorem box36647_8_gram110_checked : box36647_8_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram110_run (by decide +kernel)

def box36647_8_gram106 : Tree 11 := .split 15 0x321042a6a4523120321042a6a452312042a62154a45242a6a465a2656152 4 5 (59235188271882) box36647_8_gram107 box36647_8_gram110
private theorem box36647_8_gram106_checked : box36647_8_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram98_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram106_run box36647_8_gram106_left_eq box36647_8_gram106_right_eq box36647_8_gram107_checked box36647_8_gram110_checked

def box36647_8_gram98 : Tree 11 := .split 3 0x425121656152 5 6 (84480884863232) box36647_8_gram99 box36647_8_gram106
private theorem box36647_8_gram98_checked : box36647_8_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram88_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram98_run box36647_8_gram98_left_eq box36647_8_gram98_right_eq box36647_8_gram99_checked box36647_8_gram106_checked

def box36647_8_gram88 : Tree 11 := .split 6 0x21a661949154a49686949564 5 6 (71858036567557) box36647_8_gram89 box36647_8_gram98
private theorem box36647_8_gram88_checked : box36647_8_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram88_run box36647_8_gram88_left_eq box36647_8_gram88_right_eq box36647_8_gram89_checked box36647_8_gram98_checked

private def box36647_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram87_right.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265426561526542425142a621a661949864))).map Grid.toRows)
private def box36647_8_gram111_run0 : Option (Grid 11) := box36647_8_gram111_run0Rows.map Grid.ofRows
private theorem box36647_8_gram111_run0_eq : (box36647_8_gram87_right.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265426561526542425142a621a661949864)) = box36647_8_gram111_run0 := by decide +kernel

private def box36647_8_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run0.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265))).map Grid.toRows)
private def box36647_8_gram111_run8 : Option (Grid 11) := box36647_8_gram111_run8Rows.map Grid.ofRows
private theorem box36647_8_gram111_run8_eq : (box36647_8_gram111_run0.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265)) = box36647_8_gram111_run8 := by decide +kernel

private def box36647_8_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run8.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a45261526542))).map Grid.toRows)
private def box36647_8_gram111_run16 : Option (Grid 11) := box36647_8_gram111_run16Rows.map Grid.ofRows
private theorem box36647_8_gram111_run16_eq : (box36647_8_gram111_run8.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a45261526542)) = box36647_8_gram111_run16 := by decide +kernel

private def box36647_8_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run16.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194))).map Grid.toRows)
private def box36647_8_gram111_run24 : Option (Grid 11) := box36647_8_gram111_run24Rows.map Grid.ofRows
private theorem box36647_8_gram111_run24_eq : (box36647_8_gram111_run16.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194)) = box36647_8_gram111_run24 := by decide +kernel

private def box36647_8_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run24.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251))).map Grid.toRows)
private def box36647_8_gram111_run32 : Option (Grid 11) := box36647_8_gram111_run32Rows.map Grid.ofRows
private theorem box36647_8_gram111_run32_eq : (box36647_8_gram111_run24.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251)) = box36647_8_gram111_run32 := by decide +kernel

private def box36647_8_gram111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run32.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a462))).map Grid.toRows)
private def box36647_8_gram111_run40 : Option (Grid 11) := box36647_8_gram111_run40Rows.map Grid.ofRows
private theorem box36647_8_gram111_run40_eq : (box36647_8_gram111_run32.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a462)) = box36647_8_gram111_run40 := by decide +kernel

private def box36647_8_gram111_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run40.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265))).map Grid.toRows)
private def box36647_8_gram111_run48 : Option (Grid 11) := box36647_8_gram111_run48Rows.map Grid.ofRows
private theorem box36647_8_gram111_run48_eq : (box36647_8_gram111_run40.bind (run row36647Orientation.signs 8 0x72107154705470838792749280929842904182a982a6a2654265)) = box36647_8_gram111_run48 := by decide +kernel

private def box36647_8_gram111_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram111_run48.bind (run row36647Orientation.signs 5 0x72107154705470838792))).map Grid.toRows)
private def box36647_8_gram111_run56 : Option (Grid 11) := box36647_8_gram111_run56Rows.map Grid.ofRows
private theorem box36647_8_gram111_run56_eq : (box36647_8_gram111_run48.bind (run row36647Orientation.signs 5 0x72107154705470838792)) = box36647_8_gram111_run56 := by decide +kernel

private theorem box36647_8_gram111_run : box36647_8_gram87_right.bind (run row36647Orientation.signs 61 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265426561526542425142a621a661949864) = box36647_8_gram111_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265426561526542425142a621a661949864 box36647_8_gram111_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265 box36647_8_gram111_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a45261526542 box36647_8_gram111_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194 box36647_8_gram111_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251 box36647_8_gram111_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a462 box36647_8_gram111_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x72107154705470838792749280929842904182a982a6a2654265 box36647_8_gram111_run48_eq (box36647_8_gram111_run56_eq)))))))

def box36647_8_gram111 : Tree 11 := .close 61 0x72107154705470838792749280929842904182a982a6a2654265a964986492649164925472547492a4625462a45261524052654286a192514251405195415021a2654265216586a48194916491546154a4625462a4526152654242514265956454626542425121a6a265426561526542425142a621a661949864
private theorem box36647_8_gram111_checked : box36647_8_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram111_run (by decide +kernel)

def box36647_8_gram87 : Tree 11 := .split 7 0x615221a6615221a6619491549564 4 6 (-172840822932960) box36647_8_gram88 box36647_8_gram111
theorem box36647_8_gram87_checked : box36647_8_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram87_run box36647_8_gram87_left_eq box36647_8_gram87_right_eq box36647_8_gram88_checked box36647_8_gram111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
