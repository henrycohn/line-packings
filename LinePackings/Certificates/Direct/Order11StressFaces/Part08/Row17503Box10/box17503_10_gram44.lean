module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram43_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5))).map Grid.toRows)
private def box17503_10_gram44_run0 : Option (Grid 11) := box17503_10_gram44_run0Rows.map Grid.ofRows
private theorem box17503_10_gram44_run0_eq : (box17503_10_gram43_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5)) = box17503_10_gram44_run0 := by decide +kernel

private def box17503_10_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram44_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_10_gram44_run8 : Option (Grid 11) := box17503_10_gram44_run8Rows.map Grid.ofRows
private theorem box17503_10_gram44_run8_eq : (box17503_10_gram44_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_10_gram44_run8 := by decide +kernel

private theorem box17503_10_gram44_run : box17503_10_gram43_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28584a5) = box17503_10_gram44_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28584a5 box17503_10_gram44_run0_eq (box17503_10_gram44_run8_eq)

private def box17503_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram44_run8 0 0 1 8 (150338341237739) false).map Grid.toRows)
private def box17503_10_gram44_left : Option (Grid 11) := box17503_10_gram44_leftRows.map Grid.ofRows
private theorem box17503_10_gram44_left_eq : splitChild? row17503Orientation.signs box17503_10_gram44_run8 0 0 1 8 (150338341237739) false = box17503_10_gram44_left := by decide +kernel

private def box17503_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram44_run8 0 0 1 8 (150338341237739) true).map Grid.toRows)
private def box17503_10_gram44_right : Option (Grid 11) := box17503_10_gram44_rightRows.map Grid.ofRows
private theorem box17503_10_gram44_right_eq : splitChild? row17503Orientation.signs box17503_10_gram44_run8 0 0 1 8 (150338341237739) true = box17503_10_gram44_right := by decide +kernel

private def box17503_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram44_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_10_gram45_run0 : Option (Grid 11) := box17503_10_gram45_run0Rows.map Grid.ofRows
private theorem box17503_10_gram45_run0_eq : (box17503_10_gram44_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_10_gram45_run0 := by decide +kernel

private theorem box17503_10_gram45_run : box17503_10_gram44_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_10_gram45_run0 :=
  box17503_10_gram45_run0_eq

private def box17503_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram45_run0 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram45_left : Option (Grid 11) := box17503_10_gram45_leftRows.map Grid.ofRows
private theorem box17503_10_gram45_left_eq : splitChild? row17503Orientation.signs box17503_10_gram45_run0 0 0 1 10 (23591716447107) false = box17503_10_gram45_left := by decide +kernel

private def box17503_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram45_run0 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram45_right : Option (Grid 11) := box17503_10_gram45_rightRows.map Grid.ofRows
private theorem box17503_10_gram45_right_eq : splitChild? row17503Orientation.signs box17503_10_gram45_run0 0 0 1 10 (23591716447107) true = box17503_10_gram45_right := by decide +kernel

private def box17503_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram45_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_10_gram46_run0 : Option (Grid 11) := box17503_10_gram46_run0Rows.map Grid.ofRows
private theorem box17503_10_gram46_run0_eq : (box17503_10_gram45_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_10_gram46_run0 := by decide +kernel

private theorem box17503_10_gram46_run : box17503_10_gram45_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_10_gram46_run0 :=
  box17503_10_gram46_run0_eq

private def box17503_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram46_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram46_left : Option (Grid 11) := box17503_10_gram46_leftRows.map Grid.ofRows
private theorem box17503_10_gram46_left_eq : splitChild? row17503Orientation.signs box17503_10_gram46_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram46_left := by decide +kernel

private def box17503_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram46_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram46_right : Option (Grid 11) := box17503_10_gram46_rightRows.map Grid.ofRows
private theorem box17503_10_gram46_right_eq : splitChild? row17503Orientation.signs box17503_10_gram46_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram46_right := by decide +kernel

private def box17503_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram46_left.bind (run row17503Orientation.signs 8 0x53a8a3419276518397a14381a98484a1))).map Grid.toRows)
private def box17503_10_gram47_run0 : Option (Grid 11) := box17503_10_gram47_run0Rows.map Grid.ofRows
private theorem box17503_10_gram47_run0_eq : (box17503_10_gram46_left.bind (run row17503Orientation.signs 8 0x53a8a3419276518397a14381a98484a1)) = box17503_10_gram47_run0 := by decide +kernel

private theorem box17503_10_gram47_run : box17503_10_gram46_left.bind (run row17503Orientation.signs 8 0x53a8a3419276518397a14381a98484a1) = box17503_10_gram47_run0 :=
  box17503_10_gram47_run0_eq

private def box17503_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram47_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram47_left : Option (Grid 11) := box17503_10_gram47_leftRows.map Grid.ofRows
private theorem box17503_10_gram47_left_eq : splitChild? row17503Orientation.signs box17503_10_gram47_run0 0 0 1 8 (126034387028458) false = box17503_10_gram47_left := by decide +kernel

private def box17503_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram47_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram47_right : Option (Grid 11) := box17503_10_gram47_rightRows.map Grid.ofRows
private theorem box17503_10_gram47_right_eq : splitChild? row17503Orientation.signs box17503_10_gram47_run0 0 0 1 8 (126034387028458) true = box17503_10_gram47_right := by decide +kernel

private def box17503_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram47_left.bind (run row17503Orientation.signs 8 0xa152a29121802130321021a951a85187a9849184758387a184a18031))).map Grid.toRows)
private def box17503_10_gram48_run0 : Option (Grid 11) := box17503_10_gram48_run0Rows.map Grid.ofRows
private theorem box17503_10_gram48_run0_eq : (box17503_10_gram47_left.bind (run row17503Orientation.signs 8 0xa152a29121802130321021a951a85187a9849184758387a184a18031)) = box17503_10_gram48_run0 := by decide +kernel

private def box17503_10_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram48_run0.bind (run row17503Orientation.signs 6 0xa152a29121802130321021a9))).map Grid.toRows)
private def box17503_10_gram48_run8 : Option (Grid 11) := box17503_10_gram48_run8Rows.map Grid.ofRows
private theorem box17503_10_gram48_run8_eq : (box17503_10_gram48_run0.bind (run row17503Orientation.signs 6 0xa152a29121802130321021a9)) = box17503_10_gram48_run8 := by decide +kernel

private theorem box17503_10_gram48_run : box17503_10_gram47_left.bind (run row17503Orientation.signs 14 0xa152a29121802130321021a951a85187a9849184758387a184a18031) = box17503_10_gram48_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa152a29121802130321021a951a85187a9849184758387a184a18031 box17503_10_gram48_run0_eq (box17503_10_gram48_run8_eq)

def box17503_10_gram48 : Tree 11 := .close 14 0xa152a29121802130321021a951a85187a9849184758387a184a18031
private theorem box17503_10_gram48_checked : box17503_10_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram48_run (by decide +kernel)

private def box17503_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram47_right.bind (run row17503Orientation.signs 8 0x75a887a5a041903175a851a887a5a9849384918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram49_run0 : Option (Grid 11) := box17503_10_gram49_run0Rows.map Grid.ofRows
private theorem box17503_10_gram49_run0_eq : (box17503_10_gram47_right.bind (run row17503Orientation.signs 8 0x75a887a5a041903175a851a887a5a9849384918487a3518384a1a381a0818031)) = box17503_10_gram49_run0 := by decide +kernel

private def box17503_10_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram49_run0.bind (run row17503Orientation.signs 8 0x75a887a5a041903175a851a887a5a984))).map Grid.toRows)
private def box17503_10_gram49_run8 : Option (Grid 11) := box17503_10_gram49_run8Rows.map Grid.ofRows
private theorem box17503_10_gram49_run8_eq : (box17503_10_gram49_run0.bind (run row17503Orientation.signs 8 0x75a887a5a041903175a851a887a5a984)) = box17503_10_gram49_run8 := by decide +kernel

private theorem box17503_10_gram49_run : box17503_10_gram47_right.bind (run row17503Orientation.signs 16 0x75a887a5a041903175a851a887a5a9849384918487a3518384a1a381a0818031) = box17503_10_gram49_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x75a887a5a041903175a851a887a5a9849384918487a3518384a1a381a0818031 box17503_10_gram49_run0_eq (box17503_10_gram49_run8_eq)

private def box17503_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram49_run8 0 0 1 10 (11066392646450) false).map Grid.toRows)
private def box17503_10_gram49_left : Option (Grid 11) := box17503_10_gram49_leftRows.map Grid.ofRows
private theorem box17503_10_gram49_left_eq : splitChild? row17503Orientation.signs box17503_10_gram49_run8 0 0 1 10 (11066392646450) false = box17503_10_gram49_left := by decide +kernel

private def box17503_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram49_run8 0 0 1 10 (11066392646450) true).map Grid.toRows)
private def box17503_10_gram49_right : Option (Grid 11) := box17503_10_gram49_rightRows.map Grid.ofRows
private theorem box17503_10_gram49_right_eq : splitChild? row17503Orientation.signs box17503_10_gram49_run8 0 0 1 10 (11066392646450) true = box17503_10_gram49_right := by decide +kernel

private def box17503_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram49_left.bind (run row17503Orientation.signs 8 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a187a175a184a172a170a1a381a941a041))).map Grid.toRows)
private def box17503_10_gram50_run0 : Option (Grid 11) := box17503_10_gram50_run0Rows.map Grid.ofRows
private theorem box17503_10_gram50_run0_eq : (box17503_10_gram49_left.bind (run row17503Orientation.signs 8 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a187a175a184a172a170a1a381a941a041)) = box17503_10_gram50_run0 := by decide +kernel

private def box17503_10_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram50_run0.bind (run row17503Orientation.signs 8 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a1))).map Grid.toRows)
private def box17503_10_gram50_run8 : Option (Grid 11) := box17503_10_gram50_run8Rows.map Grid.ofRows
private theorem box17503_10_gram50_run8_eq : (box17503_10_gram50_run0.bind (run row17503Orientation.signs 8 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a1)) = box17503_10_gram50_run8 := by decide +kernel

private def box17503_10_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram50_run8.bind (run row17503Orientation.signs 7 0xa2512180823021305120a2103210))).map Grid.toRows)
private def box17503_10_gram50_run16 : Option (Grid 11) := box17503_10_gram50_run16Rows.map Grid.ofRows
private theorem box17503_10_gram50_run16_eq : (box17503_10_gram50_run8.bind (run row17503Orientation.signs 7 0xa2512180823021305120a2103210)) = box17503_10_gram50_run16 := by decide +kernel

private theorem box17503_10_gram50_run : box17503_10_gram49_left.bind (run row17503Orientation.signs 23 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a187a175a184a172a170a1a381a941a041) = box17503_10_gram50_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a187a175a184a172a170a1a381a941a041 box17503_10_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a1 box17503_10_gram50_run8_eq (box17503_10_gram50_run16_eq))

def box17503_10_gram50 : Tree 11 := .close 23 0xa2512180823021305120a210321021a950a85187927687a5a984a07397a187a175a184a172a170a1a381a941a041
private theorem box17503_10_gram50_checked : box17503_10_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram50_run (by decide +kernel)

private def box17503_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram49_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a07397a184a172a190a170a140a1a081a941))).map Grid.toRows)
private def box17503_10_gram51_run0 : Option (Grid 11) := box17503_10_gram51_run0Rows.map Grid.ofRows
private theorem box17503_10_gram51_run0_eq : (box17503_10_gram49_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a07397a184a172a190a170a140a1a081a941)) = box17503_10_gram51_run0 := by decide +kernel

private def box17503_10_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram51_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a073))).map Grid.toRows)
private def box17503_10_gram51_run8 : Option (Grid 11) := box17503_10_gram51_run8Rows.map Grid.ofRows
private theorem box17503_10_gram51_run8_eq : (box17503_10_gram51_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a073)) = box17503_10_gram51_run8 := by decide +kernel

private def box17503_10_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram51_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a2518231a980))).map Grid.toRows)
private def box17503_10_gram51_run16 : Option (Grid 11) := box17503_10_gram51_run16Rows.map Grid.ofRows
private theorem box17503_10_gram51_run16_eq : (box17503_10_gram51_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a2518231a980)) = box17503_10_gram51_run16 := by decide +kernel

private theorem box17503_10_gram51_run : box17503_10_gram49_right.bind (run row17503Orientation.signs 23 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a07397a184a172a190a170a140a1a081a941) = box17503_10_gram51_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a07397a184a172a190a170a140a1a081a941 box17503_10_gram51_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a073 box17503_10_gram51_run8_eq (box17503_10_gram51_run16_eq))

def box17503_10_gram51 : Tree 11 := .close 23 0x21a77296a28592a1a2518231a9802130321021a951a89276a9849084a07397a184a172a190a170a140a1a081a941
private theorem box17503_10_gram51_checked : box17503_10_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram51_run (by decide +kernel)

def box17503_10_gram49 : Tree 11 := .split 16 0x75a887a5a041903175a851a887a5a9849384918487a3518384a1a381a0818031 1 10 (11066392646450) box17503_10_gram50 box17503_10_gram51
private theorem box17503_10_gram49_checked : box17503_10_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram49_run box17503_10_gram49_left_eq box17503_10_gram49_right_eq box17503_10_gram50_checked box17503_10_gram51_checked

def box17503_10_gram47 : Tree 11 := .split 8 0x53a8a3419276518397a14381a98484a1 1 8 (126034387028458) box17503_10_gram48 box17503_10_gram49
private theorem box17503_10_gram47_checked : box17503_10_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram47_run box17503_10_gram47_left_eq box17503_10_gram47_right_eq box17503_10_gram48_checked box17503_10_gram49_checked

private def box17503_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram46_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a12130321021a8a38782a5a285a984708387a184a182a1))).map Grid.toRows)
private def box17503_10_gram52_run0 : Option (Grid 11) := box17503_10_gram52_run0Rows.map Grid.ofRows
private theorem box17503_10_gram52_run0_eq : (box17503_10_gram46_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a12130321021a8a38782a5a285a984708387a184a182a1)) = box17503_10_gram52_run0 := by decide +kernel

private def box17503_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram52_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a12130321021a8))).map Grid.toRows)
private def box17503_10_gram52_run8 : Option (Grid 11) := box17503_10_gram52_run8Rows.map Grid.ofRows
private theorem box17503_10_gram52_run8_eq : (box17503_10_gram52_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a12130321021a8)) = box17503_10_gram52_run8 := by decide +kernel

private def box17503_10_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram52_run8.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_10_gram52_run16 : Option (Grid 11) := box17503_10_gram52_run16Rows.map Grid.ofRows
private theorem box17503_10_gram52_run16_eq : (box17503_10_gram52_run8.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_10_gram52_run16 := by decide +kernel

private theorem box17503_10_gram52_run : box17503_10_gram46_right.bind (run row17503Orientation.signs 19 0xa21021a99276a285a07397a182a172a12130321021a8a38782a5a285a984708387a184a182a1) = box17503_10_gram52_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a285a07397a182a172a12130321021a8a38782a5a285a984708387a184a182a1 box17503_10_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a285a07397a182a172a12130321021a8 box17503_10_gram52_run8_eq (box17503_10_gram52_run16_eq))

def box17503_10_gram52 : Tree 11 := .close 19 0xa21021a99276a285a07397a182a172a12130321021a8a38782a5a285a984708387a184a182a1
private theorem box17503_10_gram52_checked : box17503_10_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram52_run (by decide +kernel)

def box17503_10_gram46 : Tree 11 := .split 1 0x72a1 8 10 (-173895602054987) box17503_10_gram47 box17503_10_gram52
private theorem box17503_10_gram46_checked : box17503_10_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram46_run box17503_10_gram46_left_eq box17503_10_gram46_right_eq box17503_10_gram47_checked box17503_10_gram52_checked

private def box17503_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram45_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_10_gram53_run0 : Option (Grid 11) := box17503_10_gram53_run0Rows.map Grid.ofRows
private theorem box17503_10_gram53_run0_eq : (box17503_10_gram45_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_10_gram53_run0 := by decide +kernel

private theorem box17503_10_gram53_run : box17503_10_gram45_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_10_gram53_run0 :=
  box17503_10_gram53_run0_eq

private def box17503_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram53_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram53_left : Option (Grid 11) := box17503_10_gram53_leftRows.map Grid.ofRows
private theorem box17503_10_gram53_left_eq : splitChild? row17503Orientation.signs box17503_10_gram53_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram53_left := by decide +kernel

private def box17503_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram53_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram53_right : Option (Grid 11) := box17503_10_gram53_rightRows.map Grid.ofRows
private theorem box17503_10_gram53_right_eq : splitChild? row17503Orientation.signs box17503_10_gram53_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram53_right := by decide +kernel

private theorem box17503_10_gram54_run : box17503_10_gram53_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram53_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram53_left

private def box17503_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram53_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram54_left : Option (Grid 11) := box17503_10_gram54_leftRows.map Grid.ofRows
private theorem box17503_10_gram54_left_eq : splitChild? row17503Orientation.signs box17503_10_gram53_left 0 0 1 8 (126034387028458) false = box17503_10_gram54_left := by decide +kernel

private def box17503_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram53_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram54_right : Option (Grid 11) := box17503_10_gram54_rightRows.map Grid.ofRows
private theorem box17503_10_gram54_right_eq : splitChild? row17503Orientation.signs box17503_10_gram53_left 0 0 1 8 (126034387028458) true = box17503_10_gram54_right := by decide +kernel

private def box17503_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram54_left.bind (run row17503Orientation.signs 8 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a98491847183518387a184a1a081408187318031))).map Grid.toRows)
private def box17503_10_gram55_run0 : Option (Grid 11) := box17503_10_gram55_run0Rows.map Grid.ofRows
private theorem box17503_10_gram55_run0_eq : (box17503_10_gram54_left.bind (run row17503Orientation.signs 8 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a98491847183518387a184a1a081408187318031)) = box17503_10_gram55_run0 := by decide +kernel

private def box17503_10_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram55_run0.bind (run row17503Orientation.signs 8 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a9849184))).map Grid.toRows)
private def box17503_10_gram55_run8 : Option (Grid 11) := box17503_10_gram55_run8Rows.map Grid.ofRows
private theorem box17503_10_gram55_run8_eq : (box17503_10_gram55_run0.bind (run row17503Orientation.signs 8 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a9849184)) = box17503_10_gram55_run8 := by decide +kernel

private def box17503_10_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram55_run8.bind (run row17503Orientation.signs 8 0xa9805187908475a1908184a0518787a5a073))).map Grid.toRows)
private def box17503_10_gram55_run16 : Option (Grid 11) := box17503_10_gram55_run16Rows.map Grid.ofRows
private theorem box17503_10_gram55_run16_eq : (box17503_10_gram55_run8.bind (run row17503Orientation.signs 8 0xa9805187908475a1908184a0518787a5a073)) = box17503_10_gram55_run16 := by decide +kernel

private def box17503_10_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram55_run16.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_10_gram55_run24 : Option (Grid 11) := box17503_10_gram55_run24Rows.map Grid.ofRows
private theorem box17503_10_gram55_run24_eq : (box17503_10_gram55_run16.bind (run row17503Orientation.signs 1 0xa980)) = box17503_10_gram55_run24 := by decide +kernel

private theorem box17503_10_gram55_run : box17503_10_gram54_left.bind (run row17503Orientation.signs 25 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a98491847183518387a184a1a081408187318031) = box17503_10_gram55_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a98491847183518387a184a1a081408187318031 box17503_10_gram55_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a9849184 box17503_10_gram55_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa9805187908475a1908184a0518787a5a073 box17503_10_gram55_run16_eq (box17503_10_gram55_run24_eq)))

private def box17503_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram55_run24 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram55_left : Option (Grid 11) := box17503_10_gram55_leftRows.map Grid.ofRows
private theorem box17503_10_gram55_left_eq : splitChild? row17503Orientation.signs box17503_10_gram55_run24 0 0 1 10 (36117040247763) false = box17503_10_gram55_left := by decide +kernel

private def box17503_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram55_run24 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram55_right : Option (Grid 11) := box17503_10_gram55_rightRows.map Grid.ofRows
private theorem box17503_10_gram55_right_eq : splitChild? row17503Orientation.signs box17503_10_gram55_run24 0 0 1 10 (36117040247763) true = box17503_10_gram55_right := by decide +kernel

private def box17503_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram55_left.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a297a187a184a172a142a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram56_run0 : Option (Grid 11) := box17503_10_gram56_run0Rows.map Grid.ofRows
private theorem box17503_10_gram56_run0_eq : (box17503_10_gram55_left.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a297a187a184a172a142a140a1a381a081)) = box17503_10_gram56_run0 := by decide +kernel

private def box17503_10_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram56_run0.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a2))).map Grid.toRows)
private def box17503_10_gram56_run8 : Option (Grid 11) := box17503_10_gram56_run8Rows.map Grid.ofRows
private theorem box17503_10_gram56_run8_eq : (box17503_10_gram56_run0.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a2)) = box17503_10_gram56_run8 := by decide +kernel

private def box17503_10_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram56_run8.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a2818271a251a98021808240213042103210))).map Grid.toRows)
private def box17503_10_gram56_run16 : Option (Grid 11) := box17503_10_gram56_run16Rows.map Grid.ofRows
private theorem box17503_10_gram56_run16_eq : (box17503_10_gram56_run8.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a2818271a251a98021808240213042103210)) = box17503_10_gram56_run16 := by decide +kernel

private def box17503_10_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram56_run16.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a281))).map Grid.toRows)
private def box17503_10_gram56_run24 : Option (Grid 11) := box17503_10_gram56_run24Rows.map Grid.ofRows
private theorem box17503_10_gram56_run24_eq : (box17503_10_gram56_run16.bind (run row17503Orientation.signs 8 0x50929582508292a182a190a1a291a281)) = box17503_10_gram56_run24 := by decide +kernel

private theorem box17503_10_gram56_run : box17503_10_gram55_left.bind (run row17503Orientation.signs 32 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a297a187a184a172a142a140a1a381a081) = box17503_10_gram56_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a297a187a184a172a142a140a1a381a081 box17503_10_gram56_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a2 box17503_10_gram56_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x50929582508292a182a190a1a291a2818271a251a98021808240213042103210 box17503_10_gram56_run16_eq (box17503_10_gram56_run24_eq)))

def box17503_10_gram56 : Tree 11 := .close 32 0x50929582508292a182a190a1a291a2818271a251a9802180824021304210321050a85187927621a591849084a07350a297a187a184a172a142a140a1a381a081
private theorem box17503_10_gram56_checked : box17503_10_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram56_run (by decide +kernel)

private def box17503_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram55_right.bind (run row17503Orientation.signs 8 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1a980518787a59184908475a184a1a081))).map Grid.toRows)
private def box17503_10_gram57_run0 : Option (Grid 11) := box17503_10_gram57_run0Rows.map Grid.ofRows
private theorem box17503_10_gram57_run0_eq : (box17503_10_gram55_right.bind (run row17503Orientation.signs 8 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1a980518787a59184908475a184a1a081)) = box17503_10_gram57_run0 := by decide +kernel

private def box17503_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram57_run0.bind (run row17503Orientation.signs 8 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1))).map Grid.toRows)
private def box17503_10_gram57_run8 : Option (Grid 11) := box17503_10_gram57_run8Rows.map Grid.ofRows
private theorem box17503_10_gram57_run8_eq : (box17503_10_gram57_run0.bind (run row17503Orientation.signs 8 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1)) = box17503_10_gram57_run8 := by decide +kernel

private def box17503_10_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram57_run8.bind (run row17503Orientation.signs 8 0x927692a17281a25121802130321021a99276a251725121a95187))).map Grid.toRows)
private def box17503_10_gram57_run16 : Option (Grid 11) := box17503_10_gram57_run16Rows.map Grid.ofRows
private theorem box17503_10_gram57_run16_eq : (box17503_10_gram57_run8.bind (run row17503Orientation.signs 8 0x927692a17281a25121802130321021a99276a251725121a95187)) = box17503_10_gram57_run16 := by decide +kernel

private def box17503_10_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram57_run16.bind (run row17503Orientation.signs 5 0x927692a17281a2512180))).map Grid.toRows)
private def box17503_10_gram57_run24 : Option (Grid 11) := box17503_10_gram57_run24Rows.map Grid.ofRows
private theorem box17503_10_gram57_run24_eq : (box17503_10_gram57_run16.bind (run row17503Orientation.signs 5 0x927692a17281a2512180)) = box17503_10_gram57_run24 := by decide +kernel

private theorem box17503_10_gram57_run : box17503_10_gram55_right.bind (run row17503Orientation.signs 29 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1a980518787a59184908475a184a1a081) = box17503_10_gram57_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1a980518787a59184908475a184a1a081 box17503_10_gram57_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1 box17503_10_gram57_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927692a17281a25121802130321021a99276a251725121a95187 box17503_10_gram57_run16_eq (box17503_10_gram57_run24_eq)))

def box17503_10_gram57 : Tree 11 := .close 29 0x927692a17281a25121802130321021a99276a251725121a95187927675a1a2517251518787a597a175a1a980518787a59184908475a184a1a081
private theorem box17503_10_gram57_checked : box17503_10_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram57_run (by decide +kernel)

def box17503_10_gram55 : Tree 11 := .split 25 0xa9805187908475a1908184a0518787a5a07390a1a3817081904175a8a387a98491847183518387a184a1a081408187318031 1 10 (36117040247763) box17503_10_gram56 box17503_10_gram57
private theorem box17503_10_gram55_checked : box17503_10_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram55_run box17503_10_gram55_left_eq box17503_10_gram55_right_eq box17503_10_gram56_checked box17503_10_gram57_checked

private def box17503_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram54_right.bind (run row17503Orientation.signs 8 0x4031a9849184908384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram58_run0 : Option (Grid 11) := box17503_10_gram58_run0Rows.map Grid.ofRows
private theorem box17503_10_gram58_run0_eq : (box17503_10_gram54_right.bind (run row17503Orientation.signs 8 0x4031a9849184908384a193814381a0818031)) = box17503_10_gram58_run0 := by decide +kernel

private def box17503_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram58_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_10_gram58_run8 : Option (Grid 11) := box17503_10_gram58_run8Rows.map Grid.ofRows
private theorem box17503_10_gram58_run8_eq : (box17503_10_gram58_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_10_gram58_run8 := by decide +kernel

private theorem box17503_10_gram58_run : box17503_10_gram54_right.bind (run row17503Orientation.signs 9 0x4031a9849184908384a193814381a0818031) = box17503_10_gram58_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4031a9849184908384a193814381a0818031 box17503_10_gram58_run0_eq (box17503_10_gram58_run8_eq)

private def box17503_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram58_run8 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram58_left : Option (Grid 11) := box17503_10_gram58_leftRows.map Grid.ofRows
private theorem box17503_10_gram58_left_eq : splitChild? row17503Orientation.signs box17503_10_gram58_run8 0 0 1 10 (36117040247763) false = box17503_10_gram58_left := by decide +kernel

private def box17503_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram58_run8 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram58_right : Option (Grid 11) := box17503_10_gram58_rightRows.map Grid.ofRows
private theorem box17503_10_gram58_right_eq : splitChild? row17503Orientation.signs box17503_10_gram58_run8 0 0 1 10 (36117040247763) true = box17503_10_gram58_right := by decide +kernel

private def box17503_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram58_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1a9809184908484a172a190a140a1a041))).map Grid.toRows)
private def box17503_10_gram59_run0 : Option (Grid 11) := box17503_10_gram59_run0Rows.map Grid.ofRows
private theorem box17503_10_gram59_run0_eq : (box17503_10_gram58_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1a9809184908484a172a190a140a1a041)) = box17503_10_gram59_run0 := by decide +kernel

private def box17503_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram59_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1))).map Grid.toRows)
private def box17503_10_gram59_run8 : Option (Grid 11) := box17503_10_gram59_run8Rows.map Grid.ofRows
private theorem box17503_10_gram59_run8_eq : (box17503_10_gram59_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1)) = box17503_10_gram59_run8 := by decide +kernel

private def box17503_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram59_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276))).map Grid.toRows)
private def box17503_10_gram59_run16 : Option (Grid 11) := box17503_10_gram59_run16Rows.map Grid.ofRows
private theorem box17503_10_gram59_run16_eq : (box17503_10_gram59_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276)) = box17503_10_gram59_run16 := by decide +kernel

private def box17503_10_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram59_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_10_gram59_run24 : Option (Grid 11) := box17503_10_gram59_run24Rows.map Grid.ofRows
private theorem box17503_10_gram59_run24_eq : (box17503_10_gram59_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_10_gram59_run24 := by decide +kernel

private theorem box17503_10_gram59_run : box17503_10_gram58_left.bind (run row17503Orientation.signs 25 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1a9809184908484a172a190a140a1a041) = box17503_10_gram59_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1a9809184908484a172a190a140a1a041 box17503_10_gram59_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1 box17503_10_gram59_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182312130321021a99276 box17503_10_gram59_run16_eq (box17503_10_gram59_run24_eq)))

def box17503_10_gram59 : Tree 11 := .close 25 0x21a77296a28592a182312130321021a9927672a1a9802130321021a9927697a190a1a9809184908484a172a190a140a1a041
private theorem box17503_10_gram59_checked : box17503_10_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram59_run (by decide +kernel)

private def box17503_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram58_right.bind (run row17503Orientation.signs 8 0x619490a164a975a1a980518390a175a853a8918487a184a172a1a081))).map Grid.toRows)
private def box17503_10_gram60_run0 : Option (Grid 11) := box17503_10_gram60_run0Rows.map Grid.ofRows
private theorem box17503_10_gram60_run0_eq : (box17503_10_gram58_right.bind (run row17503Orientation.signs 8 0x619490a164a975a1a980518390a175a853a8918487a184a172a1a081)) = box17503_10_gram60_run0 := by decide +kernel

private def box17503_10_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram60_run0.bind (run row17503Orientation.signs 6 0x619490a164a975a1a9805183))).map Grid.toRows)
private def box17503_10_gram60_run8 : Option (Grid 11) := box17503_10_gram60_run8Rows.map Grid.ofRows
private theorem box17503_10_gram60_run8_eq : (box17503_10_gram60_run0.bind (run row17503Orientation.signs 6 0x619490a164a975a1a9805183)) = box17503_10_gram60_run8 := by decide +kernel

private theorem box17503_10_gram60_run : box17503_10_gram58_right.bind (run row17503Orientation.signs 14 0x619490a164a975a1a980518390a175a853a8918487a184a172a1a081) = box17503_10_gram60_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619490a164a975a1a980518390a175a853a8918487a184a172a1a081 box17503_10_gram60_run0_eq (box17503_10_gram60_run8_eq)

private def box17503_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram60_run8 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram60_left : Option (Grid 11) := box17503_10_gram60_leftRows.map Grid.ofRows
private theorem box17503_10_gram60_left_eq : splitChild? row17503Orientation.signs box17503_10_gram60_run8 0 0 8 10 (-186420925855644) false = box17503_10_gram60_left := by decide +kernel

private def box17503_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram60_run8 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram60_right : Option (Grid 11) := box17503_10_gram60_rightRows.map Grid.ofRows
private theorem box17503_10_gram60_right_eq : splitChild? row17503Orientation.signs box17503_10_gram60_run8 0 0 8 10 (-186420925855644) true = box17503_10_gram60_right := by decide +kernel

private def box17503_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram60_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a951a850a8a6979276918497a184a1a081a980))).map Grid.toRows)
private def box17503_10_gram61_run0 : Option (Grid 11) := box17503_10_gram61_run0Rows.map Grid.ofRows
private theorem box17503_10_gram61_run0_eq : (box17503_10_gram60_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a951a850a8a6979276918497a184a1a081a980)) = box17503_10_gram61_run0 := by decide +kernel

private def box17503_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram61_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a951a8))).map Grid.toRows)
private def box17503_10_gram61_run8 : Option (Grid 11) := box17503_10_gram61_run8Rows.map Grid.ofRows
private theorem box17503_10_gram61_run8_eq : (box17503_10_gram61_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a951a8)) = box17503_10_gram61_run8 := by decide +kernel

private theorem box17503_10_gram61_run : box17503_10_gram60_left.bind (run row17503Orientation.signs 16 0x605265a160a1a671512061a921a951a850a8a6979276918497a184a1a081a980) = box17503_10_gram61_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x605265a160a1a671512061a921a951a850a8a6979276918497a184a1a081a980 box17503_10_gram61_run0_eq (box17503_10_gram61_run8_eq)

def box17503_10_gram61 : Tree 11 := .close 16 0x605265a160a1a671512061a921a951a850a8a6979276918497a184a1a081a980
private theorem box17503_10_gram61_checked : box17503_10_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram61_run (by decide +kernel)

private def box17503_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram60_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25151a8518787a1))).map Grid.toRows)
private def box17503_10_gram62_run0 : Option (Grid 11) := box17503_10_gram62_run0Rows.map Grid.ofRows
private theorem box17503_10_gram62_run0_eq : (box17503_10_gram60_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a25151a8518787a1)) = box17503_10_gram62_run0 := by decide +kernel

private def box17503_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram62_run0.bind (run row17503Orientation.signs 4 0x2180213082103210))).map Grid.toRows)
private def box17503_10_gram62_run8 : Option (Grid 11) := box17503_10_gram62_run8Rows.map Grid.ofRows
private theorem box17503_10_gram62_run8_eq : (box17503_10_gram62_run0.bind (run row17503Orientation.signs 4 0x2180213082103210)) = box17503_10_gram62_run8 := by decide +kernel

private theorem box17503_10_gram62_run : box17503_10_gram60_right.bind (run row17503Orientation.signs 12 0x218021308210321021a9927697a172a1a25151a8518787a1) = box17503_10_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x218021308210321021a9927697a172a1a25151a8518787a1 box17503_10_gram62_run0_eq (box17503_10_gram62_run8_eq)

def box17503_10_gram62 : Tree 11 := .close 12 0x218021308210321021a9927697a172a1a25151a8518787a1
private theorem box17503_10_gram62_checked : box17503_10_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram62_run (by decide +kernel)

def box17503_10_gram60 : Tree 11 := .split 14 0x619490a164a975a1a980518390a175a853a8918487a184a172a1a081 8 10 (-186420925855644) box17503_10_gram61 box17503_10_gram62
private theorem box17503_10_gram60_checked : box17503_10_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram60_run box17503_10_gram60_left_eq box17503_10_gram60_right_eq box17503_10_gram61_checked box17503_10_gram62_checked

def box17503_10_gram58 : Tree 11 := .split 9 0x4031a9849184908384a193814381a0818031 1 10 (36117040247763) box17503_10_gram59 box17503_10_gram60
private theorem box17503_10_gram58_checked : box17503_10_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram58_run box17503_10_gram58_left_eq box17503_10_gram58_right_eq box17503_10_gram59_checked box17503_10_gram60_checked

def box17503_10_gram54 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram55 box17503_10_gram58
private theorem box17503_10_gram54_checked : box17503_10_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram54_run box17503_10_gram54_left_eq box17503_10_gram54_right_eq box17503_10_gram55_checked box17503_10_gram58_checked

private def box17503_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram53_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_10_gram63_run0 : Option (Grid 11) := box17503_10_gram63_run0Rows.map Grid.ofRows
private theorem box17503_10_gram63_run0_eq : (box17503_10_gram53_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_10_gram63_run0 := by decide +kernel

private theorem box17503_10_gram63_run : box17503_10_gram53_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_10_gram63_run0 :=
  box17503_10_gram63_run0_eq

private def box17503_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram63_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram63_left : Option (Grid 11) := box17503_10_gram63_leftRows.map Grid.ofRows
private theorem box17503_10_gram63_left_eq : splitChild? row17503Orientation.signs box17503_10_gram63_run0 0 0 1 8 (126034387028458) false = box17503_10_gram63_left := by decide +kernel

private def box17503_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram63_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram63_right : Option (Grid 11) := box17503_10_gram63_rightRows.map Grid.ofRows
private theorem box17503_10_gram63_right_eq : splitChild? row17503Orientation.signs box17503_10_gram63_run0 0 0 1 8 (126034387028458) true = box17503_10_gram63_right := by decide +kernel

private def box17503_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram63_left.bind (run row17503Orientation.signs 8 0xa08282a1a281218082a5a285a08550a282a1a0818031))).map Grid.toRows)
private def box17503_10_gram64_run0 : Option (Grid 11) := box17503_10_gram64_run0Rows.map Grid.ofRows
private theorem box17503_10_gram64_run0_eq : (box17503_10_gram63_left.bind (run row17503Orientation.signs 8 0xa08282a1a281218082a5a285a08550a282a1a0818031)) = box17503_10_gram64_run0 := by decide +kernel

private def box17503_10_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram64_run0.bind (run row17503Orientation.signs 3 0xa08282a1a281))).map Grid.toRows)
private def box17503_10_gram64_run8 : Option (Grid 11) := box17503_10_gram64_run8Rows.map Grid.ofRows
private theorem box17503_10_gram64_run8_eq : (box17503_10_gram64_run0.bind (run row17503Orientation.signs 3 0xa08282a1a281)) = box17503_10_gram64_run8 := by decide +kernel

private theorem box17503_10_gram64_run : box17503_10_gram63_left.bind (run row17503Orientation.signs 11 0xa08282a1a281218082a5a285a08550a282a1a0818031) = box17503_10_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa08282a1a281218082a5a285a08550a282a1a0818031 box17503_10_gram64_run0_eq (box17503_10_gram64_run8_eq)

def box17503_10_gram64 : Tree 11 := .close 11 0xa08282a1a281218082a5a285a08550a282a1a0818031
private theorem box17503_10_gram64_checked : box17503_10_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram64_run (by decide +kernel)

private def box17503_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram63_right.bind (run row17503Orientation.signs 8 0x70a887a59083875375a175a851a85183a0818031))).map Grid.toRows)
private def box17503_10_gram65_run0 : Option (Grid 11) := box17503_10_gram65_run0Rows.map Grid.ofRows
private theorem box17503_10_gram65_run0_eq : (box17503_10_gram63_right.bind (run row17503Orientation.signs 8 0x70a887a59083875375a175a851a85183a0818031)) = box17503_10_gram65_run0 := by decide +kernel

private def box17503_10_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram65_run0.bind (run row17503Orientation.signs 2 0x70a887a5))).map Grid.toRows)
private def box17503_10_gram65_run8 : Option (Grid 11) := box17503_10_gram65_run8Rows.map Grid.ofRows
private theorem box17503_10_gram65_run8_eq : (box17503_10_gram65_run0.bind (run row17503Orientation.signs 2 0x70a887a5)) = box17503_10_gram65_run8 := by decide +kernel

private theorem box17503_10_gram65_run : box17503_10_gram63_right.bind (run row17503Orientation.signs 10 0x70a887a59083875375a175a851a85183a0818031) = box17503_10_gram65_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x70a887a59083875375a175a851a85183a0818031 box17503_10_gram65_run0_eq (box17503_10_gram65_run8_eq)

private def box17503_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram65_run8 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram65_left : Option (Grid 11) := box17503_10_gram65_leftRows.map Grid.ofRows
private theorem box17503_10_gram65_left_eq : splitChild? row17503Orientation.signs box17503_10_gram65_run8 0 0 1 10 (36117040247763) false = box17503_10_gram65_left := by decide +kernel

private def box17503_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram65_run8 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram65_right : Option (Grid 11) := box17503_10_gram65_rightRows.map Grid.ofRows
private theorem box17503_10_gram65_right_eq : splitChild? row17503Orientation.signs box17503_10_gram65_run8 0 0 1 10 (36117040247763) true = box17503_10_gram65_right := by decide +kernel

private def box17503_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram65_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a251a9805187918490847183a07387a175a184a170a1a381a081))).map Grid.toRows)
private def box17503_10_gram66_run0 : Option (Grid 11) := box17503_10_gram66_run0Rows.map Grid.ofRows
private theorem box17503_10_gram66_run0_eq : (box17503_10_gram65_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a251a9805187918490847183a07387a175a184a170a1a381a081)) = box17503_10_gram66_run0 := by decide +kernel

private def box17503_10_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram66_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a251a980518791849084))).map Grid.toRows)
private def box17503_10_gram66_run8 : Option (Grid 11) := box17503_10_gram66_run8Rows.map Grid.ofRows
private theorem box17503_10_gram66_run8_eq : (box17503_10_gram66_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a182a172a1a251a980518791849084)) = box17503_10_gram66_run8 := by decide +kernel

private def box17503_10_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram66_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a285))).map Grid.toRows)
private def box17503_10_gram66_run16 : Option (Grid 11) := box17503_10_gram66_run16Rows.map Grid.ofRows
private theorem box17503_10_gram66_run16_eq : (box17503_10_gram66_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a285)) = box17503_10_gram66_run16 := by decide +kernel

private theorem box17503_10_gram66_run : box17503_10_gram65_left.bind (run row17503Orientation.signs 24 0x218021308210321021a9927682a5a28597a182a172a1a251a9805187918490847183a07387a175a184a170a1a381a081) = box17503_10_gram66_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x218021308210321021a9927682a5a28597a182a172a1a251a9805187918490847183a07387a175a184a170a1a381a081 box17503_10_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x218021308210321021a9927682a5a28597a182a172a1a251a980518791849084 box17503_10_gram66_run8_eq (box17503_10_gram66_run16_eq))

def box17503_10_gram66 : Tree 11 := .close 24 0x218021308210321021a9927682a5a28597a182a172a1a251a9805187918490847183a07387a175a184a170a1a381a081
private theorem box17503_10_gram66_checked : box17503_10_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram66_run (by decide +kernel)

private def box17503_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram65_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a19381a2515187918487a175a1a981a081))).map Grid.toRows)
private def box17503_10_gram67_run0 : Option (Grid 11) := box17503_10_gram67_run0Rows.map Grid.ofRows
private theorem box17503_10_gram67_run0_eq : (box17503_10_gram65_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a19381a2515187918487a175a1a981a081)) = box17503_10_gram67_run0 := by decide +kernel

private def box17503_10_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram67_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a1))).map Grid.toRows)
private def box17503_10_gram67_run8 : Option (Grid 11) := box17503_10_gram67_run8Rows.map Grid.ofRows
private theorem box17503_10_gram67_run8_eq : (box17503_10_gram67_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a1)) = box17503_10_gram67_run8 := by decide +kernel

private def box17503_10_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram67_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a8))).map Grid.toRows)
private def box17503_10_gram67_run16 : Option (Grid 11) := box17503_10_gram67_run16Rows.map Grid.ofRows
private theorem box17503_10_gram67_run16_eq : (box17503_10_gram67_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a8)) = box17503_10_gram67_run16 := by decide +kernel

private def box17503_10_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram67_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a98021303210))).map Grid.toRows)
private def box17503_10_gram67_run24 : Option (Grid 11) := box17503_10_gram67_run24Rows.map Grid.ofRows
private theorem box17503_10_gram67_run24_eq : (box17503_10_gram67_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a98021303210)) = box17503_10_gram67_run24 := by decide +kernel

private def box17503_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram67_run24.bind (run row17503Orientation.signs 4 0x2180213082103210))).map Grid.toRows)
private def box17503_10_gram67_run32 : Option (Grid 11) := box17503_10_gram67_run32Rows.map Grid.ofRows
private theorem box17503_10_gram67_run32_eq : (box17503_10_gram67_run24.bind (run row17503Orientation.signs 4 0x2180213082103210)) = box17503_10_gram67_run32 := by decide +kernel

private theorem box17503_10_gram67_run : box17503_10_gram65_right.bind (run row17503Orientation.signs 36 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a19381a2515187918487a175a1a981a081) = box17503_10_gram67_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a19381a2515187918487a175a1a981a081 box17503_10_gram67_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a1 box17503_10_gram67_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a8 box17503_10_gram67_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x218021308210321021a9927697a172a1a251a98021303210 box17503_10_gram67_run24_eq (box17503_10_gram67_run32_eq))))

def box17503_10_gram67 : Tree 11 := .close 36 0x218021308210321021a9927697a172a1a251a9802130321021a9927691a29052a251725121a050a85187927687a5908350a297a175a172a19381a2515187918487a175a1a981a081
private theorem box17503_10_gram67_checked : box17503_10_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram67_run (by decide +kernel)

def box17503_10_gram65 : Tree 11 := .split 10 0x70a887a59083875375a175a851a85183a0818031 1 10 (36117040247763) box17503_10_gram66 box17503_10_gram67
private theorem box17503_10_gram65_checked : box17503_10_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram65_run box17503_10_gram65_left_eq box17503_10_gram65_right_eq box17503_10_gram66_checked box17503_10_gram67_checked

def box17503_10_gram63 : Tree 11 := .split 1 0x53a8 1 8 (126034387028458) box17503_10_gram64 box17503_10_gram65
private theorem box17503_10_gram63_checked : box17503_10_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram63_run box17503_10_gram63_left_eq box17503_10_gram63_right_eq box17503_10_gram64_checked box17503_10_gram65_checked

def box17503_10_gram53 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-173895602054987) box17503_10_gram54 box17503_10_gram63
private theorem box17503_10_gram53_checked : box17503_10_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram53_run box17503_10_gram53_left_eq box17503_10_gram53_right_eq box17503_10_gram54_checked box17503_10_gram63_checked

def box17503_10_gram45 : Tree 11 := .split 1 0x4081 1 10 (23591716447107) box17503_10_gram46 box17503_10_gram53
private theorem box17503_10_gram45_checked : box17503_10_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram45_run box17503_10_gram45_left_eq box17503_10_gram45_right_eq box17503_10_gram46_checked box17503_10_gram53_checked

private def box17503_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram44_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram68_run0 : Option (Grid 11) := box17503_10_gram68_run0Rows.map Grid.ofRows
private theorem box17503_10_gram68_run0_eq : (box17503_10_gram44_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram68_run0 := by decide +kernel

private theorem box17503_10_gram68_run : box17503_10_gram44_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram68_run0 :=
  box17503_10_gram68_run0_eq

private def box17503_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram68_run0 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram68_left : Option (Grid 11) := box17503_10_gram68_leftRows.map Grid.ofRows
private theorem box17503_10_gram68_left_eq : splitChild? row17503Orientation.signs box17503_10_gram68_run0 0 0 1 10 (23591716447107) false = box17503_10_gram68_left := by decide +kernel

private def box17503_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram68_run0 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram68_right : Option (Grid 11) := box17503_10_gram68_rightRows.map Grid.ofRows
private theorem box17503_10_gram68_right_eq : splitChild? row17503Orientation.signs box17503_10_gram68_run0 0 0 1 10 (23591716447107) true = box17503_10_gram68_right := by decide +kernel

private def box17503_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram68_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_10_gram69_run0 : Option (Grid 11) := box17503_10_gram69_run0Rows.map Grid.ofRows
private theorem box17503_10_gram69_run0_eq : (box17503_10_gram68_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_10_gram69_run0 := by decide +kernel

private theorem box17503_10_gram69_run : box17503_10_gram68_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_10_gram69_run0 :=
  box17503_10_gram69_run0_eq

private def box17503_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram69_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram69_left : Option (Grid 11) := box17503_10_gram69_leftRows.map Grid.ofRows
private theorem box17503_10_gram69_left_eq : splitChild? row17503Orientation.signs box17503_10_gram69_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram69_left := by decide +kernel

private def box17503_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram69_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram69_right : Option (Grid 11) := box17503_10_gram69_rightRows.map Grid.ofRows
private theorem box17503_10_gram69_right_eq : splitChild? row17503Orientation.signs box17503_10_gram69_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram69_right := by decide +kernel

private theorem box17503_10_gram70_run : box17503_10_gram69_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram69_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram69_left

private def box17503_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram69_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram70_left : Option (Grid 11) := box17503_10_gram70_leftRows.map Grid.ofRows
private theorem box17503_10_gram70_left_eq : splitChild? row17503Orientation.signs box17503_10_gram69_left 0 0 1 8 (174642295447019) false = box17503_10_gram70_left := by decide +kernel

private def box17503_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram69_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram70_right : Option (Grid 11) := box17503_10_gram70_rightRows.map Grid.ofRows
private theorem box17503_10_gram70_right_eq : splitChild? row17503Orientation.signs box17503_10_gram69_left 0 0 1 8 (174642295447019) true = box17503_10_gram70_right := by decide +kernel

private def box17503_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram70_left.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a3412130321021a9927697a1a98484a14381))).map Grid.toRows)
private def box17503_10_gram71_run0 : Option (Grid 11) := box17503_10_gram71_run0Rows.map Grid.ofRows
private theorem box17503_10_gram71_run0_eq : (box17503_10_gram70_left.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a3412130321021a9927697a1a98484a14381)) = box17503_10_gram71_run0 := by decide +kernel

private def box17503_10_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram71_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a341))).map Grid.toRows)
private def box17503_10_gram71_run8 : Option (Grid 11) := box17503_10_gram71_run8Rows.map Grid.ofRows
private theorem box17503_10_gram71_run8_eq : (box17503_10_gram71_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a341)) = box17503_10_gram71_run8 := by decide +kernel

private def box17503_10_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram71_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a27182312130321021a972969276))).map Grid.toRows)
private def box17503_10_gram71_run16 : Option (Grid 11) := box17503_10_gram71_run16Rows.map Grid.ofRows
private theorem box17503_10_gram71_run16_eq : (box17503_10_gram71_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a28592a1a27182312130321021a972969276)) = box17503_10_gram71_run16 := by decide +kernel

private def box17503_10_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram71_run16.bind (run row17503Orientation.signs 6 0x321032a821a7729682a5a285))).map Grid.toRows)
private def box17503_10_gram71_run24 : Option (Grid 11) := box17503_10_gram71_run24Rows.map Grid.ofRows
private theorem box17503_10_gram71_run24_eq : (box17503_10_gram71_run16.bind (run row17503Orientation.signs 6 0x321032a821a7729682a5a285)) = box17503_10_gram71_run24 := by decide +kernel

private theorem box17503_10_gram71_run : box17503_10_gram70_left.bind (run row17503Orientation.signs 30 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a3412130321021a9927697a1a98484a14381) = box17503_10_gram71_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a3412130321021a9927697a1a98484a14381 box17503_10_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a341 box17503_10_gram71_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a821a7729682a5a28592a1a27182312130321021a972969276 box17503_10_gram71_run16_eq (box17503_10_gram71_run24_eq)))

def box17503_10_gram71 : Tree 11 := .close 30 0x321032a821a7729682a5a28592a1a27182312130321021a97296927692a172a12130321021a9927672a1a3412130321021a9927697a1a98484a14381
private theorem box17503_10_gram71_checked : box17503_10_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram71_run (by decide +kernel)

private def box17503_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram70_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_10_gram72_run0 : Option (Grid 11) := box17503_10_gram72_run0Rows.map Grid.ofRows
private theorem box17503_10_gram72_run0_eq : (box17503_10_gram70_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_10_gram72_run0 := by decide +kernel

private theorem box17503_10_gram72_run : box17503_10_gram70_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_10_gram72_run0 :=
  box17503_10_gram72_run0_eq

def box17503_10_gram72 : Tree 11 := .close 2 0xa0848431
private theorem box17503_10_gram72_checked : box17503_10_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram72_run (by decide +kernel)

def box17503_10_gram70 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram71 box17503_10_gram72
private theorem box17503_10_gram70_checked : box17503_10_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram70_run box17503_10_gram70_left_eq box17503_10_gram70_right_eq box17503_10_gram71_checked box17503_10_gram72_checked

private def box17503_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram69_right.bind (run row17503Orientation.signs 4 0x53a8a341438184a1))).map Grid.toRows)
private def box17503_10_gram73_run0 : Option (Grid 11) := box17503_10_gram73_run0Rows.map Grid.ofRows
private theorem box17503_10_gram73_run0_eq : (box17503_10_gram69_right.bind (run row17503Orientation.signs 4 0x53a8a341438184a1)) = box17503_10_gram73_run0 := by decide +kernel

private theorem box17503_10_gram73_run : box17503_10_gram69_right.bind (run row17503Orientation.signs 4 0x53a8a341438184a1) = box17503_10_gram73_run0 :=
  box17503_10_gram73_run0_eq

private def box17503_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram73_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram73_left : Option (Grid 11) := box17503_10_gram73_leftRows.map Grid.ofRows
private theorem box17503_10_gram73_left_eq : splitChild? row17503Orientation.signs box17503_10_gram73_run0 0 0 1 8 (174642295447019) false = box17503_10_gram73_left := by decide +kernel

private def box17503_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram73_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram73_right : Option (Grid 11) := box17503_10_gram73_rightRows.map Grid.ofRows
private theorem box17503_10_gram73_right_eq : splitChild? row17503Orientation.signs box17503_10_gram73_run0 0 0 1 8 (174642295447019) true = box17503_10_gram73_right := by decide +kernel

private def box17503_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram73_left.bind (run row17503Orientation.signs 8 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a175a14381a98487a3518384a1a3818031))).map Grid.toRows)
private def box17503_10_gram74_run0 : Option (Grid 11) := box17503_10_gram74_run0Rows.map Grid.ofRows
private theorem box17503_10_gram74_run0_eq : (box17503_10_gram73_left.bind (run row17503Orientation.signs 8 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a175a14381a98487a3518384a1a3818031)) = box17503_10_gram74_run0 := by decide +kernel

private def box17503_10_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram74_run0.bind (run row17503Orientation.signs 8 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a1))).map Grid.toRows)
private def box17503_10_gram74_run8 : Option (Grid 11) := box17503_10_gram74_run8Rows.map Grid.ofRows
private theorem box17503_10_gram74_run8_eq : (box17503_10_gram74_run0.bind (run row17503Orientation.signs 8 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a1)) = box17503_10_gram74_run8 := by decide +kernel

private def box17503_10_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram74_run8.bind (run row17503Orientation.signs 8 0xa21021a7729692a1a25121a05187a07375a1))).map Grid.toRows)
private def box17503_10_gram74_run16 : Option (Grid 11) := box17503_10_gram74_run16Rows.map Grid.ofRows
private theorem box17503_10_gram74_run16_eq : (box17503_10_gram74_run8.bind (run row17503Orientation.signs 8 0xa21021a7729692a1a25121a05187a07375a1)) = box17503_10_gram74_run16 := by decide +kernel

private def box17503_10_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram74_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_10_gram74_run24 : Option (Grid 11) := box17503_10_gram74_run24Rows.map Grid.ofRows
private theorem box17503_10_gram74_run24_eq : (box17503_10_gram74_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_10_gram74_run24 := by decide +kernel

private theorem box17503_10_gram74_run : box17503_10_gram73_left.bind (run row17503Orientation.signs 25 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a175a14381a98487a3518384a1a3818031) = box17503_10_gram74_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a175a14381a98487a3518384a1a3818031 box17503_10_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a1 box17503_10_gram74_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a7729692a1a25121a05187a07375a1 box17503_10_gram74_run16_eq (box17503_10_gram74_run24_eq)))

def box17503_10_gram74 : Tree 11 := .close 25 0xa21021a7729692a1a25121a05187a07375a1a251a0414031518787a5708397a187a175a14381a98487a3518384a1a3818031
private theorem box17503_10_gram74_checked : box17503_10_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram74_run (by decide +kernel)

private def box17503_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram73_right.bind (run row17503Orientation.signs 7 0x4031a98484a14381a08184318031))).map Grid.toRows)
private def box17503_10_gram75_run0 : Option (Grid 11) := box17503_10_gram75_run0Rows.map Grid.ofRows
private theorem box17503_10_gram75_run0_eq : (box17503_10_gram73_right.bind (run row17503Orientation.signs 7 0x4031a98484a14381a08184318031)) = box17503_10_gram75_run0 := by decide +kernel

private theorem box17503_10_gram75_run : box17503_10_gram73_right.bind (run row17503Orientation.signs 7 0x4031a98484a14381a08184318031) = box17503_10_gram75_run0 :=
  box17503_10_gram75_run0_eq

private def box17503_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram75_run0 0 0 1 10 (11066392646450) false).map Grid.toRows)
private def box17503_10_gram75_left : Option (Grid 11) := box17503_10_gram75_leftRows.map Grid.ofRows
private theorem box17503_10_gram75_left_eq : splitChild? row17503Orientation.signs box17503_10_gram75_run0 0 0 1 10 (11066392646450) false = box17503_10_gram75_left := by decide +kernel

private def box17503_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram75_run0 0 0 1 10 (11066392646450) true).map Grid.toRows)
private def box17503_10_gram75_right : Option (Grid 11) := box17503_10_gram75_rightRows.map Grid.ofRows
private theorem box17503_10_gram75_right_eq : splitChild? row17503Orientation.signs box17503_10_gram75_run0 0 0 1 10 (11066392646450) true = box17503_10_gram75_right := by decide +kernel

private def box17503_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram75_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a872969276a984a07397a184a172a170a1a941a341a041))).map Grid.toRows)
private def box17503_10_gram76_run0 : Option (Grid 11) := box17503_10_gram76_run0Rows.map Grid.ofRows
private theorem box17503_10_gram76_run0_eq : (box17503_10_gram75_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a872969276a984a07397a184a172a170a1a941a341a041)) = box17503_10_gram76_run0 := by decide +kernel

private def box17503_10_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram76_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a872969276a984))).map Grid.toRows)
private def box17503_10_gram76_run8 : Option (Grid 11) := box17503_10_gram76_run8Rows.map Grid.ofRows
private theorem box17503_10_gram76_run8_eq : (box17503_10_gram76_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a872969276a984)) = box17503_10_gram76_run8 := by decide +kernel

private def box17503_10_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram76_run8.bind (run row17503Orientation.signs 6 0x976297a192a172a1a2512130))).map Grid.toRows)
private def box17503_10_gram76_run16 : Option (Grid 11) := box17503_10_gram76_run16Rows.map Grid.ofRows
private theorem box17503_10_gram76_run16_eq : (box17503_10_gram76_run8.bind (run row17503Orientation.signs 6 0x976297a192a172a1a2512130)) = box17503_10_gram76_run16 := by decide +kernel

private theorem box17503_10_gram76_run : box17503_10_gram75_left.bind (run row17503Orientation.signs 22 0x976297a192a172a1a25121305120321021a951a850a872969276a984a07397a184a172a170a1a941a341a041) = box17503_10_gram76_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x976297a192a172a1a25121305120321021a951a850a872969276a984a07397a184a172a170a1a941a341a041 box17503_10_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a172a1a25121305120321021a951a850a872969276a984 box17503_10_gram76_run8_eq (box17503_10_gram76_run16_eq))

def box17503_10_gram76 : Tree 11 := .close 22 0x976297a192a172a1a25121305120321021a951a850a872969276a984a07397a184a172a170a1a941a341a041
private theorem box17503_10_gram76_checked : box17503_10_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram76_run (by decide +kernel)

private def box17503_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram75_right.bind (run row17503Orientation.signs 5 0x512050a8a04197a1a081))).map Grid.toRows)
private def box17503_10_gram77_run0 : Option (Grid 11) := box17503_10_gram77_run0Rows.map Grid.ofRows
private theorem box17503_10_gram77_run0_eq : (box17503_10_gram75_right.bind (run row17503Orientation.signs 5 0x512050a8a04197a1a081)) = box17503_10_gram77_run0 := by decide +kernel

private theorem box17503_10_gram77_run : box17503_10_gram75_right.bind (run row17503Orientation.signs 5 0x512050a8a04197a1a081) = box17503_10_gram77_run0 :=
  box17503_10_gram77_run0_eq

private def box17503_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram77_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram77_left : Option (Grid 11) := box17503_10_gram77_leftRows.map Grid.ofRows
private theorem box17503_10_gram77_left_eq : splitChild? row17503Orientation.signs box17503_10_gram77_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram77_left := by decide +kernel

private def box17503_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram77_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram77_right : Option (Grid 11) := box17503_10_gram77_rightRows.map Grid.ofRows
private theorem box17503_10_gram77_right_eq : splitChild? row17503Orientation.signs box17503_10_gram77_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram77_right := by decide +kernel

private def box17503_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram77_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98484a1a081))).map Grid.toRows)
private def box17503_10_gram78_run0 : Option (Grid 11) := box17503_10_gram78_run0Rows.map Grid.ofRows
private theorem box17503_10_gram78_run0_eq : (box17503_10_gram77_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98484a1a081)) = box17503_10_gram78_run0 := by decide +kernel

private theorem box17503_10_gram78_run : box17503_10_gram77_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98484a1a081) = box17503_10_gram78_run0 :=
  box17503_10_gram78_run0_eq

def box17503_10_gram78 : Tree 11 := .close 8 0x8051512021a950a89276a98484a1a081
private theorem box17503_10_gram78_checked : box17503_10_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram78_run (by decide +kernel)

private def box17503_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram77_right.bind (run row17503Orientation.signs 7 0x512021a9927672a1a25151a850a8))).map Grid.toRows)
private def box17503_10_gram79_run0 : Option (Grid 11) := box17503_10_gram79_run0Rows.map Grid.ofRows
private theorem box17503_10_gram79_run0_eq : (box17503_10_gram77_right.bind (run row17503Orientation.signs 7 0x512021a9927672a1a25151a850a8)) = box17503_10_gram79_run0 := by decide +kernel

private theorem box17503_10_gram79_run : box17503_10_gram77_right.bind (run row17503Orientation.signs 7 0x512021a9927672a1a25151a850a8) = box17503_10_gram79_run0 :=
  box17503_10_gram79_run0_eq

def box17503_10_gram79 : Tree 11 := .close 7 0x512021a9927672a1a25151a850a8
private theorem box17503_10_gram79_checked : box17503_10_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram79_run (by decide +kernel)

def box17503_10_gram77 : Tree 11 := .split 5 0x512050a8a04197a1a081 8 10 (-161370278254331) box17503_10_gram78 box17503_10_gram79
private theorem box17503_10_gram77_checked : box17503_10_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram75_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram77_run box17503_10_gram77_left_eq box17503_10_gram77_right_eq box17503_10_gram78_checked box17503_10_gram79_checked

def box17503_10_gram75 : Tree 11 := .split 7 0x4031a98484a14381a08184318031 1 10 (11066392646450) box17503_10_gram76 box17503_10_gram77
private theorem box17503_10_gram75_checked : box17503_10_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram75_run box17503_10_gram75_left_eq box17503_10_gram75_right_eq box17503_10_gram76_checked box17503_10_gram77_checked

def box17503_10_gram73 : Tree 11 := .split 4 0x53a8a341438184a1 1 8 (174642295447019) box17503_10_gram74 box17503_10_gram75
private theorem box17503_10_gram73_checked : box17503_10_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram73_run box17503_10_gram73_left_eq box17503_10_gram73_right_eq box17503_10_gram74_checked box17503_10_gram75_checked

def box17503_10_gram69 : Tree 11 := .split 1 0x72a1 8 10 (-173895602054987) box17503_10_gram70 box17503_10_gram73
private theorem box17503_10_gram69_checked : box17503_10_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram69_run box17503_10_gram69_left_eq box17503_10_gram69_right_eq box17503_10_gram70_checked box17503_10_gram73_checked

private def box17503_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram68_right.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_10_gram80_run0 : Option (Grid 11) := box17503_10_gram80_run0Rows.map Grid.ofRows
private theorem box17503_10_gram80_run0_eq : (box17503_10_gram68_right.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_10_gram80_run0 := by decide +kernel

private theorem box17503_10_gram80_run : box17503_10_gram68_right.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_10_gram80_run0 :=
  box17503_10_gram80_run0_eq

private def box17503_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram80_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram80_left : Option (Grid 11) := box17503_10_gram80_leftRows.map Grid.ofRows
private theorem box17503_10_gram80_left_eq : splitChild? row17503Orientation.signs box17503_10_gram80_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram80_left := by decide +kernel

private def box17503_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram80_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram80_right : Option (Grid 11) := box17503_10_gram80_rightRows.map Grid.ofRows
private theorem box17503_10_gram80_right_eq : splitChild? row17503Orientation.signs box17503_10_gram80_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram80_right := by decide +kernel

private theorem box17503_10_gram81_run : box17503_10_gram80_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram80_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram80_left

private def box17503_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram80_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram81_left : Option (Grid 11) := box17503_10_gram81_leftRows.map Grid.ofRows
private theorem box17503_10_gram81_left_eq : splitChild? row17503Orientation.signs box17503_10_gram80_left 0 0 1 8 (174642295447019) false = box17503_10_gram81_left := by decide +kernel

private def box17503_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram80_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram81_right : Option (Grid 11) := box17503_10_gram81_rightRows.map Grid.ofRows
private theorem box17503_10_gram81_right_eq : splitChild? row17503Orientation.signs box17503_10_gram80_left 0 0 1 8 (174642295447019) true = box17503_10_gram81_right := by decide +kernel

private def box17503_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram81_left.bind (run row17503Orientation.signs 8 0x5183a98053a890a1a341a0414031a98090a14381a0414031a984918484a14381a0818031))).map Grid.toRows)
private def box17503_10_gram82_run0 : Option (Grid 11) := box17503_10_gram82_run0Rows.map Grid.ofRows
private theorem box17503_10_gram82_run0_eq : (box17503_10_gram81_left.bind (run row17503Orientation.signs 8 0x5183a98053a890a1a341a0414031a98090a14381a0414031a984918484a14381a0818031)) = box17503_10_gram82_run0 := by decide +kernel

private def box17503_10_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram82_run0.bind (run row17503Orientation.signs 8 0x5183a98053a890a1a341a0414031a98090a14381))).map Grid.toRows)
private def box17503_10_gram82_run8 : Option (Grid 11) := box17503_10_gram82_run8Rows.map Grid.ofRows
private theorem box17503_10_gram82_run8_eq : (box17503_10_gram82_run0.bind (run row17503Orientation.signs 8 0x5183a98053a890a1a341a0414031a98090a14381)) = box17503_10_gram82_run8 := by decide +kernel

private def box17503_10_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram82_run8.bind (run row17503Orientation.signs 2 0x5183a980))).map Grid.toRows)
private def box17503_10_gram82_run16 : Option (Grid 11) := box17503_10_gram82_run16Rows.map Grid.ofRows
private theorem box17503_10_gram82_run16_eq : (box17503_10_gram82_run8.bind (run row17503Orientation.signs 2 0x5183a980)) = box17503_10_gram82_run16 := by decide +kernel

private theorem box17503_10_gram82_run : box17503_10_gram81_left.bind (run row17503Orientation.signs 18 0x5183a98053a890a1a341a0414031a98090a14381a0414031a984918484a14381a0818031) = box17503_10_gram82_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x5183a98053a890a1a341a0414031a98090a14381a0414031a984918484a14381a0818031 box17503_10_gram82_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x5183a98053a890a1a341a0414031a98090a14381 box17503_10_gram82_run8_eq (box17503_10_gram82_run16_eq))

private def box17503_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram82_run16 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram82_left : Option (Grid 11) := box17503_10_gram82_leftRows.map Grid.ofRows
private theorem box17503_10_gram82_left_eq : splitChild? row17503Orientation.signs box17503_10_gram82_run16 0 0 1 10 (36117040247763) false = box17503_10_gram82_left := by decide +kernel

private def box17503_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram82_run16 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram82_right : Option (Grid 11) := box17503_10_gram82_rightRows.map Grid.ofRows
private theorem box17503_10_gram82_right_eq : splitChild? row17503Orientation.signs box17503_10_gram82_run16 0 0 1 10 (36117040247763) true = box17503_10_gram82_right := by decide +kernel

private def box17503_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram82_left.bind (run row17503Orientation.signs 8 0xa08550a2a09292a190a1a271a25121305120321021a950a87296927697a192a172a1a04121a0))).map Grid.toRows)
private def box17503_10_gram83_run0 : Option (Grid 11) := box17503_10_gram83_run0Rows.map Grid.ofRows
private theorem box17503_10_gram83_run0_eq : (box17503_10_gram82_left.bind (run row17503Orientation.signs 8 0xa08550a2a09292a190a1a271a25121305120321021a950a87296927697a192a172a1a04121a0)) = box17503_10_gram83_run0 := by decide +kernel

private def box17503_10_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram83_run0.bind (run row17503Orientation.signs 8 0xa08550a2a09292a190a1a271a25121305120321021a9))).map Grid.toRows)
private def box17503_10_gram83_run8 : Option (Grid 11) := box17503_10_gram83_run8Rows.map Grid.ofRows
private theorem box17503_10_gram83_run8_eq : (box17503_10_gram83_run0.bind (run row17503Orientation.signs 8 0xa08550a2a09292a190a1a271a25121305120321021a9)) = box17503_10_gram83_run8 := by decide +kernel

private def box17503_10_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram83_run8.bind (run row17503Orientation.signs 3 0xa08550a2a092))).map Grid.toRows)
private def box17503_10_gram83_run16 : Option (Grid 11) := box17503_10_gram83_run16Rows.map Grid.ofRows
private theorem box17503_10_gram83_run16_eq : (box17503_10_gram83_run8.bind (run row17503Orientation.signs 3 0xa08550a2a092)) = box17503_10_gram83_run16 := by decide +kernel

private theorem box17503_10_gram83_run : box17503_10_gram82_left.bind (run row17503Orientation.signs 19 0xa08550a2a09292a190a1a271a25121305120321021a950a87296927697a192a172a1a04121a0) = box17503_10_gram83_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa08550a2a09292a190a1a271a25121305120321021a950a87296927697a192a172a1a04121a0 box17503_10_gram83_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa08550a2a09292a190a1a271a25121305120321021a9 box17503_10_gram83_run8_eq (box17503_10_gram83_run16_eq))

def box17503_10_gram83 : Tree 11 := .close 19 0xa08550a2a09292a190a1a271a25121305120321021a950a87296927697a192a172a1a04121a0
private theorem box17503_10_gram83_checked : box17503_10_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram83_run (by decide +kernel)

private def box17503_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram82_right.bind (run row17503Orientation.signs 8 0x72a1a271a25121305120321021a97296927697a192a172a121a0a98050a8918484a190a1a081))).map Grid.toRows)
private def box17503_10_gram84_run0 : Option (Grid 11) := box17503_10_gram84_run0Rows.map Grid.ofRows
private theorem box17503_10_gram84_run0_eq : (box17503_10_gram82_right.bind (run row17503Orientation.signs 8 0x72a1a271a25121305120321021a97296927697a192a172a121a0a98050a8918484a190a1a081)) = box17503_10_gram84_run0 := by decide +kernel

private def box17503_10_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram84_run0.bind (run row17503Orientation.signs 8 0x72a1a271a25121305120321021a97296927697a192a1))).map Grid.toRows)
private def box17503_10_gram84_run8 : Option (Grid 11) := box17503_10_gram84_run8Rows.map Grid.ofRows
private theorem box17503_10_gram84_run8_eq : (box17503_10_gram84_run0.bind (run row17503Orientation.signs 8 0x72a1a271a25121305120321021a97296927697a192a1)) = box17503_10_gram84_run8 := by decide +kernel

private def box17503_10_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram84_run8.bind (run row17503Orientation.signs 3 0x72a1a271a251))).map Grid.toRows)
private def box17503_10_gram84_run16 : Option (Grid 11) := box17503_10_gram84_run16Rows.map Grid.ofRows
private theorem box17503_10_gram84_run16_eq : (box17503_10_gram84_run8.bind (run row17503Orientation.signs 3 0x72a1a271a251)) = box17503_10_gram84_run16 := by decide +kernel

private theorem box17503_10_gram84_run : box17503_10_gram82_right.bind (run row17503Orientation.signs 19 0x72a1a271a25121305120321021a97296927697a192a172a121a0a98050a8918484a190a1a081) = box17503_10_gram84_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x72a1a271a25121305120321021a97296927697a192a172a121a0a98050a8918484a190a1a081 box17503_10_gram84_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x72a1a271a25121305120321021a97296927697a192a1 box17503_10_gram84_run8_eq (box17503_10_gram84_run16_eq))

def box17503_10_gram84 : Tree 11 := .close 19 0x72a1a271a25121305120321021a97296927697a192a172a121a0a98050a8918484a190a1a081
private theorem box17503_10_gram84_checked : box17503_10_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram84_run (by decide +kernel)

def box17503_10_gram82 : Tree 11 := .split 18 0x5183a98053a890a1a341a0414031a98090a14381a0414031a984918484a14381a0818031 1 10 (36117040247763) box17503_10_gram83 box17503_10_gram84
private theorem box17503_10_gram82_checked : box17503_10_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram82_run box17503_10_gram82_left_eq box17503_10_gram82_right_eq box17503_10_gram83_checked box17503_10_gram84_checked

private def box17503_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram81_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_10_gram85_run0 : Option (Grid 11) := box17503_10_gram85_run0Rows.map Grid.ofRows
private theorem box17503_10_gram85_run0_eq : (box17503_10_gram81_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_10_gram85_run0 := by decide +kernel

private theorem box17503_10_gram85_run : box17503_10_gram81_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_10_gram85_run0 :=
  box17503_10_gram85_run0_eq

def box17503_10_gram85 : Tree 11 := .close 2 0xa0848431
private theorem box17503_10_gram85_checked : box17503_10_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram85_run (by decide +kernel)

def box17503_10_gram81 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram82 box17503_10_gram85
private theorem box17503_10_gram81_checked : box17503_10_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram81_run box17503_10_gram81_left_eq box17503_10_gram81_right_eq box17503_10_gram82_checked box17503_10_gram85_checked

private def box17503_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram80_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_10_gram86_run0 : Option (Grid 11) := box17503_10_gram86_run0Rows.map Grid.ofRows
private theorem box17503_10_gram86_run0_eq : (box17503_10_gram80_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_10_gram86_run0 := by decide +kernel

private theorem box17503_10_gram86_run : box17503_10_gram80_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_10_gram86_run0 :=
  box17503_10_gram86_run0_eq

private def box17503_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram86_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram86_left : Option (Grid 11) := box17503_10_gram86_leftRows.map Grid.ofRows
private theorem box17503_10_gram86_left_eq : splitChild? row17503Orientation.signs box17503_10_gram86_run0 0 0 1 8 (174642295447019) false = box17503_10_gram86_left := by decide +kernel

private def box17503_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram86_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram86_right : Option (Grid 11) := box17503_10_gram86_rightRows.map Grid.ofRows
private theorem box17503_10_gram86_right_eq : splitChild? row17503Orientation.signs box17503_10_gram86_run0 0 0 1 8 (174642295447019) true = box17503_10_gram86_right := by decide +kernel

private def box17503_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram86_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_10_gram87_run0 : Option (Grid 11) := box17503_10_gram87_run0Rows.map Grid.ofRows
private theorem box17503_10_gram87_run0_eq : (box17503_10_gram86_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_10_gram87_run0 := by decide +kernel

private theorem box17503_10_gram87_run : box17503_10_gram86_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_10_gram87_run0 :=
  box17503_10_gram87_run0_eq

private def box17503_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram87_run0 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram87_left : Option (Grid 11) := box17503_10_gram87_leftRows.map Grid.ofRows
private theorem box17503_10_gram87_left_eq : splitChild? row17503Orientation.signs box17503_10_gram87_run0 0 0 1 10 (36117040247763) false = box17503_10_gram87_left := by decide +kernel

private def box17503_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram87_run0 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram87_right : Option (Grid 11) := box17503_10_gram87_rightRows.map Grid.ofRows
private theorem box17503_10_gram87_right_eq : splitChild? row17503Orientation.signs box17503_10_gram87_run0 0 0 1 10 (36117040247763) true = box17503_10_gram87_right := by decide +kernel

private def box17503_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram87_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1))).map Grid.toRows)
private def box17503_10_gram88_run0 : Option (Grid 11) := box17503_10_gram88_run0Rows.map Grid.ofRows
private theorem box17503_10_gram88_run0_eq : (box17503_10_gram87_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1)) = box17503_10_gram88_run0 := by decide +kernel

private theorem box17503_10_gram88_run : box17503_10_gram87_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1) = box17503_10_gram88_run0 :=
  box17503_10_gram88_run0_eq

private def box17503_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram88_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram88_left : Option (Grid 11) := box17503_10_gram88_leftRows.map Grid.ofRows
private theorem box17503_10_gram88_left_eq : splitChild? row17503Orientation.signs box17503_10_gram88_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram88_left := by decide +kernel

private def box17503_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram88_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram88_right : Option (Grid 11) := box17503_10_gram88_rightRows.map Grid.ofRows
private theorem box17503_10_gram88_right_eq : splitChild? row17503Orientation.signs box17503_10_gram88_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram88_right := by decide +kernel

private def box17503_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram88_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a981a081))).map Grid.toRows)
private def box17503_10_gram89_run0 : Option (Grid 11) := box17503_10_gram89_run0Rows.map Grid.ofRows
private theorem box17503_10_gram89_run0_eq : (box17503_10_gram88_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a981a081)) = box17503_10_gram89_run0 := by decide +kernel

private def box17503_10_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram89_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a890a14381))).map Grid.toRows)
private def box17503_10_gram89_run8 : Option (Grid 11) := box17503_10_gram89_run8Rows.map Grid.ofRows
private theorem box17503_10_gram89_run8_eq : (box17503_10_gram89_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a890a14381)) = box17503_10_gram89_run8 := by decide +kernel

private def box17503_10_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram89_run8.bind (run row17503Orientation.signs 5 0x512021a950a8927697a1))).map Grid.toRows)
private def box17503_10_gram89_run16 : Option (Grid 11) := box17503_10_gram89_run16Rows.map Grid.ofRows
private theorem box17503_10_gram89_run16_eq : (box17503_10_gram89_run8.bind (run row17503Orientation.signs 5 0x512021a950a8927697a1)) = box17503_10_gram89_run16 := by decide +kernel

private theorem box17503_10_gram89_run : box17503_10_gram88_left.bind (run row17503Orientation.signs 21 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a981a081) = box17503_10_gram89_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a981a081 box17503_10_gram89_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a950a8927697a172a1a251a0414031a98051a890a14381 box17503_10_gram89_run8_eq (box17503_10_gram89_run16_eq))

def box17503_10_gram89 : Tree 11 := .close 21 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a981a081
private theorem box17503_10_gram89_checked : box17503_10_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram89_run (by decide +kernel)

private def box17503_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram88_right.bind (run row17503Orientation.signs 8 0x934242a1a251425121305120a210321021a9927697a154a172a193814381a25151a850a8a984918484a1))).map Grid.toRows)
private def box17503_10_gram90_run0 : Option (Grid 11) := box17503_10_gram90_run0Rows.map Grid.ofRows
private theorem box17503_10_gram90_run0_eq : (box17503_10_gram88_right.bind (run row17503Orientation.signs 8 0x934242a1a251425121305120a210321021a9927697a154a172a193814381a25151a850a8a984918484a1)) = box17503_10_gram90_run0 := by decide +kernel

private def box17503_10_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram90_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121305120a210321021a9927697a154a172a1))).map Grid.toRows)
private def box17503_10_gram90_run8 : Option (Grid 11) := box17503_10_gram90_run8Rows.map Grid.ofRows
private theorem box17503_10_gram90_run8_eq : (box17503_10_gram90_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121305120a210321021a9927697a154a172a1)) = box17503_10_gram90_run8 := by decide +kernel

private def box17503_10_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram90_run8.bind (run row17503Orientation.signs 5 0x934242a1a25142512130))).map Grid.toRows)
private def box17503_10_gram90_run16 : Option (Grid 11) := box17503_10_gram90_run16Rows.map Grid.ofRows
private theorem box17503_10_gram90_run16_eq : (box17503_10_gram90_run8.bind (run row17503Orientation.signs 5 0x934242a1a25142512130)) = box17503_10_gram90_run16 := by decide +kernel

private theorem box17503_10_gram90_run : box17503_10_gram88_right.bind (run row17503Orientation.signs 21 0x934242a1a251425121305120a210321021a9927697a154a172a193814381a25151a850a8a984918484a1) = box17503_10_gram90_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x934242a1a251425121305120a210321021a9927697a154a172a193814381a25151a850a8a984918484a1 box17503_10_gram90_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a251425121305120a210321021a9927697a154a172a1 box17503_10_gram90_run8_eq (box17503_10_gram90_run16_eq))

def box17503_10_gram90 : Tree 11 := .close 21 0x934242a1a251425121305120a210321021a9927697a154a172a193814381a25151a850a8a984918484a1
private theorem box17503_10_gram90_checked : box17503_10_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram90_run (by decide +kernel)

def box17503_10_gram88 : Tree 11 := .split 7 0x512050a8a04140314381918484a1 8 10 (-161370278254331) box17503_10_gram89 box17503_10_gram90
private theorem box17503_10_gram88_checked : box17503_10_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram88_run box17503_10_gram88_left_eq box17503_10_gram88_right_eq box17503_10_gram89_checked box17503_10_gram90_checked

private def box17503_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram87_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a172a140a1a081))).map Grid.toRows)
private def box17503_10_gram91_run0 : Option (Grid 11) := box17503_10_gram91_run0Rows.map Grid.ofRows
private theorem box17503_10_gram91_run0_eq : (box17503_10_gram87_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a172a140a1a081)) = box17503_10_gram91_run0 := by decide +kernel

private def box17503_10_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram91_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram91_run8 : Option (Grid 11) := box17503_10_gram91_run8Rows.map Grid.ofRows
private theorem box17503_10_gram91_run8_eq : (box17503_10_gram91_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram91_run8 := by decide +kernel

private theorem box17503_10_gram91_run : box17503_10_gram87_right.bind (run row17503Orientation.signs 9 0xa041403143819041918484a172a140a1a081) = box17503_10_gram91_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403143819041918484a172a140a1a081 box17503_10_gram91_run0_eq (box17503_10_gram91_run8_eq)

private def box17503_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram91_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram91_left : Option (Grid 11) := box17503_10_gram91_leftRows.map Grid.ofRows
private theorem box17503_10_gram91_left_eq : splitChild? row17503Orientation.signs box17503_10_gram91_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram91_left := by decide +kernel

private def box17503_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram91_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram91_right : Option (Grid 11) := box17503_10_gram91_rightRows.map Grid.ofRows
private theorem box17503_10_gram91_right_eq : splitChild? row17503Orientation.signs box17503_10_gram91_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram91_right := by decide +kernel

private def box17503_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram91_left.bind (run row17503Orientation.signs 8 0x927697a1a98090a1a980512050a8918484a190a1a081a980))).map Grid.toRows)
private def box17503_10_gram92_run0 : Option (Grid 11) := box17503_10_gram92_run0Rows.map Grid.ofRows
private theorem box17503_10_gram92_run0_eq : (box17503_10_gram91_left.bind (run row17503Orientation.signs 8 0x927697a1a98090a1a980512050a8918484a190a1a081a980)) = box17503_10_gram92_run0 := by decide +kernel

private def box17503_10_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram92_run0.bind (run row17503Orientation.signs 4 0x927697a1a98090a1))).map Grid.toRows)
private def box17503_10_gram92_run8 : Option (Grid 11) := box17503_10_gram92_run8Rows.map Grid.ofRows
private theorem box17503_10_gram92_run8_eq : (box17503_10_gram92_run0.bind (run row17503Orientation.signs 4 0x927697a1a98090a1)) = box17503_10_gram92_run8 := by decide +kernel

private theorem box17503_10_gram92_run : box17503_10_gram91_left.bind (run row17503Orientation.signs 12 0x927697a1a98090a1a980512050a8918484a190a1a081a980) = box17503_10_gram92_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a1a98090a1a980512050a8918484a190a1a081a980 box17503_10_gram92_run0_eq (box17503_10_gram92_run8_eq)

private def box17503_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram92_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram92_left : Option (Grid 11) := box17503_10_gram92_leftRows.map Grid.ofRows
private theorem box17503_10_gram92_left_eq : splitChild? row17503Orientation.signs box17503_10_gram92_run8 0 0 1 8 (162490318342379) false = box17503_10_gram92_left := by decide +kernel

private def box17503_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram92_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram92_right : Option (Grid 11) := box17503_10_gram92_rightRows.map Grid.ofRows
private theorem box17503_10_gram92_right_eq : splitChild? row17503Orientation.signs box17503_10_gram92_run8 0 0 1 8 (162490318342379) true = box17503_10_gram92_right := by decide +kernel

private def box17503_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram92_left.bind (run row17503Orientation.signs 8 0xa08550a2a092a082905292a190a1a25121a0a98051a850a8918484a190a1a08190818031))).map Grid.toRows)
private def box17503_10_gram93_run0 : Option (Grid 11) := box17503_10_gram93_run0Rows.map Grid.ofRows
private theorem box17503_10_gram93_run0_eq : (box17503_10_gram92_left.bind (run row17503Orientation.signs 8 0xa08550a2a092a082905292a190a1a25121a0a98051a850a8918484a190a1a08190818031)) = box17503_10_gram93_run0 := by decide +kernel

private def box17503_10_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram93_run0.bind (run row17503Orientation.signs 8 0xa08550a2a092a082905292a190a1a25121a0a980))).map Grid.toRows)
private def box17503_10_gram93_run8 : Option (Grid 11) := box17503_10_gram93_run8Rows.map Grid.ofRows
private theorem box17503_10_gram93_run8_eq : (box17503_10_gram93_run0.bind (run row17503Orientation.signs 8 0xa08550a2a092a082905292a190a1a25121a0a980)) = box17503_10_gram93_run8 := by decide +kernel

private def box17503_10_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram93_run8.bind (run row17503Orientation.signs 2 0xa08550a2))).map Grid.toRows)
private def box17503_10_gram93_run16 : Option (Grid 11) := box17503_10_gram93_run16Rows.map Grid.ofRows
private theorem box17503_10_gram93_run16_eq : (box17503_10_gram93_run8.bind (run row17503Orientation.signs 2 0xa08550a2)) = box17503_10_gram93_run16 := by decide +kernel

private theorem box17503_10_gram93_run : box17503_10_gram92_left.bind (run row17503Orientation.signs 18 0xa08550a2a092a082905292a190a1a25121a0a98051a850a8918484a190a1a08190818031) = box17503_10_gram93_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa08550a2a092a082905292a190a1a25121a0a98051a850a8918484a190a1a08190818031 box17503_10_gram93_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa08550a2a092a082905292a190a1a25121a0a980 box17503_10_gram93_run8_eq (box17503_10_gram93_run16_eq))

def box17503_10_gram93 : Tree 11 := .close 18 0xa08550a2a092a082905292a190a1a25121a0a98051a850a8918484a190a1a08190818031
private theorem box17503_10_gram93_checked : box17503_10_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram93_run (by decide +kernel)

private def box17503_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram92_right.bind (run row17503Orientation.signs 7 0x927692a172a1a25121a051a8a081))).map Grid.toRows)
private def box17503_10_gram94_run0 : Option (Grid 11) := box17503_10_gram94_run0Rows.map Grid.ofRows
private theorem box17503_10_gram94_run0_eq : (box17503_10_gram92_right.bind (run row17503Orientation.signs 7 0x927692a172a1a25121a051a8a081)) = box17503_10_gram94_run0 := by decide +kernel

private theorem box17503_10_gram94_run : box17503_10_gram92_right.bind (run row17503Orientation.signs 7 0x927692a172a1a25121a051a8a081) = box17503_10_gram94_run0 :=
  box17503_10_gram94_run0_eq

def box17503_10_gram94 : Tree 11 := .close 7 0x927692a172a1a25121a051a8a081
private theorem box17503_10_gram94_checked : box17503_10_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram94_run (by decide +kernel)

def box17503_10_gram92 : Tree 11 := .split 12 0x927697a1a98090a1a980512050a8918484a190a1a081a980 1 8 (162490318342379) box17503_10_gram93 box17503_10_gram94
private theorem box17503_10_gram92_checked : box17503_10_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram92_run box17503_10_gram92_left_eq box17503_10_gram92_right_eq box17503_10_gram93_checked box17503_10_gram94_checked

private def box17503_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram91_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a890a1a980512050a8))).map Grid.toRows)
private def box17503_10_gram95_run0 : Option (Grid 11) := box17503_10_gram95_run0Rows.map Grid.ofRows
private theorem box17503_10_gram95_run0_eq : (box17503_10_gram91_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a890a1a980512050a8)) = box17503_10_gram95_run0 := by decide +kernel

private def box17503_10_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram95_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a1))).map Grid.toRows)
private def box17503_10_gram95_run8 : Option (Grid 11) := box17503_10_gram95_run8Rows.map Grid.ofRows
private theorem box17503_10_gram95_run8_eq : (box17503_10_gram95_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a1)) = box17503_10_gram95_run8 := by decide +kernel

private def box17503_10_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram95_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_10_gram95_run16 : Option (Grid 11) := box17503_10_gram95_run16Rows.map Grid.ofRows
private theorem box17503_10_gram95_run16_eq : (box17503_10_gram95_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_10_gram95_run16 := by decide +kernel

private theorem box17503_10_gram95_run : box17503_10_gram91_right.bind (run row17503Orientation.signs 19 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a890a1a980512050a8) = box17503_10_gram95_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a890a1a980512050a8 box17503_10_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a1a25182312130321021a9927697a1 box17503_10_gram95_run8_eq (box17503_10_gram95_run16_eq))

def box17503_10_gram95 : Tree 11 := .close 19 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a890a1a980512050a8
private theorem box17503_10_gram95_checked : box17503_10_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram91_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram95_run (by decide +kernel)

def box17503_10_gram91 : Tree 11 := .split 9 0xa041403143819041918484a172a140a1a081 8 10 (-161370278254331) box17503_10_gram92 box17503_10_gram95
private theorem box17503_10_gram91_checked : box17503_10_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram87_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram91_run box17503_10_gram91_left_eq box17503_10_gram91_right_eq box17503_10_gram92_checked box17503_10_gram95_checked

def box17503_10_gram87 : Tree 11 := .split 2 0xa0818031 1 10 (36117040247763) box17503_10_gram88 box17503_10_gram91
private theorem box17503_10_gram87_checked : box17503_10_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram86_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram87_run box17503_10_gram87_left_eq box17503_10_gram87_right_eq box17503_10_gram88_checked box17503_10_gram91_checked

private def box17503_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram86_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031))).map Grid.toRows)
private def box17503_10_gram96_run0 : Option (Grid 11) := box17503_10_gram96_run0Rows.map Grid.ofRows
private theorem box17503_10_gram96_run0_eq : (box17503_10_gram86_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031)) = box17503_10_gram96_run0 := by decide +kernel

private def box17503_10_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram96_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram96_run8 : Option (Grid 11) := box17503_10_gram96_run8Rows.map Grid.ofRows
private theorem box17503_10_gram96_run8_eq : (box17503_10_gram96_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram96_run8 := by decide +kernel

private theorem box17503_10_gram96_run : box17503_10_gram86_right.bind (run row17503Orientation.signs 9 0xa04140314381a984918484a1a08184318031) = box17503_10_gram96_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381a984918484a1a08184318031 box17503_10_gram96_run0_eq (box17503_10_gram96_run8_eq)

private def box17503_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram96_run8 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram96_left : Option (Grid 11) := box17503_10_gram96_leftRows.map Grid.ofRows
private theorem box17503_10_gram96_left_eq : splitChild? row17503Orientation.signs box17503_10_gram96_run8 0 0 1 10 (36117040247763) false = box17503_10_gram96_left := by decide +kernel

private def box17503_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram96_run8 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram96_right : Option (Grid 11) := box17503_10_gram96_rightRows.map Grid.ofRows
private theorem box17503_10_gram96_right_eq : splitChild? row17503Orientation.signs box17503_10_gram96_run8 0 0 1 10 (36117040247763) true = box17503_10_gram96_right := by decide +kernel

private def box17503_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram96_left.bind (run row17503Orientation.signs 8 0x72a190a121a0a980908490a1a04140314381a984918484a140a1))).map Grid.toRows)
private def box17503_10_gram97_run0 : Option (Grid 11) := box17503_10_gram97_run0Rows.map Grid.ofRows
private theorem box17503_10_gram97_run0_eq : (box17503_10_gram96_left.bind (run row17503Orientation.signs 8 0x72a190a121a0a980908490a1a04140314381a984918484a140a1)) = box17503_10_gram97_run0 := by decide +kernel

private def box17503_10_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram97_run0.bind (run row17503Orientation.signs 5 0x72a190a121a0a9809084))).map Grid.toRows)
private def box17503_10_gram97_run8 : Option (Grid 11) := box17503_10_gram97_run8Rows.map Grid.ofRows
private theorem box17503_10_gram97_run8_eq : (box17503_10_gram97_run0.bind (run row17503Orientation.signs 5 0x72a190a121a0a9809084)) = box17503_10_gram97_run8 := by decide +kernel

private theorem box17503_10_gram97_run : box17503_10_gram96_left.bind (run row17503Orientation.signs 13 0x72a190a121a0a980908490a1a04140314381a984918484a140a1) = box17503_10_gram97_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x72a190a121a0a980908490a1a04140314381a984918484a140a1 box17503_10_gram97_run0_eq (box17503_10_gram97_run8_eq)

private def box17503_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram97_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram97_left : Option (Grid 11) := box17503_10_gram97_leftRows.map Grid.ofRows
private theorem box17503_10_gram97_left_eq : splitChild? row17503Orientation.signs box17503_10_gram97_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram97_left := by decide +kernel

private def box17503_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram97_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram97_right : Option (Grid 11) := box17503_10_gram97_rightRows.map Grid.ofRows
private theorem box17503_10_gram97_right_eq : splitChild? row17503Orientation.signs box17503_10_gram97_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram97_right := by decide +kernel

private def box17503_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram97_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980))).map Grid.toRows)
private def box17503_10_gram98_run0 : Option (Grid 11) := box17503_10_gram98_run0Rows.map Grid.ofRows
private theorem box17503_10_gram98_run0_eq : (box17503_10_gram97_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980)) = box17503_10_gram98_run0 := by decide +kernel

private def box17503_10_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram98_run0.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9))).map Grid.toRows)
private def box17503_10_gram98_run8 : Option (Grid 11) := box17503_10_gram98_run8Rows.map Grid.ofRows
private theorem box17503_10_gram98_run8_eq : (box17503_10_gram98_run0.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9)) = box17503_10_gram98_run8 := by decide +kernel

private theorem box17503_10_gram98_run : box17503_10_gram97_left.bind (run row17503Orientation.signs 13 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980) = box17503_10_gram98_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980 box17503_10_gram98_run0_eq (box17503_10_gram98_run8_eq)

def box17503_10_gram98 : Tree 11 := .close 13 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980
private theorem box17503_10_gram98_checked : box17503_10_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram97_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram98_run (by decide +kernel)

private def box17503_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram97_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25151a8512050a8))).map Grid.toRows)
private def box17503_10_gram99_run0 : Option (Grid 11) := box17503_10_gram99_run0Rows.map Grid.ofRows
private theorem box17503_10_gram99_run0_eq : (box17503_10_gram97_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25151a8512050a8)) = box17503_10_gram99_run0 := by decide +kernel

private def box17503_10_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram99_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_10_gram99_run8 : Option (Grid 11) := box17503_10_gram99_run8Rows.map Grid.ofRows
private theorem box17503_10_gram99_run8_eq : (box17503_10_gram99_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_10_gram99_run8 := by decide +kernel

private theorem box17503_10_gram99_run : box17503_10_gram97_right.bind (run row17503Orientation.signs 9 0x512021a9927697a172a1a25151a8512050a8) = box17503_10_gram99_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a172a1a25151a8512050a8 box17503_10_gram99_run0_eq (box17503_10_gram99_run8_eq)

def box17503_10_gram99 : Tree 11 := .close 9 0x512021a9927697a172a1a25151a8512050a8
private theorem box17503_10_gram99_checked : box17503_10_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram97_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram99_run (by decide +kernel)

def box17503_10_gram97 : Tree 11 := .split 13 0x72a190a121a0a980908490a1a04140314381a984918484a140a1 8 10 (-161370278254331) box17503_10_gram98 box17503_10_gram99
private theorem box17503_10_gram97_checked : box17503_10_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram97_run box17503_10_gram97_left_eq box17503_10_gram97_right_eq box17503_10_gram98_checked box17503_10_gram99_checked

private def box17503_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram96_right.bind (run row17503Orientation.signs 8 0x84204298927682a572a1a271729697a192a142a021a0a9809184908484a190a140a1a081))).map Grid.toRows)
private def box17503_10_gram100_run0 : Option (Grid 11) := box17503_10_gram100_run0Rows.map Grid.ofRows
private theorem box17503_10_gram100_run0_eq : (box17503_10_gram96_right.bind (run row17503Orientation.signs 8 0x84204298927682a572a1a271729697a192a142a021a0a9809184908484a190a140a1a081)) = box17503_10_gram100_run0 := by decide +kernel

private def box17503_10_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram100_run0.bind (run row17503Orientation.signs 8 0x84204298927682a572a1a271729697a192a142a0))).map Grid.toRows)
private def box17503_10_gram100_run8 : Option (Grid 11) := box17503_10_gram100_run8Rows.map Grid.ofRows
private theorem box17503_10_gram100_run8_eq : (box17503_10_gram100_run0.bind (run row17503Orientation.signs 8 0x84204298927682a572a1a271729697a192a142a0)) = box17503_10_gram100_run8 := by decide +kernel

private def box17503_10_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram100_run8.bind (run row17503Orientation.signs 2 0x84204298))).map Grid.toRows)
private def box17503_10_gram100_run16 : Option (Grid 11) := box17503_10_gram100_run16Rows.map Grid.ofRows
private theorem box17503_10_gram100_run16_eq : (box17503_10_gram100_run8.bind (run row17503Orientation.signs 2 0x84204298)) = box17503_10_gram100_run16 := by decide +kernel

private theorem box17503_10_gram100_run : box17503_10_gram96_right.bind (run row17503Orientation.signs 18 0x84204298927682a572a1a271729697a192a142a021a0a9809184908484a190a140a1a081) = box17503_10_gram100_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84204298927682a572a1a271729697a192a142a021a0a9809184908484a190a140a1a081 box17503_10_gram100_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84204298927682a572a1a271729697a192a142a0 box17503_10_gram100_run8_eq (box17503_10_gram100_run16_eq))

def box17503_10_gram100 : Tree 11 := .close 18 0x84204298927682a572a1a271729697a192a142a021a0a9809184908484a190a140a1a081
private theorem box17503_10_gram100_checked : box17503_10_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram100_run (by decide +kernel)

def box17503_10_gram96 : Tree 11 := .split 9 0xa04140314381a984918484a1a08184318031 1 10 (36117040247763) box17503_10_gram97 box17503_10_gram100
private theorem box17503_10_gram96_checked : box17503_10_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram96_run box17503_10_gram96_left_eq box17503_10_gram96_right_eq box17503_10_gram97_checked box17503_10_gram100_checked

def box17503_10_gram86 : Tree 11 := .split 2 0xa28582a5 1 8 (174642295447019) box17503_10_gram87 box17503_10_gram96
private theorem box17503_10_gram86_checked : box17503_10_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram86_run box17503_10_gram86_left_eq box17503_10_gram86_right_eq box17503_10_gram87_checked box17503_10_gram96_checked

def box17503_10_gram80 : Tree 11 := .split 3 0x904140314381 8 10 (-173895602054987) box17503_10_gram81 box17503_10_gram86
private theorem box17503_10_gram80_checked : box17503_10_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram80_run box17503_10_gram80_left_eq box17503_10_gram80_right_eq box17503_10_gram81_checked box17503_10_gram86_checked

def box17503_10_gram68 : Tree 11 := .split 1 0x8431 1 10 (23591716447107) box17503_10_gram69 box17503_10_gram80
private theorem box17503_10_gram68_checked : box17503_10_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram68_run box17503_10_gram68_left_eq box17503_10_gram68_right_eq box17503_10_gram69_checked box17503_10_gram80_checked

def box17503_10_gram44 : Tree 11 := .split 10 0xa28582a5a28582a5a28582a5a28582a5a28584a5 1 8 (150338341237739) box17503_10_gram45 box17503_10_gram68
theorem box17503_10_gram44_checked : box17503_10_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram44_run box17503_10_gram44_left_eq box17503_10_gram44_right_eq box17503_10_gram45_checked box17503_10_gram68_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
