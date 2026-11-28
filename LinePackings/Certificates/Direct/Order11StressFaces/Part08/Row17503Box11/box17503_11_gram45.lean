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
private def box17503_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram44_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_11_gram45_run0 : Option (Grid 11) := box17503_11_gram45_run0Rows.map Grid.ofRows
private theorem box17503_11_gram45_run0_eq : (box17503_11_gram44_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_11_gram45_run0 := by decide +kernel

private theorem box17503_11_gram45_run : box17503_11_gram44_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_11_gram45_run0 :=
  box17503_11_gram45_run0_eq

private def box17503_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram45_run0 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram45_left : Option (Grid 11) := box17503_11_gram45_leftRows.map Grid.ofRows
private theorem box17503_11_gram45_left_eq : splitChild? row17503Orientation.signs box17503_11_gram45_run0 0 0 1 10 (24707699522148) false = box17503_11_gram45_left := by decide +kernel

private def box17503_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram45_run0 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram45_right : Option (Grid 11) := box17503_11_gram45_rightRows.map Grid.ofRows
private theorem box17503_11_gram45_right_eq : splitChild? row17503Orientation.signs box17503_11_gram45_run0 0 0 1 10 (24707699522148) true = box17503_11_gram45_right := by decide +kernel

private def box17503_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram45_left.bind (run row17503Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box17503_11_gram46_run0 : Option (Grid 11) := box17503_11_gram46_run0Rows.map Grid.ofRows
private theorem box17503_11_gram46_run0_eq : (box17503_11_gram45_left.bind (run row17503Orientation.signs 2 0x42a1a041)) = box17503_11_gram46_run0 := by decide +kernel

private theorem box17503_11_gram46_run : box17503_11_gram45_left.bind (run row17503Orientation.signs 2 0x42a1a041) = box17503_11_gram46_run0 :=
  box17503_11_gram46_run0_eq

private def box17503_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram46_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram46_left : Option (Grid 11) := box17503_11_gram46_leftRows.map Grid.ofRows
private theorem box17503_11_gram46_left_eq : splitChild? row17503Orientation.signs box17503_11_gram46_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram46_left := by decide +kernel

private def box17503_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram46_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram46_right : Option (Grid 11) := box17503_11_gram46_rightRows.map Grid.ofRows
private theorem box17503_11_gram46_right_eq : splitChild? row17503Orientation.signs box17503_11_gram46_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram46_right := by decide +kernel

private def box17503_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram46_left.bind (run row17503Orientation.signs 6 0x53a8a3415183438195a884a1))).map Grid.toRows)
private def box17503_11_gram47_run0 : Option (Grid 11) := box17503_11_gram47_run0Rows.map Grid.ofRows
private theorem box17503_11_gram47_run0_eq : (box17503_11_gram46_left.bind (run row17503Orientation.signs 6 0x53a8a3415183438195a884a1)) = box17503_11_gram47_run0 := by decide +kernel

private theorem box17503_11_gram47_run : box17503_11_gram46_left.bind (run row17503Orientation.signs 6 0x53a8a3415183438195a884a1) = box17503_11_gram47_run0 :=
  box17503_11_gram47_run0_eq

private def box17503_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram47_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram47_left : Option (Grid 11) := box17503_11_gram47_leftRows.map Grid.ofRows
private theorem box17503_11_gram47_left_eq : splitChild? row17503Orientation.signs box17503_11_gram47_run0 0 0 1 8 (126722505192529) false = box17503_11_gram47_left := by decide +kernel

private def box17503_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram47_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram47_right : Option (Grid 11) := box17503_11_gram47_rightRows.map Grid.ofRows
private theorem box17503_11_gram47_right_eq : splitChild? row17503Orientation.signs box17503_11_gram47_run0 0 0 1 8 (126722505192529) true = box17503_11_gram47_right := by decide +kernel

private def box17503_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram47_left.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183708387a184a1a381a081408187318031))).map Grid.toRows)
private def box17503_11_gram48_run0 : Option (Grid 11) := box17503_11_gram48_run0Rows.map Grid.ofRows
private theorem box17503_11_gram48_run0_eq : (box17503_11_gram47_left.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183708387a184a1a381a081408187318031)) = box17503_11_gram48_run0 := by decide +kernel

private def box17503_11_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram48_run0.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183))).map Grid.toRows)
private def box17503_11_gram48_run8 : Option (Grid 11) := box17503_11_gram48_run8Rows.map Grid.ofRows
private theorem box17503_11_gram48_run8_eq : (box17503_11_gram48_run0.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183)) = box17503_11_gram48_run8 := by decide +kernel

private def box17503_11_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram48_run8.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a251))).map Grid.toRows)
private def box17503_11_gram48_run16 : Option (Grid 11) := box17503_11_gram48_run16Rows.map Grid.ofRows
private theorem box17503_11_gram48_run16_eq : (box17503_11_gram48_run8.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a251)) = box17503_11_gram48_run16 := by decide +kernel

private def box17503_11_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram48_run16.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285))).map Grid.toRows)
private def box17503_11_gram48_run24 : Option (Grid 11) := box17503_11_gram48_run24Rows.map Grid.ofRows
private theorem box17503_11_gram48_run24_eq : (box17503_11_gram48_run16.bind (run row17503Orientation.signs 8 0xa820a210821021a9927682a5a2857285)) = box17503_11_gram48_run24 := by decide +kernel

private theorem box17503_11_gram48_run : box17503_11_gram47_left.bind (run row17503Orientation.signs 32 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183708387a184a1a381a081408187318031) = box17503_11_gram48_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183708387a184a1a381a081408187318031 box17503_11_gram48_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183 box17503_11_gram48_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a251 box17503_11_gram48_run16_eq (box17503_11_gram48_run24_eq)))

def box17503_11_gram48 : Tree 11 := .close 32 0xa820a210821021a9927682a5a2857285a085a073507350a297a175a182a1a25187318240421051a85187a98475837183708387a184a1a381a081408187318031
private theorem box17503_11_gram48_checked : box17503_11_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram48_run (by decide +kernel)

private def box17503_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram47_right.bind (run row17503Orientation.signs 8 0x50a2a041403143819031a98493849184518384a18031))).map Grid.toRows)
private def box17503_11_gram49_run0 : Option (Grid 11) := box17503_11_gram49_run0Rows.map Grid.ofRows
private theorem box17503_11_gram49_run0_eq : (box17503_11_gram47_right.bind (run row17503Orientation.signs 8 0x50a2a041403143819031a98493849184518384a18031)) = box17503_11_gram49_run0 := by decide +kernel

private def box17503_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram49_run0.bind (run row17503Orientation.signs 3 0x50a2a0414031))).map Grid.toRows)
private def box17503_11_gram49_run8 : Option (Grid 11) := box17503_11_gram49_run8Rows.map Grid.ofRows
private theorem box17503_11_gram49_run8_eq : (box17503_11_gram49_run0.bind (run row17503Orientation.signs 3 0x50a2a0414031)) = box17503_11_gram49_run8 := by decide +kernel

private theorem box17503_11_gram49_run : box17503_11_gram47_right.bind (run row17503Orientation.signs 11 0x50a2a041403143819031a98493849184518384a18031) = box17503_11_gram49_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x50a2a041403143819031a98493849184518384a18031 box17503_11_gram49_run0_eq (box17503_11_gram49_run8_eq)

private def box17503_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram49_run8 0 0 1 10 (12231384150709) false).map Grid.toRows)
private def box17503_11_gram49_left : Option (Grid 11) := box17503_11_gram49_leftRows.map Grid.ofRows
private theorem box17503_11_gram49_left_eq : splitChild? row17503Orientation.signs box17503_11_gram49_run8 0 0 1 10 (12231384150709) false = box17503_11_gram49_left := by decide +kernel

private def box17503_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram49_run8 0 0 1 10 (12231384150709) true).map Grid.toRows)
private def box17503_11_gram49_right : Option (Grid 11) := box17503_11_gram49_rightRows.map Grid.ofRows
private theorem box17503_11_gram49_right_eq : splitChild? row17503Orientation.signs box17503_11_gram49_run8 0 0 1 10 (12231384150709) true = box17503_11_gram49_right := by decide +kernel

private def box17503_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram49_left.bind (run row17503Orientation.signs 8 0xa2717261a251218082302130321061a921a951a8a697927691a4a98497a184a172a1a941))).map Grid.toRows)
private def box17503_11_gram50_run0 : Option (Grid 11) := box17503_11_gram50_run0Rows.map Grid.ofRows
private theorem box17503_11_gram50_run0_eq : (box17503_11_gram49_left.bind (run row17503Orientation.signs 8 0xa2717261a251218082302130321061a921a951a8a697927691a4a98497a184a172a1a941)) = box17503_11_gram50_run0 := by decide +kernel

private def box17503_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram50_run0.bind (run row17503Orientation.signs 8 0xa2717261a251218082302130321061a921a951a8))).map Grid.toRows)
private def box17503_11_gram50_run8 : Option (Grid 11) := box17503_11_gram50_run8Rows.map Grid.ofRows
private theorem box17503_11_gram50_run8_eq : (box17503_11_gram50_run0.bind (run row17503Orientation.signs 8 0xa2717261a251218082302130321061a921a951a8)) = box17503_11_gram50_run8 := by decide +kernel

private def box17503_11_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram50_run8.bind (run row17503Orientation.signs 2 0xa2717261))).map Grid.toRows)
private def box17503_11_gram50_run16 : Option (Grid 11) := box17503_11_gram50_run16Rows.map Grid.ofRows
private theorem box17503_11_gram50_run16_eq : (box17503_11_gram50_run8.bind (run row17503Orientation.signs 2 0xa2717261)) = box17503_11_gram50_run16 := by decide +kernel

private theorem box17503_11_gram50_run : box17503_11_gram49_left.bind (run row17503Orientation.signs 18 0xa2717261a251218082302130321061a921a951a8a697927691a4a98497a184a172a1a941) = box17503_11_gram50_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa2717261a251218082302130321061a921a951a8a697927691a4a98497a184a172a1a941 box17503_11_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa2717261a251218082302130321061a921a951a8 box17503_11_gram50_run8_eq (box17503_11_gram50_run16_eq))

def box17503_11_gram50 : Tree 11 := .close 18 0xa2717261a251218082302130321061a921a951a8a697927691a4a98497a184a172a1a941
private theorem box17503_11_gram50_checked : box17503_11_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram50_run (by decide +kernel)

private def box17503_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram49_right.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a07397a184a172a190a170a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram51_run0 : Option (Grid 11) := box17503_11_gram51_run0Rows.map Grid.ofRows
private theorem box17503_11_gram51_run0_eq : (box17503_11_gram49_right.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a07397a184a172a190a170a140a1a381a081)) = box17503_11_gram51_run0 := by decide +kernel

private def box17503_11_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram51_run0.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a073))).map Grid.toRows)
private def box17503_11_gram51_run8 : Option (Grid 11) := box17503_11_gram51_run8Rows.map Grid.ofRows
private theorem box17503_11_gram51_run8_eq : (box17503_11_gram51_run0.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a073)) = box17503_11_gram51_run8 := by decide +kernel

private def box17503_11_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram51_run8.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a98021303210))).map Grid.toRows)
private def box17503_11_gram51_run16 : Option (Grid 11) := box17503_11_gram51_run16Rows.map Grid.ofRows
private theorem box17503_11_gram51_run16_eq : (box17503_11_gram51_run8.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a98021303210)) = box17503_11_gram51_run16 := by decide +kernel

private def box17503_11_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram51_run16.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a992769052))).map Grid.toRows)
private def box17503_11_gram51_run24 : Option (Grid 11) := box17503_11_gram51_run24Rows.map Grid.ofRows
private theorem box17503_11_gram51_run24_eq : (box17503_11_gram51_run16.bind (run row17503Orientation.signs 8 0xa08550a2a092a05292a190a1a251a290a9802130321021a992769052)) = box17503_11_gram51_run24 := by decide +kernel

private def box17503_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram51_run24.bind (run row17503Orientation.signs 6 0xa08550a2a092a05292a190a1))).map Grid.toRows)
private def box17503_11_gram51_run32 : Option (Grid 11) := box17503_11_gram51_run32Rows.map Grid.ofRows
private theorem box17503_11_gram51_run32_eq : (box17503_11_gram51_run24.bind (run row17503Orientation.signs 6 0xa08550a2a092a05292a190a1)) = box17503_11_gram51_run32 := by decide +kernel

private theorem box17503_11_gram51_run : box17503_11_gram49_right.bind (run row17503Orientation.signs 38 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a07397a184a172a190a170a140a1a381a081) = box17503_11_gram51_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a07397a184a172a190a170a140a1a381a081 box17503_11_gram51_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a073 box17503_11_gram51_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a98021303210 box17503_11_gram51_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa08550a2a092a05292a190a1a251a290a9802130321021a992769052 box17503_11_gram51_run24_eq (box17503_11_gram51_run32_eq))))

def box17503_11_gram51 : Tree 11 := .close 38 0xa08550a2a092a05292a190a1a251a290a9802130321021a99276905297a192a172a190a1a941a9802130321021a951a850a89276a98491849084a07397a184a172a190a170a140a1a381a081
private theorem box17503_11_gram51_checked : box17503_11_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram51_run (by decide +kernel)

def box17503_11_gram49 : Tree 11 := .split 11 0x50a2a041403143819031a98493849184518384a18031 1 10 (12231384150709) box17503_11_gram50 box17503_11_gram51
private theorem box17503_11_gram49_checked : box17503_11_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram49_run box17503_11_gram49_left_eq box17503_11_gram49_right_eq box17503_11_gram50_checked box17503_11_gram51_checked

def box17503_11_gram47 : Tree 11 := .split 6 0x53a8a3415183438195a884a1 1 8 (126722505192529) box17503_11_gram48 box17503_11_gram49
private theorem box17503_11_gram47_checked : box17503_11_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram47_run box17503_11_gram47_left_eq box17503_11_gram47_right_eq box17503_11_gram48_checked box17503_11_gram49_checked

private def box17503_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram46_right.bind (run row17503Orientation.signs 8 0xa92121a0a280821021a9927682a5a285a07397a182a172a1a387a285a984708387a184a182a1a081))).map Grid.toRows)
private def box17503_11_gram52_run0 : Option (Grid 11) := box17503_11_gram52_run0Rows.map Grid.ofRows
private theorem box17503_11_gram52_run0_eq : (box17503_11_gram46_right.bind (run row17503Orientation.signs 8 0xa92121a0a280821021a9927682a5a285a07397a182a172a1a387a285a984708387a184a182a1a081)) = box17503_11_gram52_run0 := by decide +kernel

private def box17503_11_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram52_run0.bind (run row17503Orientation.signs 8 0xa92121a0a280821021a9927682a5a285a07397a182a172a1))).map Grid.toRows)
private def box17503_11_gram52_run8 : Option (Grid 11) := box17503_11_gram52_run8Rows.map Grid.ofRows
private theorem box17503_11_gram52_run8_eq : (box17503_11_gram52_run0.bind (run row17503Orientation.signs 8 0xa92121a0a280821021a9927682a5a285a07397a182a172a1)) = box17503_11_gram52_run8 := by decide +kernel

private def box17503_11_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram52_run8.bind (run row17503Orientation.signs 4 0xa92121a0a2808210))).map Grid.toRows)
private def box17503_11_gram52_run16 : Option (Grid 11) := box17503_11_gram52_run16Rows.map Grid.ofRows
private theorem box17503_11_gram52_run16_eq : (box17503_11_gram52_run8.bind (run row17503Orientation.signs 4 0xa92121a0a2808210)) = box17503_11_gram52_run16 := by decide +kernel

private theorem box17503_11_gram52_run : box17503_11_gram46_right.bind (run row17503Orientation.signs 20 0xa92121a0a280821021a9927682a5a285a07397a182a172a1a387a285a984708387a184a182a1a081) = box17503_11_gram52_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa92121a0a280821021a9927682a5a285a07397a182a172a1a387a285a984708387a184a182a1a081 box17503_11_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa92121a0a280821021a9927682a5a285a07397a182a172a1 box17503_11_gram52_run8_eq (box17503_11_gram52_run16_eq))

def box17503_11_gram52 : Tree 11 := .close 20 0xa92121a0a280821021a9927682a5a285a07397a182a172a1a387a285a984708387a184a182a1a081
private theorem box17503_11_gram52_checked : box17503_11_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram52_run (by decide +kernel)

def box17503_11_gram46 : Tree 11 := .split 2 0x42a1a041 8 10 (-174423483979418) box17503_11_gram47 box17503_11_gram52
private theorem box17503_11_gram46_checked : box17503_11_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram46_run box17503_11_gram46_left_eq box17503_11_gram46_right_eq box17503_11_gram47_checked box17503_11_gram52_checked

private def box17503_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram45_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_11_gram53_run0 : Option (Grid 11) := box17503_11_gram53_run0Rows.map Grid.ofRows
private theorem box17503_11_gram53_run0_eq : (box17503_11_gram45_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_11_gram53_run0 := by decide +kernel

private theorem box17503_11_gram53_run : box17503_11_gram45_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_11_gram53_run0 :=
  box17503_11_gram53_run0_eq

private def box17503_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram53_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram53_left : Option (Grid 11) := box17503_11_gram53_leftRows.map Grid.ofRows
private theorem box17503_11_gram53_left_eq : splitChild? row17503Orientation.signs box17503_11_gram53_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram53_left := by decide +kernel

private def box17503_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram53_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram53_right : Option (Grid 11) := box17503_11_gram53_rightRows.map Grid.ofRows
private theorem box17503_11_gram53_right_eq : splitChild? row17503Orientation.signs box17503_11_gram53_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram53_right := by decide +kernel

private theorem box17503_11_gram54_run : box17503_11_gram53_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram53_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram53_left

private def box17503_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram53_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram54_left : Option (Grid 11) := box17503_11_gram54_leftRows.map Grid.ofRows
private theorem box17503_11_gram54_left_eq : splitChild? row17503Orientation.signs box17503_11_gram53_left 0 0 1 8 (126722505192529) false = box17503_11_gram54_left := by decide +kernel

private def box17503_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram53_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram54_right : Option (Grid 11) := box17503_11_gram54_rightRows.map Grid.ofRows
private theorem box17503_11_gram54_right_eq : splitChild? row17503Orientation.signs box17503_11_gram53_left 0 0 1 8 (126722505192529) true = box17503_11_gram54_right := by decide +kernel

private def box17503_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram54_left.bind (run row17503Orientation.signs 7 0x518775a85183908387a187318031))).map Grid.toRows)
private def box17503_11_gram55_run0 : Option (Grid 11) := box17503_11_gram55_run0Rows.map Grid.ofRows
private theorem box17503_11_gram55_run0_eq : (box17503_11_gram54_left.bind (run row17503Orientation.signs 7 0x518775a85183908387a187318031)) = box17503_11_gram55_run0 := by decide +kernel

private theorem box17503_11_gram55_run : box17503_11_gram54_left.bind (run row17503Orientation.signs 7 0x518775a85183908387a187318031) = box17503_11_gram55_run0 :=
  box17503_11_gram55_run0_eq

private def box17503_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram55_run0 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram55_left : Option (Grid 11) := box17503_11_gram55_leftRows.map Grid.ofRows
private theorem box17503_11_gram55_left_eq : splitChild? row17503Orientation.signs box17503_11_gram55_run0 0 0 1 10 (37184014893587) false = box17503_11_gram55_left := by decide +kernel

private def box17503_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram55_run0 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram55_right : Option (Grid 11) := box17503_11_gram55_rightRows.map Grid.ofRows
private theorem box17503_11_gram55_right_eq : splitChild? row17503Orientation.signs box17503_11_gram55_run0 0 0 1 10 (37184014893587) true = box17503_11_gram55_right := by decide +kernel

private def box17503_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram55_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251518787a5a984918487a175a184a1))).map Grid.toRows)
private def box17503_11_gram56_run0 : Option (Grid 11) := box17503_11_gram56_run0Rows.map Grid.ofRows
private theorem box17503_11_gram56_run0_eq : (box17503_11_gram55_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251518787a5a984918487a175a184a1)) = box17503_11_gram56_run0 := by decide +kernel

private def box17503_11_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram56_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1))).map Grid.toRows)
private def box17503_11_gram56_run8 : Option (Grid 11) := box17503_11_gram56_run8Rows.map Grid.ofRows
private theorem box17503_11_gram56_run8_eq : (box17503_11_gram56_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1)) = box17503_11_gram56_run8 := by decide +kernel

private theorem box17503_11_gram56_run : box17503_11_gram55_left.bind (run row17503Orientation.signs 16 0x218021308210321021a9927697a172a1a251518787a5a984918487a175a184a1) = box17503_11_gram56_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x218021308210321021a9927697a172a1a251518787a5a984918487a175a184a1 box17503_11_gram56_run0_eq (box17503_11_gram56_run8_eq)

def box17503_11_gram56 : Tree 11 := .close 16 0x218021308210321021a9927697a172a1a251518787a5a984918487a175a184a1
private theorem box17503_11_gram56_checked : box17503_11_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram56_run (by decide +kernel)

private def box17503_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram55_right.bind (run row17503Orientation.signs 8 0x75a1518787a597a175a1a98051879184908475a184a142a1a081))).map Grid.toRows)
private def box17503_11_gram57_run0 : Option (Grid 11) := box17503_11_gram57_run0Rows.map Grid.ofRows
private theorem box17503_11_gram57_run0_eq : (box17503_11_gram55_right.bind (run row17503Orientation.signs 8 0x75a1518787a597a175a1a98051879184908475a184a142a1a081)) = box17503_11_gram57_run0 := by decide +kernel

private def box17503_11_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram57_run0.bind (run row17503Orientation.signs 5 0x75a1518787a597a175a1))).map Grid.toRows)
private def box17503_11_gram57_run8 : Option (Grid 11) := box17503_11_gram57_run8Rows.map Grid.ofRows
private theorem box17503_11_gram57_run8_eq : (box17503_11_gram57_run0.bind (run row17503Orientation.signs 5 0x75a1518787a597a175a1)) = box17503_11_gram57_run8 := by decide +kernel

private theorem box17503_11_gram57_run : box17503_11_gram55_right.bind (run row17503Orientation.signs 13 0x75a1518787a597a175a1a98051879184908475a184a142a1a081) = box17503_11_gram57_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x75a1518787a597a175a1a98051879184908475a184a142a1a081 box17503_11_gram57_run0_eq (box17503_11_gram57_run8_eq)

private def box17503_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram57_run8 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram57_left : Option (Grid 11) := box17503_11_gram57_leftRows.map Grid.ofRows
private theorem box17503_11_gram57_left_eq : splitChild? row17503Orientation.signs box17503_11_gram57_run8 0 0 8 10 (-186899799350857) false = box17503_11_gram57_left := by decide +kernel

private def box17503_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram57_run8 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram57_right : Option (Grid 11) := box17503_11_gram57_rightRows.map Grid.ofRows
private theorem box17503_11_gram57_right_eq : splitChild? row17503Orientation.signs box17503_11_gram57_run8 0 0 8 10 (-186899799350857) true = box17503_11_gram57_right := by decide +kernel

private def box17503_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram57_left.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28597a17251a9808240421051a8908484a190a1a0814081a980))).map Grid.toRows)
private def box17503_11_gram58_run0 : Option (Grid 11) := box17503_11_gram58_run0Rows.map Grid.ofRows
private theorem box17503_11_gram58_run0_eq : (box17503_11_gram57_left.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28597a17251a9808240421051a8908484a190a1a0814081a980)) = box17503_11_gram58_run0 := by decide +kernel

private def box17503_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram58_run0.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28597a17251a9808240))).map Grid.toRows)
private def box17503_11_gram58_run8 : Option (Grid 11) := box17503_11_gram58_run8Rows.map Grid.ofRows
private theorem box17503_11_gram58_run8_eq : (box17503_11_gram58_run0.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28597a17251a9808240)) = box17503_11_gram58_run8 := by decide +kernel

private def box17503_11_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram58_run8.bind (run row17503Orientation.signs 2 0x21808210))).map Grid.toRows)
private def box17503_11_gram58_run16 : Option (Grid 11) := box17503_11_gram58_run16Rows.map Grid.ofRows
private theorem box17503_11_gram58_run16_eq : (box17503_11_gram58_run8.bind (run row17503Orientation.signs 2 0x21808210)) = box17503_11_gram58_run16 := by decide +kernel

private theorem box17503_11_gram58_run : box17503_11_gram57_left.bind (run row17503Orientation.signs 18 0x2180821021a9927682a5a28597a17251a9808240421051a8908484a190a1a0814081a980) = box17503_11_gram58_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x2180821021a9927682a5a28597a17251a9808240421051a8908484a190a1a0814081a980 box17503_11_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x2180821021a9927682a5a28597a17251a9808240 box17503_11_gram58_run8_eq (box17503_11_gram58_run16_eq))

def box17503_11_gram58 : Tree 11 := .close 18 0x2180821021a9927682a5a28597a17251a9808240421051a8908484a190a1a0814081a980
private theorem box17503_11_gram58_checked : box17503_11_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram58_run (by decide +kernel)

private def box17503_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram57_right.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172812180215050a8518750a287a1a081))).map Grid.toRows)
private def box17503_11_gram59_run0 : Option (Grid 11) := box17503_11_gram59_run0Rows.map Grid.ofRows
private theorem box17503_11_gram59_run0_eq : (box17503_11_gram57_right.bind (run row17503Orientation.signs 8 0x92767285976275a192a182a172812180215050a8518750a287a1a081)) = box17503_11_gram59_run0 := by decide +kernel

private def box17503_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram59_run0.bind (run row17503Orientation.signs 6 0x92767285976275a192a182a1))).map Grid.toRows)
private def box17503_11_gram59_run8 : Option (Grid 11) := box17503_11_gram59_run8Rows.map Grid.ofRows
private theorem box17503_11_gram59_run8_eq : (box17503_11_gram59_run0.bind (run row17503Orientation.signs 6 0x92767285976275a192a182a1)) = box17503_11_gram59_run8 := by decide +kernel

private theorem box17503_11_gram59_run : box17503_11_gram57_right.bind (run row17503Orientation.signs 14 0x92767285976275a192a182a172812180215050a8518750a287a1a081) = box17503_11_gram59_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x92767285976275a192a182a172812180215050a8518750a287a1a081 box17503_11_gram59_run0_eq (box17503_11_gram59_run8_eq)

def box17503_11_gram59 : Tree 11 := .close 14 0x92767285976275a192a182a172812180215050a8518750a287a1a081
private theorem box17503_11_gram59_checked : box17503_11_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram59_run (by decide +kernel)

def box17503_11_gram57 : Tree 11 := .split 13 0x75a1518787a597a175a1a98051879184908475a184a142a1a081 8 10 (-186899799350857) box17503_11_gram58 box17503_11_gram59
private theorem box17503_11_gram57_checked : box17503_11_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram57_run box17503_11_gram57_left_eq box17503_11_gram57_right_eq box17503_11_gram58_checked box17503_11_gram59_checked

def box17503_11_gram55 : Tree 11 := .split 7 0x518775a85183908387a187318031 1 10 (37184014893587) box17503_11_gram56 box17503_11_gram57
private theorem box17503_11_gram55_checked : box17503_11_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram55_run box17503_11_gram55_left_eq box17503_11_gram55_right_eq box17503_11_gram56_checked box17503_11_gram57_checked

private def box17503_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram54_right.bind (run row17503Orientation.signs 6 0xa341908393814381a0818031))).map Grid.toRows)
private def box17503_11_gram60_run0 : Option (Grid 11) := box17503_11_gram60_run0Rows.map Grid.ofRows
private theorem box17503_11_gram60_run0_eq : (box17503_11_gram54_right.bind (run row17503Orientation.signs 6 0xa341908393814381a0818031)) = box17503_11_gram60_run0 := by decide +kernel

private theorem box17503_11_gram60_run : box17503_11_gram54_right.bind (run row17503Orientation.signs 6 0xa341908393814381a0818031) = box17503_11_gram60_run0 :=
  box17503_11_gram60_run0_eq

private def box17503_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram60_run0 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram60_left : Option (Grid 11) := box17503_11_gram60_leftRows.map Grid.ofRows
private theorem box17503_11_gram60_left_eq : splitChild? row17503Orientation.signs box17503_11_gram60_run0 0 0 1 10 (37184014893587) false = box17503_11_gram60_left := by decide +kernel

private def box17503_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram60_run0 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram60_right : Option (Grid 11) := box17503_11_gram60_rightRows.map Grid.ofRows
private theorem box17503_11_gram60_right_eq : splitChild? row17503Orientation.signs box17503_11_gram60_run0 0 0 1 10 (37184014893587) true = box17503_11_gram60_right := by decide +kernel

private def box17503_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram60_left.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a980518390a1a98053a8918484a1))).map Grid.toRows)
private def box17503_11_gram61_run0 : Option (Grid 11) := box17503_11_gram61_run0Rows.map Grid.ofRows
private theorem box17503_11_gram61_run0_eq : (box17503_11_gram60_left.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a980518390a1a98053a8918484a1)) = box17503_11_gram61_run0 := by decide +kernel

private def box17503_11_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram61_run0.bind (run row17503Orientation.signs 3 0x619464a9a980))).map Grid.toRows)
private def box17503_11_gram61_run8 : Option (Grid 11) := box17503_11_gram61_run8Rows.map Grid.ofRows
private theorem box17503_11_gram61_run8_eq : (box17503_11_gram61_run0.bind (run row17503Orientation.signs 3 0x619464a9a980)) = box17503_11_gram61_run8 := by decide +kernel

private theorem box17503_11_gram61_run : box17503_11_gram60_left.bind (run row17503Orientation.signs 11 0x619464a9a98090a1a980518390a1a98053a8918484a1) = box17503_11_gram61_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a9a98090a1a980518390a1a98053a8918484a1 box17503_11_gram61_run0_eq (box17503_11_gram61_run8_eq)

private def box17503_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram61_run8 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram61_left : Option (Grid 11) := box17503_11_gram61_leftRows.map Grid.ofRows
private theorem box17503_11_gram61_left_eq : splitChild? row17503Orientation.signs box17503_11_gram61_run8 0 0 8 10 (-186899799350857) false = box17503_11_gram61_left := by decide +kernel

private def box17503_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram61_run8 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram61_right : Option (Grid 11) := box17503_11_gram61_rightRows.map Grid.ofRows
private theorem box17503_11_gram61_right_eq : splitChild? row17503Orientation.signs box17503_11_gram61_run8 0 0 8 10 (-186899799350857) true = box17503_11_gram61_right := by decide +kernel

private def box17503_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram61_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a850a8a697918497a184a1a980))).map Grid.toRows)
private def box17503_11_gram62_run0 : Option (Grid 11) := box17503_11_gram62_run0Rows.map Grid.ofRows
private theorem box17503_11_gram62_run0_eq : (box17503_11_gram61_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a850a8a697918497a184a1a980)) = box17503_11_gram62_run0 := by decide +kernel

private def box17503_11_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram62_run0.bind (run row17503Orientation.signs 4 0x605265a160a1a671))).map Grid.toRows)
private def box17503_11_gram62_run8 : Option (Grid 11) := box17503_11_gram62_run8Rows.map Grid.ofRows
private theorem box17503_11_gram62_run8_eq : (box17503_11_gram62_run0.bind (run row17503Orientation.signs 4 0x605265a160a1a671)) = box17503_11_gram62_run8 := by decide +kernel

private theorem box17503_11_gram62_run : box17503_11_gram61_left.bind (run row17503Orientation.signs 12 0x605265a160a1a67161a951a850a8a697918497a184a1a980) = box17503_11_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x605265a160a1a67161a951a850a8a697918497a184a1a980 box17503_11_gram62_run0_eq (box17503_11_gram62_run8_eq)

def box17503_11_gram62 : Tree 11 := .close 12 0x605265a160a1a67161a951a850a8a697918497a184a1a980
private theorem box17503_11_gram62_checked : box17503_11_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram62_run (by decide +kernel)

private def box17503_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram61_right.bind (run row17503Orientation.signs 8 0x512021a9927650a297a172a1a25151a850a8a081))).map Grid.toRows)
private def box17503_11_gram63_run0 : Option (Grid 11) := box17503_11_gram63_run0Rows.map Grid.ofRows
private theorem box17503_11_gram63_run0_eq : (box17503_11_gram61_right.bind (run row17503Orientation.signs 8 0x512021a9927650a297a172a1a25151a850a8a081)) = box17503_11_gram63_run0 := by decide +kernel

private def box17503_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram63_run0.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_11_gram63_run8 : Option (Grid 11) := box17503_11_gram63_run8Rows.map Grid.ofRows
private theorem box17503_11_gram63_run8_eq : (box17503_11_gram63_run0.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_11_gram63_run8 := by decide +kernel

private theorem box17503_11_gram63_run : box17503_11_gram61_right.bind (run row17503Orientation.signs 10 0x512021a9927650a297a172a1a25151a850a8a081) = box17503_11_gram63_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512021a9927650a297a172a1a25151a850a8a081 box17503_11_gram63_run0_eq (box17503_11_gram63_run8_eq)

def box17503_11_gram63 : Tree 11 := .close 10 0x512021a9927650a297a172a1a25151a850a8a081
private theorem box17503_11_gram63_checked : box17503_11_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram63_run (by decide +kernel)

def box17503_11_gram61 : Tree 11 := .split 11 0x619464a9a98090a1a980518390a1a98053a8918484a1 8 10 (-186899799350857) box17503_11_gram62 box17503_11_gram63
private theorem box17503_11_gram61_checked : box17503_11_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram61_run box17503_11_gram61_left_eq box17503_11_gram61_right_eq box17503_11_gram62_checked box17503_11_gram63_checked

private def box17503_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram60_right.bind (run row17503Orientation.signs 8 0x619490a164a9a0414031a980518390a14381a98053a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram64_run0 : Option (Grid 11) := box17503_11_gram64_run0Rows.map Grid.ofRows
private theorem box17503_11_gram64_run0_eq : (box17503_11_gram60_right.bind (run row17503Orientation.signs 8 0x619490a164a9a0414031a980518390a14381a98053a8918484a1a081)) = box17503_11_gram64_run0 := by decide +kernel

private def box17503_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram64_run0.bind (run row17503Orientation.signs 6 0x619490a164a9a0414031a980))).map Grid.toRows)
private def box17503_11_gram64_run8 : Option (Grid 11) := box17503_11_gram64_run8Rows.map Grid.ofRows
private theorem box17503_11_gram64_run8_eq : (box17503_11_gram64_run0.bind (run row17503Orientation.signs 6 0x619490a164a9a0414031a980)) = box17503_11_gram64_run8 := by decide +kernel

private theorem box17503_11_gram64_run : box17503_11_gram60_right.bind (run row17503Orientation.signs 14 0x619490a164a9a0414031a980518390a14381a98053a8918484a1a081) = box17503_11_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619490a164a9a0414031a980518390a14381a98053a8918484a1a081 box17503_11_gram64_run0_eq (box17503_11_gram64_run8_eq)

private def box17503_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram64_run8 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram64_left : Option (Grid 11) := box17503_11_gram64_leftRows.map Grid.ofRows
private theorem box17503_11_gram64_left_eq : splitChild? row17503Orientation.signs box17503_11_gram64_run8 0 0 8 10 (-186899799350857) false = box17503_11_gram64_left := by decide +kernel

private def box17503_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram64_run8 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram64_right : Option (Grid 11) := box17503_11_gram64_rightRows.map Grid.ofRows
private theorem box17503_11_gram64_right_eq : splitChild? row17503Orientation.signs box17503_11_gram64_run8 0 0 8 10 (-186899799350857) true = box17503_11_gram64_right := by decide +kernel

private def box17503_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram64_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a951a850a8a697918497a184a1a081a980))).map Grid.toRows)
private def box17503_11_gram65_run0 : Option (Grid 11) := box17503_11_gram65_run0Rows.map Grid.ofRows
private theorem box17503_11_gram65_run0_eq : (box17503_11_gram64_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a951a850a8a697918497a184a1a081a980)) = box17503_11_gram65_run0 := by decide +kernel

private def box17503_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram65_run0.bind (run row17503Orientation.signs 6 0x605265a160a1a671512061a9))).map Grid.toRows)
private def box17503_11_gram65_run8 : Option (Grid 11) := box17503_11_gram65_run8Rows.map Grid.ofRows
private theorem box17503_11_gram65_run8_eq : (box17503_11_gram65_run0.bind (run row17503Orientation.signs 6 0x605265a160a1a671512061a9)) = box17503_11_gram65_run8 := by decide +kernel

private theorem box17503_11_gram65_run : box17503_11_gram64_left.bind (run row17503Orientation.signs 14 0x605265a160a1a671512061a951a850a8a697918497a184a1a081a980) = box17503_11_gram65_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x605265a160a1a671512061a951a850a8a697918497a184a1a081a980 box17503_11_gram65_run0_eq (box17503_11_gram65_run8_eq)

def box17503_11_gram65 : Tree 11 := .close 14 0x605265a160a1a671512061a951a850a8a697918497a184a1a081a980
private theorem box17503_11_gram65_checked : box17503_11_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram65_run (by decide +kernel)

private def box17503_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram64_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a98051a8))).map Grid.toRows)
private def box17503_11_gram66_run0 : Option (Grid 11) := box17503_11_gram66_run0Rows.map Grid.ofRows
private theorem box17503_11_gram66_run0_eq : (box17503_11_gram64_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a172a1a251a98051a8)) = box17503_11_gram66_run0 := by decide +kernel

private def box17503_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram66_run0.bind (run row17503Orientation.signs 3 0x218021308210))).map Grid.toRows)
private def box17503_11_gram66_run8 : Option (Grid 11) := box17503_11_gram66_run8Rows.map Grid.ofRows
private theorem box17503_11_gram66_run8_eq : (box17503_11_gram66_run0.bind (run row17503Orientation.signs 3 0x218021308210)) = box17503_11_gram66_run8 := by decide +kernel

private theorem box17503_11_gram66_run : box17503_11_gram64_right.bind (run row17503Orientation.signs 11 0x218021308210321021a9927697a172a1a251a98051a8) = box17503_11_gram66_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x218021308210321021a9927697a172a1a251a98051a8 box17503_11_gram66_run0_eq (box17503_11_gram66_run8_eq)

def box17503_11_gram66 : Tree 11 := .close 11 0x218021308210321021a9927697a172a1a251a98051a8
private theorem box17503_11_gram66_checked : box17503_11_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram66_run (by decide +kernel)

def box17503_11_gram64 : Tree 11 := .split 14 0x619490a164a9a0414031a980518390a14381a98053a8918484a1a081 8 10 (-186899799350857) box17503_11_gram65 box17503_11_gram66
private theorem box17503_11_gram64_checked : box17503_11_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram64_run box17503_11_gram64_left_eq box17503_11_gram64_right_eq box17503_11_gram65_checked box17503_11_gram66_checked

def box17503_11_gram60 : Tree 11 := .split 6 0xa341908393814381a0818031 1 10 (37184014893587) box17503_11_gram61 box17503_11_gram64
private theorem box17503_11_gram60_checked : box17503_11_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram60_run box17503_11_gram60_left_eq box17503_11_gram60_right_eq box17503_11_gram61_checked box17503_11_gram64_checked

def box17503_11_gram54 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram55 box17503_11_gram60
private theorem box17503_11_gram54_checked : box17503_11_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram54_run box17503_11_gram54_left_eq box17503_11_gram54_right_eq box17503_11_gram55_checked box17503_11_gram60_checked

private def box17503_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram53_right.bind (run row17503Orientation.signs 2 0x75a853a8))).map Grid.toRows)
private def box17503_11_gram67_run0 : Option (Grid 11) := box17503_11_gram67_run0Rows.map Grid.ofRows
private theorem box17503_11_gram67_run0_eq : (box17503_11_gram53_right.bind (run row17503Orientation.signs 2 0x75a853a8)) = box17503_11_gram67_run0 := by decide +kernel

private theorem box17503_11_gram67_run : box17503_11_gram53_right.bind (run row17503Orientation.signs 2 0x75a853a8) = box17503_11_gram67_run0 :=
  box17503_11_gram67_run0_eq

private def box17503_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram67_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram67_left : Option (Grid 11) := box17503_11_gram67_leftRows.map Grid.ofRows
private theorem box17503_11_gram67_left_eq : splitChild? row17503Orientation.signs box17503_11_gram67_run0 0 0 1 8 (126722505192529) false = box17503_11_gram67_left := by decide +kernel

private def box17503_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram67_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram67_right : Option (Grid 11) := box17503_11_gram67_rightRows.map Grid.ofRows
private theorem box17503_11_gram67_right_eq : splitChild? row17503Orientation.signs box17503_11_gram67_run0 0 0 1 8 (126722505192529) true = box17503_11_gram67_right := by decide +kernel

private def box17503_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram67_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a28121802130321021a8a08782a5a285708387a182a1a0818031))).map Grid.toRows)
private def box17503_11_gram68_run0 : Option (Grid 11) := box17503_11_gram68_run0Rows.map Grid.ofRows
private theorem box17503_11_gram68_run0_eq : (box17503_11_gram67_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a28121802130321021a8a08782a5a285708387a182a1a0818031)) = box17503_11_gram68_run0 := by decide +kernel

private def box17503_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram68_run0.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a28121802130321021a8))).map Grid.toRows)
private def box17503_11_gram68_run8 : Option (Grid 11) := box17503_11_gram68_run8Rows.map Grid.ofRows
private theorem box17503_11_gram68_run8_eq : (box17503_11_gram68_run0.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a28121802130321021a8)) = box17503_11_gram68_run8 := by decide +kernel

private def box17503_11_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram68_run8.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_11_gram68_run16 : Option (Grid 11) := box17503_11_gram68_run16Rows.map Grid.ofRows
private theorem box17503_11_gram68_run16_eq : (box17503_11_gram68_run8.bind (run row17503Orientation.signs 1 0x1083)) = box17503_11_gram68_run16 := by decide +kernel

private theorem box17503_11_gram68_run : box17503_11_gram67_left.bind (run row17503Orientation.signs 17 0x108380a2a08282a1a28121802130321021a8a08782a5a285708387a182a1a0818031) = box17503_11_gram68_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x108380a2a08282a1a28121802130321021a8a08782a5a285708387a182a1a0818031 box17503_11_gram68_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x108380a2a08282a1a28121802130321021a8 box17503_11_gram68_run8_eq (box17503_11_gram68_run16_eq))

def box17503_11_gram68 : Tree 11 := .close 17 0x108380a2a08282a1a28121802130321021a8a08782a5a285708387a182a1a0818031
private theorem box17503_11_gram68_checked : box17503_11_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram68_run (by decide +kernel)

private def box17503_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram67_right.bind (run row17503Orientation.signs 8 0x70a887a59083875375a1938151a85183a0818031))).map Grid.toRows)
private def box17503_11_gram69_run0 : Option (Grid 11) := box17503_11_gram69_run0Rows.map Grid.ofRows
private theorem box17503_11_gram69_run0_eq : (box17503_11_gram67_right.bind (run row17503Orientation.signs 8 0x70a887a59083875375a1938151a85183a0818031)) = box17503_11_gram69_run0 := by decide +kernel

private def box17503_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram69_run0.bind (run row17503Orientation.signs 2 0x70a887a5))).map Grid.toRows)
private def box17503_11_gram69_run8 : Option (Grid 11) := box17503_11_gram69_run8Rows.map Grid.ofRows
private theorem box17503_11_gram69_run8_eq : (box17503_11_gram69_run0.bind (run row17503Orientation.signs 2 0x70a887a5)) = box17503_11_gram69_run8 := by decide +kernel

private theorem box17503_11_gram69_run : box17503_11_gram67_right.bind (run row17503Orientation.signs 10 0x70a887a59083875375a1938151a85183a0818031) = box17503_11_gram69_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x70a887a59083875375a1938151a85183a0818031 box17503_11_gram69_run0_eq (box17503_11_gram69_run8_eq)

private def box17503_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram69_run8 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram69_left : Option (Grid 11) := box17503_11_gram69_leftRows.map Grid.ofRows
private theorem box17503_11_gram69_left_eq : splitChild? row17503Orientation.signs box17503_11_gram69_run8 0 0 1 10 (37184014893587) false = box17503_11_gram69_left := by decide +kernel

private def box17503_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram69_run8 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram69_right : Option (Grid 11) := box17503_11_gram69_rightRows.map Grid.ofRows
private theorem box17503_11_gram69_right_eq : splitChild? row17503Orientation.signs box17503_11_gram69_run8 0 0 1 10 (37184014893587) true = box17503_11_gram69_right := by decide +kernel

private def box17503_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram69_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a980518791849084a07387a175a184a170a1a381a081))).map Grid.toRows)
private def box17503_11_gram70_run0 : Option (Grid 11) := box17503_11_gram70_run0Rows.map Grid.ofRows
private theorem box17503_11_gram70_run0_eq : (box17503_11_gram69_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a980518791849084a07387a175a184a170a1a381a081)) = box17503_11_gram70_run0 := by decide +kernel

private def box17503_11_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram70_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a98051879184))).map Grid.toRows)
private def box17503_11_gram70_run8 : Option (Grid 11) := box17503_11_gram70_run8Rows.map Grid.ofRows
private theorem box17503_11_gram70_run8_eq : (box17503_11_gram70_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a98051879184)) = box17503_11_gram70_run8 := by decide +kernel

private def box17503_11_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram70_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5))).map Grid.toRows)
private def box17503_11_gram70_run16 : Option (Grid 11) := box17503_11_gram70_run16Rows.map Grid.ofRows
private theorem box17503_11_gram70_run16_eq : (box17503_11_gram70_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5)) = box17503_11_gram70_run16 := by decide +kernel

private theorem box17503_11_gram70_run : box17503_11_gram69_left.bind (run row17503Orientation.signs 24 0x8021218021308210321021a9927682a5a28597a182a172a1a251a980518791849084a07387a175a184a170a1a381a081) = box17503_11_gram70_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8021218021308210321021a9927682a5a28597a182a172a1a251a980518791849084a07387a175a184a170a1a381a081 box17503_11_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8021218021308210321021a9927682a5a28597a182a172a1a251a98051879184 box17503_11_gram70_run8_eq (box17503_11_gram70_run16_eq))

def box17503_11_gram70 : Tree 11 := .close 24 0x8021218021308210321021a9927682a5a28597a182a172a1a251a980518791849084a07387a175a184a170a1a381a081
private theorem box17503_11_gram70_checked : box17503_11_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram70_run (by decide +kernel)

private def box17503_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram69_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a25150a85187918487a175a184a1a981a081))).map Grid.toRows)
private def box17503_11_gram71_run0 : Option (Grid 11) := box17503_11_gram71_run0Rows.map Grid.ofRows
private theorem box17503_11_gram71_run0_eq : (box17503_11_gram69_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a25150a85187918487a175a184a1a981a081)) = box17503_11_gram71_run0 := by decide +kernel

private def box17503_11_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram71_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a251))).map Grid.toRows)
private def box17503_11_gram71_run8 : Option (Grid 11) := box17503_11_gram71_run8Rows.map Grid.ofRows
private theorem box17503_11_gram71_run8_eq : (box17503_11_gram71_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a251)) = box17503_11_gram71_run8 := by decide +kernel

private def box17503_11_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram71_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a251))).map Grid.toRows)
private def box17503_11_gram71_run16 : Option (Grid 11) := box17503_11_gram71_run16Rows.map Grid.ofRows
private theorem box17503_11_gram71_run16_eq : (box17503_11_gram71_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a251)) = box17503_11_gram71_run16 := by decide +kernel

private def box17503_11_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram71_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a29052))).map Grid.toRows)
private def box17503_11_gram71_run24 : Option (Grid 11) := box17503_11_gram71_run24Rows.map Grid.ofRows
private theorem box17503_11_gram71_run24_eq : (box17503_11_gram71_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a29052)) = box17503_11_gram71_run24 := by decide +kernel

private def box17503_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram71_run24.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a2517251))).map Grid.toRows)
private def box17503_11_gram71_run32 : Option (Grid 11) := box17503_11_gram71_run32Rows.map Grid.ofRows
private theorem box17503_11_gram71_run32_eq : (box17503_11_gram71_run24.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a2517251)) = box17503_11_gram71_run32 := by decide +kernel

private def box17503_11_gram71_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram71_run32.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130))).map Grid.toRows)
private def box17503_11_gram71_run40 : Option (Grid 11) := box17503_11_gram71_run40Rows.map Grid.ofRows
private theorem box17503_11_gram71_run40_eq : (box17503_11_gram71_run32.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130)) = box17503_11_gram71_run40 := by decide +kernel

private def box17503_11_gram71_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram71_run40.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_11_gram71_run48 : Option (Grid 11) := box17503_11_gram71_run48Rows.map Grid.ofRows
private theorem box17503_11_gram71_run48_eq : (box17503_11_gram71_run40.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_11_gram71_run48 := by decide +kernel

private theorem box17503_11_gram71_run : box17503_11_gram69_right.bind (run row17503Orientation.signs 54 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a25150a85187918487a175a184a1a981a081) = box17503_11_gram71_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a25150a85187918487a175a184a1a981a081 box17503_11_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a251 box17503_11_gram71_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a251 box17503_11_gram71_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a29052 box17503_11_gram71_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a2517251 box17503_11_gram71_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130 box17503_11_gram71_run40_eq (box17503_11_gram71_run48_eq))))))

def box17503_11_gram71 : Tree 11 := .close 54 0x218021308210321021a9927682a5a28597a172a1a2518231a9802130321021a9927691a2905297a1a251725121a0a9805187927687a582a550a2905275a1a251725121a05187927675a1a25172515187908350a297a175a19381a25150a85187918487a175a184a1a981a081
private theorem box17503_11_gram71_checked : box17503_11_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram71_run (by decide +kernel)

def box17503_11_gram69 : Tree 11 := .split 10 0x70a887a59083875375a1938151a85183a0818031 1 10 (37184014893587) box17503_11_gram70 box17503_11_gram71
private theorem box17503_11_gram69_checked : box17503_11_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram69_run box17503_11_gram69_left_eq box17503_11_gram69_right_eq box17503_11_gram70_checked box17503_11_gram71_checked

def box17503_11_gram67 : Tree 11 := .split 2 0x75a853a8 1 8 (126722505192529) box17503_11_gram68 box17503_11_gram69
private theorem box17503_11_gram67_checked : box17503_11_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram67_run box17503_11_gram67_left_eq box17503_11_gram67_right_eq box17503_11_gram68_checked box17503_11_gram69_checked

def box17503_11_gram53 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-174423483979418) box17503_11_gram54 box17503_11_gram67
private theorem box17503_11_gram53_checked : box17503_11_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram53_run box17503_11_gram53_left_eq box17503_11_gram53_right_eq box17503_11_gram54_checked box17503_11_gram67_checked

def box17503_11_gram45 : Tree 11 := .split 2 0x40818031 1 10 (24707699522148) box17503_11_gram46 box17503_11_gram53
theorem box17503_11_gram45_checked : box17503_11_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram45_run box17503_11_gram45_left_eq box17503_11_gram45_right_eq box17503_11_gram46_checked box17503_11_gram53_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
