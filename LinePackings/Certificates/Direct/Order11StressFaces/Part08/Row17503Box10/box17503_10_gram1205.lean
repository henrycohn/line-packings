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
private theorem box17503_10_gram1205_run : box17503_10_gram1204_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1204_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1204_left

private def box17503_10_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1204_left 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1205_left : Option (Grid 11) := box17503_10_gram1205_leftRows.map Grid.ofRows
private theorem box17503_10_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1204_left 0 0 8 10 (-86218335450391) false = box17503_10_gram1205_left := by decide +kernel

private def box17503_10_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1204_left 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1205_right : Option (Grid 11) := box17503_10_gram1205_rightRows.map Grid.ofRows
private theorem box17503_10_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1204_left 0 0 8 10 (-86218335450391) true = box17503_10_gram1205_right := by decide +kernel

private def box17503_10_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1205_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram1206_run0 : Option (Grid 11) := box17503_10_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1206_run0_eq : (box17503_10_gram1205_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram1206_run0 := by decide +kernel

private theorem box17503_10_gram1206_run : box17503_10_gram1205_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram1206_run0 :=
  box17503_10_gram1206_run0_eq

private def box17503_10_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1206_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1206_left : Option (Grid 11) := box17503_10_gram1206_leftRows.map Grid.ofRows
private theorem box17503_10_gram1206_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1206_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1206_left := by decide +kernel

private def box17503_10_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1206_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1206_right : Option (Grid 11) := box17503_10_gram1206_rightRows.map Grid.ofRows
private theorem box17503_10_gram1206_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1206_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1206_right := by decide +kernel

private def box17503_10_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1206_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a081a25151a8a083a3818031))).map Grid.toRows)
private def box17503_10_gram1207_run0 : Option (Grid 11) := box17503_10_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1207_run0_eq : (box17503_10_gram1206_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a081a25151a8a083a3818031)) = box17503_10_gram1207_run0 := by decide +kernel

private def box17503_10_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1207_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_10_gram1207_run8 : Option (Grid 11) := box17503_10_gram1207_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1207_run8_eq : (box17503_10_gram1207_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a25121a0)) = box17503_10_gram1207_run8 := by decide +kernel

private theorem box17503_10_gram1207_run : box17503_10_gram1206_left.bind (run row17503Orientation.signs 14 0xa25121a0a25121a0a25121a0a25121a0a081a25151a8a083a3818031) = box17503_10_gram1207_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a0a25121a0a25121a0a081a25151a8a083a3818031 box17503_10_gram1207_run0_eq (box17503_10_gram1207_run8_eq)

private def box17503_10_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1207_run8 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram1207_left : Option (Grid 11) := box17503_10_gram1207_leftRows.map Grid.ofRows
private theorem box17503_10_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1207_run8 0 0 1 10 (105006321151375) false = box17503_10_gram1207_left := by decide +kernel

private def box17503_10_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1207_run8 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram1207_right : Option (Grid 11) := box17503_10_gram1207_rightRows.map Grid.ofRows
private theorem box17503_10_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1207_run8 0 0 1 10 (105006321151375) true = box17503_10_gram1207_right := by decide +kernel

private def box17503_10_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1207_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918475a184a1a081))).map Grid.toRows)
private def box17503_10_gram1208_run0 : Option (Grid 11) := box17503_10_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1208_run0_eq : (box17503_10_gram1207_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918475a184a1a081)) = box17503_10_gram1208_run0 := by decide +kernel

private def box17503_10_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1208_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_10_gram1208_run8 : Option (Grid 11) := box17503_10_gram1208_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1208_run8_eq : (box17503_10_gram1208_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_10_gram1208_run8 := by decide +kernel

private theorem box17503_10_gram1208_run : box17503_10_gram1207_left.bind (run row17503Orientation.signs 12 0x927697a192a1a2517251a94121a051a8918475a184a1a081) = box17503_10_gram1208_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a2517251a94121a051a8918475a184a1a081 box17503_10_gram1208_run0_eq (box17503_10_gram1208_run8_eq)

def box17503_10_gram1208 : Tree 11 := .close 12 0x927697a192a1a2517251a94121a051a8918475a184a1a081
private theorem box17503_10_gram1208_checked : box17503_10_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1207_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1208_run (by decide +kernel)

private def box17503_10_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1207_right.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a850a8918475a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1209_run0 : Option (Grid 11) := box17503_10_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1209_run0_eq : (box17503_10_gram1207_right.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a850a8918475a184a1a381a081a25121a0)) = box17503_10_gram1209_run0 := by decide +kernel

private def box17503_10_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1209_run0.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_10_gram1209_run8 : Option (Grid 11) := box17503_10_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1209_run8_eq : (box17503_10_gram1209_run0.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a8)) = box17503_10_gram1209_run8 := by decide +kernel

private def box17503_10_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1209_run8.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a19381))).map Grid.toRows)
private def box17503_10_gram1209_run16 : Option (Grid 11) := box17503_10_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1209_run16_eq : (box17503_10_gram1209_run8.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a19381)) = box17503_10_gram1209_run16 := by decide +kernel

private def box17503_10_gram1209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1209_run16.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a2103210))).map Grid.toRows)
private def box17503_10_gram1209_run24 : Option (Grid 11) := box17503_10_gram1209_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1209_run24_eq : (box17503_10_gram1209_run16.bind (run row17503Orientation.signs 8 0x953292a1a2513251532121a05120a2103210)) = box17503_10_gram1209_run24 := by decide +kernel

private def box17503_10_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1209_run24.bind (run row17503Orientation.signs 1 0x9532))).map Grid.toRows)
private def box17503_10_gram1209_run32 : Option (Grid 11) := box17503_10_gram1209_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1209_run32_eq : (box17503_10_gram1209_run24.bind (run row17503Orientation.signs 1 0x9532)) = box17503_10_gram1209_run32 := by decide +kernel

private theorem box17503_10_gram1209_run : box17503_10_gram1207_right.bind (run row17503Orientation.signs 33 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a850a8918475a184a1a381a081a25121a0) = box17503_10_gram1209_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a850a8918475a184a1a381a081a25121a0 box17503_10_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a8 box17503_10_gram1209_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a19381 box17503_10_gram1209_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x953292a1a2513251532121a05120a2103210 box17503_10_gram1209_run24_eq (box17503_10_gram1209_run32_eq))))

def box17503_10_gram1209 : Tree 11 := .close 33 0x953292a1a2513251532121a05120a210321021a993a89276a943954397a154a193814381a2517251a94121a053a891a851a850a8918475a184a1a381a081a25121a0
private theorem box17503_10_gram1209_checked : box17503_10_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1207_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1209_run (by decide +kernel)

def box17503_10_gram1207 : Tree 11 := .split 14 0xa25121a0a25121a0a25121a0a25121a0a081a25151a8a083a3818031 1 10 (105006321151375) box17503_10_gram1208 box17503_10_gram1209
private theorem box17503_10_gram1207_checked : box17503_10_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1206_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1207_run box17503_10_gram1207_left_eq box17503_10_gram1207_right_eq box17503_10_gram1208_checked box17503_10_gram1209_checked

private def box17503_10_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1206_right.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a9419041403153a891a851a884a1a381438184318031))).map Grid.toRows)
private def box17503_10_gram1210_run0 : Option (Grid 11) := box17503_10_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1210_run0_eq : (box17503_10_gram1206_right.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a9419041403153a891a851a884a1a381438184318031)) = box17503_10_gram1210_run0 := by decide +kernel

private def box17503_10_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1210_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94190414031))).map Grid.toRows)
private def box17503_10_gram1210_run8 : Option (Grid 11) := box17503_10_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1210_run8_eq : (box17503_10_gram1210_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a193814381a94190414031)) = box17503_10_gram1210_run8 := by decide +kernel

private def box17503_10_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1210_run8.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_10_gram1210_run16 : Option (Grid 11) := box17503_10_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1210_run16_eq : (box17503_10_gram1210_run8.bind (run row17503Orientation.signs 1 0x5198)) = box17503_10_gram1210_run16 := by decide +kernel

private theorem box17503_10_gram1210_run : box17503_10_gram1206_right.bind (run row17503Orientation.signs 17 0x519895a8954354a193814381a9419041403153a891a851a884a1a381438184318031) = box17503_10_gram1210_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x519895a8954354a193814381a9419041403153a891a851a884a1a381438184318031 box17503_10_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x519895a8954354a193814381a94190414031 box17503_10_gram1210_run8_eq (box17503_10_gram1210_run16_eq))

private def box17503_10_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1210_run16 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram1210_left : Option (Grid 11) := box17503_10_gram1210_leftRows.map Grid.ofRows
private theorem box17503_10_gram1210_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1210_run16 0 0 1 10 (105006321151375) false = box17503_10_gram1210_left := by decide +kernel

private def box17503_10_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1210_run16 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram1210_right : Option (Grid 11) := box17503_10_gram1210_rightRows.map Grid.ofRows
private theorem box17503_10_gram1210_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1210_run16 0 0 1 10 (105006321151375) true = box17503_10_gram1210_right := by decide +kernel

private def box17503_10_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1210_left.bind (run row17503Orientation.signs 8 0xa25121a0a251403121a075a14381a25151a897a184a190a1a081a941a041))).map Grid.toRows)
private def box17503_10_gram1211_run0 : Option (Grid 11) := box17503_10_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1211_run0_eq : (box17503_10_gram1210_left.bind (run row17503Orientation.signs 8 0xa25121a0a251403121a075a14381a25151a897a184a190a1a081a941a041)) = box17503_10_gram1211_run0 := by decide +kernel

private def box17503_10_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1211_run0.bind (run row17503Orientation.signs 7 0xa25121a0a251403121a075a14381))).map Grid.toRows)
private def box17503_10_gram1211_run8 : Option (Grid 11) := box17503_10_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1211_run8_eq : (box17503_10_gram1211_run0.bind (run row17503Orientation.signs 7 0xa25121a0a251403121a075a14381)) = box17503_10_gram1211_run8 := by decide +kernel

private theorem box17503_10_gram1211_run : box17503_10_gram1210_left.bind (run row17503Orientation.signs 15 0xa25121a0a251403121a075a14381a25151a897a184a190a1a081a941a041) = box17503_10_gram1211_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a251403121a075a14381a25151a897a184a190a1a081a941a041 box17503_10_gram1211_run0_eq (box17503_10_gram1211_run8_eq)

private def box17503_10_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1211_run8 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1211_left : Option (Grid 11) := box17503_10_gram1211_leftRows.map Grid.ofRows
private theorem box17503_10_gram1211_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1211_run8 0 0 8 10 (-92480997350719) false = box17503_10_gram1211_left := by decide +kernel

private def box17503_10_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1211_run8 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1211_right : Option (Grid 11) := box17503_10_gram1211_rightRows.map Grid.ofRows
private theorem box17503_10_gram1211_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1211_run8 0 0 8 10 (-92480997350719) true = box17503_10_gram1211_right := by decide +kernel

private def box17503_10_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1211_left.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276908484a140a1a381a081a251725121a0))).map Grid.toRows)
private def box17503_10_gram1212_run0 : Option (Grid 11) := box17503_10_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1212_run0_eq : (box17503_10_gram1211_left.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276908484a140a1a381a081a251725121a0)) = box17503_10_gram1212_run0 := by decide +kernel

private def box17503_10_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1212_run0.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276))).map Grid.toRows)
private def box17503_10_gram1212_run8 : Option (Grid 11) := box17503_10_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1212_run8_eq : (box17503_10_gram1212_run0.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276)) = box17503_10_gram1212_run8 := by decide +kernel

private def box17503_10_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1212_run8.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941))).map Grid.toRows)
private def box17503_10_gram1212_run16 : Option (Grid 11) := box17503_10_gram1212_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1212_run16_eq : (box17503_10_gram1212_run8.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941)) = box17503_10_gram1212_run16 := by decide +kernel

private def box17503_10_gram1212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1212_run16.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a9))).map Grid.toRows)
private def box17503_10_gram1212_run24 : Option (Grid 11) := box17503_10_gram1212_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1212_run24_eq : (box17503_10_gram1212_run16.bind (run row17503Orientation.signs 8 0x9352953292a13251a9415321329091802130a210321032a9)) = box17503_10_gram1212_run24 := by decide +kernel

private def box17503_10_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1212_run24.bind (run row17503Orientation.signs 4 0x9352953292a13251))).map Grid.toRows)
private def box17503_10_gram1212_run32 : Option (Grid 11) := box17503_10_gram1212_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1212_run32_eq : (box17503_10_gram1212_run24.bind (run row17503Orientation.signs 4 0x9352953292a13251)) = box17503_10_gram1212_run32 := by decide +kernel

private theorem box17503_10_gram1212_run : box17503_10_gram1211_left.bind (run row17503Orientation.signs 36 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276908484a140a1a381a081a251725121a0) = box17503_10_gram1212_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276908484a140a1a381a081a251725121a0 box17503_10_gram1212_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276 box17503_10_gram1212_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941 box17503_10_gram1212_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9352953292a13251a9415321329091802130a210321032a9 box17503_10_gram1212_run24_eq (box17503_10_gram1212_run32_eq))))

def box17503_10_gram1212 : Tree 11 := .close 36 0x9352953292a13251a9415321329091802130a210321032a921a993a89276905292a1a2517251a941502121a095a853a891a851a850a89276908484a140a1a381a081a251725121a0
private theorem box17503_10_gram1212_checked : box17503_10_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1211_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1212_run (by decide +kernel)

private def box17503_10_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1211_right.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a251725121a093a851a872969276918484a192a1a381a081725121a0))).map Grid.toRows)
private def box17503_10_gram1213_run0 : Option (Grid 11) := box17503_10_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1213_run0_eq : (box17503_10_gram1211_right.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a251725121a093a851a872969276918484a192a1a381a081725121a0)) = box17503_10_gram1213_run0 := by decide +kernel

private def box17503_10_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1213_run0.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a251725121a093a851a87296))).map Grid.toRows)
private def box17503_10_gram1213_run8 : Option (Grid 11) := box17503_10_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1213_run8_eq : (box17503_10_gram1213_run0.bind (run row17503Orientation.signs 8 0x32103297219772969276976297a192a1a251725121a093a851a87296)) = box17503_10_gram1213_run8 := by decide +kernel

private def box17503_10_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1213_run8.bind (run row17503Orientation.signs 6 0x321032972197729692769762))).map Grid.toRows)
private def box17503_10_gram1213_run16 : Option (Grid 11) := box17503_10_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1213_run16_eq : (box17503_10_gram1213_run8.bind (run row17503Orientation.signs 6 0x321032972197729692769762)) = box17503_10_gram1213_run16 := by decide +kernel

private theorem box17503_10_gram1213_run : box17503_10_gram1211_right.bind (run row17503Orientation.signs 22 0x32103297219772969276976297a192a1a251725121a093a851a872969276918484a192a1a381a081725121a0) = box17503_10_gram1213_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x32103297219772969276976297a192a1a251725121a093a851a872969276918484a192a1a381a081725121a0 box17503_10_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x32103297219772969276976297a192a1a251725121a093a851a87296 box17503_10_gram1213_run8_eq (box17503_10_gram1213_run16_eq))

def box17503_10_gram1213 : Tree 11 := .close 22 0x32103297219772969276976297a192a1a251725121a093a851a872969276918484a192a1a381a081725121a0
private theorem box17503_10_gram1213_checked : box17503_10_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1211_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1213_run (by decide +kernel)

def box17503_10_gram1211 : Tree 11 := .split 15 0xa25121a0a251403121a075a14381a25151a897a184a190a1a081a941a041 8 10 (-92480997350719) box17503_10_gram1212 box17503_10_gram1213
private theorem box17503_10_gram1211_checked : box17503_10_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1210_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1211_run box17503_10_gram1211_left_eq box17503_10_gram1211_right_eq box17503_10_gram1212_checked box17503_10_gram1213_checked

private def box17503_10_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1210_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403197a14381a94191a851a891a484a1a081))).map Grid.toRows)
private def box17503_10_gram1214_run0 : Option (Grid 11) := box17503_10_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1214_run0_eq : (box17503_10_gram1210_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403197a14381a94191a851a891a484a1a081)) = box17503_10_gram1214_run0 := by decide +kernel

private def box17503_10_gram1214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1214_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a251a0414031))).map Grid.toRows)
private def box17503_10_gram1214_run8 : Option (Grid 11) := box17503_10_gram1214_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1214_run8_eq : (box17503_10_gram1214_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a251a0414031)) = box17503_10_gram1214_run8 := by decide +kernel

private theorem box17503_10_gram1214_run : box17503_10_gram1210_right.bind (run row17503Orientation.signs 15 0xa25121a0a25121a0a251a041403197a14381a94191a851a891a484a1a081) = box17503_10_gram1214_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a251a041403197a14381a94191a851a891a484a1a081 box17503_10_gram1214_run0_eq (box17503_10_gram1214_run8_eq)

private def box17503_10_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1214_run8 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1214_left : Option (Grid 11) := box17503_10_gram1214_leftRows.map Grid.ofRows
private theorem box17503_10_gram1214_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1214_run8 0 0 8 10 (-92480997350719) false = box17503_10_gram1214_left := by decide +kernel

private def box17503_10_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1214_run8 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1214_right : Option (Grid 11) := box17503_10_gram1214_rightRows.map Grid.ofRows
private theorem box17503_10_gram1214_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1214_run8 0 0 8 10 (-92480997350719) true = box17503_10_gram1214_right := by decide +kernel

private def box17503_10_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1214_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1a251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_10_gram1215_run0 : Option (Grid 11) := box17503_10_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1215_run0_eq : (box17503_10_gram1214_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1a251a94121a053a891a851a8a381a081)) = box17503_10_gram1215_run0 := by decide +kernel

private def box17503_10_gram1215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1215_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1))).map Grid.toRows)
private def box17503_10_gram1215_run8 : Option (Grid 11) := box17503_10_gram1215_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1215_run8_eq : (box17503_10_gram1215_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1)) = box17503_10_gram1215_run8 := by decide +kernel

private def box17503_10_gram1215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1215_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5))).map Grid.toRows)
private def box17503_10_gram1215_run16 : Option (Grid 11) := box17503_10_gram1215_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1215_run16_eq : (box17503_10_gram1215_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5)) = box17503_10_gram1215_run16 := by decide +kernel

private def box17503_10_gram1215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1215_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172512130321072969276))).map Grid.toRows)
private def box17503_10_gram1215_run24 : Option (Grid 11) := box17503_10_gram1215_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1215_run24_eq : (box17503_10_gram1215_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172512130321072969276)) = box17503_10_gram1215_run24 := by decide +kernel

private def box17503_10_gram1215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1215_run24.bind (run row17503Orientation.signs 5 0x21766194645365926372))).map Grid.toRows)
private def box17503_10_gram1215_run32 : Option (Grid 11) := box17503_10_gram1215_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1215_run32_eq : (box17503_10_gram1215_run24.bind (run row17503Orientation.signs 5 0x21766194645365926372)) = box17503_10_gram1215_run32 := by decide +kernel

private theorem box17503_10_gram1215_run : box17503_10_gram1214_left.bind (run row17503Orientation.signs 37 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1a251a94121a053a891a851a8a381a081) = box17503_10_gram1215_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1a251a94121a053a891a851a8a381a081 box17503_10_gram1215_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1 box17503_10_gram1215_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5 box17503_10_gram1215_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x217661946453659263729172976292a172512130321072969276 box17503_10_gram1215_run24_eq (box17503_10_gram1215_run32_eq))))

def box17503_10_gram1215 : Tree 11 := .close 37 0x217661946453659263729172976292a17251213032107296927692a1a251725132512130321032a882a5829592a14351a25121a095a875a154a1a251a94121a053a891a851a8a381a081
private theorem box17503_10_gram1215_checked : box17503_10_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1214_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1215_run (by decide +kernel)

private def box17503_10_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1214_right.bind (run row17503Orientation.signs 8 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a893a853a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1216_run0 : Option (Grid 11) := box17503_10_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1216_run0_eq : (box17503_10_gram1214_right.bind (run row17503Orientation.signs 8 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a893a853a891a851a8a381a081a25121a0)) = box17503_10_gram1216_run0 := by decide +kernel

private def box17503_10_gram1216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1216_run0.bind (run row17503Orientation.signs 8 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a8))).map Grid.toRows)
private def box17503_10_gram1216_run8 : Option (Grid 11) := box17503_10_gram1216_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1216_run8_eq : (box17503_10_gram1216_run0.bind (run row17503Orientation.signs 8 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a8)) = box17503_10_gram1216_run8 := by decide +kernel

private def box17503_10_gram1216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1216_run8.bind (run row17503Orientation.signs 8 0x823132802130321082a932a921a9927682a5a28592a1a25172512130))).map Grid.toRows)
private def box17503_10_gram1216_run16 : Option (Grid 11) := box17503_10_gram1216_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1216_run16_eq : (box17503_10_gram1216_run8.bind (run row17503Orientation.signs 8 0x823132802130321082a932a921a9927682a5a28592a1a25172512130)) = box17503_10_gram1216_run16 := by decide +kernel

private def box17503_10_gram1216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1216_run16.bind (run row17503Orientation.signs 6 0x823132802130321082a932a9))).map Grid.toRows)
private def box17503_10_gram1216_run24 : Option (Grid 11) := box17503_10_gram1216_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1216_run24_eq : (box17503_10_gram1216_run16.bind (run row17503Orientation.signs 6 0x823132802130321082a932a9)) = box17503_10_gram1216_run24 := by decide +kernel

private theorem box17503_10_gram1216_run : box17503_10_gram1214_right.bind (run row17503Orientation.signs 30 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a893a853a891a851a8a381a081a25121a0) = box17503_10_gram1216_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a893a853a891a851a8a381a081a25121a0 box17503_10_gram1216_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a8 box17503_10_gram1216_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x823132802130321082a932a921a9927682a5a28592a1a25172512130 box17503_10_gram1216_run16_eq (box17503_10_gram1216_run24_eq)))

def box17503_10_gram1216 : Tree 11 := .close 30 0x823132802130321082a932a921a9927682a5a28592a1a251725121303210829575a192a13251a94121a095a893a853a891a851a8a381a081a25121a0
private theorem box17503_10_gram1216_checked : box17503_10_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1214_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1216_run (by decide +kernel)

def box17503_10_gram1214 : Tree 11 := .split 15 0xa25121a0a25121a0a251a041403197a14381a94191a851a891a484a1a081 8 10 (-92480997350719) box17503_10_gram1215 box17503_10_gram1216
private theorem box17503_10_gram1214_checked : box17503_10_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1210_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1214_run box17503_10_gram1214_left_eq box17503_10_gram1214_right_eq box17503_10_gram1215_checked box17503_10_gram1216_checked

def box17503_10_gram1210 : Tree 11 := .split 17 0x519895a8954354a193814381a9419041403153a891a851a884a1a381438184318031 1 10 (105006321151375) box17503_10_gram1211 box17503_10_gram1214
private theorem box17503_10_gram1210_checked : box17503_10_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1206_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1210_run box17503_10_gram1210_left_eq box17503_10_gram1210_right_eq box17503_10_gram1211_checked box17503_10_gram1214_checked

def box17503_10_gram1206 : Tree 11 := .split 1 0x91a8 1 8 (186794272551659) box17503_10_gram1207 box17503_10_gram1210
private theorem box17503_10_gram1206_checked : box17503_10_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1205_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1206_run box17503_10_gram1206_left_eq box17503_10_gram1206_right_eq box17503_10_gram1207_checked box17503_10_gram1210_checked

private def box17503_10_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1205_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_10_gram1217_run0 : Option (Grid 11) := box17503_10_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1217_run0_eq : (box17503_10_gram1205_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_10_gram1217_run0 := by decide +kernel

private theorem box17503_10_gram1217_run : box17503_10_gram1205_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_10_gram1217_run0 :=
  box17503_10_gram1217_run0_eq

private def box17503_10_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1217_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1217_left : Option (Grid 11) := box17503_10_gram1217_leftRows.map Grid.ofRows
private theorem box17503_10_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1217_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1217_left := by decide +kernel

private def box17503_10_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1217_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1217_right : Option (Grid 11) := box17503_10_gram1217_rightRows.map Grid.ofRows
private theorem box17503_10_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1217_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1217_right := by decide +kernel

private def box17503_10_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1217_left.bind (run row17503Orientation.signs 8 0x82a0a28582a075a1a25151a8a0818031))).map Grid.toRows)
private def box17503_10_gram1218_run0 : Option (Grid 11) := box17503_10_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1218_run0_eq : (box17503_10_gram1217_left.bind (run row17503Orientation.signs 8 0x82a0a28582a075a1a25151a8a0818031)) = box17503_10_gram1218_run0 := by decide +kernel

private theorem box17503_10_gram1218_run : box17503_10_gram1217_left.bind (run row17503Orientation.signs 8 0x82a0a28582a075a1a25151a8a0818031) = box17503_10_gram1218_run0 :=
  box17503_10_gram1218_run0_eq

private def box17503_10_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1218_run0 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1218_left : Option (Grid 11) := box17503_10_gram1218_leftRows.map Grid.ofRows
private theorem box17503_10_gram1218_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1218_run0 0 0 8 10 (-79955673550063) false = box17503_10_gram1218_left := by decide +kernel

private def box17503_10_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1218_run0 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1218_right : Option (Grid 11) := box17503_10_gram1218_rightRows.map Grid.ofRows
private theorem box17503_10_gram1218_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1218_run0 0 0 8 10 (-79955673550063) true = box17503_10_gram1218_right := by decide +kernel

private def box17503_10_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1218_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a94182a021a091a851a8a285918484a1a081))).map Grid.toRows)
private def box17503_10_gram1219_run0 : Option (Grid 11) := box17503_10_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1219_run0_eq : (box17503_10_gram1218_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a94182a021a091a851a8a285918484a1a081)) = box17503_10_gram1219_run0 := by decide +kernel

private def box17503_10_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1219_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a941))).map Grid.toRows)
private def box17503_10_gram1219_run8 : Option (Grid 11) := box17503_10_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1219_run8_eq : (box17503_10_gram1219_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a17251a941)) = box17503_10_gram1219_run8 := by decide +kernel

private def box17503_10_gram1219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1219_run8.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_10_gram1219_run16 : Option (Grid 11) := box17503_10_gram1219_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1219_run16_eq : (box17503_10_gram1219_run8.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_10_gram1219_run16 := by decide +kernel

private theorem box17503_10_gram1219_run : box17503_10_gram1218_left.bind (run row17503Orientation.signs 18 0x21a7219772969276a285976297a192a17251a94182a021a091a851a8a285918484a1a081) = box17503_10_gram1219_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285976297a192a17251a94182a021a091a851a8a285918484a1a081 box17503_10_gram1219_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285976297a192a17251a941 box17503_10_gram1219_run8_eq (box17503_10_gram1219_run16_eq))

def box17503_10_gram1219 : Tree 11 := .close 18 0x21a7219772969276a285976297a192a17251a94182a021a091a851a8a285918484a1a081
private theorem box17503_10_gram1219_checked : box17503_10_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1218_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1219_run (by decide +kernel)

private def box17503_10_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1218_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a053a891a851a8a285918484a1a381a081))).map Grid.toRows)
private def box17503_10_gram1220_run0 : Option (Grid 11) := box17503_10_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1220_run0_eq : (box17503_10_gram1218_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a053a891a851a8a285918484a1a381a081)) = box17503_10_gram1220_run0 := by decide +kernel

private def box17503_10_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1220_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a0))).map Grid.toRows)
private def box17503_10_gram1220_run8 : Option (Grid 11) := box17503_10_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1220_run8_eq : (box17503_10_gram1220_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a0)) = box17503_10_gram1220_run8 := by decide +kernel

private def box17503_10_gram1220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1220_run8.bind (run row17503Orientation.signs 3 0x927692859543))).map Grid.toRows)
private def box17503_10_gram1220_run16 : Option (Grid 11) := box17503_10_gram1220_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1220_run16_eq : (box17503_10_gram1220_run8.bind (run row17503Orientation.signs 3 0x927692859543)) = box17503_10_gram1220_run16 := by decide +kernel

private theorem box17503_10_gram1220_run : box17503_10_gram1218_right.bind (run row17503Orientation.signs 19 0x92769285954397a154a1938143817251a94182a021a053a891a851a8a285918484a1a381a081) = box17503_10_gram1220_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x92769285954397a154a1938143817251a94182a021a053a891a851a8a285918484a1a381a081 box17503_10_gram1220_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x92769285954397a154a1938143817251a94182a021a0 box17503_10_gram1220_run8_eq (box17503_10_gram1220_run16_eq))

def box17503_10_gram1220 : Tree 11 := .close 19 0x92769285954397a154a1938143817251a94182a021a053a891a851a8a285918484a1a381a081
private theorem box17503_10_gram1220_checked : box17503_10_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1218_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1220_run (by decide +kernel)

def box17503_10_gram1218 : Tree 11 := .split 8 0x82a0a28582a075a1a25151a8a0818031 8 10 (-79955673550063) box17503_10_gram1219 box17503_10_gram1220
private theorem box17503_10_gram1218_checked : box17503_10_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1217_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1218_run box17503_10_gram1218_left_eq box17503_10_gram1218_right_eq box17503_10_gram1219_checked box17503_10_gram1220_checked

private def box17503_10_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1217_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a081a251a941903191a851a89384a08384a143818031))).map Grid.toRows)
private def box17503_10_gram1221_run0 : Option (Grid 11) := box17503_10_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1221_run0_eq : (box17503_10_gram1217_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a081a251a941903191a851a89384a08384a143818031)) = box17503_10_gram1221_run0 := by decide +kernel

private def box17503_10_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1221_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a081a251a941))).map Grid.toRows)
private def box17503_10_gram1221_run8 : Option (Grid 11) := box17503_10_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1221_run8_eq : (box17503_10_gram1221_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a081a251a941)) = box17503_10_gram1221_run8 := by decide +kernel

private def box17503_10_gram1221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1221_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_10_gram1221_run16 : Option (Grid 11) := box17503_10_gram1221_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1221_run16_eq : (box17503_10_gram1221_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_10_gram1221_run16 := by decide +kernel

private theorem box17503_10_gram1221_run : box17503_10_gram1217_right.bind (run row17503Orientation.signs 17 0xa25121a0a25121a0a25121a0a081a251a941903191a851a89384a08384a143818031) = box17503_10_gram1221_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a0a081a251a941903191a851a89384a08384a143818031 box17503_10_gram1221_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a0a081a251a941 box17503_10_gram1221_run8_eq (box17503_10_gram1221_run16_eq))

private def box17503_10_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1221_run16 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1221_left : Option (Grid 11) := box17503_10_gram1221_leftRows.map Grid.ofRows
private theorem box17503_10_gram1221_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1221_run16 0 0 8 10 (-79955673550063) false = box17503_10_gram1221_left := by decide +kernel

private def box17503_10_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1221_run16 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1221_right : Option (Grid 11) := box17503_10_gram1221_rightRows.map Grid.ofRows
private theorem box17503_10_gram1221_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1221_run16 0 0 8 10 (-79955673550063) true = box17503_10_gram1221_right := by decide +kernel

private def box17503_10_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1221_left.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a091a851a8a081))).map Grid.toRows)
private def box17503_10_gram1222_run0 : Option (Grid 11) := box17503_10_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1222_run0_eq : (box17503_10_gram1221_left.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a091a851a8a081)) = box17503_10_gram1222_run0 := by decide +kernel

private theorem box17503_10_gram1222_run : box17503_10_gram1221_left.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a091a851a8a081) = box17503_10_gram1222_run0 :=
  box17503_10_gram1222_run0_eq

private def box17503_10_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1222_run0 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram1222_left : Option (Grid 11) := box17503_10_gram1222_leftRows.map Grid.ofRows
private theorem box17503_10_gram1222_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1222_run0 0 0 1 10 (105006321151375) false = box17503_10_gram1222_left := by decide +kernel

private def box17503_10_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1222_run0 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram1222_right : Option (Grid 11) := box17503_10_gram1222_rightRows.map Grid.ofRows
private theorem box17503_10_gram1222_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1222_run0 0 0 1 10 (105006321151375) true = box17503_10_gram1222_right := by decide +kernel

private def box17503_10_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1222_left.bind (run row17503Orientation.signs 8 0x439292a142a14381a251425121a0321021a993a851a89276918497a184a154a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_10_gram1223_run0 : Option (Grid 11) := box17503_10_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1223_run0_eq : (box17503_10_gram1222_left.bind (run row17503Orientation.signs 8 0x439292a142a14381a251425121a0321021a993a851a89276918497a184a154a1a381a081a2517251a94121a0)) = box17503_10_gram1223_run0 := by decide +kernel

private def box17503_10_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1223_run0.bind (run row17503Orientation.signs 8 0x439292a142a14381a251425121a0321021a993a851a89276918497a1))).map Grid.toRows)
private def box17503_10_gram1223_run8 : Option (Grid 11) := box17503_10_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1223_run8_eq : (box17503_10_gram1223_run0.bind (run row17503Orientation.signs 8 0x439292a142a14381a251425121a0321021a993a851a89276918497a1)) = box17503_10_gram1223_run8 := by decide +kernel

private def box17503_10_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1223_run8.bind (run row17503Orientation.signs 6 0x439292a142a14381a2514251))).map Grid.toRows)
private def box17503_10_gram1223_run16 : Option (Grid 11) := box17503_10_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1223_run16_eq : (box17503_10_gram1223_run8.bind (run row17503Orientation.signs 6 0x439292a142a14381a2514251)) = box17503_10_gram1223_run16 := by decide +kernel

private theorem box17503_10_gram1223_run : box17503_10_gram1222_left.bind (run row17503Orientation.signs 22 0x439292a142a14381a251425121a0321021a993a851a89276918497a184a154a1a381a081a2517251a94121a0) = box17503_10_gram1223_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x439292a142a14381a251425121a0321021a993a851a89276918497a184a154a1a381a081a2517251a94121a0 box17503_10_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x439292a142a14381a251425121a0321021a993a851a89276918497a1 box17503_10_gram1223_run8_eq (box17503_10_gram1223_run16_eq))

def box17503_10_gram1223 : Tree 11 := .close 22 0x439292a142a14381a251425121a0321021a993a851a89276918497a184a154a1a381a081a2517251a94121a0
private theorem box17503_10_gram1223_checked : box17503_10_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1222_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1223_run (by decide +kernel)

private def box17503_10_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1222_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8927697a1a2517251a94121a091a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_10_gram1224_run0 : Option (Grid 11) := box17503_10_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1224_run0_eq : (box17503_10_gram1222_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8927697a1a2517251a94121a091a851a8918484a1a381a081)) = box17503_10_gram1224_run0 := by decide +kernel

private def box17503_10_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1224_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8927697a1a2517251))).map Grid.toRows)
private def box17503_10_gram1224_run8 : Option (Grid 11) := box17503_10_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1224_run8_eq : (box17503_10_gram1224_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8927697a1a2517251)) = box17503_10_gram1224_run8 := by decide +kernel

private def box17503_10_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1224_run8.bind (run row17503Orientation.signs 2 0xa9212130))).map Grid.toRows)
private def box17503_10_gram1224_run16 : Option (Grid 11) := box17503_10_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1224_run16_eq : (box17503_10_gram1224_run8.bind (run row17503Orientation.signs 2 0xa9212130)) = box17503_10_gram1224_run16 := by decide +kernel

private theorem box17503_10_gram1224_run : box17503_10_gram1222_right.bind (run row17503Orientation.signs 18 0xa9212130321032a921a993a8927697a1a2517251a94121a091a851a8918484a1a381a081) = box17503_10_gram1224_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa9212130321032a921a993a8927697a1a2517251a94121a091a851a8918484a1a381a081 box17503_10_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa9212130321032a921a993a8927697a1a2517251 box17503_10_gram1224_run8_eq (box17503_10_gram1224_run16_eq))

def box17503_10_gram1224 : Tree 11 := .close 18 0xa9212130321032a921a993a8927697a1a2517251a94121a091a851a8918484a1a381a081
private theorem box17503_10_gram1224_checked : box17503_10_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1222_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1224_run (by decide +kernel)

def box17503_10_gram1222 : Tree 11 := .split 8 0xa25121a075a1a25121a091a851a8a081 1 10 (105006321151375) box17503_10_gram1223 box17503_10_gram1224
private theorem box17503_10_gram1222_checked : box17503_10_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1221_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1222_run box17503_10_gram1222_left_eq box17503_10_gram1222_right_eq box17503_10_gram1223_checked box17503_10_gram1224_checked

private def box17503_10_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1221_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a850a8918484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1225_run0 : Option (Grid 11) := box17503_10_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1225_run0_eq : (box17503_10_gram1221_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a850a8918484a140a1a381a081a25121a0)) = box17503_10_gram1225_run0 := by decide +kernel

private def box17503_10_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1225_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a8))).map Grid.toRows)
private def box17503_10_gram1225_run8 : Option (Grid 11) := box17503_10_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1225_run8_eq : (box17503_10_gram1225_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a8)) = box17503_10_gram1225_run8 := by decide +kernel

private def box17503_10_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1225_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a1))).map Grid.toRows)
private def box17503_10_gram1225_run16 : Option (Grid 11) := box17503_10_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1225_run16_eq : (box17503_10_gram1225_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a1)) = box17503_10_gram1225_run16 := by decide +kernel

private def box17503_10_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1225_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a09276))).map Grid.toRows)
private def box17503_10_gram1225_run24 : Option (Grid 11) := box17503_10_gram1225_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1225_run24_eq : (box17503_10_gram1225_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a09276)) = box17503_10_gram1225_run24 := by decide +kernel

private def box17503_10_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1225_run24.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a041))).map Grid.toRows)
private def box17503_10_gram1225_run32 : Option (Grid 11) := box17503_10_gram1225_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1225_run32_eq : (box17503_10_gram1225_run24.bind (run row17503Orientation.signs 8 0x8094905292a1a251502121a050a892769184a94343817251a041)) = box17503_10_gram1225_run32 := by decide +kernel

private def box17503_10_gram1225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1225_run32.bind (run row17503Orientation.signs 5 0x8094905292a1a2515021))).map Grid.toRows)
private def box17503_10_gram1225_run40 : Option (Grid 11) := box17503_10_gram1225_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1225_run40_eq : (box17503_10_gram1225_run32.bind (run row17503Orientation.signs 5 0x8094905292a1a2515021)) = box17503_10_gram1225_run40 := by decide +kernel

private theorem box17503_10_gram1225_run : box17503_10_gram1221_right.bind (run row17503Orientation.signs 45 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a850a8918484a140a1a381a081a25121a0) = box17503_10_gram1225_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a850a8918484a140a1a381a081a25121a0 box17503_10_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a8 box17503_10_gram1225_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a1 box17503_10_gram1225_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a09276 box17503_10_gram1225_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a251502121a050a892769184a94343817251a041 box17503_10_gram1225_run32_eq (box17503_10_gram1225_run40_eq)))))

def box17503_10_gram1225 : Tree 11 := .close 45 0x8094905292a1a251502121a050a892769184a94343817251a04184904098905292a1a251502121a092769543a251725121a093a897a175a154a14381a251a94121a053a891a851a890a850a8918484a140a1a381a081a25121a0
private theorem box17503_10_gram1225_checked : box17503_10_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1221_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1225_run (by decide +kernel)

def box17503_10_gram1221 : Tree 11 := .split 17 0xa25121a0a25121a0a25121a0a081a251a941903191a851a89384a08384a143818031 8 10 (-79955673550063) box17503_10_gram1222 box17503_10_gram1225
private theorem box17503_10_gram1221_checked : box17503_10_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1217_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1221_run box17503_10_gram1221_left_eq box17503_10_gram1221_right_eq box17503_10_gram1222_checked box17503_10_gram1225_checked

def box17503_10_gram1217 : Tree 11 := .split 2 0xa031a381 1 8 (186794272551659) box17503_10_gram1218 box17503_10_gram1221
private theorem box17503_10_gram1217_checked : box17503_10_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1205_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1217_run box17503_10_gram1217_left_eq box17503_10_gram1217_right_eq box17503_10_gram1218_checked box17503_10_gram1221_checked

def box17503_10_gram1205 : Tree 11 := .split 0 0x0 8 10 (-86218335450391) box17503_10_gram1206 box17503_10_gram1217
theorem box17503_10_gram1205_checked : box17503_10_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1204_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1205_run box17503_10_gram1205_left_eq box17503_10_gram1205_right_eq box17503_10_gram1206_checked box17503_10_gram1217_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
