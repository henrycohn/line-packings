module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1063_right.bind (run row17503Orientation.signs 4 0x519891a884318031))).map Grid.toRows)
private def box17503_8_gram1085_run0 : Option (Grid 11) := box17503_8_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1085_run0_eq : (box17503_8_gram1063_right.bind (run row17503Orientation.signs 4 0x519891a884318031)) = box17503_8_gram1085_run0 := by decide +kernel

private theorem box17503_8_gram1085_run : box17503_8_gram1063_right.bind (run row17503Orientation.signs 4 0x519891a884318031) = box17503_8_gram1085_run0 :=
  box17503_8_gram1085_run0_eq

private def box17503_8_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1085_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1085_left : Option (Grid 11) := box17503_8_gram1085_leftRows.map Grid.ofRows
private theorem box17503_8_gram1085_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1085_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1085_left := by decide +kernel

private def box17503_8_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1085_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1085_right : Option (Grid 11) := box17503_8_gram1085_rightRows.map Grid.ofRows
private theorem box17503_8_gram1085_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1085_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1085_right := by decide +kernel

private def box17503_8_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1085_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram1086_run0 : Option (Grid 11) := box17503_8_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1086_run0_eq : (box17503_8_gram1085_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram1086_run0 := by decide +kernel

private theorem box17503_8_gram1086_run : box17503_8_gram1085_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram1086_run0 :=
  box17503_8_gram1086_run0_eq

private def box17503_8_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1086_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1086_left : Option (Grid 11) := box17503_8_gram1086_leftRows.map Grid.ofRows
private theorem box17503_8_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1086_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1086_left := by decide +kernel

private def box17503_8_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1086_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1086_right : Option (Grid 11) := box17503_8_gram1086_rightRows.map Grid.ofRows
private theorem box17503_8_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1086_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1086_right := by decide +kernel

private def box17503_8_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1086_left.bind (run row17503Orientation.signs 8 0x954354a190a193814381a9419031503153a891a851a8))).map Grid.toRows)
private def box17503_8_gram1087_run0 : Option (Grid 11) := box17503_8_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1087_run0_eq : (box17503_8_gram1086_left.bind (run row17503Orientation.signs 8 0x954354a190a193814381a9419031503153a891a851a8)) = box17503_8_gram1087_run0 := by decide +kernel

private def box17503_8_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1087_run0.bind (run row17503Orientation.signs 3 0x954354a190a1))).map Grid.toRows)
private def box17503_8_gram1087_run8 : Option (Grid 11) := box17503_8_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1087_run8_eq : (box17503_8_gram1087_run0.bind (run row17503Orientation.signs 3 0x954354a190a1)) = box17503_8_gram1087_run8 := by decide +kernel

private theorem box17503_8_gram1087_run : box17503_8_gram1086_left.bind (run row17503Orientation.signs 11 0x954354a190a193814381a9419031503153a891a851a8) = box17503_8_gram1087_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a190a193814381a9419031503153a891a851a8 box17503_8_gram1087_run0_eq (box17503_8_gram1087_run8_eq)

private def box17503_8_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1087_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1087_left : Option (Grid 11) := box17503_8_gram1087_leftRows.map Grid.ofRows
private theorem box17503_8_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1087_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1087_left := by decide +kernel

private def box17503_8_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1087_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1087_right : Option (Grid 11) := box17503_8_gram1087_rightRows.map Grid.ofRows
private theorem box17503_8_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1087_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1087_right := by decide +kernel

private def box17503_8_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1087_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1088_run0 : Option (Grid 11) := box17503_8_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1088_run0_eq : (box17503_8_gram1087_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1088_run0 := by decide +kernel

private theorem box17503_8_gram1088_run : box17503_8_gram1087_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1088_run0 :=
  box17503_8_gram1088_run0_eq

private def box17503_8_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1088_run0 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1088_left : Option (Grid 11) := box17503_8_gram1088_leftRows.map Grid.ofRows
private theorem box17503_8_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1088_run0 0 0 1 10 (128660853898095) false = box17503_8_gram1088_left := by decide +kernel

private def box17503_8_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1088_run0 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1088_right : Option (Grid 11) := box17503_8_gram1088_rightRows.map Grid.ofRows
private theorem box17503_8_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1088_run0 0 0 1 10 (128660853898095) true = box17503_8_gram1088_right := by decide +kernel

private def box17503_8_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1088_left.bind (run row17503Orientation.signs 4 0xa25195a851a8a941))).map Grid.toRows)
private def box17503_8_gram1089_run0 : Option (Grid 11) := box17503_8_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1089_run0_eq : (box17503_8_gram1088_left.bind (run row17503Orientation.signs 4 0xa25195a851a8a941)) = box17503_8_gram1089_run0 := by decide +kernel

private theorem box17503_8_gram1089_run : box17503_8_gram1088_left.bind (run row17503Orientation.signs 4 0xa25195a851a8a941) = box17503_8_gram1089_run0 :=
  box17503_8_gram1089_run0_eq

private def box17503_8_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1089_run0 0 0 8 10 (-90792309011071) false).map Grid.toRows)
private def box17503_8_gram1089_left : Option (Grid 11) := box17503_8_gram1089_leftRows.map Grid.ofRows
private theorem box17503_8_gram1089_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1089_run0 0 0 8 10 (-90792309011071) false = box17503_8_gram1089_left := by decide +kernel

private def box17503_8_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1089_run0 0 0 8 10 (-90792309011071) true).map Grid.toRows)
private def box17503_8_gram1089_right : Option (Grid 11) := box17503_8_gram1089_rightRows.map Grid.ofRows
private theorem box17503_8_gram1089_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1089_run0 0 0 8 10 (-90792309011071) true = box17503_8_gram1089_right := by decide +kernel

private def box17503_8_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1089_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a251215095a853a891a851a850a8a985a381a081))).map Grid.toRows)
private def box17503_8_gram1090_run0 : Option (Grid 11) := box17503_8_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1090_run0_eq : (box17503_8_gram1089_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a251215095a853a891a851a850a8a985a381a081)) = box17503_8_gram1090_run0 := by decide +kernel

private def box17503_8_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1090_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a2512150))).map Grid.toRows)
private def box17503_8_gram1090_run8 : Option (Grid 11) := box17503_8_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1090_run8_eq : (box17503_8_gram1090_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a2512150)) = box17503_8_gram1090_run8 := by decide +kernel

private def box17503_8_gram1090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1090_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a941213032105198))).map Grid.toRows)
private def box17503_8_gram1090_run16 : Option (Grid 11) := box17503_8_gram1090_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1090_run16_eq : (box17503_8_gram1090_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a941213032105198)) = box17503_8_gram1090_run16 := by decide +kernel

private def box17503_8_gram1090_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1090_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a1))).map Grid.toRows)
private def box17503_8_gram1090_run24 : Option (Grid 11) := box17503_8_gram1090_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1090_run24_eq : (box17503_8_gram1090_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a5976297a1)) = box17503_8_gram1090_run24 := by decide +kernel

private def box17503_8_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1090_run24.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_8_gram1090_run32 : Option (Grid 11) := box17503_8_gram1090_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1090_run32_eq : (box17503_8_gram1090_run24.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_8_gram1090_run32 := by decide +kernel

private theorem box17503_8_gram1090_run : box17503_8_gram1089_left.bind (run row17503Orientation.signs 33 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a251215095a853a891a851a850a8a985a381a081) = box17503_8_gram1090_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a251215095a853a891a851a850a8a985a381a081 box17503_8_gram1090_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a2512150 box17503_8_gram1090_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a941213032105198 box17503_8_gram1090_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a9a29882a721a77296927687a5976297a1 box17503_8_gram1090_run24_eq (box17503_8_gram1090_run32_eq))))

def box17503_8_gram1090 : Tree 11 := .close 33 0x21a9a29882a721a77296927687a5976297a175a192a1a2517251a9412130321051988295329591a475a192a19381a251215095a853a891a851a850a8a985a381a081
private theorem box17503_8_gram1090_checked : box17503_8_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1089_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1090_run (by decide +kernel)

private def box17503_8_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1089_right.bind (run row17503Orientation.signs 8 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a25121a095a851a850a8a98540a1a381a081))).map Grid.toRows)
private def box17503_8_gram1091_run0 : Option (Grid 11) := box17503_8_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1091_run0_eq : (box17503_8_gram1089_right.bind (run row17503Orientation.signs 8 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a25121a095a851a850a8a98540a1a381a081)) = box17503_8_gram1091_run0 := by decide +kernel

private def box17503_8_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1091_run0.bind (run row17503Orientation.signs 8 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a251))).map Grid.toRows)
private def box17503_8_gram1091_run8 : Option (Grid 11) := box17503_8_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1091_run8_eq : (box17503_8_gram1091_run0.bind (run row17503Orientation.signs 8 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a251)) = box17503_8_gram1091_run8 := by decide +kernel

private def box17503_8_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1091_run8.bind (run row17503Orientation.signs 8 0x6054659260929052605292a190a1a251502121303210))).map Grid.toRows)
private def box17503_8_gram1091_run16 : Option (Grid 11) := box17503_8_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1091_run16_eq : (box17503_8_gram1091_run8.bind (run row17503Orientation.signs 8 0x6054659260929052605292a190a1a251502121303210)) = box17503_8_gram1091_run16 := by decide +kernel

private def box17503_8_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1091_run16.bind (run row17503Orientation.signs 3 0x605465926092))).map Grid.toRows)
private def box17503_8_gram1091_run24 : Option (Grid 11) := box17503_8_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1091_run24_eq : (box17503_8_gram1091_run16.bind (run row17503Orientation.signs 3 0x605465926092)) = box17503_8_gram1091_run24 := by decide +kernel

private theorem box17503_8_gram1091_run : box17503_8_gram1089_right.bind (run row17503Orientation.signs 27 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a25121a095a851a850a8a98540a1a381a081) = box17503_8_gram1091_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a25121a095a851a850a8a98540a1a381a081 box17503_8_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a251 box17503_8_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x6054659260929052605292a190a1a251502121303210 box17503_8_gram1091_run16_eq (box17503_8_gram1091_run24_eq)))

def box17503_8_gram1091 : Tree 11 := .close 27 0x6054659260929052605292a190a1a25150212130321032a8659882a5829591a454a192a1a25121a095a851a850a8a98540a1a381a081
private theorem box17503_8_gram1091_checked : box17503_8_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1089_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1091_run (by decide +kernel)

def box17503_8_gram1089 : Tree 11 := .split 4 0xa25195a851a8a941 8 10 (-90792309011071) box17503_8_gram1090 box17503_8_gram1091
private theorem box17503_8_gram1089_checked : box17503_8_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1088_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1089_run box17503_8_gram1089_left_eq box17503_8_gram1089_right_eq box17503_8_gram1090_checked box17503_8_gram1091_checked

private def box17503_8_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1088_right.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a851a891a451a484a154a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1092_run0 : Option (Grid 11) := box17503_8_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run0_eq : (box17503_8_gram1088_right.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a851a891a451a484a154a140a1a381a081)) = box17503_8_gram1092_run0 := by decide +kernel

private def box17503_8_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run0.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a8))).map Grid.toRows)
private def box17503_8_gram1092_run8 : Option (Grid 11) := box17503_8_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run8_eq : (box17503_8_gram1092_run0.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a8)) = box17503_8_gram1092_run8 := by decide +kernel

private def box17503_8_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run8.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a851985043))).map Grid.toRows)
private def box17503_8_gram1092_run16 : Option (Grid 11) := box17503_8_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run16_eq : (box17503_8_gram1092_run8.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a851985043)) = box17503_8_gram1092_run16 := by decide +kernel

private def box17503_8_gram1092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run16.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a1))).map Grid.toRows)
private def box17503_8_gram1092_run24 : Option (Grid 11) := box17503_8_gram1092_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run24_eq : (box17503_8_gram1092_run16.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a1)) = box17503_8_gram1092_run24 := by decide +kernel

private def box17503_8_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run24.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a251))).map Grid.toRows)
private def box17503_8_gram1092_run32 : Option (Grid 11) := box17503_8_gram1092_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run32_eq : (box17503_8_gram1092_run24.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a251)) = box17503_8_gram1092_run32 := by decide +kernel

private def box17503_8_gram1092_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run32.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a8))).map Grid.toRows)
private def box17503_8_gram1092_run40 : Option (Grid 11) := box17503_8_gram1092_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run40_eq : (box17503_8_gram1092_run32.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a8)) = box17503_8_gram1092_run40 := by decide +kernel

private def box17503_8_gram1092_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run40.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251))).map Grid.toRows)
private def box17503_8_gram1092_run48 : Option (Grid 11) := box17503_8_gram1092_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run48_eq : (box17503_8_gram1092_run40.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a1a27172616451a2514251)) = box17503_8_gram1092_run48 := by decide +kernel

private def box17503_8_gram1092_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1092_run48.bind (run row17503Orientation.signs 5 0x80648692649260929052))).map Grid.toRows)
private def box17503_8_gram1092_run56 : Option (Grid 11) := box17503_8_gram1092_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1092_run56_eq : (box17503_8_gram1092_run48.bind (run row17503Orientation.signs 5 0x80648692649260929052)) = box17503_8_gram1092_run56 := by decide +kernel

private theorem box17503_8_gram1092_run : box17503_8_gram1088_right.bind (run row17503Orientation.signs 61 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a851a891a451a484a154a140a1a381a081) = box17503_8_gram1092_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a851a891a451a484a154a140a1a381a081 box17503_8_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a8 box17503_8_gram1092_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a851985043 box17503_8_gram1092_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a1 box17503_8_gram1092_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a251 box17503_8_gram1092_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a8 box17503_8_gram1092_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x80648692649260929052605292a142a1a27172616451a2514251 box17503_8_gram1092_run48_eq (box17503_8_gram1092_run56_eq)))))))

def box17503_8_gram1092 : Tree 11 := .close 61 0x80648692649260929052605292a142a1a27172616451a2514251a94182316521918021306120321032a85098429682a582959052605292a1a25121303210659832956194504354a192a14351a2514031215064a995a85198504354a1938190814351a94195a853a891a851a891a451a484a154a140a1a381a081
private theorem box17503_8_gram1092_checked : box17503_8_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1088_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1092_run (by decide +kernel)

def box17503_8_gram1088 : Tree 11 := .split 1 0x8031 1 10 (128660853898095) box17503_8_gram1089 box17503_8_gram1092
private theorem box17503_8_gram1088_checked : box17503_8_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1087_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1088_run box17503_8_gram1088_left_eq box17503_8_gram1088_right_eq box17503_8_gram1089_checked box17503_8_gram1092_checked

private def box17503_8_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1087_right.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a850a887a184a140a1a381a08184318031))).map Grid.toRows)
private def box17503_8_gram1093_run0 : Option (Grid 11) := box17503_8_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run0_eq : (box17503_8_gram1087_right.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a850a887a184a140a1a381a08184318031)) = box17503_8_gram1093_run0 := by decide +kernel

private def box17503_8_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run0.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a8))).map Grid.toRows)
private def box17503_8_gram1093_run8 : Option (Grid 11) := box17503_8_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run8_eq : (box17503_8_gram1093_run0.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a8)) = box17503_8_gram1093_run8 := by decide +kernel

private def box17503_8_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run8.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081))).map Grid.toRows)
private def box17503_8_gram1093_run16 : Option (Grid 11) := box17503_8_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run16_eq : (box17503_8_gram1093_run8.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081)) = box17503_8_gram1093_run16 := by decide +kernel

private def box17503_8_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run16.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a25150212130321065985198))).map Grid.toRows)
private def box17503_8_gram1093_run24 : Option (Grid 11) := box17503_8_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run24_eq : (box17503_8_gram1093_run16.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a25150212130321065985198)) = box17503_8_gram1093_run24 := by decide +kernel

private def box17503_8_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run24.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a1))).map Grid.toRows)
private def box17503_8_gram1093_run32 : Option (Grid 11) := box17503_8_gram1093_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run32_eq : (box17503_8_gram1093_run24.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a1)) = box17503_8_gram1093_run32 := by decide +kernel

private def box17503_8_gram1093_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run32.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a86598))).map Grid.toRows)
private def box17503_8_gram1093_run40 : Option (Grid 11) := box17503_8_gram1093_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run40_eq : (box17503_8_gram1093_run32.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a86598)) = box17503_8_gram1093_run40 := by decide +kernel

private def box17503_8_gram1093_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run40.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a2518231))).map Grid.toRows)
private def box17503_8_gram1093_run48 : Option (Grid 11) := box17503_8_gram1093_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run48_eq : (box17503_8_gram1093_run40.bind (run row17503Orientation.signs 8 0x806486548692649260929052605292a142a1a27172616451a2518231)) = box17503_8_gram1093_run48 := by decide +kernel

private def box17503_8_gram1093_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1093_run48.bind (run row17503Orientation.signs 6 0x806486548692649260929052))).map Grid.toRows)
private def box17503_8_gram1093_run56 : Option (Grid 11) := box17503_8_gram1093_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1093_run56_eq : (box17503_8_gram1093_run48.bind (run row17503Orientation.signs 6 0x806486548692649260929052)) = box17503_8_gram1093_run56 := by decide +kernel

private theorem box17503_8_gram1093_run : box17503_8_gram1087_right.bind (run row17503Orientation.signs 62 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a850a887a184a140a1a381a08184318031) = box17503_8_gram1093_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a850a887a184a140a1a381a08184318031 box17503_8_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a8 box17503_8_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081 box17503_8_gram1093_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a25150212130321065985198 box17503_8_gram1093_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a1 box17503_8_gram1093_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a86598 box17503_8_gram1093_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x806486548692649260929052605292a142a1a27172616451a2518231 box17503_8_gram1093_run48_eq (box17503_8_gram1093_run56_eq)))))))

def box17503_8_gram1093 : Tree 11 := .close 62 0x806486548692649260929052605292a142a1a27172616451a251823140316521502121306120321032a865985098429682a582959052605254a192a186714351a251502121303210659851983295619454a192a164a995a893819081a2514251a9412150a21053a891a851a850a887a184a140a1a381a08184318031
private theorem box17503_8_gram1093_checked : box17503_8_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1087_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1093_run (by decide +kernel)

def box17503_8_gram1087 : Tree 11 := .split 11 0x954354a190a193814381a9419031503153a891a851a8 1 8 (185849149819938) box17503_8_gram1088 box17503_8_gram1093
private theorem box17503_8_gram1087_checked : box17503_8_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1086_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1087_run box17503_8_gram1087_left_eq box17503_8_gram1087_right_eq box17503_8_gram1088_checked box17503_8_gram1093_checked

private def box17503_8_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1086_right.bind (run row17503Orientation.signs 4 0x54a1a94153a851a8))).map Grid.toRows)
private def box17503_8_gram1094_run0 : Option (Grid 11) := box17503_8_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1094_run0_eq : (box17503_8_gram1086_right.bind (run row17503Orientation.signs 4 0x54a1a94153a851a8)) = box17503_8_gram1094_run0 := by decide +kernel

private theorem box17503_8_gram1094_run : box17503_8_gram1086_right.bind (run row17503Orientation.signs 4 0x54a1a94153a851a8) = box17503_8_gram1094_run0 :=
  box17503_8_gram1094_run0_eq

private def box17503_8_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1094_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1094_left : Option (Grid 11) := box17503_8_gram1094_leftRows.map Grid.ofRows
private theorem box17503_8_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1094_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1094_left := by decide +kernel

private def box17503_8_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1094_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1094_right : Option (Grid 11) := box17503_8_gram1094_rightRows.map Grid.ofRows
private theorem box17503_8_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1094_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1094_right := by decide +kernel

private def box17503_8_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1094_left.bind (run row17503Orientation.signs 8 0x93a8a943745190314381a25151a8954384a1a381938143818031))).map Grid.toRows)
private def box17503_8_gram1095_run0 : Option (Grid 11) := box17503_8_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1095_run0_eq : (box17503_8_gram1094_left.bind (run row17503Orientation.signs 8 0x93a8a943745190314381a25151a8954384a1a381938143818031)) = box17503_8_gram1095_run0 := by decide +kernel

private def box17503_8_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1095_run0.bind (run row17503Orientation.signs 5 0x93a8a943745190314381))).map Grid.toRows)
private def box17503_8_gram1095_run8 : Option (Grid 11) := box17503_8_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1095_run8_eq : (box17503_8_gram1095_run0.bind (run row17503Orientation.signs 5 0x93a8a943745190314381)) = box17503_8_gram1095_run8 := by decide +kernel

private theorem box17503_8_gram1095_run : box17503_8_gram1094_left.bind (run row17503Orientation.signs 13 0x93a8a943745190314381a25151a8954384a1a381938143818031) = box17503_8_gram1095_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a943745190314381a25151a8954384a1a381938143818031 box17503_8_gram1095_run0_eq (box17503_8_gram1095_run8_eq)

private def box17503_8_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1095_run8 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1095_left : Option (Grid 11) := box17503_8_gram1095_leftRows.map Grid.ofRows
private theorem box17503_8_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1095_run8 0 0 1 10 (128660853898095) false = box17503_8_gram1095_left := by decide +kernel

private def box17503_8_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1095_run8 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1095_right : Option (Grid 11) := box17503_8_gram1095_rightRows.map Grid.ofRows
private theorem box17503_8_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1095_run8 0 0 1 10 (128660853898095) true = box17503_8_gram1095_right := by decide +kernel

private def box17503_8_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1095_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94397a175a184a174a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1096_run0 : Option (Grid 11) := box17503_8_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run0_eq : (box17503_8_gram1095_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94397a175a184a174a140a1a381a081a251)) = box17503_8_gram1096_run0 := by decide +kernel

private def box17503_8_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a943))).map Grid.toRows)
private def box17503_8_gram1096_run8 : Option (Grid 11) := box17503_8_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run8_eq : (box17503_8_gram1096_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a943)) = box17503_8_gram1096_run8 := by decide +kernel

private def box17503_8_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8))).map Grid.toRows)
private def box17503_8_gram1096_run16 : Option (Grid 11) := box17503_8_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run16_eq : (box17503_8_gram1096_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8)) = box17503_8_gram1096_run16 := by decide +kernel

private def box17503_8_gram1096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a8))).map Grid.toRows)
private def box17503_8_gram1096_run24 : Option (Grid 11) := box17503_8_gram1096_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run24_eq : (box17503_8_gram1096_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a8)) = box17503_8_gram1096_run24 := by decide +kernel

private def box17503_8_gram1096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a0))).map Grid.toRows)
private def box17503_8_gram1096_run32 : Option (Grid 11) := box17503_8_gram1096_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run32_eq : (box17503_8_gram1096_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a0)) = box17503_8_gram1096_run32 := by decide +kernel

private def box17503_8_gram1096_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130))).map Grid.toRows)
private def box17503_8_gram1096_run40 : Option (Grid 11) := box17503_8_gram1096_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run40_eq : (box17503_8_gram1096_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130)) = box17503_8_gram1096_run40 := by decide +kernel

private def box17503_8_gram1096_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a2518490))).map Grid.toRows)
private def box17503_8_gram1096_run48 : Option (Grid 11) := box17503_8_gram1096_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run48_eq : (box17503_8_gram1096_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a2518490)) = box17503_8_gram1096_run48 := by decide +kernel

private def box17503_8_gram1096_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run48.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a8))).map Grid.toRows)
private def box17503_8_gram1096_run56 : Option (Grid 11) := box17503_8_gram1096_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run56_eq : (box17503_8_gram1096_run48.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a8)) = box17503_8_gram1096_run56 := by decide +kernel

private def box17503_8_gram1096_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run56.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a5))).map Grid.toRows)
private def box17503_8_gram1096_run64 : Option (Grid 11) := box17503_8_gram1096_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run64_eq : (box17503_8_gram1096_run56.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142512130321093a832a8427682a5)) = box17503_8_gram1096_run64 := by decide +kernel

private def box17503_8_gram1096_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1096_run64.bind (run row17503Orientation.signs 7 0x321021a43294429392a142a14381))).map Grid.toRows)
private def box17503_8_gram1096_run72 : Option (Grid 11) := box17503_8_gram1096_run72Rows.map Grid.ofRows
private theorem box17503_8_gram1096_run72_eq : (box17503_8_gram1096_run64.bind (run row17503Orientation.signs 7 0x321021a43294429392a142a14381)) = box17503_8_gram1096_run72 := by decide +kernel

private theorem box17503_8_gram1096_run : box17503_8_gram1095_left.bind (run row17503Orientation.signs 79 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94397a175a184a174a140a1a381a081a251) = box17503_8_gram1096_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94397a175a184a174a140a1a381a081a251 box17503_8_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a943 box17503_8_gram1096_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8 box17503_8_gram1096_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a8 box17503_8_gram1096_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a0 box17503_8_gram1096_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130 box17503_8_gram1096_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a2518490 box17503_8_gram1096_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a8 box17503_8_gram1096_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a43294429392a142a14381a25142512130321093a832a8427682a5 box17503_8_gram1096_run64_eq (box17503_8_gram1096_run72_eq)))))))))

def box17503_8_gram1096 : Tree 11 := .close 79 0x321021a43294429392a142a14381a25142512130321093a832a8427682a58295a251725184902130321064a995a832a87296a943905292a14381a25184902130321032a8905292a1a25182a02130321032a88295a285a943a25182a021a095a893a88295a285a943a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94397a175a184a174a140a1a381a081a251
private theorem box17503_8_gram1096_checked : box17503_8_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1095_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1096_run (by decide +kernel)

private def box17503_8_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1095_right.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a891a851a890a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_8_gram1097_run0 : Option (Grid 11) := box17503_8_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run0_eq : (box17503_8_gram1095_right.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a891a851a890a891a4a94384a1a381a081)) = box17503_8_gram1097_run0 := by decide +kernel

private def box17503_8_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a8))).map Grid.toRows)
private def box17503_8_gram1097_run8 : Option (Grid 11) := box17503_8_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run8_eq : (box17503_8_gram1097_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a8)) = box17503_8_gram1097_run8 := by decide +kernel

private def box17503_8_gram1097_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a9435043))).map Grid.toRows)
private def box17503_8_gram1097_run16 : Option (Grid 11) := box17503_8_gram1097_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run16_eq : (box17503_8_gram1097_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a9435043)) = box17503_8_gram1097_run16 := by decide +kernel

private def box17503_8_gram1097_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run16.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8))).map Grid.toRows)
private def box17503_8_gram1097_run24 : Option (Grid 11) := box17503_8_gram1097_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run24_eq : (box17503_8_gram1097_run16.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8)) = box17503_8_gram1097_run24 := by decide +kernel

private def box17503_8_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run24.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a85098))).map Grid.toRows)
private def box17503_8_gram1097_run32 : Option (Grid 11) := box17503_8_gram1097_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run32_eq : (box17503_8_gram1097_run24.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a85098)) = box17503_8_gram1097_run32 := by decide +kernel

private def box17503_8_gram1097_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run32.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a2859052))).map Grid.toRows)
private def box17503_8_gram1097_run40 : Option (Grid 11) := box17503_8_gram1097_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run40_eq : (box17503_8_gram1097_run32.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a2859052)) = box17503_8_gram1097_run40 := by decide +kernel

private def box17503_8_gram1097_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run40.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130))).map Grid.toRows)
private def box17503_8_gram1097_run48 : Option (Grid 11) := box17503_8_gram1097_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run48_eq : (box17503_8_gram1097_run40.bind (run row17503Orientation.signs 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130)) = box17503_8_gram1097_run48 := by decide +kernel

private def box17503_8_gram1097_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1097_run48.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941918021303210))).map Grid.toRows)
private def box17503_8_gram1097_run56 : Option (Grid 11) := box17503_8_gram1097_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1097_run56_eq : (box17503_8_gram1097_run48.bind (run row17503Orientation.signs 8 0xa932a2919381a251a941918021303210)) = box17503_8_gram1097_run56 := by decide +kernel

private theorem box17503_8_gram1097_run : box17503_8_gram1095_right.bind (run row17503Orientation.signs 64 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a891a851a890a891a4a94384a1a381a081) = box17503_8_gram1097_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a891a851a890a891a4a94384a1a381a081 box17503_8_gram1097_run0_eq (run_from_eq row17503Orientation.signs 8 48 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a8 box17503_8_gram1097_run8_eq (run_from_eq row17503Orientation.signs 8 40 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a9435043 box17503_8_gram1097_run16_eq (run_from_eq row17503Orientation.signs 8 32 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8 box17503_8_gram1097_run24_eq (run_from_eq row17503Orientation.signs 8 24 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a85098 box17503_8_gram1097_run32_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a2859052 box17503_8_gram1097_run40_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130 box17503_8_gram1097_run48_eq (box17503_8_gram1097_run56_eq)))))))

def box17503_8_gram1097 : Tree 11 := .close 64 0xa932a2919381a251a9419180213032103294905292a142a1a251425150212130321032a85098429682a58295a285905292a1a2512130321064a995a832a8509882a58295a9439052a25121a095a893a8a285a943a25121a093a88295a943504392a143819081a25121a095a893a853a891a851a890a891a4a94384a1a381a081
private theorem box17503_8_gram1097_checked : box17503_8_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1095_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1097_run (by decide +kernel)

def box17503_8_gram1095 : Tree 11 := .split 13 0x93a8a943745190314381a25151a8954384a1a381938143818031 1 10 (128660853898095) box17503_8_gram1096 box17503_8_gram1097
private theorem box17503_8_gram1095_checked : box17503_8_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1094_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1095_run box17503_8_gram1095_left_eq box17503_8_gram1095_right_eq box17503_8_gram1096_checked box17503_8_gram1097_checked

private def box17503_8_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1094_right.bind (run row17503Orientation.signs 8 0x91a850a8954350a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1098_run0 : Option (Grid 11) := box17503_8_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1098_run0_eq : (box17503_8_gram1094_right.bind (run row17503Orientation.signs 8 0x91a850a8954350a193814381a0818031)) = box17503_8_gram1098_run0 := by decide +kernel

private theorem box17503_8_gram1098_run : box17503_8_gram1094_right.bind (run row17503Orientation.signs 8 0x91a850a8954350a193814381a0818031) = box17503_8_gram1098_run0 :=
  box17503_8_gram1098_run0_eq

private def box17503_8_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1098_run0 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1098_left : Option (Grid 11) := box17503_8_gram1098_leftRows.map Grid.ofRows
private theorem box17503_8_gram1098_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1098_run0 0 0 1 10 (128660853898095) false = box17503_8_gram1098_left := by decide +kernel

private def box17503_8_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1098_run0 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1098_right : Option (Grid 11) := box17503_8_gram1098_rightRows.map Grid.ofRows
private theorem box17503_8_gram1098_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1098_run0 0 0 1 10 (128660853898095) true = box17503_8_gram1098_right := by decide +kernel

private def box17503_8_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1098_left.bind (run row17503Orientation.signs 8 0xa2854031829554a192a14351a251215095a853a851a854a1a381a941))).map Grid.toRows)
private def box17503_8_gram1099_run0 : Option (Grid 11) := box17503_8_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1099_run0_eq : (box17503_8_gram1098_left.bind (run row17503Orientation.signs 8 0xa2854031829554a192a14351a251215095a853a851a854a1a381a941)) = box17503_8_gram1099_run0 := by decide +kernel

private def box17503_8_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1099_run0.bind (run row17503Orientation.signs 6 0xa2854031829554a192a14351))).map Grid.toRows)
private def box17503_8_gram1099_run8 : Option (Grid 11) := box17503_8_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1099_run8_eq : (box17503_8_gram1099_run0.bind (run row17503Orientation.signs 6 0xa2854031829554a192a14351)) = box17503_8_gram1099_run8 := by decide +kernel

private theorem box17503_8_gram1099_run : box17503_8_gram1098_left.bind (run row17503Orientation.signs 14 0xa2854031829554a192a14351a251215095a853a851a854a1a381a941) = box17503_8_gram1099_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa2854031829554a192a14351a251215095a853a851a854a1a381a941 box17503_8_gram1099_run0_eq (box17503_8_gram1099_run8_eq)

private def box17503_8_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1099_run8 0 0 8 10 (-78169460715396) false).map Grid.toRows)
private def box17503_8_gram1099_left : Option (Grid 11) := box17503_8_gram1099_leftRows.map Grid.ofRows
private theorem box17503_8_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1099_run8 0 0 8 10 (-78169460715396) false = box17503_8_gram1099_left := by decide +kernel

private def box17503_8_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1099_run8 0 0 8 10 (-78169460715396) true).map Grid.toRows)
private def box17503_8_gram1099_right : Option (Grid 11) := box17503_8_gram1099_rightRows.map Grid.ofRows
private theorem box17503_8_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1099_run8 0 0 8 10 (-78169460715396) true = box17503_8_gram1099_right := by decide +kernel

private def box17503_8_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1099_left.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a78295a98587a192a170a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1100_run0 : Option (Grid 11) := box17503_8_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1100_run0_eq : (box17503_8_gram1099_left.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a78295a98587a192a170a140a1a381a081)) = box17503_8_gram1100_run0 := by decide +kernel

private def box17503_8_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1100_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a7))).map Grid.toRows)
private def box17503_8_gram1100_run8 : Option (Grid 11) := box17503_8_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1100_run8_eq : (box17503_8_gram1100_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a7)) = box17503_8_gram1100_run8 := by decide +kernel

private def box17503_8_gram1100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1100_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351))).map Grid.toRows)
private def box17503_8_gram1100_run16 : Option (Grid 11) := box17503_8_gram1100_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1100_run16_eq : (box17503_8_gram1100_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351)) = box17503_8_gram1100_run16 := by decide +kernel

private def box17503_8_gram1100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1100_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a865985198))).map Grid.toRows)
private def box17503_8_gram1100_run24 : Option (Grid 11) := box17503_8_gram1100_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1100_run24_eq : (box17503_8_gram1100_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251903150212130321093a865985198)) = box17503_8_gram1100_run24 := by decide +kernel

private def box17503_8_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1100_run24.bind (run row17503Orientation.signs 6 0x907660929052605297a192a1))).map Grid.toRows)
private def box17503_8_gram1100_run32 : Option (Grid 11) := box17503_8_gram1100_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1100_run32_eq : (box17503_8_gram1100_run24.bind (run row17503Orientation.signs 6 0x907660929052605297a192a1)) = box17503_8_gram1100_run32 := by decide +kernel

private theorem box17503_8_gram1100_run : box17503_8_gram1099_left.bind (run row17503Orientation.signs 38 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a78295a98587a192a170a140a1a381a081) = box17503_8_gram1100_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a78295a98587a192a170a140a1a381a081 box17503_8_gram1100_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a7 box17503_8_gram1100_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351 box17503_8_gram1100_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x907660929052605297a192a1a251903150212130321093a865985198 box17503_8_gram1100_run24_eq (box17503_8_gram1100_run32_eq))))

def box17503_8_gram1100 : Tree 11 := .close 38 0x907660929052605297a192a1a251903150212130321093a8659851983295a28591a4504354a192a193814351a941215095a853a891a851a850a886a78295a98587a192a170a140a1a381a081
private theorem box17503_8_gram1100_checked : box17503_8_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1099_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1100_run (by decide +kernel)

private def box17503_8_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1099_right.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a853a891a851a850a8a985a285a381a081))).map Grid.toRows)
private def box17503_8_gram1101_run0 : Option (Grid 11) := box17503_8_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1101_run0_eq : (box17503_8_gram1099_right.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a853a891a851a850a8a985a285a381a081)) = box17503_8_gram1101_run0 := by decide +kernel

private def box17503_8_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1101_run0.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a8))).map Grid.toRows)
private def box17503_8_gram1101_run8 : Option (Grid 11) := box17503_8_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1101_run8_eq : (box17503_8_gram1101_run0.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a8)) = box17503_8_gram1101_run8 := by decide +kernel

private def box17503_8_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1101_run8.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a8))).map Grid.toRows)
private def box17503_8_gram1101_run16 : Option (Grid 11) := box17503_8_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1101_run16_eq : (box17503_8_gram1101_run8.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a8)) = box17503_8_gram1101_run16 := by decide +kernel

private def box17503_8_gram1101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1101_run16.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351))).map Grid.toRows)
private def box17503_8_gram1101_run24 : Option (Grid 11) := box17503_8_gram1101_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1101_run24_eq : (box17503_8_gram1101_run16.bind (run row17503Orientation.signs 8 0x6094605440936453659260929052605292a14351)) = box17503_8_gram1101_run24 := by decide +kernel

private def box17503_8_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1101_run24.bind (run row17503Orientation.signs 2 0x60946054))).map Grid.toRows)
private def box17503_8_gram1101_run32 : Option (Grid 11) := box17503_8_gram1101_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1101_run32_eq : (box17503_8_gram1101_run24.bind (run row17503Orientation.signs 2 0x60946054)) = box17503_8_gram1101_run32 := by decide +kernel

private theorem box17503_8_gram1101_run : box17503_8_gram1099_right.bind (run row17503Orientation.signs 34 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a853a891a851a850a8a985a285a381a081) = box17503_8_gram1101_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a853a891a851a850a8a985a285a381a081 box17503_8_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a8 box17503_8_gram1101_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a8 box17503_8_gram1101_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x6094605440936453659260929052605292a14351 box17503_8_gram1101_run24_eq (box17503_8_gram1101_run32_eq))))

def box17503_8_gram1101 : Tree 11 := .close 34 0x6094605440936453659260929052605292a14351a251a941903150212130321093a832a86598829591a454a192a1a25121a095a853a891a851a850a8a985a285a381a081
private theorem box17503_8_gram1101_checked : box17503_8_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1099_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1101_run (by decide +kernel)

def box17503_8_gram1099 : Tree 11 := .split 14 0xa2854031829554a192a14351a251215095a853a851a854a1a381a941 8 10 (-78169460715396) box17503_8_gram1100 box17503_8_gram1101
private theorem box17503_8_gram1099_checked : box17503_8_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1098_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1099_run box17503_8_gram1099_left_eq box17503_8_gram1099_right_eq box17503_8_gram1100_checked box17503_8_gram1101_checked

private def box17503_8_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1098_right.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a891a851a850a891a451a4a381a081a941))).map Grid.toRows)
private def box17503_8_gram1102_run0 : Option (Grid 11) := box17503_8_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1102_run0_eq : (box17503_8_gram1098_right.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a891a851a850a891a451a4a381a081a941)) = box17503_8_gram1102_run0 := by decide +kernel

private def box17503_8_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1102_run0.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a8))).map Grid.toRows)
private def box17503_8_gram1102_run8 : Option (Grid 11) := box17503_8_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1102_run8_eq : (box17503_8_gram1102_run0.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a8)) = box17503_8_gram1102_run8 := by decide +kernel

private def box17503_8_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1102_run8.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a8))).map Grid.toRows)
private def box17503_8_gram1102_run16 : Option (Grid 11) := box17503_8_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1102_run16_eq : (box17503_8_gram1102_run8.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a8)) = box17503_8_gram1102_run16 := by decide +kernel

private def box17503_8_gram1102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1102_run16.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194))).map Grid.toRows)
private def box17503_8_gram1102_run24 : Option (Grid 11) := box17503_8_gram1102_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1102_run24_eq : (box17503_8_gram1102_run16.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194)) = box17503_8_gram1102_run24 := by decide +kernel

private def box17503_8_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1102_run24.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a2517251))).map Grid.toRows)
private def box17503_8_gram1102_run32 : Option (Grid 11) := box17503_8_gram1102_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1102_run32_eq : (box17503_8_gram1102_run24.bind (run row17503Orientation.signs 8 0x6192917261729762615292a17261a2517251)) = box17503_8_gram1102_run32 := by decide +kernel

private def box17503_8_gram1102_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1102_run32.bind (run row17503Orientation.signs 1 0x6192))).map Grid.toRows)
private def box17503_8_gram1102_run40 : Option (Grid 11) := box17503_8_gram1102_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1102_run40_eq : (box17503_8_gram1102_run32.bind (run row17503Orientation.signs 1 0x6192)) = box17503_8_gram1102_run40 := by decide +kernel

private theorem box17503_8_gram1102_run : box17503_8_gram1098_right.bind (run row17503Orientation.signs 41 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a891a851a850a891a451a4a381a081a941) = box17503_8_gram1102_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a891a851a850a891a451a4a381a081a941 box17503_8_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a8 box17503_8_gram1102_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a8 box17503_8_gram1102_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194 box17503_8_gram1102_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x6192917261729762615292a17261a2517251 box17503_8_gram1102_run32_eq (box17503_8_gram1102_run40_eq)))))

def box17503_8_gram1102 : Tree 11 := .close 41 0x6192917261729762615292a17261a251725121306120321032a882a58295a2856194605292a1a2512130321064a995a832a86598829575a192a1a251a941215095a891a851a850a891a451a4a381a081a941
private theorem box17503_8_gram1102_checked : box17503_8_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1098_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1102_run (by decide +kernel)

def box17503_8_gram1098 : Tree 11 := .split 8 0x91a850a8954350a193814381a0818031 1 10 (128660853898095) box17503_8_gram1099 box17503_8_gram1102
private theorem box17503_8_gram1098_checked : box17503_8_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1094_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1098_run box17503_8_gram1098_left_eq box17503_8_gram1098_right_eq box17503_8_gram1099_checked box17503_8_gram1102_checked

def box17503_8_gram1094 : Tree 11 := .split 4 0x54a1a94153a851a8 1 8 (185849149819938) box17503_8_gram1095 box17503_8_gram1098
private theorem box17503_8_gram1094_checked : box17503_8_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1086_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1094_run box17503_8_gram1094_left_eq box17503_8_gram1094_right_eq box17503_8_gram1095_checked box17503_8_gram1098_checked

def box17503_8_gram1086 : Tree 11 := .split 1 0xa371 8 10 (-84480884863233) box17503_8_gram1087 box17503_8_gram1094
private theorem box17503_8_gram1086_checked : box17503_8_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1085_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1086_run box17503_8_gram1086_left_eq box17503_8_gram1086_right_eq box17503_8_gram1087_checked box17503_8_gram1094_checked

private def box17503_8_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1085_right.bind (run row17503Orientation.signs 8 0x95a8954354a150a193814381a94153a891a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_8_gram1103_run0 : Option (Grid 11) := box17503_8_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1103_run0_eq : (box17503_8_gram1085_right.bind (run row17503Orientation.signs 8 0x95a8954354a150a193814381a94153a891a891a451a484a1a081a371)) = box17503_8_gram1103_run0 := by decide +kernel

private def box17503_8_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1103_run0.bind (run row17503Orientation.signs 6 0x95a8954354a150a193814381))).map Grid.toRows)
private def box17503_8_gram1103_run8 : Option (Grid 11) := box17503_8_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1103_run8_eq : (box17503_8_gram1103_run0.bind (run row17503Orientation.signs 6 0x95a8954354a150a193814381)) = box17503_8_gram1103_run8 := by decide +kernel

private theorem box17503_8_gram1103_run : box17503_8_gram1085_right.bind (run row17503Orientation.signs 14 0x95a8954354a150a193814381a94153a891a891a451a484a1a081a371) = box17503_8_gram1103_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x95a8954354a150a193814381a94153a891a891a451a484a1a081a371 box17503_8_gram1103_run0_eq (box17503_8_gram1103_run8_eq)

private def box17503_8_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1103_run8 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1103_left : Option (Grid 11) := box17503_8_gram1103_leftRows.map Grid.ofRows
private theorem box17503_8_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1103_run8 0 0 8 10 (-84480884863233) false = box17503_8_gram1103_left := by decide +kernel

private def box17503_8_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1103_run8 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1103_right : Option (Grid 11) := box17503_8_gram1103_rightRows.map Grid.ofRows
private theorem box17503_8_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1103_run8 0 0 8 10 (-84480884863233) true = box17503_8_gram1103_right := by decide +kernel

private def box17503_8_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1103_left.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a861a851a850a886a7a98587a184a1a081))).map Grid.toRows)
private def box17503_8_gram1104_run0 : Option (Grid 11) := box17503_8_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run0_eq : (box17503_8_gram1103_left.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a861a851a850a886a7a98587a184a1a081)) = box17503_8_gram1104_run0 := by decide +kernel

private def box17503_8_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run0.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a8))).map Grid.toRows)
private def box17503_8_gram1104_run8 : Option (Grid 11) := box17503_8_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run8_eq : (box17503_8_gram1104_run0.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a8)) = box17503_8_gram1104_run8 := by decide +kernel

private def box17503_8_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run8.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a1))).map Grid.toRows)
private def box17503_8_gram1104_run16 : Option (Grid 11) := box17503_8_gram1104_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run16_eq : (box17503_8_gram1104_run8.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a1)) = box17503_8_gram1104_run16 := by decide +kernel

private def box17503_8_gram1104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run16.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295))).map Grid.toRows)
private def box17503_8_gram1104_run24 : Option (Grid 11) := box17503_8_gram1104_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run24_eq : (box17503_8_gram1104_run16.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295)) = box17503_8_gram1104_run24 := by decide +kernel

private def box17503_8_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run24.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a2514251))).map Grid.toRows)
private def box17503_8_gram1104_run32 : Option (Grid 11) := box17503_8_gram1104_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run32_eq : (box17503_8_gram1104_run24.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a2514251)) = box17503_8_gram1104_run32 := by decide +kernel

private def box17503_8_gram1104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run32.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a8))).map Grid.toRows)
private def box17503_8_gram1104_run40 : Option (Grid 11) := box17503_8_gram1104_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run40_eq : (box17503_8_gram1104_run32.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a8)) = box17503_8_gram1104_run40 := by decide +kernel

private def box17503_8_gram1104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run40.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295))).map Grid.toRows)
private def box17503_8_gram1104_run48 : Option (Grid 11) := box17503_8_gram1104_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run48_eq : (box17503_8_gram1104_run40.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295)) = box17503_8_gram1104_run48 := by decide +kernel

private def box17503_8_gram1104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run48.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251))).map Grid.toRows)
private def box17503_8_gram1104_run56 : Option (Grid 11) := box17503_8_gram1104_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run56_eq : (box17503_8_gram1104_run48.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251)) = box17503_8_gram1104_run56 := by decide +kernel

private def box17503_8_gram1104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run56.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a092709297629052))).map Grid.toRows)
private def box17503_8_gram1104_run64 : Option (Grid 11) := box17503_8_gram1104_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run64_eq : (box17503_8_gram1104_run56.bind (run row17503Orientation.signs 8 0x1073704374a271a270a2a092709297629052)) = box17503_8_gram1104_run64 := by decide +kernel

private def box17503_8_gram1104_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1104_run64.bind (run row17503Orientation.signs 1 0x1073))).map Grid.toRows)
private def box17503_8_gram1104_run72 : Option (Grid 11) := box17503_8_gram1104_run72Rows.map Grid.ofRows
private theorem box17503_8_gram1104_run72_eq : (box17503_8_gram1104_run64.bind (run row17503Orientation.signs 1 0x1073)) = box17503_8_gram1104_run72 := by decide +kernel

private theorem box17503_8_gram1104_run : box17503_8_gram1103_left.bind (run row17503Orientation.signs 73 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a861a851a850a886a7a98587a184a1a081) = box17503_8_gram1104_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a861a851a850a886a7a98587a184a1a081 box17503_8_gram1104_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a8 box17503_8_gram1104_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a1 box17503_8_gram1104_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295 box17503_8_gram1104_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a2514251 box17503_8_gram1104_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a8 box17503_8_gram1104_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295 box17503_8_gram1104_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251 box17503_8_gram1104_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x1073704374a271a270a2a092709297629052 box17503_8_gram1104_run64_eq (box17503_8_gram1104_run72_eq)))))))))

def box17503_8_gram1104 : Tree 11 := .close 73 0x1073704374a271a270a2a0927092976290524052a14292a142a1a2917261a2517251a24121306120321032a8429682a58295a2856194605292a1a2516480213032a865988295a285924360528671a251425190314031215093a892a8659842968295619443515031321064a995a853a875a154a192a1a251a9412150a31075a891a861a851a850a886a7a98587a184a1a081
private theorem box17503_8_gram1104_checked : box17503_8_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1103_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1104_run (by decide +kernel)

private def box17503_8_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1103_right.bind (run row17503Orientation.signs 5 0x95a893a8a941903191a8))).map Grid.toRows)
private def box17503_8_gram1105_run0 : Option (Grid 11) := box17503_8_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1105_run0_eq : (box17503_8_gram1103_right.bind (run row17503Orientation.signs 5 0x95a893a8a941903191a8)) = box17503_8_gram1105_run0 := by decide +kernel

private theorem box17503_8_gram1105_run : box17503_8_gram1103_right.bind (run row17503Orientation.signs 5 0x95a893a8a941903191a8) = box17503_8_gram1105_run0 :=
  box17503_8_gram1105_run0_eq

private def box17503_8_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1105_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1105_left : Option (Grid 11) := box17503_8_gram1105_leftRows.map Grid.ofRows
private theorem box17503_8_gram1105_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1105_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1105_left := by decide +kernel

private def box17503_8_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1105_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1105_right : Option (Grid 11) := box17503_8_gram1105_rightRows.map Grid.ofRows
private theorem box17503_8_gram1105_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1105_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1105_right := by decide +kernel

private def box17503_8_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1105_left.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_8_gram1106_run0 : Option (Grid 11) := box17503_8_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1106_run0_eq : (box17503_8_gram1105_left.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_8_gram1106_run0 := by decide +kernel

private theorem box17503_8_gram1106_run : box17503_8_gram1105_left.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_8_gram1106_run0 :=
  box17503_8_gram1106_run0_eq

private def box17503_8_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1106_run0 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1106_left : Option (Grid 11) := box17503_8_gram1106_leftRows.map Grid.ofRows
private theorem box17503_8_gram1106_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1106_run0 0 0 1 10 (141283702193771) false = box17503_8_gram1106_left := by decide +kernel

private def box17503_8_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1106_run0 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1106_right : Option (Grid 11) := box17503_8_gram1106_rightRows.map Grid.ofRows
private theorem box17503_8_gram1106_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1106_run0 0 0 1 10 (141283702193771) true = box17503_8_gram1106_right := by decide +kernel

private def box17503_8_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1106_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a851a8829584a192a140a1a381a251a941))).map Grid.toRows)
private def box17503_8_gram1107_run0 : Option (Grid 11) := box17503_8_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1107_run0_eq : (box17503_8_gram1106_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a851a8829584a192a140a1a381a251a941)) = box17503_8_gram1107_run0 := by decide +kernel

private def box17503_8_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1107_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a8))).map Grid.toRows)
private def box17503_8_gram1107_run8 : Option (Grid 11) := box17503_8_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1107_run8_eq : (box17503_8_gram1107_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a8)) = box17503_8_gram1107_run8 := by decide +kernel

private def box17503_8_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1107_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295))).map Grid.toRows)
private def box17503_8_gram1107_run16 : Option (Grid 11) := box17503_8_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1107_run16_eq : (box17503_8_gram1107_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295)) = box17503_8_gram1107_run16 := by decide +kernel

private def box17503_8_gram1107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1107_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a25121303210))).map Grid.toRows)
private def box17503_8_gram1107_run24 : Option (Grid 11) := box17503_8_gram1107_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1107_run24_eq : (box17503_8_gram1107_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a25121303210)) = box17503_8_gram1107_run24 := by decide +kernel

private def box17503_8_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1107_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a8))).map Grid.toRows)
private def box17503_8_gram1107_run32 : Option (Grid 11) := box17503_8_gram1107_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1107_run32_eq : (box17503_8_gram1107_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a251a94191802130321032a8)) = box17503_8_gram1107_run32 := by decide +kernel

private def box17503_8_gram1107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1107_run32.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_8_gram1107_run40 : Option (Grid 11) := box17503_8_gram1107_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1107_run40_eq : (box17503_8_gram1107_run32.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_8_gram1107_run40 := by decide +kernel

private theorem box17503_8_gram1107_run : box17503_8_gram1106_left.bind (run row17503Orientation.signs 43 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a851a8829584a192a140a1a381a251a941) = box17503_8_gram1107_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a851a8829584a192a140a1a381a251a941 box17503_8_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a8 box17503_8_gram1107_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295 box17503_8_gram1107_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a25121303210 box17503_8_gram1107_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8a285a251a94191802130321032a8 box17503_8_gram1107_run32_eq (box17503_8_gram1107_run40_eq)))))

def box17503_8_gram1107 : Tree 11 := .close 43 0x312032a921a993a8a285a251a94191802130321032a882a58295905292a19081a2512130321032a88295a28592a1a251215095a88295a285a943504354a1438195a893a853a851a8829584a192a140a1a381a251a941
private theorem box17503_8_gram1107_checked : box17503_8_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1106_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1107_run (by decide +kernel)

private def box17503_8_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1106_right.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a893a891a851a850a891a451a4a381a941))).map Grid.toRows)
private def box17503_8_gram1108_run0 : Option (Grid 11) := box17503_8_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1108_run0_eq : (box17503_8_gram1106_right.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a893a891a851a850a891a451a4a381a941)) = box17503_8_gram1108_run0 := by decide +kernel

private def box17503_8_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1108_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a8))).map Grid.toRows)
private def box17503_8_gram1108_run8 : Option (Grid 11) := box17503_8_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1108_run8_eq : (box17503_8_gram1108_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a8)) = box17503_8_gram1108_run8 := by decide +kernel

private def box17503_8_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1108_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a285a2512130321095a892a8))).map Grid.toRows)
private def box17503_8_gram1108_run16 : Option (Grid 11) := box17503_8_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1108_run16_eq : (box17503_8_gram1108_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a285a2512130321095a892a8)) = box17503_8_gram1108_run16 := by decide +kernel

private def box17503_8_gram1108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1108_run16.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_8_gram1108_run24 : Option (Grid 11) := box17503_8_gram1108_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1108_run24_eq : (box17503_8_gram1108_run16.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_8_gram1108_run24 := by decide +kernel

private theorem box17503_8_gram1108_run : box17503_8_gram1106_right.bind (run row17503Orientation.signs 27 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a893a891a851a850a891a451a4a381a941) = box17503_8_gram1108_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a893a891a851a850a891a451a4a381a941 box17503_8_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a8 box17503_8_gram1108_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a882a58295a285a2512130321095a892a8 box17503_8_gram1108_run16_eq (box17503_8_gram1108_run24_eq)))

def box17503_8_gram1108 : Tree 11 := .close 27 0x312021a932a882a58295a285a2512130321095a892a832a882a5829592a3a251a941215095a893a891a851a850a891a451a4a381a941
private theorem box17503_8_gram1108_checked : box17503_8_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1106_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1108_run (by decide +kernel)

def box17503_8_gram1106 : Tree 11 := .split 2 0x51a88031 1 10 (141283702193771) box17503_8_gram1107 box17503_8_gram1108
private theorem box17503_8_gram1106_checked : box17503_8_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1105_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1106_run box17503_8_gram1106_left_eq box17503_8_gram1106_right_eq box17503_8_gram1107_checked box17503_8_gram1108_checked

private def box17503_8_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1105_right.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a851a850a8a943a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram1109_run0 : Option (Grid 11) := box17503_8_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1109_run0_eq : (box17503_8_gram1105_right.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a851a850a8a943a3814381a08184318031)) = box17503_8_gram1109_run0 := by decide +kernel

private def box17503_8_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1109_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a8))).map Grid.toRows)
private def box17503_8_gram1109_run8 : Option (Grid 11) := box17503_8_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1109_run8_eq : (box17503_8_gram1109_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a8)) = box17503_8_gram1109_run8 := by decide +kernel

private def box17503_8_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1109_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a293a2512130321095a893a83295))).map Grid.toRows)
private def box17503_8_gram1109_run16 : Option (Grid 11) := box17503_8_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1109_run16_eq : (box17503_8_gram1109_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a293a2512130321095a893a83295)) = box17503_8_gram1109_run16 := by decide +kernel

private def box17503_8_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1109_run16.bind (run row17503Orientation.signs 4 0x312021a932a882a5))).map Grid.toRows)
private def box17503_8_gram1109_run24 : Option (Grid 11) := box17503_8_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1109_run24_eq : (box17503_8_gram1109_run16.bind (run row17503Orientation.signs 4 0x312021a932a882a5)) = box17503_8_gram1109_run24 := by decide +kernel

private theorem box17503_8_gram1109_run : box17503_8_gram1105_right.bind (run row17503Orientation.signs 28 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a851a850a8a943a3814381a08184318031) = box17503_8_gram1109_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a851a850a8a943a3814381a08184318031 box17503_8_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a8 box17503_8_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a882a58295a293a2512130321095a893a83295 box17503_8_gram1109_run16_eq (box17503_8_gram1109_run24_eq)))

def box17503_8_gram1109 : Tree 11 := .close 28 0x312021a932a882a58295a293a2512130321095a893a8329592a39381a251a941215095a853a891a851a850a8a943a3814381a08184318031
private theorem box17503_8_gram1109_checked : box17503_8_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1105_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1109_run (by decide +kernel)

def box17503_8_gram1105 : Tree 11 := .split 5 0x95a893a8a941903191a8 1 8 (185849149819938) box17503_8_gram1106 box17503_8_gram1109
private theorem box17503_8_gram1105_checked : box17503_8_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1103_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1105_run box17503_8_gram1105_left_eq box17503_8_gram1105_right_eq box17503_8_gram1106_checked box17503_8_gram1109_checked

def box17503_8_gram1103 : Tree 11 := .split 14 0x95a8954354a150a193814381a94153a891a891a451a484a1a081a371 8 10 (-84480884863233) box17503_8_gram1104 box17503_8_gram1105
private theorem box17503_8_gram1103_checked : box17503_8_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1085_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1103_run box17503_8_gram1103_left_eq box17503_8_gram1103_right_eq box17503_8_gram1104_checked box17503_8_gram1105_checked

def box17503_8_gram1085 : Tree 11 := .split 4 0x519891a884318031 1 10 (134972278045933) box17503_8_gram1086 box17503_8_gram1103
theorem box17503_8_gram1085_checked : box17503_8_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1085_run box17503_8_gram1085_left_eq box17503_8_gram1085_right_eq box17503_8_gram1086_checked box17503_8_gram1103_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
