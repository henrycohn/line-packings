module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a1))).map Grid.toRows)
private def box17503_3_gram26_run0 : Option (Grid 11) := box17503_3_gram26_run0Rows.map Grid.ofRows
private theorem box17503_3_gram26_run0_eq : (box17503_3_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a1)) = box17503_3_gram26_run0 := by decide +kernel

private def box17503_3_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram26_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_3_gram26_run8 : Option (Grid 11) := box17503_3_gram26_run8Rows.map Grid.ofRows
private theorem box17503_3_gram26_run8_eq : (box17503_3_gram26_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_3_gram26_run8 := by decide +kernel

private theorem box17503_3_gram26_run : box17503_3_gram25_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28584a1) = box17503_3_gram26_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28584a1 box17503_3_gram26_run0_eq (box17503_3_gram26_run8_eq)

private def box17503_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram26_run8 0 0 1 8 (146150007504197) false).map Grid.toRows)
private def box17503_3_gram26_left : Option (Grid 11) := box17503_3_gram26_leftRows.map Grid.ofRows
private theorem box17503_3_gram26_left_eq : splitChild? row17503Orientation.signs box17503_3_gram26_run8 0 0 1 8 (146150007504197) false = box17503_3_gram26_left := by decide +kernel

private def box17503_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram26_run8 0 0 1 8 (146150007504197) true).map Grid.toRows)
private def box17503_3_gram26_right : Option (Grid 11) := box17503_3_gram26_rightRows.map Grid.ofRows
private theorem box17503_3_gram26_right_eq : splitChild? row17503Orientation.signs box17503_3_gram26_run8 0 0 1 8 (146150007504197) true = box17503_3_gram26_right := by decide +kernel

private def box17503_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram26_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_3_gram27_run0 : Option (Grid 11) := box17503_3_gram27_run0Rows.map Grid.ofRows
private theorem box17503_3_gram27_run0_eq : (box17503_3_gram26_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_3_gram27_run0 := by decide +kernel

private theorem box17503_3_gram27_run : box17503_3_gram26_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_3_gram27_run0 :=
  box17503_3_gram27_run0_eq

private def box17503_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram27_run0 0 0 1 10 (15844170408247) false).map Grid.toRows)
private def box17503_3_gram27_left : Option (Grid 11) := box17503_3_gram27_leftRows.map Grid.ofRows
private theorem box17503_3_gram27_left_eq : splitChild? row17503Orientation.signs box17503_3_gram27_run0 0 0 1 10 (15844170408247) false = box17503_3_gram27_left := by decide +kernel

private def box17503_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram27_run0 0 0 1 10 (15844170408247) true).map Grid.toRows)
private def box17503_3_gram27_right : Option (Grid 11) := box17503_3_gram27_rightRows.map Grid.ofRows
private theorem box17503_3_gram27_right_eq : splitChild? row17503Orientation.signs box17503_3_gram27_run0 0 0 1 10 (15844170408247) true = box17503_3_gram27_right := by decide +kernel

private def box17503_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram27_left.bind (run row17503Orientation.signs 7 0x518353a8a3419041438184a1a041))).map Grid.toRows)
private def box17503_3_gram28_run0 : Option (Grid 11) := box17503_3_gram28_run0Rows.map Grid.ofRows
private theorem box17503_3_gram28_run0_eq : (box17503_3_gram27_left.bind (run row17503Orientation.signs 7 0x518353a8a3419041438184a1a041)) = box17503_3_gram28_run0 := by decide +kernel

private theorem box17503_3_gram28_run : box17503_3_gram27_left.bind (run row17503Orientation.signs 7 0x518353a8a3419041438184a1a041) = box17503_3_gram28_run0 :=
  box17503_3_gram28_run0_eq

private def box17503_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram28_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram28_left : Option (Grid 11) := box17503_3_gram28_leftRows.map Grid.ofRows
private theorem box17503_3_gram28_left_eq : splitChild? row17503Orientation.signs box17503_3_gram28_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram28_left := by decide +kernel

private def box17503_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram28_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram28_right : Option (Grid 11) := box17503_3_gram28_rightRows.map Grid.ofRows
private theorem box17503_3_gram28_right_eq : splitChild? row17503Orientation.signs box17503_3_gram28_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram28_right := by decide +kernel

private def box17503_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram28_left.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4a984908475837183708387a184a1a081))).map Grid.toRows)
private def box17503_3_gram29_run0 : Option (Grid 11) := box17503_3_gram29_run0Rows.map Grid.ofRows
private theorem box17503_3_gram29_run0_eq : (box17503_3_gram28_left.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4a984908475837183708387a184a1a081)) = box17503_3_gram29_run0 := by decide +kernel

private def box17503_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram29_run0.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4))).map Grid.toRows)
private def box17503_3_gram29_run8 : Option (Grid 11) := box17503_3_gram29_run8Rows.map Grid.ofRows
private theorem box17503_3_gram29_run8_eq : (box17503_3_gram29_run0.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4)) = box17503_3_gram29_run8 := by decide +kernel

private def box17503_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram29_run8.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183))).map Grid.toRows)
private def box17503_3_gram29_run16 : Option (Grid 11) := box17503_3_gram29_run16Rows.map Grid.ofRows
private theorem box17503_3_gram29_run16_eq : (box17503_3_gram29_run8.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183)) = box17503_3_gram29_run16 := by decide +kernel

private def box17503_3_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram29_run16.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a980))).map Grid.toRows)
private def box17503_3_gram29_run24 : Option (Grid 11) := box17503_3_gram29_run24Rows.map Grid.ofRows
private theorem box17503_3_gram29_run24_eq : (box17503_3_gram29_run16.bind (run row17503Orientation.signs 8 0x80a5a08550a2a092a052905292a190a1a291a251a980)) = box17503_3_gram29_run24 := by decide +kernel

private def box17503_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram29_run24.bind (run row17503Orientation.signs 3 0x80a5a08550a2))).map Grid.toRows)
private def box17503_3_gram29_run32 : Option (Grid 11) := box17503_3_gram29_run32Rows.map Grid.ofRows
private theorem box17503_3_gram29_run32_eq : (box17503_3_gram29_run24.bind (run row17503Orientation.signs 3 0x80a5a08550a2)) = box17503_3_gram29_run32 := by decide +kernel

private theorem box17503_3_gram29_run : box17503_3_gram28_left.bind (run row17503Orientation.signs 35 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4a984908475837183708387a184a1a081) = box17503_3_gram29_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4a984908475837183708387a184a1a081 box17503_3_gram29_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4 box17503_3_gram29_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183 box17503_3_gram29_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80a5a08550a2a092a052905292a190a1a291a251a980 box17503_3_gram29_run24_eq (box17503_3_gram29_run32_eq))))

def box17503_3_gram29 : Tree 11 := .close 35 0x80a5a08550a2a092a052905292a190a1a291a251a9802130321021a950a85187927687a57183a07397a175a172a1a387518787a591a4a984908475837183708387a184a1a081
private theorem box17503_3_gram29_checked : box17503_3_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram29_run (by decide +kernel)

private def box17503_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram28_right.bind (run row17503Orientation.signs 8 0x312032a8a387218782a5a285718387a182a1))).map Grid.toRows)
private def box17503_3_gram30_run0 : Option (Grid 11) := box17503_3_gram30_run0Rows.map Grid.ofRows
private theorem box17503_3_gram30_run0_eq : (box17503_3_gram28_right.bind (run row17503Orientation.signs 8 0x312032a8a387218782a5a285718387a182a1)) = box17503_3_gram30_run0 := by decide +kernel

private def box17503_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram30_run0.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_3_gram30_run8 : Option (Grid 11) := box17503_3_gram30_run8Rows.map Grid.ofRows
private theorem box17503_3_gram30_run8_eq : (box17503_3_gram30_run0.bind (run row17503Orientation.signs 1 0x3120)) = box17503_3_gram30_run8 := by decide +kernel

private theorem box17503_3_gram30_run : box17503_3_gram28_right.bind (run row17503Orientation.signs 9 0x312032a8a387218782a5a285718387a182a1) = box17503_3_gram30_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x312032a8a387218782a5a285718387a182a1 box17503_3_gram30_run0_eq (box17503_3_gram30_run8_eq)

def box17503_3_gram30 : Tree 11 := .close 9 0x312032a8a387218782a5a285718387a182a1
private theorem box17503_3_gram30_checked : box17503_3_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram30_run (by decide +kernel)

def box17503_3_gram28 : Tree 11 := .split 7 0x518353a8a3419041438184a1a041 8 10 (-170209619367750) box17503_3_gram29 box17503_3_gram30
private theorem box17503_3_gram28_checked : box17503_3_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram28_run box17503_3_gram28_left_eq box17503_3_gram28_right_eq box17503_3_gram29_checked box17503_3_gram30_checked

private def box17503_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041))).map Grid.toRows)
private def box17503_3_gram31_run0 : Option (Grid 11) := box17503_3_gram31_run0Rows.map Grid.ofRows
private theorem box17503_3_gram31_run0_eq : (box17503_3_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041)) = box17503_3_gram31_run0 := by decide +kernel

private theorem box17503_3_gram31_run : box17503_3_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041) = box17503_3_gram31_run0 :=
  box17503_3_gram31_run0_eq

private def box17503_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram31_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram31_left : Option (Grid 11) := box17503_3_gram31_leftRows.map Grid.ofRows
private theorem box17503_3_gram31_left_eq : splitChild? row17503Orientation.signs box17503_3_gram31_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram31_left := by decide +kernel

private def box17503_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram31_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram31_right : Option (Grid 11) := box17503_3_gram31_rightRows.map Grid.ofRows
private theorem box17503_3_gram31_right_eq : splitChild? row17503Orientation.signs box17503_3_gram31_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram31_right := by decide +kernel

private def box17503_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram31_left.bind (run row17503Orientation.signs 8 0x9052927697a153a850a8a98484a1a081))).map Grid.toRows)
private def box17503_3_gram32_run0 : Option (Grid 11) := box17503_3_gram32_run0Rows.map Grid.ofRows
private theorem box17503_3_gram32_run0_eq : (box17503_3_gram31_left.bind (run row17503Orientation.signs 8 0x9052927697a153a850a8a98484a1a081)) = box17503_3_gram32_run0 := by decide +kernel

private theorem box17503_3_gram32_run : box17503_3_gram31_left.bind (run row17503Orientation.signs 8 0x9052927697a153a850a8a98484a1a081) = box17503_3_gram32_run0 :=
  box17503_3_gram32_run0_eq

private def box17503_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram32_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram32_left : Option (Grid 11) := box17503_3_gram32_leftRows.map Grid.ofRows
private theorem box17503_3_gram32_left_eq : splitChild? row17503Orientation.signs box17503_3_gram32_run0 0 0 1 8 (121256414159129) false = box17503_3_gram32_left := by decide +kernel

private def box17503_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram32_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram32_right : Option (Grid 11) := box17503_3_gram32_rightRows.map Grid.ofRows
private theorem box17503_3_gram32_right_eq : splitChild? row17503Orientation.signs box17503_3_gram32_run0 0 0 1 8 (121256414159129) true = box17503_3_gram32_right := by decide +kernel

private def box17503_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram32_left.bind (run row17503Orientation.signs 8 0xa152a2912180827051a85187a984918471835183708387a184a18031))).map Grid.toRows)
private def box17503_3_gram33_run0 : Option (Grid 11) := box17503_3_gram33_run0Rows.map Grid.ofRows
private theorem box17503_3_gram33_run0_eq : (box17503_3_gram32_left.bind (run row17503Orientation.signs 8 0xa152a2912180827051a85187a984918471835183708387a184a18031)) = box17503_3_gram33_run0 := by decide +kernel

private def box17503_3_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram33_run0.bind (run row17503Orientation.signs 6 0xa152a2912180827051a85187))).map Grid.toRows)
private def box17503_3_gram33_run8 : Option (Grid 11) := box17503_3_gram33_run8Rows.map Grid.ofRows
private theorem box17503_3_gram33_run8_eq : (box17503_3_gram33_run0.bind (run row17503Orientation.signs 6 0xa152a2912180827051a85187)) = box17503_3_gram33_run8 := by decide +kernel

private theorem box17503_3_gram33_run : box17503_3_gram32_left.bind (run row17503Orientation.signs 14 0xa152a2912180827051a85187a984918471835183708387a184a18031) = box17503_3_gram33_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa152a2912180827051a85187a984918471835183708387a184a18031 box17503_3_gram33_run0_eq (box17503_3_gram33_run8_eq)

def box17503_3_gram33 : Tree 11 := .close 14 0xa152a2912180827051a85187a984918471835183708387a184a18031
private theorem box17503_3_gram33_checked : box17503_3_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram33_run (by decide +kernel)

private def box17503_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram32_right.bind (run row17503Orientation.signs 8 0x82a5a285a291823121802130321021a9927697a1a980918490839381a0818031))).map Grid.toRows)
private def box17503_3_gram34_run0 : Option (Grid 11) := box17503_3_gram34_run0Rows.map Grid.ofRows
private theorem box17503_3_gram34_run0_eq : (box17503_3_gram32_right.bind (run row17503Orientation.signs 8 0x82a5a285a291823121802130321021a9927697a1a980918490839381a0818031)) = box17503_3_gram34_run0 := by decide +kernel

private def box17503_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram34_run0.bind (run row17503Orientation.signs 8 0x82a5a285a291823121802130321021a9))).map Grid.toRows)
private def box17503_3_gram34_run8 : Option (Grid 11) := box17503_3_gram34_run8Rows.map Grid.ofRows
private theorem box17503_3_gram34_run8_eq : (box17503_3_gram34_run0.bind (run row17503Orientation.signs 8 0x82a5a285a291823121802130321021a9)) = box17503_3_gram34_run8 := by decide +kernel

private theorem box17503_3_gram34_run : box17503_3_gram32_right.bind (run row17503Orientation.signs 16 0x82a5a285a291823121802130321021a9927697a1a980918490839381a0818031) = box17503_3_gram34_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a5a285a291823121802130321021a9927697a1a980918490839381a0818031 box17503_3_gram34_run0_eq (box17503_3_gram34_run8_eq)

def box17503_3_gram34 : Tree 11 := .close 16 0x82a5a285a291823121802130321021a9927697a1a980918490839381a0818031
private theorem box17503_3_gram34_checked : box17503_3_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram34_run (by decide +kernel)

def box17503_3_gram32 : Tree 11 := .split 8 0x9052927697a153a850a8a98484a1a081 1 8 (121256414159129) box17503_3_gram33 box17503_3_gram34
private theorem box17503_3_gram32_checked : box17503_3_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram32_run box17503_3_gram32_left_eq box17503_3_gram32_right_eq box17503_3_gram33_checked box17503_3_gram34_checked

private theorem box17503_3_gram35_run : box17503_3_gram31_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram31_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram31_right

private def box17503_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram31_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram35_left : Option (Grid 11) := box17503_3_gram35_leftRows.map Grid.ofRows
private theorem box17503_3_gram35_left_eq : splitChild? row17503Orientation.signs box17503_3_gram31_right 0 0 1 8 (121256414159129) false = box17503_3_gram35_left := by decide +kernel

private def box17503_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram31_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram35_right : Option (Grid 11) := box17503_3_gram35_rightRows.map Grid.ofRows
private theorem box17503_3_gram35_right_eq : splitChild? row17503Orientation.signs box17503_3_gram31_right 0 0 1 8 (121256414159129) true = box17503_3_gram35_right := by decide +kernel

private def box17503_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram35_left.bind (run row17503Orientation.signs 8 0xa2102187a08782a5a28571837083a07387a182a1a38187318031))).map Grid.toRows)
private def box17503_3_gram36_run0 : Option (Grid 11) := box17503_3_gram36_run0Rows.map Grid.ofRows
private theorem box17503_3_gram36_run0_eq : (box17503_3_gram35_left.bind (run row17503Orientation.signs 8 0xa2102187a08782a5a28571837083a07387a182a1a38187318031)) = box17503_3_gram36_run0 := by decide +kernel

private def box17503_3_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram36_run0.bind (run row17503Orientation.signs 5 0xa2102187a08782a5a285))).map Grid.toRows)
private def box17503_3_gram36_run8 : Option (Grid 11) := box17503_3_gram36_run8Rows.map Grid.ofRows
private theorem box17503_3_gram36_run8_eq : (box17503_3_gram36_run0.bind (run row17503Orientation.signs 5 0xa2102187a08782a5a285)) = box17503_3_gram36_run8 := by decide +kernel

private theorem box17503_3_gram36_run : box17503_3_gram35_left.bind (run row17503Orientation.signs 13 0xa2102187a08782a5a28571837083a07387a182a1a38187318031) = box17503_3_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa2102187a08782a5a28571837083a07387a182a1a38187318031 box17503_3_gram36_run0_eq (box17503_3_gram36_run8_eq)

def box17503_3_gram36 : Tree 11 := .close 13 0xa2102187a08782a5a28571837083a07387a182a1a38187318031
private theorem box17503_3_gram36_checked : box17503_3_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram36_run (by decide +kernel)

private def box17503_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram35_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8918487a35183908384a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram37_run0 : Option (Grid 11) := box17503_3_gram37_run0Rows.map Grid.ofRows
private theorem box17503_3_gram37_run0_eq : (box17503_3_gram35_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8918487a35183908384a1a381a0818031)) = box17503_3_gram37_run0 := by decide +kernel

private def box17503_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram37_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8))).map Grid.toRows)
private def box17503_3_gram37_run8 : Option (Grid 11) := box17503_3_gram37_run8Rows.map Grid.ofRows
private theorem box17503_3_gram37_run8_eq : (box17503_3_gram37_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8)) = box17503_3_gram37_run8 := by decide +kernel

private def box17503_3_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram37_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07372a19781a251a9808270))).map Grid.toRows)
private def box17503_3_gram37_run16 : Option (Grid 11) := box17503_3_gram37_run16Rows.map Grid.ofRows
private theorem box17503_3_gram37_run16_eq : (box17503_3_gram37_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07372a19781a251a9808270)) = box17503_3_gram37_run16 := by decide +kernel

private def box17503_3_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram37_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_3_gram37_run24 : Option (Grid 11) := box17503_3_gram37_run24Rows.map Grid.ofRows
private theorem box17503_3_gram37_run24_eq : (box17503_3_gram37_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_3_gram37_run24 := by decide +kernel

private theorem box17503_3_gram37_run : box17503_3_gram35_right.bind (run row17503Orientation.signs 26 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8918487a35183908384a1a381a0818031) = box17503_3_gram37_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8918487a35183908384a1a381a0818031 box17503_3_gram37_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8 box17503_3_gram37_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a285a07372a19781a251a9808270 box17503_3_gram37_run16_eq (box17503_3_gram37_run24_eq)))

def box17503_3_gram37 : Tree 11 := .close 26 0xa21021a99276a285a07372a19781a251a980827051877083a07387a175a170a1708175a8918487a35183908384a1a381a0818031
private theorem box17503_3_gram37_checked : box17503_3_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram37_run (by decide +kernel)

def box17503_3_gram35 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram36 box17503_3_gram37
private theorem box17503_3_gram35_checked : box17503_3_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram35_run box17503_3_gram35_left_eq box17503_3_gram35_right_eq box17503_3_gram36_checked box17503_3_gram37_checked

def box17503_3_gram31 : Tree 11 := .split 5 0xa341438184a172a1a041 8 10 (-170209619367750) box17503_3_gram32 box17503_3_gram35
private theorem box17503_3_gram31_checked : box17503_3_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram31_run box17503_3_gram31_left_eq box17503_3_gram31_right_eq box17503_3_gram32_checked box17503_3_gram35_checked

def box17503_3_gram27 : Tree 11 := .split 2 0x40818031 1 10 (15844170408247) box17503_3_gram28 box17503_3_gram31
private theorem box17503_3_gram27_checked : box17503_3_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram27_run box17503_3_gram27_left_eq box17503_3_gram27_right_eq box17503_3_gram28_checked box17503_3_gram31_checked

private def box17503_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram26_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_3_gram38_run0 : Option (Grid 11) := box17503_3_gram38_run0Rows.map Grid.ofRows
private theorem box17503_3_gram38_run0_eq : (box17503_3_gram26_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram38_run0 := by decide +kernel

private theorem box17503_3_gram38_run : box17503_3_gram26_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram38_run0 :=
  box17503_3_gram38_run0_eq

private def box17503_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram38_run0 0 0 1 10 (15844170408247) false).map Grid.toRows)
private def box17503_3_gram38_left : Option (Grid 11) := box17503_3_gram38_leftRows.map Grid.ofRows
private theorem box17503_3_gram38_left_eq : splitChild? row17503Orientation.signs box17503_3_gram38_run0 0 0 1 10 (15844170408247) false = box17503_3_gram38_left := by decide +kernel

private def box17503_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram38_run0 0 0 1 10 (15844170408247) true).map Grid.toRows)
private def box17503_3_gram38_right : Option (Grid 11) := box17503_3_gram38_rightRows.map Grid.ofRows
private theorem box17503_3_gram38_right_eq : splitChild? row17503Orientation.signs box17503_3_gram38_run0 0 0 1 10 (15844170408247) true = box17503_3_gram38_right := by decide +kernel

private def box17503_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram38_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_3_gram39_run0 : Option (Grid 11) := box17503_3_gram39_run0Rows.map Grid.ofRows
private theorem box17503_3_gram39_run0_eq : (box17503_3_gram38_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_3_gram39_run0 := by decide +kernel

private theorem box17503_3_gram39_run : box17503_3_gram38_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_3_gram39_run0 :=
  box17503_3_gram39_run0_eq

private def box17503_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram39_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram39_left : Option (Grid 11) := box17503_3_gram39_leftRows.map Grid.ofRows
private theorem box17503_3_gram39_left_eq : splitChild? row17503Orientation.signs box17503_3_gram39_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram39_left := by decide +kernel

private def box17503_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram39_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram39_right : Option (Grid 11) := box17503_3_gram39_rightRows.map Grid.ofRows
private theorem box17503_3_gram39_right_eq : splitChild? row17503Orientation.signs box17503_3_gram39_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram39_right := by decide +kernel

private def box17503_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram39_left.bind (run row17503Orientation.signs 8 0x9852953292a182312130321021a953a89276a28572a18231a3212130321021a9927697a19381a984918484a1))).map Grid.toRows)
private def box17503_3_gram40_run0 : Option (Grid 11) := box17503_3_gram40_run0Rows.map Grid.ofRows
private theorem box17503_3_gram40_run0_eq : (box17503_3_gram39_left.bind (run row17503Orientation.signs 8 0x9852953292a182312130321021a953a89276a28572a18231a3212130321021a9927697a19381a984918484a1)) = box17503_3_gram40_run0 := by decide +kernel

private def box17503_3_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram40_run0.bind (run row17503Orientation.signs 8 0x9852953292a182312130321021a953a89276a28572a18231a3212130))).map Grid.toRows)
private def box17503_3_gram40_run8 : Option (Grid 11) := box17503_3_gram40_run8Rows.map Grid.ofRows
private theorem box17503_3_gram40_run8_eq : (box17503_3_gram40_run0.bind (run row17503Orientation.signs 8 0x9852953292a182312130321021a953a89276a28572a18231a3212130)) = box17503_3_gram40_run8 := by decide +kernel

private def box17503_3_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram40_run8.bind (run row17503Orientation.signs 6 0x9852953292a1823121303210))).map Grid.toRows)
private def box17503_3_gram40_run16 : Option (Grid 11) := box17503_3_gram40_run16Rows.map Grid.ofRows
private theorem box17503_3_gram40_run16_eq : (box17503_3_gram40_run8.bind (run row17503Orientation.signs 6 0x9852953292a1823121303210)) = box17503_3_gram40_run16 := by decide +kernel

private theorem box17503_3_gram40_run : box17503_3_gram39_left.bind (run row17503Orientation.signs 22 0x9852953292a182312130321021a953a89276a28572a18231a3212130321021a9927697a19381a984918484a1) = box17503_3_gram40_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9852953292a182312130321021a953a89276a28572a18231a3212130321021a9927697a19381a984918484a1 box17503_3_gram40_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9852953292a182312130321021a953a89276a28572a18231a3212130 box17503_3_gram40_run8_eq (box17503_3_gram40_run16_eq))

def box17503_3_gram40 : Tree 11 := .close 22 0x9852953292a182312130321021a953a89276a28572a18231a3212130321021a9927697a19381a984918484a1
private theorem box17503_3_gram40_checked : box17503_3_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram40_run (by decide +kernel)

private def box17503_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram39_right.bind (run row17503Orientation.signs 6 0xa341a0414031438153a884a1))).map Grid.toRows)
private def box17503_3_gram41_run0 : Option (Grid 11) := box17503_3_gram41_run0Rows.map Grid.ofRows
private theorem box17503_3_gram41_run0_eq : (box17503_3_gram39_right.bind (run row17503Orientation.signs 6 0xa341a0414031438153a884a1)) = box17503_3_gram41_run0 := by decide +kernel

private theorem box17503_3_gram41_run : box17503_3_gram39_right.bind (run row17503Orientation.signs 6 0xa341a0414031438153a884a1) = box17503_3_gram41_run0 :=
  box17503_3_gram41_run0_eq

private def box17503_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram41_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram41_left : Option (Grid 11) := box17503_3_gram41_leftRows.map Grid.ofRows
private theorem box17503_3_gram41_left_eq : splitChild? row17503Orientation.signs box17503_3_gram41_run0 0 0 1 8 (171043600849265) false = box17503_3_gram41_left := by decide +kernel

private def box17503_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram41_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram41_right : Option (Grid 11) := box17503_3_gram41_rightRows.map Grid.ofRows
private theorem box17503_3_gram41_right_eq : splitChild? row17503Orientation.signs box17503_3_gram41_run0 0 0 1 8 (171043600849265) true = box17503_3_gram41_right := by decide +kernel

private def box17503_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram41_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07382a172a19781a2515187708387a175a1a984918487a3518384a1a381))).map Grid.toRows)
private def box17503_3_gram42_run0 : Option (Grid 11) := box17503_3_gram42_run0Rows.map Grid.ofRows
private theorem box17503_3_gram42_run0_eq : (box17503_3_gram41_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07382a172a19781a2515187708387a175a1a984918487a3518384a1a381)) = box17503_3_gram42_run0 := by decide +kernel

private def box17503_3_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram42_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07382a172a19781a25151877083))).map Grid.toRows)
private def box17503_3_gram42_run8 : Option (Grid 11) := box17503_3_gram42_run8Rows.map Grid.ofRows
private theorem box17503_3_gram42_run8_eq : (box17503_3_gram42_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07382a172a19781a25151877083)) = box17503_3_gram42_run8 := by decide +kernel

private def box17503_3_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram42_run8.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_3_gram42_run16 : Option (Grid 11) := box17503_3_gram42_run16Rows.map Grid.ofRows
private theorem box17503_3_gram42_run16_eq : (box17503_3_gram42_run8.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_3_gram42_run16 := by decide +kernel

private theorem box17503_3_gram42_run : box17503_3_gram41_left.bind (run row17503Orientation.signs 19 0xa21021a99276a285a07382a172a19781a2515187708387a175a1a984918487a3518384a1a381) = box17503_3_gram42_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a285a07382a172a19781a2515187708387a175a1a984918487a3518384a1a381 box17503_3_gram42_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a285a07382a172a19781a25151877083 box17503_3_gram42_run8_eq (box17503_3_gram42_run16_eq))

def box17503_3_gram42 : Tree 11 := .close 19 0xa21021a99276a285a07382a172a19781a2515187708387a175a1a984918487a3518384a1a381
private theorem box17503_3_gram42_checked : box17503_3_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram42_run (by decide +kernel)

private def box17503_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram41_right.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984a07384a170a1a3814381a08184318031))).map Grid.toRows)
private def box17503_3_gram43_run0 : Option (Grid 11) := box17503_3_gram43_run0Rows.map Grid.ofRows
private theorem box17503_3_gram43_run0_eq : (box17503_3_gram41_right.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984a07384a170a1a3814381a08184318031)) = box17503_3_gram43_run0 := by decide +kernel

private def box17503_3_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram43_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984))).map Grid.toRows)
private def box17503_3_gram43_run8 : Option (Grid 11) := box17503_3_gram43_run8Rows.map Grid.ofRows
private theorem box17503_3_gram43_run8_eq : (box17503_3_gram43_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984)) = box17503_3_gram43_run8 := by decide +kernel

private def box17503_3_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram43_run8.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120))).map Grid.toRows)
private def box17503_3_gram43_run16 : Option (Grid 11) := box17503_3_gram43_run16Rows.map Grid.ofRows
private theorem box17503_3_gram43_run16_eq : (box17503_3_gram43_run8.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120)) = box17503_3_gram43_run16 := by decide +kernel

private def box17503_3_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram43_run16.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a073))).map Grid.toRows)
private def box17503_3_gram43_run24 : Option (Grid 11) := box17503_3_gram43_run24Rows.map Grid.ofRows
private theorem box17503_3_gram43_run24_eq : (box17503_3_gram43_run16.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a0518787a3a073)) = box17503_3_gram43_run24 := by decide +kernel

private def box17503_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram43_run24.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_3_gram43_run32 : Option (Grid 11) := box17503_3_gram43_run32Rows.map Grid.ofRows
private theorem box17503_3_gram43_run32_eq : (box17503_3_gram43_run24.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_3_gram43_run32 := by decide +kernel

private theorem box17503_3_gram43_run : box17503_3_gram41_right.bind (run row17503Orientation.signs 34 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984a07384a170a1a3814381a08184318031) = box17503_3_gram43_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984a07384a170a1a3814381a08184318031 box17503_3_gram43_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984 box17503_3_gram43_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120 box17503_3_gram43_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a9927672a1a25121a0518787a3a073 box17503_3_gram43_run24_eq (box17503_3_gram43_run32_eq))))

def box17503_3_gram43 : Tree 11 := .close 34 0x8051512021a9927672a1a25121a0518787a3a07375a1a25121a0a31051a8a07370a15120a31050a8a07397a170a1a0414031a984a07384a170a1a3814381a08184318031
private theorem box17503_3_gram43_checked : box17503_3_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram43_run (by decide +kernel)

def box17503_3_gram41 : Tree 11 := .split 6 0xa341a0414031438153a884a1 1 8 (171043600849265) box17503_3_gram42 box17503_3_gram43
private theorem box17503_3_gram41_checked : box17503_3_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram41_run box17503_3_gram41_left_eq box17503_3_gram41_right_eq box17503_3_gram42_checked box17503_3_gram43_checked

def box17503_3_gram39 : Tree 11 := .split 1 0x72a1 8 10 (-170209619367750) box17503_3_gram40 box17503_3_gram41
private theorem box17503_3_gram39_checked : box17503_3_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram39_run box17503_3_gram39_left_eq box17503_3_gram39_right_eq box17503_3_gram40_checked box17503_3_gram41_checked

private def box17503_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram38_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_3_gram44_run0 : Option (Grid 11) := box17503_3_gram44_run0Rows.map Grid.ofRows
private theorem box17503_3_gram44_run0_eq : (box17503_3_gram38_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_3_gram44_run0 := by decide +kernel

private theorem box17503_3_gram44_run : box17503_3_gram38_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_3_gram44_run0 :=
  box17503_3_gram44_run0_eq

private def box17503_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram44_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram44_left : Option (Grid 11) := box17503_3_gram44_leftRows.map Grid.ofRows
private theorem box17503_3_gram44_left_eq : splitChild? row17503Orientation.signs box17503_3_gram44_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram44_left := by decide +kernel

private def box17503_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram44_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram44_right : Option (Grid 11) := box17503_3_gram44_rightRows.map Grid.ofRows
private theorem box17503_3_gram44_right_eq : splitChild? row17503Orientation.signs box17503_3_gram44_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram44_right := by decide +kernel

private def box17503_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram44_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1))).map Grid.toRows)
private def box17503_3_gram45_run0 : Option (Grid 11) := box17503_3_gram45_run0Rows.map Grid.ofRows
private theorem box17503_3_gram45_run0_eq : (box17503_3_gram44_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1)) = box17503_3_gram45_run0 := by decide +kernel

private theorem box17503_3_gram45_run : box17503_3_gram44_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1) = box17503_3_gram45_run0 :=
  box17503_3_gram45_run0_eq

private def box17503_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram45_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram45_left : Option (Grid 11) := box17503_3_gram45_leftRows.map Grid.ofRows
private theorem box17503_3_gram45_left_eq : splitChild? row17503Orientation.signs box17503_3_gram45_run0 0 0 1 8 (171043600849265) false = box17503_3_gram45_left := by decide +kernel

private def box17503_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram45_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram45_right : Option (Grid 11) := box17503_3_gram45_rightRows.map Grid.ofRows
private theorem box17503_3_gram45_right_eq : splitChild? row17503Orientation.signs box17503_3_gram45_run0 0 0 1 8 (171043600849265) true = box17503_3_gram45_right := by decide +kernel

private def box17503_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram45_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184908397a184a1a98193814381a0818031))).map Grid.toRows)
private def box17503_3_gram46_run0 : Option (Grid 11) := box17503_3_gram46_run0Rows.map Grid.ofRows
private theorem box17503_3_gram46_run0_eq : (box17503_3_gram45_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184908397a184a1a98193814381a0818031)) = box17503_3_gram46_run0 := by decide +kernel

private def box17503_3_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram46_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184))).map Grid.toRows)
private def box17503_3_gram46_run8 : Option (Grid 11) := box17503_3_gram46_run8Rows.map Grid.ofRows
private theorem box17503_3_gram46_run8_eq : (box17503_3_gram46_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184)) = box17503_3_gram46_run8 := by decide +kernel

private def box17503_3_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram46_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a1))).map Grid.toRows)
private def box17503_3_gram46_run16 : Option (Grid 11) := box17503_3_gram46_run16Rows.map Grid.ofRows
private theorem box17503_3_gram46_run16_eq : (box17503_3_gram46_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a1)) = box17503_3_gram46_run16 := by decide +kernel

private def box17503_3_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram46_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231))).map Grid.toRows)
private def box17503_3_gram46_run24 : Option (Grid 11) := box17503_3_gram46_run24Rows.map Grid.ofRows
private theorem box17503_3_gram46_run24_eq : (box17503_3_gram46_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28597a172a18231)) = box17503_3_gram46_run24 := by decide +kernel

private def box17503_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram46_run24.bind (run row17503Orientation.signs 3 0x218021308210))).map Grid.toRows)
private def box17503_3_gram46_run32 : Option (Grid 11) := box17503_3_gram46_run32Rows.map Grid.ofRows
private theorem box17503_3_gram46_run32_eq : (box17503_3_gram46_run24.bind (run row17503Orientation.signs 3 0x218021308210)) = box17503_3_gram46_run32 := by decide +kernel

private theorem box17503_3_gram46_run : box17503_3_gram45_left.bind (run row17503Orientation.signs 35 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184908397a184a1a98193814381a0818031) = box17503_3_gram46_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184908397a184a1a98193814381a0818031 box17503_3_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184 box17503_3_gram46_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a1 box17503_3_gram46_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x218021308210321021a9927682a5a28597a172a18231 box17503_3_gram46_run24_eq (box17503_3_gram46_run32_eq))))

def box17503_3_gram46 : Tree 11 := .close 35 0x218021308210321021a9927682a5a28597a172a18231a9802130321021a99276905297a172a190a1a041403121a950a89276a9849184908397a184a1a98193814381a0818031
private theorem box17503_3_gram46_checked : box17503_3_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram46_run (by decide +kernel)

private def box17503_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram45_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98497a184a1a981a08184318031))).map Grid.toRows)
private def box17503_3_gram47_run0 : Option (Grid 11) := box17503_3_gram47_run0Rows.map Grid.ofRows
private theorem box17503_3_gram47_run0_eq : (box17503_3_gram45_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98497a184a1a981a08184318031)) = box17503_3_gram47_run0 := by decide +kernel

private def box17503_3_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram47_run0.bind (run row17503Orientation.signs 4 0x8051512021a950a8))).map Grid.toRows)
private def box17503_3_gram47_run8 : Option (Grid 11) := box17503_3_gram47_run8Rows.map Grid.ofRows
private theorem box17503_3_gram47_run8_eq : (box17503_3_gram47_run0.bind (run row17503Orientation.signs 4 0x8051512021a950a8)) = box17503_3_gram47_run8 := by decide +kernel

private theorem box17503_3_gram47_run : box17503_3_gram45_right.bind (run row17503Orientation.signs 12 0x8051512021a950a89276a98497a184a1a981a08184318031) = box17503_3_gram47_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8051512021a950a89276a98497a184a1a981a08184318031 box17503_3_gram47_run0_eq (box17503_3_gram47_run8_eq)

def box17503_3_gram47 : Tree 11 := .close 12 0x8051512021a950a89276a98497a184a1a981a08184318031
private theorem box17503_3_gram47_checked : box17503_3_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram47_run (by decide +kernel)

def box17503_3_gram45 : Tree 11 := .split 5 0xa04140314381918484a1 1 8 (171043600849265) box17503_3_gram46 box17503_3_gram47
private theorem box17503_3_gram45_checked : box17503_3_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram45_run box17503_3_gram45_left_eq box17503_3_gram45_right_eq box17503_3_gram46_checked box17503_3_gram47_checked

private def box17503_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram44_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_3_gram48_run0 : Option (Grid 11) := box17503_3_gram48_run0Rows.map Grid.ofRows
private theorem box17503_3_gram48_run0_eq : (box17503_3_gram44_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_3_gram48_run0 := by decide +kernel

private theorem box17503_3_gram48_run : box17503_3_gram44_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_3_gram48_run0 :=
  box17503_3_gram48_run0_eq

private def box17503_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram48_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram48_left : Option (Grid 11) := box17503_3_gram48_leftRows.map Grid.ofRows
private theorem box17503_3_gram48_left_eq : splitChild? row17503Orientation.signs box17503_3_gram48_run0 0 0 1 8 (171043600849265) false = box17503_3_gram48_left := by decide +kernel

private def box17503_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram48_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram48_right : Option (Grid 11) := box17503_3_gram48_rightRows.map Grid.ofRows
private theorem box17503_3_gram48_right_eq : splitChild? row17503Orientation.signs box17503_3_gram48_run0 0 0 1 8 (171043600849265) true = box17503_3_gram48_right := by decide +kernel

private def box17503_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram48_left.bind (run row17503Orientation.signs 7 0x518353a8a341a041403143818031))).map Grid.toRows)
private def box17503_3_gram49_run0 : Option (Grid 11) := box17503_3_gram49_run0Rows.map Grid.ofRows
private theorem box17503_3_gram49_run0_eq : (box17503_3_gram48_left.bind (run row17503Orientation.signs 7 0x518353a8a341a041403143818031)) = box17503_3_gram49_run0 := by decide +kernel

private theorem box17503_3_gram49_run : box17503_3_gram48_left.bind (run row17503Orientation.signs 7 0x518353a8a341a041403143818031) = box17503_3_gram49_run0 :=
  box17503_3_gram49_run0_eq

private def box17503_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram49_run0 0 0 1 10 (28707957821539) false).map Grid.toRows)
private def box17503_3_gram49_left : Option (Grid 11) := box17503_3_gram49_leftRows.map Grid.ofRows
private theorem box17503_3_gram49_left_eq : splitChild? row17503Orientation.signs box17503_3_gram49_run0 0 0 1 10 (28707957821539) false = box17503_3_gram49_left := by decide +kernel

private def box17503_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram49_run0 0 0 1 10 (28707957821539) true).map Grid.toRows)
private def box17503_3_gram49_right : Option (Grid 11) := box17503_3_gram49_rightRows.map Grid.ofRows
private theorem box17503_3_gram49_right_eq : splitChild? row17503Orientation.signs box17503_3_gram49_run0 0 0 1 10 (28707957821539) true = box17503_3_gram49_right := by decide +kernel

private def box17503_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram49_left.bind (run row17503Orientation.signs 8 0x729697a192a172a19781a25121a0518787a175a1a25151a85187918487a3a07375a184a170a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram50_run0 : Option (Grid 11) := box17503_3_gram50_run0Rows.map Grid.ofRows
private theorem box17503_3_gram50_run0_eq : (box17503_3_gram49_left.bind (run row17503Orientation.signs 8 0x729697a192a172a19781a25121a0518787a175a1a25151a85187918487a3a07375a184a170a1a981a381a081)) = box17503_3_gram50_run0 := by decide +kernel

private def box17503_3_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram50_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a19781a25121a0518787a175a1a25151a851879184))).map Grid.toRows)
private def box17503_3_gram50_run8 : Option (Grid 11) := box17503_3_gram50_run8Rows.map Grid.ofRows
private theorem box17503_3_gram50_run8_eq : (box17503_3_gram50_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a19781a25121a0518787a175a1a25151a851879184)) = box17503_3_gram50_run8 := by decide +kernel

private def box17503_3_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram50_run8.bind (run row17503Orientation.signs 6 0x729697a192a172a19781a251))).map Grid.toRows)
private def box17503_3_gram50_run16 : Option (Grid 11) := box17503_3_gram50_run16Rows.map Grid.ofRows
private theorem box17503_3_gram50_run16_eq : (box17503_3_gram50_run8.bind (run row17503Orientation.signs 6 0x729697a192a172a19781a251)) = box17503_3_gram50_run16 := by decide +kernel

private theorem box17503_3_gram50_run : box17503_3_gram49_left.bind (run row17503Orientation.signs 22 0x729697a192a172a19781a25121a0518787a175a1a25151a85187918487a3a07375a184a170a1a981a381a081) = box17503_3_gram50_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x729697a192a172a19781a25121a0518787a175a1a25151a85187918487a3a07375a184a170a1a981a381a081 box17503_3_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x729697a192a172a19781a25121a0518787a175a1a25151a851879184 box17503_3_gram50_run8_eq (box17503_3_gram50_run16_eq))

def box17503_3_gram50 : Tree 11 := .close 22 0x729697a192a172a19781a25121a0518787a175a1a25151a85187918487a3a07375a184a170a1a981a381a081
private theorem box17503_3_gram50_checked : box17503_3_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram50_run (by decide +kernel)

private def box17503_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram49_right.bind (run row17503Orientation.signs 7 0x90839381918487a384a172a1a381))).map Grid.toRows)
private def box17503_3_gram51_run0 : Option (Grid 11) := box17503_3_gram51_run0Rows.map Grid.ofRows
private theorem box17503_3_gram51_run0_eq : (box17503_3_gram49_right.bind (run row17503Orientation.signs 7 0x90839381918487a384a172a1a381)) = box17503_3_gram51_run0 := by decide +kernel

private theorem box17503_3_gram51_run : box17503_3_gram49_right.bind (run row17503Orientation.signs 7 0x90839381918487a384a172a1a381) = box17503_3_gram51_run0 :=
  box17503_3_gram51_run0_eq

private def box17503_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram51_run0 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram51_left : Option (Grid 11) := box17503_3_gram51_leftRows.map Grid.ofRows
private theorem box17503_3_gram51_left_eq : splitChild? row17503Orientation.signs box17503_3_gram51_run0 0 0 8 10 (-157345831954458) false = box17503_3_gram51_left := by decide +kernel

private def box17503_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram51_run0 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram51_right : Option (Grid 11) := box17503_3_gram51_rightRows.map Grid.ofRows
private theorem box17503_3_gram51_right_eq : splitChild? row17503Orientation.signs box17503_3_gram51_run0 0 0 8 10 (-157345831954458) true = box17503_3_gram51_right := by decide +kernel

private def box17503_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram51_left.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184908487a397a184a140a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram52_run0 : Option (Grid 11) := box17503_3_gram52_run0Rows.map Grid.ofRows
private theorem box17503_3_gram52_run0_eq : (box17503_3_gram51_left.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184908487a397a184a140a1a981a381a081)) = box17503_3_gram52_run0 := by decide +kernel

private def box17503_3_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram52_run0.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184))).map Grid.toRows)
private def box17503_3_gram52_run8 : Option (Grid 11) := box17503_3_gram52_run8Rows.map Grid.ofRows
private theorem box17503_3_gram52_run8_eq : (box17503_3_gram52_run0.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184)) = box17503_3_gram52_run8 := by decide +kernel

private def box17503_3_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram52_run8.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a1))).map Grid.toRows)
private def box17503_3_gram52_run16 : Option (Grid 11) := box17503_3_gram52_run16Rows.map Grid.ofRows
private theorem box17503_3_gram52_run16_eq : (box17503_3_gram52_run8.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a1)) = box17503_3_gram52_run16 := by decide +kernel

private def box17503_3_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram52_run16.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a9))).map Grid.toRows)
private def box17503_3_gram52_run24 : Option (Grid 11) := box17503_3_gram52_run24Rows.map Grid.ofRows
private theorem box17503_3_gram52_run24_eq : (box17503_3_gram52_run16.bind (run row17503Orientation.signs 8 0x21a7a29772969276976297a192a172a1a251a9802130321021a9)) = box17503_3_gram52_run24 := by decide +kernel

private def box17503_3_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram52_run24.bind (run row17503Orientation.signs 5 0x21a7a297729692769762))).map Grid.toRows)
private def box17503_3_gram52_run32 : Option (Grid 11) := box17503_3_gram52_run32Rows.map Grid.ofRows
private theorem box17503_3_gram52_run32_eq : (box17503_3_gram52_run24.bind (run row17503Orientation.signs 5 0x21a7a297729692769762)) = box17503_3_gram52_run32 := by decide +kernel

private theorem box17503_3_gram52_run : box17503_3_gram51_left.bind (run row17503Orientation.signs 37 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184908487a397a184a140a1a981a381a081) = box17503_3_gram52_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184908487a397a184a140a1a981a381a081 box17503_3_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184 box17503_3_gram52_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a1 box17503_3_gram52_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7a29772969276976297a192a172a1a251a9802130321021a9 box17503_3_gram52_run24_eq (box17503_3_gram52_run32_eq))))

def box17503_3_gram52 : Tree 11 := .close 37 0x21a7a29772969276976297a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a19041a980512051a850a892769184908487a397a184a140a1a981a381a081
private theorem box17503_3_gram52_checked : box17503_3_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram52_run (by decide +kernel)

private def box17503_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram51_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974a07397a174a172a17481a25151a8a984708387a184a1))).map Grid.toRows)
private def box17503_3_gram53_run0 : Option (Grid 11) := box17503_3_gram53_run0Rows.map Grid.ofRows
private theorem box17503_3_gram53_run0_eq : (box17503_3_gram51_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974a07397a174a172a17481a25151a8a984708387a184a1)) = box17503_3_gram53_run0 := by decide +kernel

private def box17503_3_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram53_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a974a07397a174a1))).map Grid.toRows)
private def box17503_3_gram53_run8 : Option (Grid 11) := box17503_3_gram53_run8Rows.map Grid.ofRows
private theorem box17503_3_gram53_run8_eq : (box17503_3_gram53_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a974a07397a174a1)) = box17503_3_gram53_run8 := by decide +kernel

private theorem box17503_3_gram53_run : box17503_3_gram51_right.bind (run row17503Orientation.signs 15 0xa21021a99276a974a07397a174a172a17481a25151a8a984708387a184a1) = box17503_3_gram53_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a974a07397a174a172a17481a25151a8a984708387a184a1 box17503_3_gram53_run0_eq (box17503_3_gram53_run8_eq)

def box17503_3_gram53 : Tree 11 := .close 15 0xa21021a99276a974a07397a174a172a17481a25151a8a984708387a184a1
private theorem box17503_3_gram53_checked : box17503_3_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram53_run (by decide +kernel)

def box17503_3_gram51 : Tree 11 := .split 7 0x90839381918487a384a172a1a381 8 10 (-157345831954458) box17503_3_gram52 box17503_3_gram53
private theorem box17503_3_gram51_checked : box17503_3_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram49_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram51_run box17503_3_gram51_left_eq box17503_3_gram51_right_eq box17503_3_gram52_checked box17503_3_gram53_checked

def box17503_3_gram49 : Tree 11 := .split 7 0x518353a8a341a041403143818031 1 10 (28707957821539) box17503_3_gram50 box17503_3_gram51
private theorem box17503_3_gram49_checked : box17503_3_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram49_run box17503_3_gram49_left_eq box17503_3_gram49_right_eq box17503_3_gram50_checked box17503_3_gram51_checked

private def box17503_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram48_right.bind (run row17503Orientation.signs 8 0x9052a041403150a89276908397a193814381a0414031a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_3_gram54_run0 : Option (Grid 11) := box17503_3_gram54_run0Rows.map Grid.ofRows
private theorem box17503_3_gram54_run0_eq : (box17503_3_gram48_right.bind (run row17503Orientation.signs 8 0x9052a041403150a89276908397a193814381a0414031a984918484a14381a08184318031)) = box17503_3_gram54_run0 := by decide +kernel

private def box17503_3_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram54_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a89276908397a193814381a041))).map Grid.toRows)
private def box17503_3_gram54_run8 : Option (Grid 11) := box17503_3_gram54_run8Rows.map Grid.ofRows
private theorem box17503_3_gram54_run8_eq : (box17503_3_gram54_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a89276908397a193814381a041)) = box17503_3_gram54_run8 := by decide +kernel

private def box17503_3_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram54_run8.bind (run row17503Orientation.signs 2 0x9052a041))).map Grid.toRows)
private def box17503_3_gram54_run16 : Option (Grid 11) := box17503_3_gram54_run16Rows.map Grid.ofRows
private theorem box17503_3_gram54_run16_eq : (box17503_3_gram54_run8.bind (run row17503Orientation.signs 2 0x9052a041)) = box17503_3_gram54_run16 := by decide +kernel

private theorem box17503_3_gram54_run : box17503_3_gram48_right.bind (run row17503Orientation.signs 18 0x9052a041403150a89276908397a193814381a0414031a984918484a14381a08184318031) = box17503_3_gram54_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052a041403150a89276908397a193814381a0414031a984918484a14381a08184318031 box17503_3_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052a041403150a89276908397a193814381a041 box17503_3_gram54_run8_eq (box17503_3_gram54_run16_eq))

private def box17503_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram54_run16 0 0 1 10 (28707957821539) false).map Grid.toRows)
private def box17503_3_gram54_left : Option (Grid 11) := box17503_3_gram54_leftRows.map Grid.ofRows
private theorem box17503_3_gram54_left_eq : splitChild? row17503Orientation.signs box17503_3_gram54_run16 0 0 1 10 (28707957821539) false = box17503_3_gram54_left := by decide +kernel

private def box17503_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram54_run16 0 0 1 10 (28707957821539) true).map Grid.toRows)
private def box17503_3_gram54_right : Option (Grid 11) := box17503_3_gram54_rightRows.map Grid.ofRows
private theorem box17503_3_gram54_right_eq : splitChild? row17503Orientation.signs box17503_3_gram54_run16 0 0 1 10 (28707957821539) true = box17503_3_gram54_right := by decide +kernel

private def box17503_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram54_left.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a842989276a984918497a184a172a1a041))).map Grid.toRows)
private def box17503_3_gram55_run0 : Option (Grid 11) := box17503_3_gram55_run0Rows.map Grid.ofRows
private theorem box17503_3_gram55_run0_eq : (box17503_3_gram54_left.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a842989276a984918497a184a172a1a041)) = box17503_3_gram55_run0 := by decide +kernel

private def box17503_3_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram55_run0.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a8))).map Grid.toRows)
private def box17503_3_gram55_run8 : Option (Grid 11) := box17503_3_gram55_run8Rows.map Grid.ofRows
private theorem box17503_3_gram55_run8_eq : (box17503_3_gram55_run0.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a8)) = box17503_3_gram55_run8 := by decide +kernel

private def box17503_3_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram55_run8.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a1))).map Grid.toRows)
private def box17503_3_gram55_run16 : Option (Grid 11) := box17503_3_gram55_run16Rows.map Grid.ofRows
private theorem box17503_3_gram55_run16_eq : (box17503_3_gram55_run8.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a1)) = box17503_3_gram55_run16 := by decide +kernel

private def box17503_3_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram55_run16.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a2514251823142802130))).map Grid.toRows)
private def box17503_3_gram55_run24 : Option (Grid 11) := box17503_3_gram55_run24Rows.map Grid.ofRows
private theorem box17503_3_gram55_run24_eq : (box17503_3_gram55_run16.bind (run row17503Orientation.signs 8 0x90829052504254a192a1a2514251823142802130)) = box17503_3_gram55_run24 := by decide +kernel

private def box17503_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram55_run24.bind (run row17503Orientation.signs 2 0x90829052))).map Grid.toRows)
private def box17503_3_gram55_run32 : Option (Grid 11) := box17503_3_gram55_run32Rows.map Grid.ofRows
private theorem box17503_3_gram55_run32_eq : (box17503_3_gram55_run24.bind (run row17503Orientation.signs 2 0x90829052)) = box17503_3_gram55_run32 := by decide +kernel

private theorem box17503_3_gram55_run : box17503_3_gram54_left.bind (run row17503Orientation.signs 34 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a842989276a984918497a184a172a1a041) = box17503_3_gram55_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a842989276a984918497a184a172a1a041 box17503_3_gram55_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a8 box17503_3_gram55_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a1 box17503_3_gram55_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90829052504254a192a1a2514251823142802130 box17503_3_gram55_run24_eq (box17503_3_gram55_run32_eq))))

def box17503_3_gram55 : Tree 11 := .close 34 0x90829052504254a192a1a25142518231428021305120321021a992769084429397a154a172a190a121305120321021a951a850a842989276a984918497a184a172a1a041
private theorem box17503_3_gram55_checked : box17503_3_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram55_run (by decide +kernel)

private def box17503_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram54_right.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a980512051a850a89184908484a190a140a1a081))).map Grid.toRows)
private def box17503_3_gram56_run0 : Option (Grid 11) := box17503_3_gram56_run0Rows.map Grid.ofRows
private theorem box17503_3_gram56_run0_eq : (box17503_3_gram54_right.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a980512051a850a89184908484a190a140a1a081)) = box17503_3_gram56_run0 := by decide +kernel

private def box17503_3_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram56_run0.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a9805120))).map Grid.toRows)
private def box17503_3_gram56_run8 : Option (Grid 11) := box17503_3_gram56_run8Rows.map Grid.ofRows
private theorem box17503_3_gram56_run8_eq : (box17503_3_gram56_run0.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a9805120)) = box17503_3_gram56_run8 := by decide +kernel

private def box17503_3_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram56_run8.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120a210321021a94298))).map Grid.toRows)
private def box17503_3_gram56_run16 : Option (Grid 11) := box17503_3_gram56_run16Rows.map Grid.ofRows
private theorem box17503_3_gram56_run16_eq : (box17503_3_gram56_run8.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120a210321021a94298)) = box17503_3_gram56_run16 := by decide +kernel

private def box17503_3_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram56_run16.bind (run row17503Orientation.signs 2 0x943242a1))).map Grid.toRows)
private def box17503_3_gram56_run24 : Option (Grid 11) := box17503_3_gram56_run24Rows.map Grid.ofRows
private theorem box17503_3_gram56_run24_eq : (box17503_3_gram56_run16.bind (run row17503Orientation.signs 2 0x943242a1)) = box17503_3_gram56_run24 := by decide +kernel

private theorem box17503_3_gram56_run : box17503_3_gram54_right.bind (run row17503Orientation.signs 26 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a980512051a850a89184908484a190a140a1a081) = box17503_3_gram56_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a980512051a850a89184908484a190a140a1a081 box17503_3_gram56_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a9805120 box17503_3_gram56_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x943242a1a251425121305120a210321021a94298 box17503_3_gram56_run16_eq (box17503_3_gram56_run24_eq)))

def box17503_3_gram56 : Tree 11 := .close 26 0x943242a1a251425121305120a210321021a942989276938497a154a172a121a0a980512051a850a89184908484a190a140a1a081
private theorem box17503_3_gram56_checked : box17503_3_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram56_run (by decide +kernel)

def box17503_3_gram54 : Tree 11 := .split 18 0x9052a041403150a89276908397a193814381a0414031a984918484a14381a08184318031 1 10 (28707957821539) box17503_3_gram55 box17503_3_gram56
private theorem box17503_3_gram54_checked : box17503_3_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram54_run box17503_3_gram54_left_eq box17503_3_gram54_right_eq box17503_3_gram55_checked box17503_3_gram56_checked

def box17503_3_gram48 : Tree 11 := .split 1 0xa285 1 8 (171043600849265) box17503_3_gram49 box17503_3_gram54
private theorem box17503_3_gram48_checked : box17503_3_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram48_run box17503_3_gram48_left_eq box17503_3_gram48_right_eq box17503_3_gram49_checked box17503_3_gram54_checked

def box17503_3_gram44 : Tree 11 := .split 1 0x72a1 8 10 (-170209619367750) box17503_3_gram45 box17503_3_gram48
private theorem box17503_3_gram44_checked : box17503_3_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram44_run box17503_3_gram44_left_eq box17503_3_gram44_right_eq box17503_3_gram45_checked box17503_3_gram48_checked

def box17503_3_gram38 : Tree 11 := .split 1 0x8431 1 10 (15844170408247) box17503_3_gram39 box17503_3_gram44
private theorem box17503_3_gram38_checked : box17503_3_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram38_run box17503_3_gram38_left_eq box17503_3_gram38_right_eq box17503_3_gram39_checked box17503_3_gram44_checked

def box17503_3_gram26 : Tree 11 := .split 10 0xa28582a5a28582a5a28582a5a28582a5a28584a1 1 8 (146150007504197) box17503_3_gram27 box17503_3_gram38
theorem box17503_3_gram26_checked : box17503_3_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram26_run box17503_3_gram26_left_eq box17503_3_gram26_right_eq box17503_3_gram27_checked box17503_3_gram38_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
