module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram46_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_12_gram74_run0 : Option (Grid 11) := box17503_12_gram74_run0Rows.map Grid.ofRows
private theorem box17503_12_gram74_run0_eq : (box17503_12_gram46_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram74_run0 := by decide +kernel

private theorem box17503_12_gram74_run : box17503_12_gram46_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram74_run0 :=
  box17503_12_gram74_run0_eq

private def box17503_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram74_run0 0 0 1 10 (25825980293135) false).map Grid.toRows)
private def box17503_12_gram74_left : Option (Grid 11) := box17503_12_gram74_leftRows.map Grid.ofRows
private theorem box17503_12_gram74_left_eq : splitChild? row17503Orientation.signs box17503_12_gram74_run0 0 0 1 10 (25825980293135) false = box17503_12_gram74_left := by decide +kernel

private def box17503_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram74_run0 0 0 1 10 (25825980293135) true).map Grid.toRows)
private def box17503_12_gram74_right : Option (Grid 11) := box17503_12_gram74_rightRows.map Grid.ofRows
private theorem box17503_12_gram74_right_eq : splitChild? row17503Orientation.signs box17503_12_gram74_run0 0 0 1 10 (25825980293135) true = box17503_12_gram74_right := by decide +kernel

private theorem box17503_12_gram75_run : box17503_12_gram74_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram74_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram74_left

private def box17503_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram74_left 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram75_left : Option (Grid 11) := box17503_12_gram75_leftRows.map Grid.ofRows
private theorem box17503_12_gram75_left_eq : splitChild? row17503Orientation.signs box17503_12_gram74_left 0 0 8 10 (-174951694146126) false = box17503_12_gram75_left := by decide +kernel

private def box17503_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram74_left 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram75_right : Option (Grid 11) := box17503_12_gram75_rightRows.map Grid.ofRows
private theorem box17503_12_gram75_right_eq : splitChild? row17503Orientation.signs box17503_12_gram74_left 0 0 8 10 (-174951694146126) true = box17503_12_gram75_right := by decide +kernel

private theorem box17503_12_gram76_run : box17503_12_gram75_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram75_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram75_left

private def box17503_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram75_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram76_left : Option (Grid 11) := box17503_12_gram76_leftRows.map Grid.ofRows
private theorem box17503_12_gram76_left_eq : splitChild? row17503Orientation.signs box17503_12_gram75_left 0 0 1 8 (175674654394200) false = box17503_12_gram76_left := by decide +kernel

private def box17503_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram75_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram76_right : Option (Grid 11) := box17503_12_gram76_rightRows.map Grid.ofRows
private theorem box17503_12_gram76_right_eq : splitChild? row17503Orientation.signs box17503_12_gram75_left 0 0 1 8 (175674654394200) true = box17503_12_gram76_right := by decide +kernel

private def box17503_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram76_left.bind (run row17503Orientation.signs 8 0x5183a041403153a84381a341903191a4a98484a14381a0818031))).map Grid.toRows)
private def box17503_12_gram77_run0 : Option (Grid 11) := box17503_12_gram77_run0Rows.map Grid.ofRows
private theorem box17503_12_gram77_run0_eq : (box17503_12_gram76_left.bind (run row17503Orientation.signs 8 0x5183a041403153a84381a341903191a4a98484a14381a0818031)) = box17503_12_gram77_run0 := by decide +kernel

private def box17503_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram77_run0.bind (run row17503Orientation.signs 5 0x5183a041403153a84381))).map Grid.toRows)
private def box17503_12_gram77_run8 : Option (Grid 11) := box17503_12_gram77_run8Rows.map Grid.ofRows
private theorem box17503_12_gram77_run8_eq : (box17503_12_gram77_run0.bind (run row17503Orientation.signs 5 0x5183a041403153a84381)) = box17503_12_gram77_run8 := by decide +kernel

private theorem box17503_12_gram77_run : box17503_12_gram76_left.bind (run row17503Orientation.signs 13 0x5183a041403153a84381a341903191a4a98484a14381a0818031) = box17503_12_gram77_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5183a041403153a84381a341903191a4a98484a14381a0818031 box17503_12_gram77_run0_eq (box17503_12_gram77_run8_eq)

private def box17503_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram77_run8 0 0 1 10 (13398837472052) false).map Grid.toRows)
private def box17503_12_gram77_left : Option (Grid 11) := box17503_12_gram77_leftRows.map Grid.ofRows
private theorem box17503_12_gram77_left_eq : splitChild? row17503Orientation.signs box17503_12_gram77_run8 0 0 1 10 (13398837472052) false = box17503_12_gram77_left := by decide +kernel

private def box17503_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram77_run8 0 0 1 10 (13398837472052) true).map Grid.toRows)
private def box17503_12_gram77_right : Option (Grid 11) := box17503_12_gram77_rightRows.map Grid.ofRows
private theorem box17503_12_gram77_right_eq : splitChild? row17503Orientation.signs box17503_12_gram77_run8 0 0 1 10 (13398837472052) true = box17503_12_gram77_right := by decide +kernel

private def box17503_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram77_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927691a4a98497a184a172a1a941))).map Grid.toRows)
private def box17503_12_gram78_run0 : Option (Grid 11) := box17503_12_gram78_run0Rows.map Grid.ofRows
private theorem box17503_12_gram78_run0_eq : (box17503_12_gram77_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927691a4a98497a184a172a1a941)) = box17503_12_gram78_run0 := by decide +kernel

private def box17503_12_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram78_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8))).map Grid.toRows)
private def box17503_12_gram78_run8 : Option (Grid 11) := box17503_12_gram78_run8Rows.map Grid.ofRows
private theorem box17503_12_gram78_run8_eq : (box17503_12_gram78_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8)) = box17503_12_gram78_run8 := by decide +kernel

private def box17503_12_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram78_run8.bind (run row17503Orientation.signs 1 0xa271))).map Grid.toRows)
private def box17503_12_gram78_run16 : Option (Grid 11) := box17503_12_gram78_run16Rows.map Grid.ofRows
private theorem box17503_12_gram78_run16_eq : (box17503_12_gram78_run8.bind (run row17503Orientation.signs 1 0xa271)) = box17503_12_gram78_run16 := by decide +kernel

private theorem box17503_12_gram78_run : box17503_12_gram77_left.bind (run row17503Orientation.signs 17 0xa2717261a25121305120321061a921a950a8a697927691a4a98497a184a172a1a941) = box17503_12_gram78_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa2717261a25121305120321061a921a950a8a697927691a4a98497a184a172a1a941 box17503_12_gram78_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa2717261a25121305120321061a921a950a8 box17503_12_gram78_run8_eq (box17503_12_gram78_run16_eq))

def box17503_12_gram78 : Tree 11 := .close 17 0xa2717261a25121305120321061a921a950a8a697927691a4a98497a184a172a1a941
private theorem box17503_12_gram78_checked : box17503_12_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram78_run (by decide +kernel)

private def box17503_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram77_right.bind (run row17503Orientation.signs 8 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a950a89276a98497a184a172a190a1a081))).map Grid.toRows)
private def box17503_12_gram79_run0 : Option (Grid 11) := box17503_12_gram79_run0Rows.map Grid.ofRows
private theorem box17503_12_gram79_run0_eq : (box17503_12_gram77_right.bind (run row17503Orientation.signs 8 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a950a89276a98497a184a172a190a1a081)) = box17503_12_gram79_run0 := by decide +kernel

private def box17503_12_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram79_run0.bind (run row17503Orientation.signs 8 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a9))).map Grid.toRows)
private def box17503_12_gram79_run8 : Option (Grid 11) := box17503_12_gram79_run8Rows.map Grid.ofRows
private theorem box17503_12_gram79_run8_eq : (box17503_12_gram79_run0.bind (run row17503Orientation.signs 8 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a9)) = box17503_12_gram79_run8 := by decide +kernel

private def box17503_12_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram79_run8.bind (run row17503Orientation.signs 8 0xa251a280218021305120a210321021a950a8927682a5))).map Grid.toRows)
private def box17503_12_gram79_run16 : Option (Grid 11) := box17503_12_gram79_run16Rows.map Grid.ofRows
private theorem box17503_12_gram79_run16_eq : (box17503_12_gram79_run8.bind (run row17503Orientation.signs 8 0xa251a280218021305120a210321021a950a8927682a5)) = box17503_12_gram79_run16 := by decide +kernel

private def box17503_12_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram79_run16.bind (run row17503Orientation.signs 3 0xa251a2802180))).map Grid.toRows)
private def box17503_12_gram79_run24 : Option (Grid 11) := box17503_12_gram79_run24Rows.map Grid.ofRows
private theorem box17503_12_gram79_run24_eq : (box17503_12_gram79_run16.bind (run row17503Orientation.signs 3 0xa251a2802180)) = box17503_12_gram79_run24 := by decide +kernel

private theorem box17503_12_gram79_run : box17503_12_gram77_right.bind (run row17503Orientation.signs 27 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a950a89276a98497a184a172a190a1a081) = box17503_12_gram79_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a950a89276a98497a184a172a190a1a081 box17503_12_gram79_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a9 box17503_12_gram79_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa251a280218021305120a210321021a950a8927682a5 box17503_12_gram79_run16_eq (box17503_12_gram79_run24_eq)))

def box17503_12_gram79 : Tree 11 := .close 27 0xa251a280218021305120a210321021a950a8927682a5a05297a172a1a290a9802130321021a950a89276a98497a184a172a190a1a081
private theorem box17503_12_gram79_checked : box17503_12_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram79_run (by decide +kernel)

def box17503_12_gram77 : Tree 11 := .split 13 0x5183a041403153a84381a341903191a4a98484a14381a0818031 1 10 (13398837472052) box17503_12_gram78 box17503_12_gram79
private theorem box17503_12_gram77_checked : box17503_12_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram77_run box17503_12_gram77_left_eq box17503_12_gram77_right_eq box17503_12_gram78_checked box17503_12_gram79_checked

private def box17503_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram76_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_12_gram80_run0 : Option (Grid 11) := box17503_12_gram80_run0Rows.map Grid.ofRows
private theorem box17503_12_gram80_run0_eq : (box17503_12_gram76_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_12_gram80_run0 := by decide +kernel

private theorem box17503_12_gram80_run : box17503_12_gram76_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_12_gram80_run0 :=
  box17503_12_gram80_run0_eq

def box17503_12_gram80 : Tree 11 := .close 2 0xa0848431
private theorem box17503_12_gram80_checked : box17503_12_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram80_run (by decide +kernel)

def box17503_12_gram76 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram77 box17503_12_gram80
private theorem box17503_12_gram76_checked : box17503_12_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram76_run box17503_12_gram76_left_eq box17503_12_gram76_right_eq box17503_12_gram77_checked box17503_12_gram80_checked

private def box17503_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram75_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_12_gram81_run0 : Option (Grid 11) := box17503_12_gram81_run0Rows.map Grid.ofRows
private theorem box17503_12_gram81_run0_eq : (box17503_12_gram75_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_12_gram81_run0 := by decide +kernel

private theorem box17503_12_gram81_run : box17503_12_gram75_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_12_gram81_run0 :=
  box17503_12_gram81_run0_eq

private def box17503_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram81_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram81_left : Option (Grid 11) := box17503_12_gram81_leftRows.map Grid.ofRows
private theorem box17503_12_gram81_left_eq : splitChild? row17503Orientation.signs box17503_12_gram81_run0 0 0 1 8 (175674654394200) false = box17503_12_gram81_left := by decide +kernel

private def box17503_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram81_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram81_right : Option (Grid 11) := box17503_12_gram81_rightRows.map Grid.ofRows
private theorem box17503_12_gram81_right_eq : splitChild? row17503Orientation.signs box17503_12_gram81_run0 0 0 1 8 (175674654394200) true = box17503_12_gram81_right := by decide +kernel

private def box17503_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram81_left.bind (run row17503Orientation.signs 5 0x518353a8a34143818031))).map Grid.toRows)
private def box17503_12_gram82_run0 : Option (Grid 11) := box17503_12_gram82_run0Rows.map Grid.ofRows
private theorem box17503_12_gram82_run0_eq : (box17503_12_gram81_left.bind (run row17503Orientation.signs 5 0x518353a8a34143818031)) = box17503_12_gram82_run0 := by decide +kernel

private theorem box17503_12_gram82_run : box17503_12_gram81_left.bind (run row17503Orientation.signs 5 0x518353a8a34143818031) = box17503_12_gram82_run0 :=
  box17503_12_gram82_run0_eq

private def box17503_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram82_run0 0 0 1 10 (13398837472052) false).map Grid.toRows)
private def box17503_12_gram82_left : Option (Grid 11) := box17503_12_gram82_leftRows.map Grid.ofRows
private theorem box17503_12_gram82_left_eq : splitChild? row17503Orientation.signs box17503_12_gram82_run0 0 0 1 10 (13398837472052) false = box17503_12_gram82_left := by decide +kernel

private def box17503_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram82_run0 0 0 1 10 (13398837472052) true).map Grid.toRows)
private def box17503_12_gram82_right : Option (Grid 11) := box17503_12_gram82_rightRows.map Grid.ofRows
private theorem box17503_12_gram82_right_eq : splitChild? row17503Orientation.signs box17503_12_gram82_run0 0 0 1 10 (13398837472052) true = box17503_12_gram82_right := by decide +kernel

private def box17503_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram82_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251a94151a85187a98487a375a184a1a381))).map Grid.toRows)
private def box17503_12_gram83_run0 : Option (Grid 11) := box17503_12_gram83_run0Rows.map Grid.ofRows
private theorem box17503_12_gram83_run0_eq : (box17503_12_gram82_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251a94151a85187a98487a375a184a1a381)) = box17503_12_gram83_run0 := by decide +kernel

private def box17503_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram83_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251))).map Grid.toRows)
private def box17503_12_gram83_run8 : Option (Grid 11) := box17503_12_gram83_run8Rows.map Grid.ofRows
private theorem box17503_12_gram83_run8_eq : (box17503_12_gram83_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251)) = box17503_12_gram83_run8 := by decide +kernel

private def box17503_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram83_run8.bind (run row17503Orientation.signs 7 0x9276976292a172a1a25121303210))).map Grid.toRows)
private def box17503_12_gram83_run16 : Option (Grid 11) := box17503_12_gram83_run16Rows.map Grid.ofRows
private theorem box17503_12_gram83_run16_eq : (box17503_12_gram83_run8.bind (run row17503Orientation.signs 7 0x9276976292a172a1a25121303210)) = box17503_12_gram83_run16 := by decide +kernel

private theorem box17503_12_gram83_run : box17503_12_gram82_left.bind (run row17503Orientation.signs 23 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251a94151a85187a98487a375a184a1a381) = box17503_12_gram83_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251a94151a85187a98487a375a184a1a381 box17503_12_gram83_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251 box17503_12_gram83_run8_eq (box17503_12_gram83_run16_eq))

def box17503_12_gram83 : Tree 11 := .close 23 0x9276976292a172a1a2512130321021a95187927697a187a175a172a1a251a94151a85187a98487a375a184a1a381
private theorem box17503_12_gram83_checked : box17503_12_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram83_run (by decide +kernel)

private def box17503_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram82_right.bind (run row17503Orientation.signs 8 0xa041403197a175a1438151a8a984918487a384a1a381))).map Grid.toRows)
private def box17503_12_gram84_run0 : Option (Grid 11) := box17503_12_gram84_run0Rows.map Grid.ofRows
private theorem box17503_12_gram84_run0_eq : (box17503_12_gram82_right.bind (run row17503Orientation.signs 8 0xa041403197a175a1438151a8a984918487a384a1a381)) = box17503_12_gram84_run0 := by decide +kernel

private def box17503_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram84_run0.bind (run row17503Orientation.signs 3 0xa041403197a1))).map Grid.toRows)
private def box17503_12_gram84_run8 : Option (Grid 11) := box17503_12_gram84_run8Rows.map Grid.ofRows
private theorem box17503_12_gram84_run8_eq : (box17503_12_gram84_run0.bind (run row17503Orientation.signs 3 0xa041403197a1)) = box17503_12_gram84_run8 := by decide +kernel

private theorem box17503_12_gram84_run : box17503_12_gram82_right.bind (run row17503Orientation.signs 11 0xa041403197a175a1438151a8a984918487a384a1a381) = box17503_12_gram84_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa041403197a175a1438151a8a984918487a384a1a381 box17503_12_gram84_run0_eq (box17503_12_gram84_run8_eq)

private def box17503_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram84_run8 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram84_left : Option (Grid 11) := box17503_12_gram84_leftRows.map Grid.ofRows
private theorem box17503_12_gram84_left_eq : splitChild? row17503Orientation.signs box17503_12_gram84_run8 0 0 8 10 (-162524551325044) false = box17503_12_gram84_left := by decide +kernel

private def box17503_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram84_run8 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram84_right : Option (Grid 11) := box17503_12_gram84_rightRows.map Grid.ofRows
private theorem box17503_12_gram84_right_eq : splitChild? row17503Orientation.signs box17503_12_gram84_run8 0 0 8 10 (-162524551325044) true = box17503_12_gram84_right := by decide +kernel

private def box17503_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram84_left.bind (run row17503Orientation.signs 8 0x512021a95187927697a175a172a1a25151a850a85187a98487a184a1a081))).map Grid.toRows)
private def box17503_12_gram85_run0 : Option (Grid 11) := box17503_12_gram85_run0Rows.map Grid.ofRows
private theorem box17503_12_gram85_run0_eq : (box17503_12_gram84_left.bind (run row17503Orientation.signs 8 0x512021a95187927697a175a172a1a25151a850a85187a98487a184a1a081)) = box17503_12_gram85_run0 := by decide +kernel

private def box17503_12_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram85_run0.bind (run row17503Orientation.signs 7 0x512021a95187927697a175a172a1))).map Grid.toRows)
private def box17503_12_gram85_run8 : Option (Grid 11) := box17503_12_gram85_run8Rows.map Grid.ofRows
private theorem box17503_12_gram85_run8_eq : (box17503_12_gram85_run0.bind (run row17503Orientation.signs 7 0x512021a95187927697a175a172a1)) = box17503_12_gram85_run8 := by decide +kernel

private theorem box17503_12_gram85_run : box17503_12_gram84_left.bind (run row17503Orientation.signs 15 0x512021a95187927697a175a172a1a25151a850a85187a98487a184a1a081) = box17503_12_gram85_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a95187927697a175a172a1a25151a850a85187a98487a184a1a081 box17503_12_gram85_run0_eq (box17503_12_gram85_run8_eq)

def box17503_12_gram85 : Tree 11 := .close 15 0x512021a95187927697a175a172a1a25151a850a85187a98487a184a1a081
private theorem box17503_12_gram85_checked : box17503_12_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram85_run (by decide +kernel)

private def box17503_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram84_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a07372a1a25151a85187708387a1a381))).map Grid.toRows)
private def box17503_12_gram86_run0 : Option (Grid 11) := box17503_12_gram86_run0Rows.map Grid.ofRows
private theorem box17503_12_gram86_run0_eq : (box17503_12_gram84_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a07372a1a25151a85187708387a1a381)) = box17503_12_gram86_run0 := by decide +kernel

private def box17503_12_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram86_run0.bind (run row17503Orientation.signs 5 0x8051512021a950a89276))).map Grid.toRows)
private def box17503_12_gram86_run8 : Option (Grid 11) := box17503_12_gram86_run8Rows.map Grid.ofRows
private theorem box17503_12_gram86_run8_eq : (box17503_12_gram86_run0.bind (run row17503Orientation.signs 5 0x8051512021a950a89276)) = box17503_12_gram86_run8 := by decide +kernel

private theorem box17503_12_gram86_run : box17503_12_gram84_right.bind (run row17503Orientation.signs 13 0x8051512021a950a89276a07372a1a25151a85187708387a1a381) = box17503_12_gram86_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8051512021a950a89276a07372a1a25151a85187708387a1a381 box17503_12_gram86_run0_eq (box17503_12_gram86_run8_eq)

def box17503_12_gram86 : Tree 11 := .close 13 0x8051512021a950a89276a07372a1a25151a85187708387a1a381
private theorem box17503_12_gram86_checked : box17503_12_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram86_run (by decide +kernel)

def box17503_12_gram84 : Tree 11 := .split 11 0xa041403197a175a1438151a8a984918487a384a1a381 8 10 (-162524551325044) box17503_12_gram85 box17503_12_gram86
private theorem box17503_12_gram84_checked : box17503_12_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram84_run box17503_12_gram84_left_eq box17503_12_gram84_right_eq box17503_12_gram85_checked box17503_12_gram86_checked

def box17503_12_gram82 : Tree 11 := .split 5 0x518353a8a34143818031 1 10 (13398837472052) box17503_12_gram83 box17503_12_gram84
private theorem box17503_12_gram82_checked : box17503_12_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram82_run box17503_12_gram82_left_eq box17503_12_gram82_right_eq box17503_12_gram83_checked box17503_12_gram84_checked

private def box17503_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram81_right.bind (run row17503Orientation.signs 8 0x40314381904191a4a98484a1a08184318031))).map Grid.toRows)
private def box17503_12_gram87_run0 : Option (Grid 11) := box17503_12_gram87_run0Rows.map Grid.ofRows
private theorem box17503_12_gram87_run0_eq : (box17503_12_gram81_right.bind (run row17503Orientation.signs 8 0x40314381904191a4a98484a1a08184318031)) = box17503_12_gram87_run0 := by decide +kernel

private def box17503_12_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram87_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_12_gram87_run8 : Option (Grid 11) := box17503_12_gram87_run8Rows.map Grid.ofRows
private theorem box17503_12_gram87_run8_eq : (box17503_12_gram87_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_12_gram87_run8 := by decide +kernel

private theorem box17503_12_gram87_run : box17503_12_gram81_right.bind (run row17503Orientation.signs 9 0x40314381904191a4a98484a1a08184318031) = box17503_12_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x40314381904191a4a98484a1a08184318031 box17503_12_gram87_run0_eq (box17503_12_gram87_run8_eq)

private def box17503_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram87_run8 0 0 1 10 (13398837472052) false).map Grid.toRows)
private def box17503_12_gram87_left : Option (Grid 11) := box17503_12_gram87_leftRows.map Grid.ofRows
private theorem box17503_12_gram87_left_eq : splitChild? row17503Orientation.signs box17503_12_gram87_run8 0 0 1 10 (13398837472052) false = box17503_12_gram87_left := by decide +kernel

private def box17503_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram87_run8 0 0 1 10 (13398837472052) true).map Grid.toRows)
private def box17503_12_gram87_right : Option (Grid 11) := box17503_12_gram87_rightRows.map Grid.ofRows
private theorem box17503_12_gram87_right_eq : splitChild? row17503Orientation.signs box17503_12_gram87_run8 0 0 1 10 (13398837472052) true = box17503_12_gram87_right := by decide +kernel

private def box17503_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram87_left.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084814397a184a172a190a140a1a941a041))).map Grid.toRows)
private def box17503_12_gram88_run0 : Option (Grid 11) := box17503_12_gram88_run0Rows.map Grid.ofRows
private theorem box17503_12_gram88_run0_eq : (box17503_12_gram87_left.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084814397a184a172a190a140a1a941a041)) = box17503_12_gram88_run0 := by decide +kernel

private def box17503_12_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram88_run0.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084))).map Grid.toRows)
private def box17503_12_gram88_run8 : Option (Grid 11) := box17503_12_gram88_run8Rows.map Grid.ofRows
private theorem box17503_12_gram88_run8_eq : (box17503_12_gram88_run0.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084)) = box17503_12_gram88_run8 := by decide +kernel

private def box17503_12_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram88_run8.bind (run row17503Orientation.signs 6 0xa092a05292a1a251a2902130))).map Grid.toRows)
private def box17503_12_gram88_run16 : Option (Grid 11) := box17503_12_gram88_run16Rows.map Grid.ofRows
private theorem box17503_12_gram88_run16_eq : (box17503_12_gram88_run8.bind (run row17503Orientation.signs 6 0xa092a05292a1a251a2902130)) = box17503_12_gram88_run16 := by decide +kernel

private theorem box17503_12_gram88_run : box17503_12_gram87_left.bind (run row17503Orientation.signs 22 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084814397a184a172a190a140a1a941a041) = box17503_12_gram88_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084814397a184a172a190a140a1a941a041 box17503_12_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084 box17503_12_gram88_run8_eq (box17503_12_gram88_run16_eq))

def box17503_12_gram88 : Tree 11 := .close 22 0xa092a05292a1a251a29021305120321021a951a850a89276a9849084814397a184a172a190a140a1a941a041
private theorem box17503_12_gram88_checked : box17503_12_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram88_run (by decide +kernel)

private def box17503_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram87_right.bind (run row17503Orientation.signs 8 0x512050a8a041403197a14381a98484a1a081))).map Grid.toRows)
private def box17503_12_gram89_run0 : Option (Grid 11) := box17503_12_gram89_run0Rows.map Grid.ofRows
private theorem box17503_12_gram89_run0_eq : (box17503_12_gram87_right.bind (run row17503Orientation.signs 8 0x512050a8a041403197a14381a98484a1a081)) = box17503_12_gram89_run0 := by decide +kernel

private def box17503_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram89_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_12_gram89_run8 : Option (Grid 11) := box17503_12_gram89_run8Rows.map Grid.ofRows
private theorem box17503_12_gram89_run8_eq : (box17503_12_gram89_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_12_gram89_run8 := by decide +kernel

private theorem box17503_12_gram89_run : box17503_12_gram87_right.bind (run row17503Orientation.signs 9 0x512050a8a041403197a14381a98484a1a081) = box17503_12_gram89_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512050a8a041403197a14381a98484a1a081 box17503_12_gram89_run0_eq (box17503_12_gram89_run8_eq)

private def box17503_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram89_run8 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram89_left : Option (Grid 11) := box17503_12_gram89_leftRows.map Grid.ofRows
private theorem box17503_12_gram89_left_eq : splitChild? row17503Orientation.signs box17503_12_gram89_run8 0 0 8 10 (-162524551325044) false = box17503_12_gram89_left := by decide +kernel

private def box17503_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram89_run8 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram89_right : Option (Grid 11) := box17503_12_gram89_rightRows.map Grid.ofRows
private theorem box17503_12_gram89_right_eq : splitChild? row17503Orientation.signs box17503_12_gram89_run8 0 0 8 10 (-162524551325044) true = box17503_12_gram89_right := by decide +kernel

private def box17503_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram89_left.bind (run row17503Orientation.signs 1 0xa084))).map Grid.toRows)
private def box17503_12_gram90_run0 : Option (Grid 11) := box17503_12_gram90_run0Rows.map Grid.ofRows
private theorem box17503_12_gram90_run0_eq : (box17503_12_gram89_left.bind (run row17503Orientation.signs 1 0xa084)) = box17503_12_gram90_run0 := by decide +kernel

private theorem box17503_12_gram90_run : box17503_12_gram89_left.bind (run row17503Orientation.signs 1 0xa084) = box17503_12_gram90_run0 :=
  box17503_12_gram90_run0_eq

def box17503_12_gram90 : Tree 11 := .close 1 0xa084
private theorem box17503_12_gram90_checked : box17503_12_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram90_run (by decide +kernel)

private def box17503_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram89_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25121a051a850a8a285))).map Grid.toRows)
private def box17503_12_gram91_run0 : Option (Grid 11) := box17503_12_gram91_run0Rows.map Grid.ofRows
private theorem box17503_12_gram91_run0_eq : (box17503_12_gram89_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25121a051a850a8a285)) = box17503_12_gram91_run0 := by decide +kernel

private def box17503_12_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram91_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_12_gram91_run8 : Option (Grid 11) := box17503_12_gram91_run8Rows.map Grid.ofRows
private theorem box17503_12_gram91_run8_eq : (box17503_12_gram91_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_12_gram91_run8 := by decide +kernel

private theorem box17503_12_gram91_run : box17503_12_gram89_right.bind (run row17503Orientation.signs 9 0x512021a9927672a1a25121a051a850a8a285) = box17503_12_gram91_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512021a9927672a1a25121a051a850a8a285 box17503_12_gram91_run0_eq (box17503_12_gram91_run8_eq)

def box17503_12_gram91 : Tree 11 := .close 9 0x512021a9927672a1a25121a051a850a8a285
private theorem box17503_12_gram91_checked : box17503_12_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram91_run (by decide +kernel)

def box17503_12_gram89 : Tree 11 := .split 9 0x512050a8a041403197a14381a98484a1a081 8 10 (-162524551325044) box17503_12_gram90 box17503_12_gram91
private theorem box17503_12_gram89_checked : box17503_12_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram89_run box17503_12_gram89_left_eq box17503_12_gram89_right_eq box17503_12_gram90_checked box17503_12_gram91_checked

def box17503_12_gram87 : Tree 11 := .split 9 0x40314381904191a4a98484a1a08184318031 1 10 (13398837472052) box17503_12_gram88 box17503_12_gram89
private theorem box17503_12_gram87_checked : box17503_12_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram87_run box17503_12_gram87_left_eq box17503_12_gram87_right_eq box17503_12_gram88_checked box17503_12_gram89_checked

def box17503_12_gram81 : Tree 11 := .split 2 0xa28582a5 1 8 (175674654394200) box17503_12_gram82 box17503_12_gram87
private theorem box17503_12_gram81_checked : box17503_12_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram81_run box17503_12_gram81_left_eq box17503_12_gram81_right_eq box17503_12_gram82_checked box17503_12_gram87_checked

def box17503_12_gram75 : Tree 11 := .split 0 0x0 8 10 (-174951694146126) box17503_12_gram76 box17503_12_gram81
private theorem box17503_12_gram75_checked : box17503_12_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram75_run box17503_12_gram75_left_eq box17503_12_gram75_right_eq box17503_12_gram76_checked box17503_12_gram81_checked

private def box17503_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram74_right.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_12_gram92_run0 : Option (Grid 11) := box17503_12_gram92_run0Rows.map Grid.ofRows
private theorem box17503_12_gram92_run0_eq : (box17503_12_gram74_right.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_12_gram92_run0 := by decide +kernel

private theorem box17503_12_gram92_run : box17503_12_gram74_right.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_12_gram92_run0 :=
  box17503_12_gram92_run0_eq

private def box17503_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram92_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram92_left : Option (Grid 11) := box17503_12_gram92_leftRows.map Grid.ofRows
private theorem box17503_12_gram92_left_eq : splitChild? row17503Orientation.signs box17503_12_gram92_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram92_left := by decide +kernel

private def box17503_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram92_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram92_right : Option (Grid 11) := box17503_12_gram92_rightRows.map Grid.ofRows
private theorem box17503_12_gram92_right_eq : splitChild? row17503Orientation.signs box17503_12_gram92_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram92_right := by decide +kernel

private def box17503_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram92_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a98484a1))).map Grid.toRows)
private def box17503_12_gram93_run0 : Option (Grid 11) := box17503_12_gram93_run0Rows.map Grid.ofRows
private theorem box17503_12_gram93_run0_eq : (box17503_12_gram92_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a98484a1)) = box17503_12_gram93_run0 := by decide +kernel

private theorem box17503_12_gram93_run : box17503_12_gram92_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a98484a1) = box17503_12_gram93_run0 :=
  box17503_12_gram93_run0_eq

private def box17503_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram93_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram93_left : Option (Grid 11) := box17503_12_gram93_leftRows.map Grid.ofRows
private theorem box17503_12_gram93_left_eq : splitChild? row17503Orientation.signs box17503_12_gram93_run0 0 0 1 8 (175674654394200) false = box17503_12_gram93_left := by decide +kernel

private def box17503_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram93_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram93_right : Option (Grid 11) := box17503_12_gram93_rightRows.map Grid.ofRows
private theorem box17503_12_gram93_right_eq : splitChild? row17503Orientation.signs box17503_12_gram93_run0 0 0 1 8 (175674654394200) true = box17503_12_gram93_right := by decide +kernel

private def box17503_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram93_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381a0414031a98084a190a14381a0818031))).map Grid.toRows)
private def box17503_12_gram94_run0 : Option (Grid 11) := box17503_12_gram94_run0Rows.map Grid.ofRows
private theorem box17503_12_gram94_run0_eq : (box17503_12_gram93_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381a0414031a98084a190a14381a0818031)) = box17503_12_gram94_run0 := by decide +kernel

private def box17503_12_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram94_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381))).map Grid.toRows)
private def box17503_12_gram94_run8 : Option (Grid 11) := box17503_12_gram94_run8Rows.map Grid.ofRows
private theorem box17503_12_gram94_run8_eq : (box17503_12_gram94_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381)) = box17503_12_gram94_run8 := by decide +kernel

private def box17503_12_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram94_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a9805120))).map Grid.toRows)
private def box17503_12_gram94_run16 : Option (Grid 11) := box17503_12_gram94_run16Rows.map Grid.ofRows
private theorem box17503_12_gram94_run16_eq : (box17503_12_gram94_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a9805120)) = box17503_12_gram94_run16 := by decide +kernel

private def box17503_12_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram94_run16.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9))).map Grid.toRows)
private def box17503_12_gram94_run24 : Option (Grid 11) := box17503_12_gram94_run24Rows.map Grid.ofRows
private theorem box17503_12_gram94_run24_eq : (box17503_12_gram94_run16.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a061a960a990a660a1a67161a9)) = box17503_12_gram94_run24 := by decide +kernel

private def box17503_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram94_run24.bind (run row17503Orientation.signs 4 0xa085506265a160a1))).map Grid.toRows)
private def box17503_12_gram94_run32 : Option (Grid 11) := box17503_12_gram94_run32Rows.map Grid.ofRows
private theorem box17503_12_gram94_run32_eq : (box17503_12_gram94_run24.bind (run row17503Orientation.signs 4 0xa085506265a160a1)) = box17503_12_gram94_run32 := by decide +kernel

private theorem box17503_12_gram94_run : box17503_12_gram93_left.bind (run row17503Orientation.signs 36 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381a0414031a98084a190a14381a0818031) = box17503_12_gram94_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381a0414031a98084a190a14381a0818031 box17503_12_gram94_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381 box17503_12_gram94_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a9805120 box17503_12_gram94_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa085506265a160a1a67161a061a960a990a660a1a67161a9 box17503_12_gram94_run24_eq (box17503_12_gram94_run32_eq))))

def box17503_12_gram94 : Tree 11 := .close 36 0xa085506265a160a1a67161a061a960a990a660a1a67161a9a67161a9a6976194518397a1a980512064a950a890a1a0414031a98090a14381a0414031a98084a190a14381a0818031
private theorem box17503_12_gram94_checked : box17503_12_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram93_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram94_run (by decide +kernel)

private def box17503_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram93_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_12_gram95_run0 : Option (Grid 11) := box17503_12_gram95_run0Rows.map Grid.ofRows
private theorem box17503_12_gram95_run0_eq : (box17503_12_gram93_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_12_gram95_run0 := by decide +kernel

private theorem box17503_12_gram95_run : box17503_12_gram93_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_12_gram95_run0 :=
  box17503_12_gram95_run0_eq

def box17503_12_gram95 : Tree 11 := .close 2 0xa0848431
private theorem box17503_12_gram95_checked : box17503_12_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram95_run (by decide +kernel)

def box17503_12_gram93 : Tree 11 := .split 6 0xa0414031438191a8a98484a1 1 8 (175674654394200) box17503_12_gram94 box17503_12_gram95
private theorem box17503_12_gram93_checked : box17503_12_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram93_run box17503_12_gram93_left_eq box17503_12_gram93_right_eq box17503_12_gram94_checked box17503_12_gram95_checked

private def box17503_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram92_right.bind (run row17503Orientation.signs 3 0xa28582a5a285))).map Grid.toRows)
private def box17503_12_gram96_run0 : Option (Grid 11) := box17503_12_gram96_run0Rows.map Grid.ofRows
private theorem box17503_12_gram96_run0_eq : (box17503_12_gram92_right.bind (run row17503Orientation.signs 3 0xa28582a5a285)) = box17503_12_gram96_run0 := by decide +kernel

private theorem box17503_12_gram96_run : box17503_12_gram92_right.bind (run row17503Orientation.signs 3 0xa28582a5a285) = box17503_12_gram96_run0 :=
  box17503_12_gram96_run0_eq

private def box17503_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram96_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram96_left : Option (Grid 11) := box17503_12_gram96_leftRows.map Grid.ofRows
private theorem box17503_12_gram96_left_eq : splitChild? row17503Orientation.signs box17503_12_gram96_run0 0 0 1 8 (175674654394200) false = box17503_12_gram96_left := by decide +kernel

private def box17503_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram96_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram96_right : Option (Grid 11) := box17503_12_gram96_rightRows.map Grid.ofRows
private theorem box17503_12_gram96_right_eq : splitChild? row17503Orientation.signs box17503_12_gram96_run0 0 0 1 8 (175674654394200) true = box17503_12_gram96_right := by decide +kernel

private def box17503_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram96_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram97_run0 : Option (Grid 11) := box17503_12_gram97_run0Rows.map Grid.ofRows
private theorem box17503_12_gram97_run0_eq : (box17503_12_gram96_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram97_run0 := by decide +kernel

private theorem box17503_12_gram97_run : box17503_12_gram96_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram97_run0 :=
  box17503_12_gram97_run0_eq

private def box17503_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram97_run0 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram97_left : Option (Grid 11) := box17503_12_gram97_leftRows.map Grid.ofRows
private theorem box17503_12_gram97_left_eq : splitChild? row17503Orientation.signs box17503_12_gram97_run0 0 0 1 10 (38253123114217) false = box17503_12_gram97_left := by decide +kernel

private def box17503_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram97_run0 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram97_right : Option (Grid 11) := box17503_12_gram97_rightRows.map Grid.ofRows
private theorem box17503_12_gram97_right_eq : splitChild? row17503Orientation.signs box17503_12_gram97_run0 0 0 1 10 (38253123114217) true = box17503_12_gram97_right := by decide +kernel

private def box17503_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram97_left.bind (run row17503Orientation.signs 6 0x9041a984918484a140a1a041))).map Grid.toRows)
private def box17503_12_gram98_run0 : Option (Grid 11) := box17503_12_gram98_run0Rows.map Grid.ofRows
private theorem box17503_12_gram98_run0_eq : (box17503_12_gram97_left.bind (run row17503Orientation.signs 6 0x9041a984918484a140a1a041)) = box17503_12_gram98_run0 := by decide +kernel

private theorem box17503_12_gram98_run : box17503_12_gram97_left.bind (run row17503Orientation.signs 6 0x9041a984918484a140a1a041) = box17503_12_gram98_run0 :=
  box17503_12_gram98_run0_eq

private def box17503_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram98_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram98_left : Option (Grid 11) := box17503_12_gram98_leftRows.map Grid.ofRows
private theorem box17503_12_gram98_left_eq : splitChild? row17503Orientation.signs box17503_12_gram98_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram98_left := by decide +kernel

private def box17503_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram98_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram98_right : Option (Grid 11) := box17503_12_gram98_rightRows.map Grid.ofRows
private theorem box17503_12_gram98_right_eq : splitChild? row17503Orientation.signs box17503_12_gram98_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram98_right := by decide +kernel

private def box17503_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram98_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a081))).map Grid.toRows)
private def box17503_12_gram99_run0 : Option (Grid 11) := box17503_12_gram99_run0Rows.map Grid.ofRows
private theorem box17503_12_gram99_run0_eq : (box17503_12_gram98_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a081)) = box17503_12_gram99_run0 := by decide +kernel

private def box17503_12_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram99_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a1))).map Grid.toRows)
private def box17503_12_gram99_run8 : Option (Grid 11) := box17503_12_gram99_run8Rows.map Grid.ofRows
private theorem box17503_12_gram99_run8_eq : (box17503_12_gram99_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a1)) = box17503_12_gram99_run8 := by decide +kernel

private def box17503_12_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram99_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276))).map Grid.toRows)
private def box17503_12_gram99_run16 : Option (Grid 11) := box17503_12_gram99_run16Rows.map Grid.ofRows
private theorem box17503_12_gram99_run16_eq : (box17503_12_gram99_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276)) = box17503_12_gram99_run16 := by decide +kernel

private theorem box17503_12_gram99_run : box17503_12_gram98_left.bind (run row17503Orientation.signs 24 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a081) = box17503_12_gram99_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a081 box17503_12_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a1 box17503_12_gram99_run8_eq (box17503_12_gram99_run16_eq))

def box17503_12_gram99 : Tree 11 := .close 24 0xa25121305120a210321021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a190a1a081
private theorem box17503_12_gram99_checked : box17503_12_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram99_run (by decide +kernel)

private def box17503_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram98_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a8518390a153a8a381))).map Grid.toRows)
private def box17503_12_gram100_run0 : Option (Grid 11) := box17503_12_gram100_run0Rows.map Grid.ofRows
private theorem box17503_12_gram100_run0_eq : (box17503_12_gram98_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a8518390a153a8a381)) = box17503_12_gram100_run0 := by decide +kernel

private def box17503_12_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram100_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a1))).map Grid.toRows)
private def box17503_12_gram100_run8 : Option (Grid 11) := box17503_12_gram100_run8Rows.map Grid.ofRows
private theorem box17503_12_gram100_run8_eq : (box17503_12_gram100_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182312130321021a9927697a1)) = box17503_12_gram100_run8 := by decide +kernel

private def box17503_12_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram100_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_12_gram100_run16 : Option (Grid 11) := box17503_12_gram100_run16Rows.map Grid.ofRows
private theorem box17503_12_gram100_run16_eq : (box17503_12_gram100_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_12_gram100_run16 := by decide +kernel

private theorem box17503_12_gram100_run : box17503_12_gram98_right.bind (run row17503Orientation.signs 19 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a8518390a153a8a381) = box17503_12_gram100_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a8518390a153a8a381 box17503_12_gram100_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a1a25182312130321021a9927697a1 box17503_12_gram100_run8_eq (box17503_12_gram100_run16_eq))

def box17503_12_gram100 : Tree 11 := .close 19 0x21a77296a28592a1a25182312130321021a9927697a172a1a251a98051a8518390a153a8a381
private theorem box17503_12_gram100_checked : box17503_12_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram100_run (by decide +kernel)

def box17503_12_gram98 : Tree 11 := .split 6 0x9041a984918484a140a1a041 8 10 (-162524551325044) box17503_12_gram99 box17503_12_gram100
private theorem box17503_12_gram98_checked : box17503_12_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram98_run box17503_12_gram98_left_eq box17503_12_gram98_right_eq box17503_12_gram99_checked box17503_12_gram100_checked

private def box17503_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram97_right.bind (run row17503Orientation.signs 2 0xa981a081))).map Grid.toRows)
private def box17503_12_gram101_run0 : Option (Grid 11) := box17503_12_gram101_run0Rows.map Grid.ofRows
private theorem box17503_12_gram101_run0_eq : (box17503_12_gram97_right.bind (run row17503Orientation.signs 2 0xa981a081)) = box17503_12_gram101_run0 := by decide +kernel

private theorem box17503_12_gram101_run : box17503_12_gram97_right.bind (run row17503Orientation.signs 2 0xa981a081) = box17503_12_gram101_run0 :=
  box17503_12_gram101_run0_eq

private def box17503_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram101_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram101_left : Option (Grid 11) := box17503_12_gram101_leftRows.map Grid.ofRows
private theorem box17503_12_gram101_left_eq : splitChild? row17503Orientation.signs box17503_12_gram101_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram101_left := by decide +kernel

private def box17503_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram101_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram101_right : Option (Grid 11) := box17503_12_gram101_rightRows.map Grid.ofRows
private theorem box17503_12_gram101_right_eq : splitChild? row17503Orientation.signs box17503_12_gram101_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram101_right := by decide +kernel

private def box17503_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram101_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1))).map Grid.toRows)
private def box17503_12_gram102_run0 : Option (Grid 11) := box17503_12_gram102_run0Rows.map Grid.ofRows
private theorem box17503_12_gram102_run0_eq : (box17503_12_gram101_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1)) = box17503_12_gram102_run0 := by decide +kernel

private theorem box17503_12_gram102_run : box17503_12_gram101_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1) = box17503_12_gram102_run0 :=
  box17503_12_gram102_run0_eq

private def box17503_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram102_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram102_left : Option (Grid 11) := box17503_12_gram102_leftRows.map Grid.ofRows
private theorem box17503_12_gram102_left_eq : splitChild? row17503Orientation.signs box17503_12_gram102_run0 0 0 1 8 (163608991697155) false = box17503_12_gram102_left := by decide +kernel

private def box17503_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram102_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram102_right : Option (Grid 11) := box17503_12_gram102_rightRows.map Grid.ofRows
private theorem box17503_12_gram102_right_eq : splitChild? row17503Orientation.signs box17503_12_gram102_run0 0 0 1 8 (163608991697155) true = box17503_12_gram102_right := by decide +kernel

private def box17503_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram102_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_12_gram103_run0 : Option (Grid 11) := box17503_12_gram103_run0Rows.map Grid.ofRows
private theorem box17503_12_gram103_run0_eq : (box17503_12_gram102_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031)) = box17503_12_gram103_run0 := by decide +kernel

private def box17503_12_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram103_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_12_gram103_run8 : Option (Grid 11) := box17503_12_gram103_run8Rows.map Grid.ofRows
private theorem box17503_12_gram103_run8_eq : (box17503_12_gram103_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_12_gram103_run8 := by decide +kernel

private theorem box17503_12_gram103_run : box17503_12_gram102_left.bind (run row17503Orientation.signs 11 0x927697a192a172a1a25121a0a98051a890a1a0818031) = box17503_12_gram103_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a98051a890a1a0818031 box17503_12_gram103_run0_eq (box17503_12_gram103_run8_eq)

def box17503_12_gram103 : Tree 11 := .close 11 0x927697a192a172a1a25121a0a98051a890a1a0818031
private theorem box17503_12_gram103_checked : box17503_12_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram103_run (by decide +kernel)

private def box17503_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram102_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8908490a140a1a08184318031))).map Grid.toRows)
private def box17503_12_gram104_run0 : Option (Grid 11) := box17503_12_gram104_run0Rows.map Grid.ofRows
private theorem box17503_12_gram104_run0_eq : (box17503_12_gram102_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8908490a140a1a08184318031)) = box17503_12_gram104_run0 := by decide +kernel

private def box17503_12_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram104_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_12_gram104_run8 : Option (Grid 11) := box17503_12_gram104_run8Rows.map Grid.ofRows
private theorem box17503_12_gram104_run8_eq : (box17503_12_gram104_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_12_gram104_run8 := by decide +kernel

private theorem box17503_12_gram104_run : box17503_12_gram102_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512051a850a8908490a140a1a08184318031) = box17503_12_gram104_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512051a850a8908490a140a1a08184318031 box17503_12_gram104_run0_eq (box17503_12_gram104_run8_eq)

def box17503_12_gram104 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512051a850a8908490a140a1a08184318031
private theorem box17503_12_gram104_checked : box17503_12_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram104_run (by decide +kernel)

def box17503_12_gram102 : Tree 11 := .split 7 0x512050a8a04140314381918484a1 1 8 (163608991697155) box17503_12_gram103 box17503_12_gram104
private theorem box17503_12_gram102_checked : box17503_12_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram102_run box17503_12_gram102_left_eq box17503_12_gram102_right_eq box17503_12_gram103_checked box17503_12_gram104_checked

private def box17503_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram101_right.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1))).map Grid.toRows)
private def box17503_12_gram105_run0 : Option (Grid 11) := box17503_12_gram105_run0Rows.map Grid.ofRows
private theorem box17503_12_gram105_run0_eq : (box17503_12_gram101_right.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1)) = box17503_12_gram105_run0 := by decide +kernel

private theorem box17503_12_gram105_run : box17503_12_gram101_right.bind (run row17503Orientation.signs 7 0x512050a8a04140314381918484a1) = box17503_12_gram105_run0 :=
  box17503_12_gram105_run0_eq

private def box17503_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram105_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram105_left : Option (Grid 11) := box17503_12_gram105_leftRows.map Grid.ofRows
private theorem box17503_12_gram105_left_eq : splitChild? row17503Orientation.signs box17503_12_gram105_run0 0 0 1 8 (163608991697155) false = box17503_12_gram105_left := by decide +kernel

private def box17503_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram105_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram105_right : Option (Grid 11) := box17503_12_gram105_rightRows.map Grid.ofRows
private theorem box17503_12_gram105_right_eq : splitChild? row17503Orientation.signs box17503_12_gram105_run0 0 0 1 8 (163608991697155) true = box17503_12_gram105_right := by decide +kernel

private def box17503_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram105_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_12_gram106_run0 : Option (Grid 11) := box17503_12_gram106_run0Rows.map Grid.ofRows
private theorem box17503_12_gram106_run0_eq : (box17503_12_gram105_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a890a1a0818031)) = box17503_12_gram106_run0 := by decide +kernel

private def box17503_12_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram106_run0.bind (run row17503Orientation.signs 3 0x21a7729697a1))).map Grid.toRows)
private def box17503_12_gram106_run8 : Option (Grid 11) := box17503_12_gram106_run8Rows.map Grid.ofRows
private theorem box17503_12_gram106_run8_eq : (box17503_12_gram106_run0.bind (run row17503Orientation.signs 3 0x21a7729697a1)) = box17503_12_gram106_run8 := by decide +kernel

private theorem box17503_12_gram106_run : box17503_12_gram105_left.bind (run row17503Orientation.signs 11 0x21a7729697a192a1a25121a0a98051a890a1a0818031) = box17503_12_gram106_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a7729697a192a1a25121a0a98051a890a1a0818031 box17503_12_gram106_run0_eq (box17503_12_gram106_run8_eq)

def box17503_12_gram106 : Tree 11 := .close 11 0x21a7729697a192a1a25121a0a98051a890a1a0818031
private theorem box17503_12_gram106_checked : box17503_12_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram106_run (by decide +kernel)

private def box17503_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram105_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram107_run0 : Option (Grid 11) := box17503_12_gram107_run0Rows.map Grid.ofRows
private theorem box17503_12_gram107_run0_eq : (box17503_12_gram105_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031)) = box17503_12_gram107_run0 := by decide +kernel

private def box17503_12_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram107_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_12_gram107_run8 : Option (Grid 11) := box17503_12_gram107_run8Rows.map Grid.ofRows
private theorem box17503_12_gram107_run8_eq : (box17503_12_gram107_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_12_gram107_run8 := by decide +kernel

private theorem box17503_12_gram107_run : box17503_12_gram105_right.bind (run row17503Orientation.signs 13 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031) = box17503_12_gram107_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031 box17503_12_gram107_run0_eq (box17503_12_gram107_run8_eq)

def box17503_12_gram107 : Tree 11 := .close 13 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031
private theorem box17503_12_gram107_checked : box17503_12_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram107_run (by decide +kernel)

def box17503_12_gram105 : Tree 11 := .split 7 0x512050a8a04140314381918484a1 1 8 (163608991697155) box17503_12_gram106 box17503_12_gram107
private theorem box17503_12_gram105_checked : box17503_12_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram101_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram105_run box17503_12_gram105_left_eq box17503_12_gram105_right_eq box17503_12_gram106_checked box17503_12_gram107_checked

def box17503_12_gram101 : Tree 11 := .split 2 0xa981a081 8 10 (-162524551325044) box17503_12_gram102 box17503_12_gram105
private theorem box17503_12_gram101_checked : box17503_12_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram101_run box17503_12_gram101_left_eq box17503_12_gram101_right_eq box17503_12_gram102_checked box17503_12_gram105_checked

def box17503_12_gram97 : Tree 11 := .split 2 0xa0818031 1 10 (38253123114217) box17503_12_gram98 box17503_12_gram101
private theorem box17503_12_gram97_checked : box17503_12_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram97_run box17503_12_gram97_left_eq box17503_12_gram97_right_eq box17503_12_gram98_checked box17503_12_gram101_checked

private def box17503_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram96_right.bind (run row17503Orientation.signs 8 0xa980a04140314381918484a1a08184318031))).map Grid.toRows)
private def box17503_12_gram108_run0 : Option (Grid 11) := box17503_12_gram108_run0Rows.map Grid.ofRows
private theorem box17503_12_gram108_run0_eq : (box17503_12_gram96_right.bind (run row17503Orientation.signs 8 0xa980a04140314381918484a1a08184318031)) = box17503_12_gram108_run0 := by decide +kernel

private def box17503_12_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram108_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_12_gram108_run8 : Option (Grid 11) := box17503_12_gram108_run8Rows.map Grid.ofRows
private theorem box17503_12_gram108_run8_eq : (box17503_12_gram108_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_12_gram108_run8 := by decide +kernel

private theorem box17503_12_gram108_run : box17503_12_gram96_right.bind (run row17503Orientation.signs 9 0xa980a04140314381918484a1a08184318031) = box17503_12_gram108_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa980a04140314381918484a1a08184318031 box17503_12_gram108_run0_eq (box17503_12_gram108_run8_eq)

private def box17503_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram108_run8 0 0 1 10 (38253123114217) false).map Grid.toRows)
private def box17503_12_gram108_left : Option (Grid 11) := box17503_12_gram108_leftRows.map Grid.ofRows
private theorem box17503_12_gram108_left_eq : splitChild? row17503Orientation.signs box17503_12_gram108_run8 0 0 1 10 (38253123114217) false = box17503_12_gram108_left := by decide +kernel

private def box17503_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram108_run8 0 0 1 10 (38253123114217) true).map Grid.toRows)
private def box17503_12_gram108_right : Option (Grid 11) := box17503_12_gram108_rightRows.map Grid.ofRows
private theorem box17503_12_gram108_right_eq : splitChild? row17503Orientation.signs box17503_12_gram108_run8 0 0 1 10 (38253123114217) true = box17503_12_gram108_right := by decide +kernel

private def box17503_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram108_left.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a051a8a9849184908484a190a140a1a041))).map Grid.toRows)
private def box17503_12_gram109_run0 : Option (Grid 11) := box17503_12_gram109_run0Rows.map Grid.ofRows
private theorem box17503_12_gram109_run0_eq : (box17503_12_gram108_left.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a051a8a9849184908484a190a140a1a041)) = box17503_12_gram109_run0 := by decide +kernel

private def box17503_12_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run0.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a0))).map Grid.toRows)
private def box17503_12_gram109_run8 : Option (Grid 11) := box17503_12_gram109_run8Rows.map Grid.ofRows
private theorem box17503_12_gram109_run8_eq : (box17503_12_gram109_run0.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a0)) = box17503_12_gram109_run8 := by decide +kernel

private def box17503_12_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run8.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031))).map Grid.toRows)
private def box17503_12_gram109_run16 : Option (Grid 11) := box17503_12_gram109_run16Rows.map Grid.ofRows
private theorem box17503_12_gram109_run16_eq : (box17503_12_gram109_run8.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031)) = box17503_12_gram109_run16 := by decide +kernel

private def box17503_12_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run16.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a980))).map Grid.toRows)
private def box17503_12_gram109_run24 : Option (Grid 11) := box17503_12_gram109_run24Rows.map Grid.ofRows
private theorem box17503_12_gram109_run24_eq : (box17503_12_gram109_run16.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a980)) = box17503_12_gram109_run24 := by decide +kernel

private def box17503_12_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run24.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271))).map Grid.toRows)
private def box17503_12_gram109_run32 : Option (Grid 11) := box17503_12_gram109_run32Rows.map Grid.ofRows
private theorem box17503_12_gram109_run32_eq : (box17503_12_gram109_run24.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271)) = box17503_12_gram109_run32 := by decide +kernel

private def box17503_12_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run32.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a271))).map Grid.toRows)
private def box17503_12_gram109_run40 : Option (Grid 11) := box17503_12_gram109_run40Rows.map Grid.ofRows
private theorem box17503_12_gram109_run40_eq : (box17503_12_gram109_run32.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a271)) = box17503_12_gram109_run40 := by decide +kernel

private def box17503_12_gram109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run40.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a08240))).map Grid.toRows)
private def box17503_12_gram109_run48 : Option (Grid 11) := box17503_12_gram109_run48Rows.map Grid.ofRows
private theorem box17503_12_gram109_run48_eq : (box17503_12_gram109_run40.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a08240)) = box17503_12_gram109_run48 := by decide +kernel

private def box17503_12_gram109_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run48.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a9))).map Grid.toRows)
private def box17503_12_gram109_run56 : Option (Grid 11) := box17503_12_gram109_run56Rows.map Grid.ofRows
private theorem box17503_12_gram109_run56_eq : (box17503_12_gram109_run48.bind (run row17503Orientation.signs 8 0x908290729762905292a172a1a251823121a0328082405120321021a9)) = box17503_12_gram109_run56 := by decide +kernel

private def box17503_12_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram109_run56.bind (run row17503Orientation.signs 6 0x908290729762905292a172a1))).map Grid.toRows)
private def box17503_12_gram109_run64 : Option (Grid 11) := box17503_12_gram109_run64Rows.map Grid.ofRows
private theorem box17503_12_gram109_run64_eq : (box17503_12_gram109_run56.bind (run row17503Orientation.signs 6 0x908290729762905292a172a1)) = box17503_12_gram109_run64 := by decide +kernel

private theorem box17503_12_gram109_run : box17503_12_gram108_left.bind (run row17503Orientation.signs 70 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a051a8a9849184908484a190a140a1a041) = box17503_12_gram109_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a051a8a9849184908484a190a140a1a041 box17503_12_gram109_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a0 box17503_12_gram109_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031 box17503_12_gram109_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a980 box17503_12_gram109_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271 box17503_12_gram109_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a271 box17503_12_gram109_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a08240 box17503_12_gram109_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x908290729762905292a172a1a251823121a0328082405120321021a9 box17503_12_gram109_run56_eq (box17503_12_gram109_run64_eq))))))))

def box17503_12_gram109 : Tree 11 := .close 70 0x908290729762905292a172a1a251823121a0328082405120321021a94298927682a5a28572a1a27121a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a271a980729682a592a190a1a27121a0a98050a87296908497a192a1a271a0414031a980729697a192a172a190a1438121a051a8a9849184908484a190a140a1a041
private theorem box17503_12_gram109_checked : box17503_12_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram109_run (by decide +kernel)

private def box17503_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram108_right.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a121a0a98050a8908484a190a140a1a081))).map Grid.toRows)
private def box17503_12_gram110_run0 : Option (Grid 11) := box17503_12_gram110_run0Rows.map Grid.ofRows
private theorem box17503_12_gram110_run0_eq : (box17503_12_gram108_right.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a121a0a98050a8908484a190a140a1a081)) = box17503_12_gram110_run0 := by decide +kernel

private def box17503_12_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram110_run0.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a1))).map Grid.toRows)
private def box17503_12_gram110_run8 : Option (Grid 11) := box17503_12_gram110_run8Rows.map Grid.ofRows
private theorem box17503_12_gram110_run8_eq : (box17503_12_gram110_run0.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a1)) = box17503_12_gram110_run8 := by decide +kernel

private theorem box17503_12_gram110_run : box17503_12_gram108_right.bind (run row17503Orientation.signs 16 0x82a0a28082a5a052a271729697a192a121a0a98050a8908484a190a140a1a081) = box17503_12_gram110_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a28082a5a052a271729697a192a121a0a98050a8908484a190a140a1a081 box17503_12_gram110_run0_eq (box17503_12_gram110_run8_eq)

def box17503_12_gram110 : Tree 11 := .close 16 0x82a0a28082a5a052a271729697a192a121a0a98050a8908484a190a140a1a081
private theorem box17503_12_gram110_checked : box17503_12_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram110_run (by decide +kernel)

def box17503_12_gram108 : Tree 11 := .split 9 0xa980a04140314381918484a1a08184318031 1 10 (38253123114217) box17503_12_gram109 box17503_12_gram110
private theorem box17503_12_gram108_checked : box17503_12_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram108_run box17503_12_gram108_left_eq box17503_12_gram108_right_eq box17503_12_gram109_checked box17503_12_gram110_checked

def box17503_12_gram96 : Tree 11 := .split 3 0xa28582a5a285 1 8 (175674654394200) box17503_12_gram97 box17503_12_gram108
private theorem box17503_12_gram96_checked : box17503_12_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram96_run box17503_12_gram96_left_eq box17503_12_gram96_right_eq box17503_12_gram97_checked box17503_12_gram108_checked

def box17503_12_gram92 : Tree 11 := .split 3 0x904140314381 8 10 (-174951694146126) box17503_12_gram93 box17503_12_gram96
private theorem box17503_12_gram92_checked : box17503_12_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram92_run box17503_12_gram92_left_eq box17503_12_gram92_right_eq box17503_12_gram93_checked box17503_12_gram96_checked

def box17503_12_gram74 : Tree 11 := .split 1 0x8431 1 10 (25825980293135) box17503_12_gram75 box17503_12_gram92
theorem box17503_12_gram74_checked : box17503_12_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram74_run box17503_12_gram74_left_eq box17503_12_gram74_right_eq box17503_12_gram75_checked box17503_12_gram92_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
