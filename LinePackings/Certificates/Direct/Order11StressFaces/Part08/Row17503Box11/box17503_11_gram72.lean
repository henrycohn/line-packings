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
private def box17503_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram44_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram72_run0 : Option (Grid 11) := box17503_11_gram72_run0Rows.map Grid.ofRows
private theorem box17503_11_gram72_run0_eq : (box17503_11_gram44_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram72_run0 := by decide +kernel

private theorem box17503_11_gram72_run : box17503_11_gram44_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram72_run0 :=
  box17503_11_gram72_run0_eq

private def box17503_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram72_run0 0 0 1 10 (24707699522148) false).map Grid.toRows)
private def box17503_11_gram72_left : Option (Grid 11) := box17503_11_gram72_leftRows.map Grid.ofRows
private theorem box17503_11_gram72_left_eq : splitChild? row17503Orientation.signs box17503_11_gram72_run0 0 0 1 10 (24707699522148) false = box17503_11_gram72_left := by decide +kernel

private def box17503_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram72_run0 0 0 1 10 (24707699522148) true).map Grid.toRows)
private def box17503_11_gram72_right : Option (Grid 11) := box17503_11_gram72_rightRows.map Grid.ofRows
private theorem box17503_11_gram72_right_eq : splitChild? row17503Orientation.signs box17503_11_gram72_run0 0 0 1 10 (24707699522148) true = box17503_11_gram72_right := by decide +kernel

private theorem box17503_11_gram73_run : box17503_11_gram72_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram72_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram72_left

private def box17503_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram72_left 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram73_left : Option (Grid 11) := box17503_11_gram73_leftRows.map Grid.ofRows
private theorem box17503_11_gram73_left_eq : splitChild? row17503Orientation.signs box17503_11_gram72_left 0 0 8 10 (-174423483979418) false = box17503_11_gram73_left := by decide +kernel

private def box17503_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram72_left 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram73_right : Option (Grid 11) := box17503_11_gram73_rightRows.map Grid.ofRows
private theorem box17503_11_gram73_right_eq : splitChild? row17503Orientation.signs box17503_11_gram72_left 0 0 8 10 (-174423483979418) true = box17503_11_gram73_right := by decide +kernel

private theorem box17503_11_gram74_run : box17503_11_gram73_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram73_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram73_left

private def box17503_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram73_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram74_left : Option (Grid 11) := box17503_11_gram74_leftRows.map Grid.ofRows
private theorem box17503_11_gram74_left_eq : splitChild? row17503Orientation.signs box17503_11_gram73_left 0 0 1 8 (175158244879040) false = box17503_11_gram74_left := by decide +kernel

private def box17503_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram73_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram74_right : Option (Grid 11) := box17503_11_gram74_rightRows.map Grid.ofRows
private theorem box17503_11_gram74_right_eq : splitChild? row17503Orientation.signs box17503_11_gram73_left 0 0 1 8 (175158244879040) true = box17503_11_gram74_right := by decide +kernel

private def box17503_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram74_left.bind (run row17503Orientation.signs 6 0xa984918484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram75_run0 : Option (Grid 11) := box17503_11_gram75_run0Rows.map Grid.ofRows
private theorem box17503_11_gram75_run0_eq : (box17503_11_gram74_left.bind (run row17503Orientation.signs 6 0xa984918484a1a08140818031)) = box17503_11_gram75_run0 := by decide +kernel

private theorem box17503_11_gram75_run : box17503_11_gram74_left.bind (run row17503Orientation.signs 6 0xa984918484a1a08140818031) = box17503_11_gram75_run0 :=
  box17503_11_gram75_run0_eq

private def box17503_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram75_run0 0 0 1 10 (12231384150709) false).map Grid.toRows)
private def box17503_11_gram75_left : Option (Grid 11) := box17503_11_gram75_leftRows.map Grid.ofRows
private theorem box17503_11_gram75_left_eq : splitChild? row17503Orientation.signs box17503_11_gram75_run0 0 0 1 10 (12231384150709) false = box17503_11_gram75_left := by decide +kernel

private def box17503_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram75_run0 0 0 1 10 (12231384150709) true).map Grid.toRows)
private def box17503_11_gram75_right : Option (Grid 11) := box17503_11_gram75_rightRows.map Grid.ofRows
private theorem box17503_11_gram75_right_eq : splitChild? row17503Orientation.signs box17503_11_gram75_run0 0 0 1 10 (12231384150709) true = box17503_11_gram75_right := by decide +kernel

private def box17503_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram75_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927691a4a984518397a184a172a1a941a041))).map Grid.toRows)
private def box17503_11_gram76_run0 : Option (Grid 11) := box17503_11_gram76_run0Rows.map Grid.ofRows
private theorem box17503_11_gram76_run0_eq : (box17503_11_gram75_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927691a4a984518397a184a172a1a941a041)) = box17503_11_gram76_run0 := by decide +kernel

private def box17503_11_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram76_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a6979276))).map Grid.toRows)
private def box17503_11_gram76_run8 : Option (Grid 11) := box17503_11_gram76_run8Rows.map Grid.ofRows
private theorem box17503_11_gram76_run8_eq : (box17503_11_gram76_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a6979276)) = box17503_11_gram76_run8 := by decide +kernel

private def box17503_11_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram76_run8.bind (run row17503Orientation.signs 3 0xa2717261a251))).map Grid.toRows)
private def box17503_11_gram76_run16 : Option (Grid 11) := box17503_11_gram76_run16Rows.map Grid.ofRows
private theorem box17503_11_gram76_run16_eq : (box17503_11_gram76_run8.bind (run row17503Orientation.signs 3 0xa2717261a251)) = box17503_11_gram76_run16 := by decide +kernel

private theorem box17503_11_gram76_run : box17503_11_gram75_left.bind (run row17503Orientation.signs 19 0xa2717261a25121305120321061a921a950a8a697927691a4a984518397a184a172a1a941a041) = box17503_11_gram76_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa2717261a25121305120321061a921a950a8a697927691a4a984518397a184a172a1a941a041 box17503_11_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa2717261a25121305120321061a921a950a8a6979276 box17503_11_gram76_run8_eq (box17503_11_gram76_run16_eq))

def box17503_11_gram76 : Tree 11 := .close 19 0xa2717261a25121305120321061a921a950a8a697927691a4a984518397a184a172a1a941a041
private theorem box17503_11_gram76_checked : box17503_11_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram76_run (by decide +kernel)

private def box17503_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram75_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a94182312130321021a99276a984918497a184a172a1a941))).map Grid.toRows)
private def box17503_11_gram77_run0 : Option (Grid 11) := box17503_11_gram77_run0Rows.map Grid.ofRows
private theorem box17503_11_gram77_run0_eq : (box17503_11_gram75_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a94182312130321021a99276a984918497a184a172a1a941)) = box17503_11_gram77_run0 := by decide +kernel

private def box17503_11_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram77_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a941823121303210))).map Grid.toRows)
private def box17503_11_gram77_run8 : Option (Grid 11) := box17503_11_gram77_run8Rows.map Grid.ofRows
private theorem box17503_11_gram77_run8_eq : (box17503_11_gram77_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a941823121303210)) = box17503_11_gram77_run8 := by decide +kernel

private def box17503_11_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram77_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_11_gram77_run16 : Option (Grid 11) := box17503_11_gram77_run16Rows.map Grid.ofRows
private theorem box17503_11_gram77_run16_eq : (box17503_11_gram77_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_11_gram77_run16 := by decide +kernel

private theorem box17503_11_gram77_run : box17503_11_gram75_right.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a94182312130321021a99276a984918497a184a172a1a941) = box17503_11_gram77_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a94182312130321021a99276a984918497a184a172a1a941 box17503_11_gram77_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a941823121303210 box17503_11_gram77_run8_eq (box17503_11_gram77_run16_eq))

def box17503_11_gram77 : Tree 11 := .close 17 0x21a77296a28597a192a1a94182312130321021a99276a984918497a184a172a1a941
private theorem box17503_11_gram77_checked : box17503_11_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram77_run (by decide +kernel)

def box17503_11_gram75 : Tree 11 := .split 6 0xa984918484a1a08140818031 1 10 (12231384150709) box17503_11_gram76 box17503_11_gram77
private theorem box17503_11_gram75_checked : box17503_11_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram75_run box17503_11_gram75_left_eq box17503_11_gram75_right_eq box17503_11_gram76_checked box17503_11_gram77_checked

private def box17503_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram74_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_11_gram78_run0 : Option (Grid 11) := box17503_11_gram78_run0Rows.map Grid.ofRows
private theorem box17503_11_gram78_run0_eq : (box17503_11_gram74_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_11_gram78_run0 := by decide +kernel

private theorem box17503_11_gram78_run : box17503_11_gram74_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_11_gram78_run0 :=
  box17503_11_gram78_run0_eq

def box17503_11_gram78 : Tree 11 := .close 2 0xa0848431
private theorem box17503_11_gram78_checked : box17503_11_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram78_run (by decide +kernel)

def box17503_11_gram74 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram75 box17503_11_gram78
private theorem box17503_11_gram74_checked : box17503_11_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram74_run box17503_11_gram74_left_eq box17503_11_gram74_right_eq box17503_11_gram75_checked box17503_11_gram78_checked

private def box17503_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram73_right.bind (run row17503Orientation.signs 3 0xa341438184a1))).map Grid.toRows)
private def box17503_11_gram79_run0 : Option (Grid 11) := box17503_11_gram79_run0Rows.map Grid.ofRows
private theorem box17503_11_gram79_run0_eq : (box17503_11_gram73_right.bind (run row17503Orientation.signs 3 0xa341438184a1)) = box17503_11_gram79_run0 := by decide +kernel

private theorem box17503_11_gram79_run : box17503_11_gram73_right.bind (run row17503Orientation.signs 3 0xa341438184a1) = box17503_11_gram79_run0 :=
  box17503_11_gram79_run0_eq

private def box17503_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram79_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram79_left : Option (Grid 11) := box17503_11_gram79_leftRows.map Grid.ofRows
private theorem box17503_11_gram79_left_eq : splitChild? row17503Orientation.signs box17503_11_gram79_run0 0 0 1 8 (175158244879040) false = box17503_11_gram79_left := by decide +kernel

private def box17503_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram79_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram79_right : Option (Grid 11) := box17503_11_gram79_rightRows.map Grid.ofRows
private theorem box17503_11_gram79_right_eq : splitChild? row17503Orientation.signs box17503_11_gram79_run0 0 0 1 8 (175158244879040) true = box17503_11_gram79_right := by decide +kernel

private def box17503_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram79_left.bind (run row17503Orientation.signs 7 0x87a575a14031518353a887a3a381))).map Grid.toRows)
private def box17503_11_gram80_run0 : Option (Grid 11) := box17503_11_gram80_run0Rows.map Grid.ofRows
private theorem box17503_11_gram80_run0_eq : (box17503_11_gram79_left.bind (run row17503Orientation.signs 7 0x87a575a14031518353a887a3a381)) = box17503_11_gram80_run0 := by decide +kernel

private theorem box17503_11_gram80_run : box17503_11_gram79_left.bind (run row17503Orientation.signs 7 0x87a575a14031518353a887a3a381) = box17503_11_gram80_run0 :=
  box17503_11_gram80_run0_eq

private def box17503_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram80_run0 0 0 1 10 (12231384150709) false).map Grid.toRows)
private def box17503_11_gram80_left : Option (Grid 11) := box17503_11_gram80_leftRows.map Grid.ofRows
private theorem box17503_11_gram80_left_eq : splitChild? row17503Orientation.signs box17503_11_gram80_run0 0 0 1 10 (12231384150709) false = box17503_11_gram80_left := by decide +kernel

private def box17503_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram80_run0 0 0 1 10 (12231384150709) true).map Grid.toRows)
private def box17503_11_gram80_right : Option (Grid 11) := box17503_11_gram80_rightRows.map Grid.ofRows
private theorem box17503_11_gram80_right_eq : splitChild? row17503Orientation.signs box17503_11_gram80_run0 0 0 1 10 (12231384150709) true = box17503_11_gram80_right := by decide +kernel

private def box17503_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram80_left.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a1a2515187a984708387a175a184a1a381a941a041))).map Grid.toRows)
private def box17503_11_gram81_run0 : Option (Grid 11) := box17503_11_gram81_run0Rows.map Grid.ofRows
private theorem box17503_11_gram81_run0_eq : (box17503_11_gram80_left.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a1a2515187a984708387a175a184a1a381a941a041)) = box17503_11_gram81_run0 := by decide +kernel

private def box17503_11_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram81_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a1a2515187))).map Grid.toRows)
private def box17503_11_gram81_run8 : Option (Grid 11) := box17503_11_gram81_run8Rows.map Grid.ofRows
private theorem box17503_11_gram81_run8_eq : (box17503_11_gram81_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a1a2515187)) = box17503_11_gram81_run8 := by decide +kernel

private theorem box17503_11_gram81_run : box17503_11_gram80_left.bind (run row17503Orientation.signs 16 0xa21021a99276a07397a172a1a2515187a984708387a175a184a1a381a941a041) = box17503_11_gram81_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a07397a172a1a2515187a984708387a175a184a1a381a941a041 box17503_11_gram81_run0_eq (box17503_11_gram81_run8_eq)

def box17503_11_gram81 : Tree 11 := .close 16 0xa21021a99276a07397a172a1a2515187a984708387a175a184a1a381a941a041
private theorem box17503_11_gram81_checked : box17503_11_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram81_run (by decide +kernel)

private def box17503_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram80_right.bind (run row17503Orientation.signs 8 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a172a1a2515187a9849184708387a184a1))).map Grid.toRows)
private def box17503_11_gram82_run0 : Option (Grid 11) := box17503_11_gram82_run0Rows.map Grid.ofRows
private theorem box17503_11_gram82_run0_eq : (box17503_11_gram80_right.bind (run row17503Orientation.signs 8 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a172a1a2515187a9849184708387a184a1)) = box17503_11_gram82_run0 := by decide +kernel

private def box17503_11_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram82_run0.bind (run row17503Orientation.signs 8 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a1))).map Grid.toRows)
private def box17503_11_gram82_run8 : Option (Grid 11) := box17503_11_gram82_run8Rows.map Grid.ofRows
private theorem box17503_11_gram82_run8_eq : (box17503_11_gram82_run0.bind (run row17503Orientation.signs 8 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a1)) = box17503_11_gram82_run8 := by decide +kernel

private def box17503_11_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram82_run8.bind (run row17503Orientation.signs 8 0xa21021a77296a285a07392a1a251a041))).map Grid.toRows)
private def box17503_11_gram82_run16 : Option (Grid 11) := box17503_11_gram82_run16Rows.map Grid.ofRows
private theorem box17503_11_gram82_run16_eq : (box17503_11_gram82_run8.bind (run row17503Orientation.signs 8 0xa21021a77296a285a07392a1a251a041)) = box17503_11_gram82_run16 := by decide +kernel

private theorem box17503_11_gram82_run : box17503_11_gram80_right.bind (run row17503Orientation.signs 24 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a172a1a2515187a9849184708387a184a1) = box17503_11_gram82_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a172a1a2515187a9849184708387a184a1 box17503_11_gram82_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a1 box17503_11_gram82_run8_eq (box17503_11_gram82_run16_eq))

def box17503_11_gram82 : Tree 11 := .close 24 0xa21021a77296a285a07392a1a251a04182312130321021a95187927697a175a172a1a2515187a9849184708387a184a1
private theorem box17503_11_gram82_checked : box17503_11_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram82_run (by decide +kernel)

def box17503_11_gram80 : Tree 11 := .split 7 0x87a575a14031518353a887a3a381 1 10 (12231384150709) box17503_11_gram81 box17503_11_gram82
private theorem box17503_11_gram80_checked : box17503_11_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram80_run box17503_11_gram80_left_eq box17503_11_gram80_right_eq box17503_11_gram81_checked box17503_11_gram82_checked

private def box17503_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram79_right.bind (run row17503Orientation.signs 8 0x90414031a98491844381a08184318031))).map Grid.toRows)
private def box17503_11_gram83_run0 : Option (Grid 11) := box17503_11_gram83_run0Rows.map Grid.ofRows
private theorem box17503_11_gram83_run0_eq : (box17503_11_gram79_right.bind (run row17503Orientation.signs 8 0x90414031a98491844381a08184318031)) = box17503_11_gram83_run0 := by decide +kernel

private theorem box17503_11_gram83_run : box17503_11_gram79_right.bind (run row17503Orientation.signs 8 0x90414031a98491844381a08184318031) = box17503_11_gram83_run0 :=
  box17503_11_gram83_run0_eq

private def box17503_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram83_run0 0 0 1 10 (12231384150709) false).map Grid.toRows)
private def box17503_11_gram83_left : Option (Grid 11) := box17503_11_gram83_leftRows.map Grid.ofRows
private theorem box17503_11_gram83_left_eq : splitChild? row17503Orientation.signs box17503_11_gram83_run0 0 0 1 10 (12231384150709) false = box17503_11_gram83_left := by decide +kernel

private def box17503_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram83_run0 0 0 1 10 (12231384150709) true).map Grid.toRows)
private def box17503_11_gram83_right : Option (Grid 11) := box17503_11_gram83_rightRows.map Grid.ofRows
private theorem box17503_11_gram83_right_eq : splitChild? row17503Orientation.signs box17503_11_gram83_run0 0 0 1 10 (12231384150709) true = box17503_11_gram83_right := by decide +kernel

private def box17503_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram83_left.bind (run row17503Orientation.signs 8 0xa092a0529052a251a29021305120321021a995a851a850a89276a984908497a184a172a190a140a1a941a041))).map Grid.toRows)
private def box17503_11_gram84_run0 : Option (Grid 11) := box17503_11_gram84_run0Rows.map Grid.ofRows
private theorem box17503_11_gram84_run0_eq : (box17503_11_gram83_left.bind (run row17503Orientation.signs 8 0xa092a0529052a251a29021305120321021a995a851a850a89276a984908497a184a172a190a140a1a941a041)) = box17503_11_gram84_run0 := by decide +kernel

private def box17503_11_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram84_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a251a29021305120321021a995a851a850a89276a984))).map Grid.toRows)
private def box17503_11_gram84_run8 : Option (Grid 11) := box17503_11_gram84_run8Rows.map Grid.ofRows
private theorem box17503_11_gram84_run8_eq : (box17503_11_gram84_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a251a29021305120321021a995a851a850a89276a984)) = box17503_11_gram84_run8 := by decide +kernel

private def box17503_11_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram84_run8.bind (run row17503Orientation.signs 6 0xa092a0529052a251a2902130))).map Grid.toRows)
private def box17503_11_gram84_run16 : Option (Grid 11) := box17503_11_gram84_run16Rows.map Grid.ofRows
private theorem box17503_11_gram84_run16_eq : (box17503_11_gram84_run8.bind (run row17503Orientation.signs 6 0xa092a0529052a251a2902130)) = box17503_11_gram84_run16 := by decide +kernel

private theorem box17503_11_gram84_run : box17503_11_gram83_left.bind (run row17503Orientation.signs 22 0xa092a0529052a251a29021305120321021a995a851a850a89276a984908497a184a172a190a140a1a941a041) = box17503_11_gram84_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa092a0529052a251a29021305120321021a995a851a850a89276a984908497a184a172a190a140a1a941a041 box17503_11_gram84_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa092a0529052a251a29021305120321021a995a851a850a89276a984 box17503_11_gram84_run8_eq (box17503_11_gram84_run16_eq))

def box17503_11_gram84 : Tree 11 := .close 22 0xa092a0529052a251a29021305120321021a995a851a850a89276a984908497a184a172a190a140a1a941a041
private theorem box17503_11_gram84_checked : box17503_11_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram84_run (by decide +kernel)

private def box17503_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram83_right.bind (run row17503Orientation.signs 8 0x512050a8a04197a1a98484a172a1a081))).map Grid.toRows)
private def box17503_11_gram85_run0 : Option (Grid 11) := box17503_11_gram85_run0Rows.map Grid.ofRows
private theorem box17503_11_gram85_run0_eq : (box17503_11_gram83_right.bind (run row17503Orientation.signs 8 0x512050a8a04197a1a98484a172a1a081)) = box17503_11_gram85_run0 := by decide +kernel

private theorem box17503_11_gram85_run : box17503_11_gram83_right.bind (run row17503Orientation.signs 8 0x512050a8a04197a1a98484a172a1a081) = box17503_11_gram85_run0 :=
  box17503_11_gram85_run0_eq

private def box17503_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram85_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram85_left : Option (Grid 11) := box17503_11_gram85_leftRows.map Grid.ofRows
private theorem box17503_11_gram85_left_eq : splitChild? row17503Orientation.signs box17503_11_gram85_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram85_left := by decide +kernel

private def box17503_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram85_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram85_right : Option (Grid 11) := box17503_11_gram85_rightRows.map Grid.ofRows
private theorem box17503_11_gram85_right_eq : splitChild? row17503Orientation.signs box17503_11_gram85_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram85_right := by decide +kernel

private def box17503_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram85_left.bind (run row17503Orientation.signs 8 0x512021a951a850a8927681a4a984a08484a140a1a081))).map Grid.toRows)
private def box17503_11_gram86_run0 : Option (Grid 11) := box17503_11_gram86_run0Rows.map Grid.ofRows
private theorem box17503_11_gram86_run0_eq : (box17503_11_gram85_left.bind (run row17503Orientation.signs 8 0x512021a951a850a8927681a4a984a08484a140a1a081)) = box17503_11_gram86_run0 := by decide +kernel

private def box17503_11_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram86_run0.bind (run row17503Orientation.signs 3 0x512021a951a8))).map Grid.toRows)
private def box17503_11_gram86_run8 : Option (Grid 11) := box17503_11_gram86_run8Rows.map Grid.ofRows
private theorem box17503_11_gram86_run8_eq : (box17503_11_gram86_run0.bind (run row17503Orientation.signs 3 0x512021a951a8)) = box17503_11_gram86_run8 := by decide +kernel

private theorem box17503_11_gram86_run : box17503_11_gram85_left.bind (run row17503Orientation.signs 11 0x512021a951a850a8927681a4a984a08484a140a1a081) = box17503_11_gram86_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x512021a951a850a8927681a4a984a08484a140a1a081 box17503_11_gram86_run0_eq (box17503_11_gram86_run8_eq)

def box17503_11_gram86 : Tree 11 := .close 11 0x512021a951a850a8927681a4a984a08484a140a1a081
private theorem box17503_11_gram86_checked : box17503_11_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram86_run (by decide +kernel)

private def box17503_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram85_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25121a051a850a8a285))).map Grid.toRows)
private def box17503_11_gram87_run0 : Option (Grid 11) := box17503_11_gram87_run0Rows.map Grid.ofRows
private theorem box17503_11_gram87_run0_eq : (box17503_11_gram85_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25121a051a850a8a285)) = box17503_11_gram87_run0 := by decide +kernel

private def box17503_11_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram87_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_11_gram87_run8 : Option (Grid 11) := box17503_11_gram87_run8Rows.map Grid.ofRows
private theorem box17503_11_gram87_run8_eq : (box17503_11_gram87_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_11_gram87_run8 := by decide +kernel

private theorem box17503_11_gram87_run : box17503_11_gram85_right.bind (run row17503Orientation.signs 9 0x512021a9927672a1a25121a051a850a8a285) = box17503_11_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512021a9927672a1a25121a051a850a8a285 box17503_11_gram87_run0_eq (box17503_11_gram87_run8_eq)

def box17503_11_gram87 : Tree 11 := .close 9 0x512021a9927672a1a25121a051a850a8a285
private theorem box17503_11_gram87_checked : box17503_11_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram85_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram87_run (by decide +kernel)

def box17503_11_gram85 : Tree 11 := .split 8 0x512050a8a04197a1a98484a172a1a081 8 10 (-161947168607979) box17503_11_gram86 box17503_11_gram87
private theorem box17503_11_gram85_checked : box17503_11_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram85_run box17503_11_gram85_left_eq box17503_11_gram85_right_eq box17503_11_gram86_checked box17503_11_gram87_checked

def box17503_11_gram83 : Tree 11 := .split 8 0x90414031a98491844381a08184318031 1 10 (12231384150709) box17503_11_gram84 box17503_11_gram85
private theorem box17503_11_gram83_checked : box17503_11_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram83_run box17503_11_gram83_left_eq box17503_11_gram83_right_eq box17503_11_gram84_checked box17503_11_gram85_checked

def box17503_11_gram79 : Tree 11 := .split 3 0xa341438184a1 1 8 (175158244879040) box17503_11_gram80 box17503_11_gram83
private theorem box17503_11_gram79_checked : box17503_11_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram79_run box17503_11_gram79_left_eq box17503_11_gram79_right_eq box17503_11_gram80_checked box17503_11_gram83_checked

def box17503_11_gram73 : Tree 11 := .split 0 0x0 8 10 (-174423483979418) box17503_11_gram74 box17503_11_gram79
private theorem box17503_11_gram73_checked : box17503_11_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram73_run box17503_11_gram73_left_eq box17503_11_gram73_right_eq box17503_11_gram74_checked box17503_11_gram79_checked

private def box17503_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram72_right.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_11_gram88_run0 : Option (Grid 11) := box17503_11_gram88_run0Rows.map Grid.ofRows
private theorem box17503_11_gram88_run0_eq : (box17503_11_gram72_right.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_11_gram88_run0 := by decide +kernel

private theorem box17503_11_gram88_run : box17503_11_gram72_right.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_11_gram88_run0 :=
  box17503_11_gram88_run0_eq

private def box17503_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram88_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram88_left : Option (Grid 11) := box17503_11_gram88_leftRows.map Grid.ofRows
private theorem box17503_11_gram88_left_eq : splitChild? row17503Orientation.signs box17503_11_gram88_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram88_left := by decide +kernel

private def box17503_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram88_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram88_right : Option (Grid 11) := box17503_11_gram88_rightRows.map Grid.ofRows
private theorem box17503_11_gram88_right_eq : splitChild? row17503Orientation.signs box17503_11_gram88_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram88_right := by decide +kernel

private def box17503_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram88_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram89_run0 : Option (Grid 11) := box17503_11_gram89_run0Rows.map Grid.ofRows
private theorem box17503_11_gram89_run0_eq : (box17503_11_gram88_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram89_run0 := by decide +kernel

private theorem box17503_11_gram89_run : box17503_11_gram88_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram89_run0 :=
  box17503_11_gram89_run0_eq

private def box17503_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram89_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram89_left : Option (Grid 11) := box17503_11_gram89_leftRows.map Grid.ofRows
private theorem box17503_11_gram89_left_eq : splitChild? row17503Orientation.signs box17503_11_gram89_run0 0 0 1 8 (175158244879040) false = box17503_11_gram89_left := by decide +kernel

private def box17503_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram89_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram89_right : Option (Grid 11) := box17503_11_gram89_rightRows.map Grid.ofRows
private theorem box17503_11_gram89_right_eq : splitChild? row17503Orientation.signs box17503_11_gram89_run0 0 0 1 8 (175158244879040) true = box17503_11_gram89_right := by decide +kernel

private def box17503_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram89_left.bind (run row17503Orientation.signs 8 0x619464a9a980518390a1a98053a890a1a341a04140314381a98484a1a0818031))).map Grid.toRows)
private def box17503_11_gram90_run0 : Option (Grid 11) := box17503_11_gram90_run0Rows.map Grid.ofRows
private theorem box17503_11_gram90_run0_eq : (box17503_11_gram89_left.bind (run row17503Orientation.signs 8 0x619464a9a980518390a1a98053a890a1a341a04140314381a98484a1a0818031)) = box17503_11_gram90_run0 := by decide +kernel

private def box17503_11_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram90_run0.bind (run row17503Orientation.signs 8 0x619464a9a980518390a1a98053a890a1))).map Grid.toRows)
private def box17503_11_gram90_run8 : Option (Grid 11) := box17503_11_gram90_run8Rows.map Grid.ofRows
private theorem box17503_11_gram90_run8_eq : (box17503_11_gram90_run0.bind (run row17503Orientation.signs 8 0x619464a9a980518390a1a98053a890a1)) = box17503_11_gram90_run8 := by decide +kernel

private theorem box17503_11_gram90_run : box17503_11_gram89_left.bind (run row17503Orientation.signs 16 0x619464a9a980518390a1a98053a890a1a341a04140314381a98484a1a0818031) = box17503_11_gram90_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x619464a9a980518390a1a98053a890a1a341a04140314381a98484a1a0818031 box17503_11_gram90_run0_eq (box17503_11_gram90_run8_eq)

private def box17503_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram90_run8 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram90_left : Option (Grid 11) := box17503_11_gram90_leftRows.map Grid.ofRows
private theorem box17503_11_gram90_left_eq : splitChild? row17503Orientation.signs box17503_11_gram90_run8 0 0 1 10 (37184014893587) false = box17503_11_gram90_left := by decide +kernel

private def box17503_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram90_run8 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram90_right : Option (Grid 11) := box17503_11_gram90_rightRows.map Grid.ofRows
private theorem box17503_11_gram90_right_eq : splitChild? row17503Orientation.signs box17503_11_gram90_run8 0 0 1 10 (37184014893587) true = box17503_11_gram90_right := by decide +kernel

private def box17503_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram90_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a950a8a6979276918497a184a172a1a041))).map Grid.toRows)
private def box17503_11_gram91_run0 : Option (Grid 11) := box17503_11_gram91_run0Rows.map Grid.ofRows
private theorem box17503_11_gram91_run0_eq : (box17503_11_gram90_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a950a8a6979276918497a184a172a1a041)) = box17503_11_gram91_run0 := by decide +kernel

private def box17503_11_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram91_run0.bind (run row17503Orientation.signs 7 0x605265a160a1a671512061a921a9))).map Grid.toRows)
private def box17503_11_gram91_run8 : Option (Grid 11) := box17503_11_gram91_run8Rows.map Grid.ofRows
private theorem box17503_11_gram91_run8_eq : (box17503_11_gram91_run0.bind (run row17503Orientation.signs 7 0x605265a160a1a671512061a921a9)) = box17503_11_gram91_run8 := by decide +kernel

private theorem box17503_11_gram91_run : box17503_11_gram90_left.bind (run row17503Orientation.signs 15 0x605265a160a1a671512061a921a950a8a6979276918497a184a172a1a041) = box17503_11_gram91_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x605265a160a1a671512061a921a950a8a6979276918497a184a172a1a041 box17503_11_gram91_run0_eq (box17503_11_gram91_run8_eq)

def box17503_11_gram91 : Tree 11 := .close 15 0x605265a160a1a671512061a921a950a8a6979276918497a184a172a1a041
private theorem box17503_11_gram91_checked : box17503_11_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram91_run (by decide +kernel)

private def box17503_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram90_right.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a9927672a1a67121a061a991a850a8a69797a1a081))).map Grid.toRows)
private def box17503_11_gram92_run0 : Option (Grid 11) := box17503_11_gram92_run0Rows.map Grid.ofRows
private theorem box17503_11_gram92_run0_eq : (box17503_11_gram90_right.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a9927672a1a67121a061a991a850a8a69797a1a081)) = box17503_11_gram92_run0 := by decide +kernel

private def box17503_11_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram92_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a9927672a1))).map Grid.toRows)
private def box17503_11_gram92_run8 : Option (Grid 11) := box17503_11_gram92_run8Rows.map Grid.ofRows
private theorem box17503_11_gram92_run8_eq : (box17503_11_gram92_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a921a9927672a1)) = box17503_11_gram92_run8 := by decide +kernel

private def box17503_11_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram92_run8.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_11_gram92_run16 : Option (Grid 11) := box17503_11_gram92_run16Rows.map Grid.ofRows
private theorem box17503_11_gram92_run16_eq : (box17503_11_gram92_run8.bind (run row17503Orientation.signs 1 0x6052)) = box17503_11_gram92_run16 := by decide +kernel

private theorem box17503_11_gram92_run : box17503_11_gram90_right.bind (run row17503Orientation.signs 17 0x605265a160a1a671512061a921a9927672a1a67121a061a991a850a8a69797a1a081) = box17503_11_gram92_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x605265a160a1a671512061a921a9927672a1a67121a061a991a850a8a69797a1a081 box17503_11_gram92_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x605265a160a1a671512061a921a9927672a1 box17503_11_gram92_run8_eq (box17503_11_gram92_run16_eq))

def box17503_11_gram92 : Tree 11 := .close 17 0x605265a160a1a671512061a921a9927672a1a67121a061a991a850a8a69797a1a081
private theorem box17503_11_gram92_checked : box17503_11_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram92_run (by decide +kernel)

def box17503_11_gram90 : Tree 11 := .split 16 0x619464a9a980518390a1a98053a890a1a341a04140314381a98484a1a0818031 1 10 (37184014893587) box17503_11_gram91 box17503_11_gram92
private theorem box17503_11_gram90_checked : box17503_11_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram90_run box17503_11_gram90_left_eq box17503_11_gram90_right_eq box17503_11_gram91_checked box17503_11_gram92_checked

private def box17503_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram89_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_11_gram93_run0 : Option (Grid 11) := box17503_11_gram93_run0Rows.map Grid.ofRows
private theorem box17503_11_gram93_run0_eq : (box17503_11_gram89_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_11_gram93_run0 := by decide +kernel

private theorem box17503_11_gram93_run : box17503_11_gram89_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_11_gram93_run0 :=
  box17503_11_gram93_run0_eq

def box17503_11_gram93 : Tree 11 := .close 2 0xa0848431
private theorem box17503_11_gram93_checked : box17503_11_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram93_run (by decide +kernel)

def box17503_11_gram89 : Tree 11 := .split 1 0x91a8 1 8 (175158244879040) box17503_11_gram90 box17503_11_gram93
private theorem box17503_11_gram89_checked : box17503_11_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram89_run box17503_11_gram89_left_eq box17503_11_gram89_right_eq box17503_11_gram90_checked box17503_11_gram93_checked

private def box17503_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram88_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram94_run0 : Option (Grid 11) := box17503_11_gram94_run0Rows.map Grid.ofRows
private theorem box17503_11_gram94_run0_eq : (box17503_11_gram88_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram94_run0 := by decide +kernel

private theorem box17503_11_gram94_run : box17503_11_gram88_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_11_gram94_run0 :=
  box17503_11_gram94_run0_eq

private def box17503_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram94_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram94_left : Option (Grid 11) := box17503_11_gram94_leftRows.map Grid.ofRows
private theorem box17503_11_gram94_left_eq : splitChild? row17503Orientation.signs box17503_11_gram94_run0 0 0 1 8 (175158244879040) false = box17503_11_gram94_left := by decide +kernel

private def box17503_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram94_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram94_right : Option (Grid 11) := box17503_11_gram94_rightRows.map Grid.ofRows
private theorem box17503_11_gram94_right_eq : splitChild? row17503Orientation.signs box17503_11_gram94_run0 0 0 1 8 (175158244879040) true = box17503_11_gram94_right := by decide +kernel

private def box17503_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram94_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram95_run0 : Option (Grid 11) := box17503_11_gram95_run0Rows.map Grid.ofRows
private theorem box17503_11_gram95_run0_eq : (box17503_11_gram94_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram95_run0 := by decide +kernel

private theorem box17503_11_gram95_run : box17503_11_gram94_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram95_run0 :=
  box17503_11_gram95_run0_eq

private def box17503_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram95_run0 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram95_left : Option (Grid 11) := box17503_11_gram95_leftRows.map Grid.ofRows
private theorem box17503_11_gram95_left_eq : splitChild? row17503Orientation.signs box17503_11_gram95_run0 0 0 1 10 (37184014893587) false = box17503_11_gram95_left := by decide +kernel

private def box17503_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram95_run0 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram95_right : Option (Grid 11) := box17503_11_gram95_rightRows.map Grid.ofRows
private theorem box17503_11_gram95_right_eq : splitChild? row17503Orientation.signs box17503_11_gram95_run0 0 0 1 10 (37184014893587) true = box17503_11_gram95_right := by decide +kernel

private def box17503_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram95_left.bind (run row17503Orientation.signs 6 0x90419031918484a140a1a041))).map Grid.toRows)
private def box17503_11_gram96_run0 : Option (Grid 11) := box17503_11_gram96_run0Rows.map Grid.ofRows
private theorem box17503_11_gram96_run0_eq : (box17503_11_gram95_left.bind (run row17503Orientation.signs 6 0x90419031918484a140a1a041)) = box17503_11_gram96_run0 := by decide +kernel

private theorem box17503_11_gram96_run : box17503_11_gram95_left.bind (run row17503Orientation.signs 6 0x90419031918484a140a1a041) = box17503_11_gram96_run0 :=
  box17503_11_gram96_run0_eq

private def box17503_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram96_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram96_left : Option (Grid 11) := box17503_11_gram96_leftRows.map Grid.ofRows
private theorem box17503_11_gram96_left_eq : splitChild? row17503Orientation.signs box17503_11_gram96_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram96_left := by decide +kernel

private def box17503_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram96_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram96_right : Option (Grid 11) := box17503_11_gram96_rightRows.map Grid.ofRows
private theorem box17503_11_gram96_right_eq : splitChild? row17503Orientation.signs box17503_11_gram96_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram96_right := by decide +kernel

private def box17503_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram96_left.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a251a0414031a98051a890a14381512050a8a081a980))).map Grid.toRows)
private def box17503_11_gram97_run0 : Option (Grid 11) := box17503_11_gram97_run0Rows.map Grid.ofRows
private theorem box17503_11_gram97_run0_eq : (box17503_11_gram96_left.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a251a0414031a98051a890a14381512050a8a081a980)) = box17503_11_gram97_run0 := by decide +kernel

private def box17503_11_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram97_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a251a0414031))).map Grid.toRows)
private def box17503_11_gram97_run8 : Option (Grid 11) := box17503_11_gram97_run8Rows.map Grid.ofRows
private theorem box17503_11_gram97_run8_eq : (box17503_11_gram97_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a251a0414031)) = box17503_11_gram97_run8 := by decide +kernel

private def box17503_11_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram97_run8.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_11_gram97_run16 : Option (Grid 11) := box17503_11_gram97_run16Rows.map Grid.ofRows
private theorem box17503_11_gram97_run16_eq : (box17503_11_gram97_run8.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_11_gram97_run16 := by decide +kernel

private theorem box17503_11_gram97_run : box17503_11_gram96_left.bind (run row17503Orientation.signs 18 0x8051512021a950a8927697a172a1a251a0414031a98051a890a14381512050a8a081a980) = box17503_11_gram97_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8051512021a950a8927697a172a1a251a0414031a98051a890a14381512050a8a081a980 box17503_11_gram97_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a950a8927697a172a1a251a0414031 box17503_11_gram97_run8_eq (box17503_11_gram97_run16_eq))

def box17503_11_gram97 : Tree 11 := .close 18 0x8051512021a950a8927697a172a1a251a0414031a98051a890a14381512050a8a081a980
private theorem box17503_11_gram97_checked : box17503_11_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram97_run (by decide +kernel)

private def box17503_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram96_right.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381a980512053a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_11_gram98_run0 : Option (Grid 11) := box17503_11_gram98_run0Rows.map Grid.ofRows
private theorem box17503_11_gram98_run0_eq : (box17503_11_gram96_right.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381a980512053a851a850a887a3a381a081)) = box17503_11_gram98_run0 := by decide +kernel

private def box17503_11_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram98_run0.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381))).map Grid.toRows)
private def box17503_11_gram98_run8 : Option (Grid 11) := box17503_11_gram98_run8Rows.map Grid.ofRows
private theorem box17503_11_gram98_run8_eq : (box17503_11_gram98_run0.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381)) = box17503_11_gram98_run8 := by decide +kernel

private def box17503_11_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram98_run8.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251))).map Grid.toRows)
private def box17503_11_gram98_run16 : Option (Grid 11) := box17503_11_gram98_run16Rows.map Grid.ofRows
private theorem box17503_11_gram98_run16_eq : (box17503_11_gram98_run8.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251)) = box17503_11_gram98_run16 := by decide +kernel

private def box17503_11_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram98_run16.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a05182315021213051203210))).map Grid.toRows)
private def box17503_11_gram98_run24 : Option (Grid 11) := box17503_11_gram98_run24Rows.map Grid.ofRows
private theorem box17503_11_gram98_run24_eq : (box17503_11_gram98_run16.bind (run row17503Orientation.signs 8 0x1053539250929582905292a190a1a251a05182315021213051203210)) = box17503_11_gram98_run24 := by decide +kernel

private def box17503_11_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram98_run24.bind (run row17503Orientation.signs 6 0x1053539250929582905292a1))).map Grid.toRows)
private def box17503_11_gram98_run32 : Option (Grid 11) := box17503_11_gram98_run32Rows.map Grid.ofRows
private theorem box17503_11_gram98_run32_eq : (box17503_11_gram98_run24.bind (run row17503Orientation.signs 6 0x1053539250929582905292a1)) = box17503_11_gram98_run32 := by decide +kernel

private theorem box17503_11_gram98_run : box17503_11_gram96_right.bind (run row17503Orientation.signs 38 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381a980512053a851a850a887a3a381a081) = box17503_11_gram98_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381a980512053a851a850a887a3a381a081 box17503_11_gram98_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381 box17503_11_gram98_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251 box17503_11_gram98_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x1053539250929582905292a190a1a251a05182315021213051203210 box17503_11_gram98_run24_eq (box17503_11_gram98_run32_eq))))

def box17503_11_gram98 : Tree 11 := .close 38 0x1053539250929582905292a190a1a251a0518231502121305120321021a95187927682a597a175a172a1a251a98051a8518787a587a175a190a19381a980512053a851a850a887a3a381a081
private theorem box17503_11_gram98_checked : box17503_11_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram98_run (by decide +kernel)

def box17503_11_gram96 : Tree 11 := .split 6 0x90419031918484a140a1a041 8 10 (-161947168607979) box17503_11_gram97 box17503_11_gram98
private theorem box17503_11_gram96_checked : box17503_11_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram96_run box17503_11_gram96_left_eq box17503_11_gram96_right_eq box17503_11_gram97_checked box17503_11_gram98_checked

private def box17503_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram95_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a981a081))).map Grid.toRows)
private def box17503_11_gram99_run0 : Option (Grid 11) := box17503_11_gram99_run0Rows.map Grid.ofRows
private theorem box17503_11_gram99_run0_eq : (box17503_11_gram95_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a981a081)) = box17503_11_gram99_run0 := by decide +kernel

private def box17503_11_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram99_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram99_run8 : Option (Grid 11) := box17503_11_gram99_run8Rows.map Grid.ofRows
private theorem box17503_11_gram99_run8_eq : (box17503_11_gram99_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram99_run8 := by decide +kernel

private theorem box17503_11_gram99_run : box17503_11_gram95_right.bind (run row17503Orientation.signs 9 0xa041403143819041918484a140a1a981a081) = box17503_11_gram99_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403143819041918484a140a1a981a081 box17503_11_gram99_run0_eq (box17503_11_gram99_run8_eq)

private def box17503_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram99_run8 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram99_left : Option (Grid 11) := box17503_11_gram99_leftRows.map Grid.ofRows
private theorem box17503_11_gram99_left_eq : splitChild? row17503Orientation.signs box17503_11_gram99_run8 0 0 8 10 (-161947168607979) false = box17503_11_gram99_left := by decide +kernel

private def box17503_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram99_run8 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram99_right : Option (Grid 11) := box17503_11_gram99_rightRows.map Grid.ofRows
private theorem box17503_11_gram99_right_eq : splitChild? row17503Orientation.signs box17503_11_gram99_run8 0 0 8 10 (-161947168607979) true = box17503_11_gram99_right := by decide +kernel

private def box17503_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram99_left.bind (run row17503Orientation.signs 3 0x512050a8a081))).map Grid.toRows)
private def box17503_11_gram100_run0 : Option (Grid 11) := box17503_11_gram100_run0Rows.map Grid.ofRows
private theorem box17503_11_gram100_run0_eq : (box17503_11_gram99_left.bind (run row17503Orientation.signs 3 0x512050a8a081)) = box17503_11_gram100_run0 := by decide +kernel

private theorem box17503_11_gram100_run : box17503_11_gram99_left.bind (run row17503Orientation.signs 3 0x512050a8a081) = box17503_11_gram100_run0 :=
  box17503_11_gram100_run0_eq

private def box17503_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram100_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram100_left : Option (Grid 11) := box17503_11_gram100_leftRows.map Grid.ofRows
private theorem box17503_11_gram100_left_eq : splitChild? row17503Orientation.signs box17503_11_gram100_run0 0 0 1 8 (163049309957412) false = box17503_11_gram100_left := by decide +kernel

private def box17503_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram100_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram100_right : Option (Grid 11) := box17503_11_gram100_rightRows.map Grid.ofRows
private theorem box17503_11_gram100_right_eq : splitChild? row17503Orientation.signs box17503_11_gram100_run0 0 0 1 8 (163049309957412) true = box17503_11_gram100_right := by decide +kernel

private def box17503_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram100_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031))).map Grid.toRows)
private def box17503_11_gram101_run0 : Option (Grid 11) := box17503_11_gram101_run0Rows.map Grid.ofRows
private theorem box17503_11_gram101_run0_eq : (box17503_11_gram100_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031)) = box17503_11_gram101_run0 := by decide +kernel

private def box17503_11_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram101_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_11_gram101_run8 : Option (Grid 11) := box17503_11_gram101_run8Rows.map Grid.ofRows
private theorem box17503_11_gram101_run8_eq : (box17503_11_gram101_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_11_gram101_run8 := by decide +kernel

private theorem box17503_11_gram101_run : box17503_11_gram100_left.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a0a98051a8a0818031) = box17503_11_gram101_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8a0818031 box17503_11_gram101_run0_eq (box17503_11_gram101_run8_eq)

def box17503_11_gram101 : Tree 11 := .close 10 0x927697a192a172a1a25121a0a98051a8a0818031
private theorem box17503_11_gram101_checked : box17503_11_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram101_run (by decide +kernel)

private def box17503_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram100_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031))).map Grid.toRows)
private def box17503_11_gram102_run0 : Option (Grid 11) := box17503_11_gram102_run0Rows.map Grid.ofRows
private theorem box17503_11_gram102_run0_eq : (box17503_11_gram100_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031)) = box17503_11_gram102_run0 := by decide +kernel

private def box17503_11_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram102_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_11_gram102_run8 : Option (Grid 11) := box17503_11_gram102_run8Rows.map Grid.ofRows
private theorem box17503_11_gram102_run8_eq : (box17503_11_gram102_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_11_gram102_run8 := by decide +kernel

private theorem box17503_11_gram102_run : box17503_11_gram100_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a0a98051a8a0818031) = box17503_11_gram102_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8a0818031 box17503_11_gram102_run0_eq (box17503_11_gram102_run8_eq)

def box17503_11_gram102 : Tree 11 := .close 10 0x927697a192a172a1a25121a0a98051a8a0818031
private theorem box17503_11_gram102_checked : box17503_11_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram102_run (by decide +kernel)

def box17503_11_gram100 : Tree 11 := .split 3 0x512050a8a081 1 8 (163049309957412) box17503_11_gram101 box17503_11_gram102
private theorem box17503_11_gram100_checked : box17503_11_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram99_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram100_run box17503_11_gram100_left_eq box17503_11_gram100_right_eq box17503_11_gram101_checked box17503_11_gram102_checked

private def box17503_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram99_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1a251a98051a890a1a980512050a890a1))).map Grid.toRows)
private def box17503_11_gram103_run0 : Option (Grid 11) := box17503_11_gram103_run0Rows.map Grid.ofRows
private theorem box17503_11_gram103_run0_eq : (box17503_11_gram99_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1a251a98051a890a1a980512050a890a1)) = box17503_11_gram103_run0 := by decide +kernel

private def box17503_11_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram103_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1))).map Grid.toRows)
private def box17503_11_gram103_run8 : Option (Grid 11) := box17503_11_gram103_run8Rows.map Grid.ofRows
private theorem box17503_11_gram103_run8_eq : (box17503_11_gram103_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1)) = box17503_11_gram103_run8 := by decide +kernel

private def box17503_11_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram103_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285824342a172514251))).map Grid.toRows)
private def box17503_11_gram103_run16 : Option (Grid 11) := box17503_11_gram103_run16Rows.map Grid.ofRows
private theorem box17503_11_gram103_run16_eq : (box17503_11_gram103_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285824342a172514251)) = box17503_11_gram103_run16 := by decide +kernel

private def box17503_11_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram103_run16.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_11_gram103_run24 : Option (Grid 11) := box17503_11_gram103_run24Rows.map Grid.ofRows
private theorem box17503_11_gram103_run24_eq : (box17503_11_gram103_run16.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_11_gram103_run24 := by decide +kernel

private theorem box17503_11_gram103_run : box17503_11_gram99_right.bind (run row17503Orientation.signs 27 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1a251a98051a890a1a980512050a890a1) = box17503_11_gram103_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1a251a98051a890a1a980512050a890a1 box17503_11_gram103_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1 box17503_11_gram103_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a99276a285824342a172514251 box17503_11_gram103_run16_eq (box17503_11_gram103_run24_eq)))

def box17503_11_gram103 : Tree 11 := .close 27 0xa52121a05120a21021a99276a285824342a1725142512130321021a9927697a175a154a172a1a251a98051a890a1a980512050a890a1
private theorem box17503_11_gram103_checked : box17503_11_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram99_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram103_run (by decide +kernel)

def box17503_11_gram99 : Tree 11 := .split 9 0xa041403143819041918484a140a1a981a081 8 10 (-161947168607979) box17503_11_gram100 box17503_11_gram103
private theorem box17503_11_gram99_checked : box17503_11_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram95_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram99_run box17503_11_gram99_left_eq box17503_11_gram99_right_eq box17503_11_gram100_checked box17503_11_gram103_checked

def box17503_11_gram95 : Tree 11 := .split 2 0xa0818031 1 10 (37184014893587) box17503_11_gram96 box17503_11_gram99
private theorem box17503_11_gram95_checked : box17503_11_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram95_run box17503_11_gram95_left_eq box17503_11_gram95_right_eq box17503_11_gram96_checked box17503_11_gram99_checked

private def box17503_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram94_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031))).map Grid.toRows)
private def box17503_11_gram104_run0 : Option (Grid 11) := box17503_11_gram104_run0Rows.map Grid.ofRows
private theorem box17503_11_gram104_run0_eq : (box17503_11_gram94_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031)) = box17503_11_gram104_run0 := by decide +kernel

private def box17503_11_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram104_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram104_run8 : Option (Grid 11) := box17503_11_gram104_run8Rows.map Grid.ofRows
private theorem box17503_11_gram104_run8_eq : (box17503_11_gram104_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram104_run8 := by decide +kernel

private theorem box17503_11_gram104_run : box17503_11_gram94_right.bind (run row17503Orientation.signs 9 0xa04140314381a984918484a1a08184318031) = box17503_11_gram104_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381a984918484a1a08184318031 box17503_11_gram104_run0_eq (box17503_11_gram104_run8_eq)

private def box17503_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram104_run8 0 0 1 10 (37184014893587) false).map Grid.toRows)
private def box17503_11_gram104_left : Option (Grid 11) := box17503_11_gram104_leftRows.map Grid.ofRows
private theorem box17503_11_gram104_left_eq : splitChild? row17503Orientation.signs box17503_11_gram104_run8 0 0 1 10 (37184014893587) false = box17503_11_gram104_left := by decide +kernel

private def box17503_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram104_run8 0 0 1 10 (37184014893587) true).map Grid.toRows)
private def box17503_11_gram104_right : Option (Grid 11) := box17503_11_gram104_rightRows.map Grid.ofRows
private theorem box17503_11_gram104_right_eq : splitChild? row17503Orientation.signs box17503_11_gram104_run8 0 0 1 10 (37184014893587) true = box17503_11_gram104_right := by decide +kernel

private def box17503_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram104_left.bind (run row17503Orientation.signs 8 0x90a1a041403172a1438121a0a9849184908484a190a1a041))).map Grid.toRows)
private def box17503_11_gram105_run0 : Option (Grid 11) := box17503_11_gram105_run0Rows.map Grid.ofRows
private theorem box17503_11_gram105_run0_eq : (box17503_11_gram104_left.bind (run row17503Orientation.signs 8 0x90a1a041403172a1438121a0a9849184908484a190a1a041)) = box17503_11_gram105_run0 := by decide +kernel

private def box17503_11_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram105_run0.bind (run row17503Orientation.signs 4 0x90a1a041403172a1))).map Grid.toRows)
private def box17503_11_gram105_run8 : Option (Grid 11) := box17503_11_gram105_run8Rows.map Grid.ofRows
private theorem box17503_11_gram105_run8_eq : (box17503_11_gram105_run0.bind (run row17503Orientation.signs 4 0x90a1a041403172a1)) = box17503_11_gram105_run8 := by decide +kernel

private theorem box17503_11_gram105_run : box17503_11_gram104_left.bind (run row17503Orientation.signs 12 0x90a1a041403172a1438121a0a9849184908484a190a1a041) = box17503_11_gram105_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a041403172a1438121a0a9849184908484a190a1a041 box17503_11_gram105_run0_eq (box17503_11_gram105_run8_eq)

private def box17503_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram105_run8 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram105_left : Option (Grid 11) := box17503_11_gram105_leftRows.map Grid.ofRows
private theorem box17503_11_gram105_left_eq : splitChild? row17503Orientation.signs box17503_11_gram105_run8 0 0 8 10 (-161947168607979) false = box17503_11_gram105_left := by decide +kernel

private def box17503_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram105_run8 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram105_right : Option (Grid 11) := box17503_11_gram105_rightRows.map Grid.ofRows
private theorem box17503_11_gram105_right_eq : splitChild? row17503Orientation.signs box17503_11_gram105_run8 0 0 8 10 (-161947168607979) true = box17503_11_gram105_right := by decide +kernel

private def box17503_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram105_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980))).map Grid.toRows)
private def box17503_11_gram106_run0 : Option (Grid 11) := box17503_11_gram106_run0Rows.map Grid.ofRows
private theorem box17503_11_gram106_run0_eq : (box17503_11_gram105_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980)) = box17503_11_gram106_run0 := by decide +kernel

private def box17503_11_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram106_run0.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9))).map Grid.toRows)
private def box17503_11_gram106_run8 : Option (Grid 11) := box17503_11_gram106_run8Rows.map Grid.ofRows
private theorem box17503_11_gram106_run8_eq : (box17503_11_gram106_run0.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9)) = box17503_11_gram106_run8 := by decide +kernel

private theorem box17503_11_gram106_run : box17503_11_gram105_left.bind (run row17503Orientation.signs 13 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980) = box17503_11_gram106_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980 box17503_11_gram106_run0_eq (box17503_11_gram106_run8_eq)

def box17503_11_gram106 : Tree 11 := .close 13 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980
private theorem box17503_11_gram106_checked : box17503_11_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram106_run (by decide +kernel)

private def box17503_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram105_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25151a8512050a8))).map Grid.toRows)
private def box17503_11_gram107_run0 : Option (Grid 11) := box17503_11_gram107_run0Rows.map Grid.ofRows
private theorem box17503_11_gram107_run0_eq : (box17503_11_gram105_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25151a8512050a8)) = box17503_11_gram107_run0 := by decide +kernel

private def box17503_11_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram107_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_11_gram107_run8 : Option (Grid 11) := box17503_11_gram107_run8Rows.map Grid.ofRows
private theorem box17503_11_gram107_run8_eq : (box17503_11_gram107_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_11_gram107_run8 := by decide +kernel

private theorem box17503_11_gram107_run : box17503_11_gram105_right.bind (run row17503Orientation.signs 9 0x512021a9927697a172a1a25151a8512050a8) = box17503_11_gram107_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a172a1a25151a8512050a8 box17503_11_gram107_run0_eq (box17503_11_gram107_run8_eq)

def box17503_11_gram107 : Tree 11 := .close 9 0x512021a9927697a172a1a25151a8512050a8
private theorem box17503_11_gram107_checked : box17503_11_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram105_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram107_run (by decide +kernel)

def box17503_11_gram105 : Tree 11 := .split 12 0x90a1a041403172a1438121a0a9849184908484a190a1a041 8 10 (-161947168607979) box17503_11_gram106 box17503_11_gram107
private theorem box17503_11_gram105_checked : box17503_11_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram105_run box17503_11_gram105_left_eq box17503_11_gram105_right_eq box17503_11_gram106_checked box17503_11_gram107_checked

private def box17503_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram104_right.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a05272a1a271729697a192a121a0a98050a89184908484a190a140a1a081))).map Grid.toRows)
private def box17503_11_gram108_run0 : Option (Grid 11) := box17503_11_gram108_run0Rows.map Grid.ofRows
private theorem box17503_11_gram108_run0_eq : (box17503_11_gram104_right.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a05272a1a271729697a192a121a0a98050a89184908484a190a140a1a081)) = box17503_11_gram108_run0 := by decide +kernel

private def box17503_11_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram108_run0.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a05272a1a271729697a192a121a0))).map Grid.toRows)
private def box17503_11_gram108_run8 : Option (Grid 11) := box17503_11_gram108_run8Rows.map Grid.ofRows
private theorem box17503_11_gram108_run8_eq : (box17503_11_gram108_run0.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a05272a1a271729697a192a121a0)) = box17503_11_gram108_run8 := by decide +kernel

private def box17503_11_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram108_run8.bind (run row17503Orientation.signs 4 0xa820a21021989276))).map Grid.toRows)
private def box17503_11_gram108_run16 : Option (Grid 11) := box17503_11_gram108_run16Rows.map Grid.ofRows
private theorem box17503_11_gram108_run16_eq : (box17503_11_gram108_run8.bind (run row17503Orientation.signs 4 0xa820a21021989276)) = box17503_11_gram108_run16 := by decide +kernel

private theorem box17503_11_gram108_run : box17503_11_gram104_right.bind (run row17503Orientation.signs 20 0xa820a2102198927682a5a05272a1a271729697a192a121a0a98050a89184908484a190a140a1a081) = box17503_11_gram108_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa820a2102198927682a5a05272a1a271729697a192a121a0a98050a89184908484a190a140a1a081 box17503_11_gram108_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa820a2102198927682a5a05272a1a271729697a192a121a0 box17503_11_gram108_run8_eq (box17503_11_gram108_run16_eq))

def box17503_11_gram108 : Tree 11 := .close 20 0xa820a2102198927682a5a05272a1a271729697a192a121a0a98050a89184908484a190a140a1a081
private theorem box17503_11_gram108_checked : box17503_11_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram108_run (by decide +kernel)

def box17503_11_gram104 : Tree 11 := .split 9 0xa04140314381a984918484a1a08184318031 1 10 (37184014893587) box17503_11_gram105 box17503_11_gram108
private theorem box17503_11_gram104_checked : box17503_11_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram94_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram104_run box17503_11_gram104_left_eq box17503_11_gram104_right_eq box17503_11_gram105_checked box17503_11_gram108_checked

def box17503_11_gram94 : Tree 11 := .split 1 0xa285 1 8 (175158244879040) box17503_11_gram95 box17503_11_gram104
private theorem box17503_11_gram94_checked : box17503_11_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram94_run box17503_11_gram94_left_eq box17503_11_gram94_right_eq box17503_11_gram95_checked box17503_11_gram104_checked

def box17503_11_gram88 : Tree 11 := .split 3 0x904140314381 8 10 (-174423483979418) box17503_11_gram89 box17503_11_gram94
private theorem box17503_11_gram88_checked : box17503_11_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram88_run box17503_11_gram88_left_eq box17503_11_gram88_right_eq box17503_11_gram89_checked box17503_11_gram94_checked

def box17503_11_gram72 : Tree 11 := .split 1 0x8431 1 10 (24707699522148) box17503_11_gram73 box17503_11_gram88
theorem box17503_11_gram72_checked : box17503_11_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram72_run box17503_11_gram72_left_eq box17503_11_gram72_right_eq box17503_11_gram73_checked box17503_11_gram88_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
