module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram703_right.bind (run row17503Orientation.signs 2 0xa310a081))).map Grid.toRows)
private def box17503_6_gram759_run0 : Option (Grid 11) := box17503_6_gram759_run0Rows.map Grid.ofRows
private theorem box17503_6_gram759_run0_eq : (box17503_6_gram703_right.bind (run row17503Orientation.signs 2 0xa310a081)) = box17503_6_gram759_run0 := by decide +kernel

private theorem box17503_6_gram759_run : box17503_6_gram703_right.bind (run row17503Orientation.signs 2 0xa310a081) = box17503_6_gram759_run0 :=
  box17503_6_gram759_run0_eq

private def box17503_6_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram759_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram759_left : Option (Grid 11) := box17503_6_gram759_leftRows.map Grid.ofRows
private theorem box17503_6_gram759_left_eq : splitChild? row17503Orientation.signs box17503_6_gram759_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram759_left := by decide +kernel

private def box17503_6_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram759_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram759_right : Option (Grid 11) := box17503_6_gram759_rightRows.map Grid.ofRows
private theorem box17503_6_gram759_right_eq : splitChild? row17503Orientation.signs box17503_6_gram759_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram759_right := by decide +kernel

private def box17503_6_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram759_left.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_6_gram760_run0 : Option (Grid 11) := box17503_6_gram760_run0Rows.map Grid.ofRows
private theorem box17503_6_gram760_run0_eq : (box17503_6_gram759_left.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_6_gram760_run0 := by decide +kernel

private theorem box17503_6_gram760_run : box17503_6_gram759_left.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_6_gram760_run0 :=
  box17503_6_gram760_run0_eq

def box17503_6_gram760 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_6_gram760_checked : box17503_6_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram759_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram760_run (by decide +kernel)

private def box17503_6_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram759_right.bind (run row17503Orientation.signs 5 0x91a451a4a94153a891a8))).map Grid.toRows)
private def box17503_6_gram761_run0 : Option (Grid 11) := box17503_6_gram761_run0Rows.map Grid.ofRows
private theorem box17503_6_gram761_run0_eq : (box17503_6_gram759_right.bind (run row17503Orientation.signs 5 0x91a451a4a94153a891a8)) = box17503_6_gram761_run0 := by decide +kernel

private theorem box17503_6_gram761_run : box17503_6_gram759_right.bind (run row17503Orientation.signs 5 0x91a451a4a94153a891a8) = box17503_6_gram761_run0 :=
  box17503_6_gram761_run0_eq

private def box17503_6_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram761_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram761_left : Option (Grid 11) := box17503_6_gram761_leftRows.map Grid.ofRows
private theorem box17503_6_gram761_left_eq : splitChild? row17503Orientation.signs box17503_6_gram761_run0 0 0 1 8 (172583114980650) false = box17503_6_gram761_left := by decide +kernel

private def box17503_6_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram761_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram761_right : Option (Grid 11) := box17503_6_gram761_rightRows.map Grid.ofRows
private theorem box17503_6_gram761_right_eq : splitChild? row17503Orientation.signs box17503_6_gram761_run0 0 0 1 8 (172583114980650) true = box17503_6_gram761_right := by decide +kernel

private def box17503_6_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram761_left.bind (run row17503Orientation.signs 7 0x5031519895a3718387a193818031))).map Grid.toRows)
private def box17503_6_gram762_run0 : Option (Grid 11) := box17503_6_gram762_run0Rows.map Grid.ofRows
private theorem box17503_6_gram762_run0_eq : (box17503_6_gram761_left.bind (run row17503Orientation.signs 7 0x5031519895a3718387a193818031)) = box17503_6_gram762_run0 := by decide +kernel

private theorem box17503_6_gram762_run : box17503_6_gram761_left.bind (run row17503Orientation.signs 7 0x5031519895a3718387a193818031) = box17503_6_gram762_run0 :=
  box17503_6_gram762_run0_eq

private def box17503_6_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram762_run0 0 0 1 10 (169388770603217) false).map Grid.toRows)
private def box17503_6_gram762_left : Option (Grid 11) := box17503_6_gram762_leftRows.map Grid.ofRows
private theorem box17503_6_gram762_left_eq : splitChild? row17503Orientation.signs box17503_6_gram762_run0 0 0 1 10 (169388770603217) false = box17503_6_gram762_left := by decide +kernel

private def box17503_6_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram762_run0 0 0 1 10 (169388770603217) true).map Grid.toRows)
private def box17503_6_gram762_right : Option (Grid 11) := box17503_6_gram762_rightRows.map Grid.ofRows
private theorem box17503_6_gram762_right_eq : splitChild? row17503Orientation.signs box17503_6_gram762_run0 0 0 1 10 (169388770603217) true = box17503_6_gram762_right := by decide +kernel

private def box17503_6_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram762_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a495a340a1a371a941))).map Grid.toRows)
private def box17503_6_gram763_run0 : Option (Grid 11) := box17503_6_gram763_run0Rows.map Grid.ofRows
private theorem box17503_6_gram763_run0_eq : (box17503_6_gram762_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a495a340a1a371a941)) = box17503_6_gram763_run0 := by decide +kernel

private def box17503_6_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram763_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_6_gram763_run8 : Option (Grid 11) := box17503_6_gram763_run8Rows.map Grid.ofRows
private theorem box17503_6_gram763_run8_eq : (box17503_6_gram763_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_6_gram763_run8 := by decide +kernel

private theorem box17503_6_gram763_run : box17503_6_gram762_left.bind (run row17503Orientation.signs 9 0x619464a995a8a94191a495a340a1a371a941) = box17503_6_gram763_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619464a995a8a94191a495a340a1a371a941 box17503_6_gram763_run0_eq (box17503_6_gram763_run8_eq)

private def box17503_6_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram763_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram763_left : Option (Grid 11) := box17503_6_gram763_leftRows.map Grid.ofRows
private theorem box17503_6_gram763_left_eq : splitChild? row17503Orientation.signs box17503_6_gram763_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram763_left := by decide +kernel

private def box17503_6_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram763_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram763_right : Option (Grid 11) := box17503_6_gram763_rightRows.map Grid.ofRows
private theorem box17503_6_gram763_right_eq : splitChild? row17503Orientation.signs box17503_6_gram763_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram763_right := by decide +kernel

private def box17503_6_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram763_left.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8a985a28591a487a184a1a981a381a081))).map Grid.toRows)
private def box17503_6_gram764_run0 : Option (Grid 11) := box17503_6_gram764_run0Rows.map Grid.ofRows
private theorem box17503_6_gram764_run0_eq : (box17503_6_gram763_left.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8a985a28591a487a184a1a981a381a081)) = box17503_6_gram764_run0 := by decide +kernel

private def box17503_6_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run0.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8))).map Grid.toRows)
private def box17503_6_gram764_run8 : Option (Grid 11) := box17503_6_gram764_run8Rows.map Grid.ofRows
private theorem box17503_6_gram764_run8_eq : (box17503_6_gram764_run0.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8)) = box17503_6_gram764_run8 := by decide +kernel

private def box17503_6_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run8.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a310))).map Grid.toRows)
private def box17503_6_gram764_run16 : Option (Grid 11) := box17503_6_gram764_run16Rows.map Grid.ofRows
private theorem box17503_6_gram764_run16_eq : (box17503_6_gram764_run8.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a310)) = box17503_6_gram764_run16 := by decide +kernel

private def box17503_6_gram764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run16.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a36052))).map Grid.toRows)
private def box17503_6_gram764_run24 : Option (Grid 11) := box17503_6_gram764_run24Rows.map Grid.ofRows
private theorem box17503_6_gram764_run24_eq : (box17503_6_gram764_run16.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a36052)) = box17503_6_gram764_run24 := by decide +kernel

private def box17503_6_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run24.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a198))).map Grid.toRows)
private def box17503_6_gram764_run32 : Option (Grid 11) := box17503_6_gram764_run32Rows.map Grid.ofRows
private theorem box17503_6_gram764_run32_eq : (box17503_6_gram764_run24.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a198)) = box17503_6_gram764_run32 := by decide +kernel

private def box17503_6_gram764_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run32.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251))).map Grid.toRows)
private def box17503_6_gram764_run40 : Option (Grid 11) := box17503_6_gram764_run40Rows.map Grid.ofRows
private theorem box17503_6_gram764_run40_eq : (box17503_6_gram764_run32.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251)) = box17503_6_gram764_run40 := by decide +kernel

private def box17503_6_gram764_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run40.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a1))).map Grid.toRows)
private def box17503_6_gram764_run48 : Option (Grid 11) := box17503_6_gram764_run48Rows.map Grid.ofRows
private theorem box17503_6_gram764_run48_eq : (box17503_6_gram764_run40.bind (run row17503Orientation.signs 8 0x107661946094608470934093609290626152605297a1)) = box17503_6_gram764_run48 := by decide +kernel

private def box17503_6_gram764_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram764_run48.bind (run row17503Orientation.signs 3 0x107661946094))).map Grid.toRows)
private def box17503_6_gram764_run56 : Option (Grid 11) := box17503_6_gram764_run56Rows.map Grid.ofRows
private theorem box17503_6_gram764_run56_eq : (box17503_6_gram764_run48.bind (run row17503Orientation.signs 3 0x107661946094)) = box17503_6_gram764_run56 := by decide +kernel

private theorem box17503_6_gram764_run : box17503_6_gram763_left.bind (run row17503Orientation.signs 59 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8a985a28591a487a184a1a981a381a081) = box17503_6_gram764_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8a985a28591a487a184a1a981a381a081 box17503_6_gram764_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8 box17503_6_gram764_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a310 box17503_6_gram764_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a36052 box17503_6_gram764_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a198 box17503_6_gram764_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251 box17503_6_gram764_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x107661946094608470934093609290626152605297a1 box17503_6_gram764_run48_eq (box17503_6_gram764_run56_eq)))))))

def box17503_6_gram764 : Tree 11 := .close 59 0x107661946094608470934093609290626152605297a184a192a170a140a1938186716571a251a9419031503164802130321061a9a1985198329591a4a1946194608492a3605284914391938186716571a9412150a31064a995a875a853a891a861a851a850a8a985a28591a487a184a1a981a381a081
private theorem box17503_6_gram764_checked : box17503_6_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram763_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram764_run (by decide +kernel)

private def box17503_6_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram763_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a8329591a492a19381a251a941a198519891a495a853a891a850a8a985))).map Grid.toRows)
private def box17503_6_gram765_run0 : Option (Grid 11) := box17503_6_gram765_run0Rows.map Grid.ofRows
private theorem box17503_6_gram765_run0_eq : (box17503_6_gram763_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a8329591a492a19381a251a941a198519891a495a853a891a850a8a985)) = box17503_6_gram765_run0 := by decide +kernel

private def box17503_6_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram765_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a8329591a492a19381a251a941))).map Grid.toRows)
private def box17503_6_gram765_run8 : Option (Grid 11) := box17503_6_gram765_run8Rows.map Grid.ofRows
private theorem box17503_6_gram765_run8_eq : (box17503_6_gram765_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213095a8329591a492a19381a251a941)) = box17503_6_gram765_run8 := by decide +kernel

private def box17503_6_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram765_run8.bind (run row17503Orientation.signs 4 0x905292a1a2519031))).map Grid.toRows)
private def box17503_6_gram765_run16 : Option (Grid 11) := box17503_6_gram765_run16Rows.map Grid.ofRows
private theorem box17503_6_gram765_run16_eq : (box17503_6_gram765_run8.bind (run row17503Orientation.signs 4 0x905292a1a2519031)) = box17503_6_gram765_run16 := by decide +kernel

private theorem box17503_6_gram765_run : box17503_6_gram763_right.bind (run row17503Orientation.signs 20 0x905292a1a2519031213095a8329591a492a19381a251a941a198519891a495a853a891a850a8a985) = box17503_6_gram765_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905292a1a2519031213095a8329591a492a19381a251a941a198519891a495a853a891a850a8a985 box17503_6_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a2519031213095a8329591a492a19381a251a941 box17503_6_gram765_run8_eq (box17503_6_gram765_run16_eq))

def box17503_6_gram765 : Tree 11 := .close 20 0x905292a1a2519031213095a8329591a492a19381a251a941a198519891a495a853a891a850a8a985
private theorem box17503_6_gram765_checked : box17503_6_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram763_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram765_run (by decide +kernel)

def box17503_6_gram763 : Tree 11 := .split 9 0x619464a995a8a94191a495a340a1a371a941 8 10 (-108188775249351) box17503_6_gram764 box17503_6_gram765
private theorem box17503_6_gram763_checked : box17503_6_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram762_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram763_run box17503_6_gram763_left_eq box17503_6_gram763_right_eq box17503_6_gram764_checked box17503_6_gram765_checked

private def box17503_6_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram762_right.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_6_gram766_run0 : Option (Grid 11) := box17503_6_gram766_run0Rows.map Grid.ofRows
private theorem box17503_6_gram766_run0_eq : (box17503_6_gram762_right.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_6_gram766_run0 := by decide +kernel

private theorem box17503_6_gram766_run : box17503_6_gram762_right.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_6_gram766_run0 :=
  box17503_6_gram766_run0_eq

def box17503_6_gram766 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_6_gram766_checked : box17503_6_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram762_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram766_run (by decide +kernel)

def box17503_6_gram762 : Tree 11 := .split 7 0x5031519895a3718387a193818031 1 10 (169388770603217) box17503_6_gram763 box17503_6_gram766
private theorem box17503_6_gram762_checked : box17503_6_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram761_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram762_run box17503_6_gram762_left_eq box17503_6_gram762_right_eq box17503_6_gram763_checked box17503_6_gram766_checked

private def box17503_6_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram761_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram767_run0 : Option (Grid 11) := box17503_6_gram767_run0Rows.map Grid.ofRows
private theorem box17503_6_gram767_run0_eq : (box17503_6_gram761_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram767_run0 := by decide +kernel

private theorem box17503_6_gram767_run : box17503_6_gram761_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram767_run0 :=
  box17503_6_gram767_run0_eq

def box17503_6_gram767 : Tree 11 := .close 1 0x91a8
private theorem box17503_6_gram767_checked : box17503_6_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram761_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram767_run (by decide +kernel)

def box17503_6_gram761 : Tree 11 := .split 5 0x91a451a4a94153a891a8 1 8 (172583114980650) box17503_6_gram762 box17503_6_gram767
private theorem box17503_6_gram761_checked : box17503_6_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram759_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram761_run box17503_6_gram761_left_eq box17503_6_gram761_right_eq box17503_6_gram762_checked box17503_6_gram767_checked

def box17503_6_gram759 : Tree 11 := .split 2 0xa310a081 8 10 (-120908491555489) box17503_6_gram760 box17503_6_gram761
theorem box17503_6_gram759_checked : box17503_6_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram703_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram759_run box17503_6_gram759_left_eq box17503_6_gram759_right_eq box17503_6_gram760_checked box17503_6_gram761_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
