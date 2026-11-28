module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram55_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_13_gram63_run0 : Option (Grid 12) := box8141_13_gram63_run0Rows.map Grid.ofRows
private theorem box8141_13_gram63_run0_eq : (box8141_13_gram55_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_13_gram63_run0 := by decide +kernel

private theorem box8141_13_gram63_run : box8141_13_gram55_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_13_gram63_run0 :=
  box8141_13_gram63_run0_eq

private def box8141_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram63_run0 0 0 1 7 (39635725724662) false).map Grid.toRows)
private def box8141_13_gram63_left : Option (Grid 12) := box8141_13_gram63_leftRows.map Grid.ofRows
private theorem box8141_13_gram63_left_eq : splitChild? row8141Orientation.signs box8141_13_gram63_run0 0 0 1 7 (39635725724662) false = box8141_13_gram63_left := by decide +kernel

private def box8141_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram63_run0 0 0 1 7 (39635725724662) true).map Grid.toRows)
private def box8141_13_gram63_right : Option (Grid 12) := box8141_13_gram63_rightRows.map Grid.ofRows
private theorem box8141_13_gram63_right_eq : splitChild? row8141Orientation.signs box8141_13_gram63_run0 0 0 1 7 (39635725724662) true = box8141_13_gram63_right := by decide +kernel

private def box8141_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram63_left.bind (run row8141Orientation.signs 3 0xb197a1737031))).map Grid.toRows)
private def box8141_13_gram64_run0 : Option (Grid 12) := box8141_13_gram64_run0Rows.map Grid.ofRows
private theorem box8141_13_gram64_run0_eq : (box8141_13_gram63_left.bind (run row8141Orientation.signs 3 0xb197a1737031)) = box8141_13_gram64_run0 := by decide +kernel

private theorem box8141_13_gram64_run : box8141_13_gram63_left.bind (run row8141Orientation.signs 3 0xb197a1737031) = box8141_13_gram64_run0 :=
  box8141_13_gram64_run0_eq

private def box8141_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram64_run0 0 0 1 9 (153241419878423) false).map Grid.toRows)
private def box8141_13_gram64_left : Option (Grid 12) := box8141_13_gram64_leftRows.map Grid.ofRows
private theorem box8141_13_gram64_left_eq : splitChild? row8141Orientation.signs box8141_13_gram64_run0 0 0 1 9 (153241419878423) false = box8141_13_gram64_left := by decide +kernel

private def box8141_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram64_run0 0 0 1 9 (153241419878423) true).map Grid.toRows)
private def box8141_13_gram64_right : Option (Grid 12) := box8141_13_gram64_rightRows.map Grid.ofRows
private theorem box8141_13_gram64_right_eq : splitChild? row8141Orientation.signs box8141_13_gram64_run0 0 0 1 9 (153241419878423) true = box8141_13_gram64_right := by decide +kernel

private def box8141_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram64_left.bind (run row8141Orientation.signs 32 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864816476b1967187b9a9b8519896b7819661949864816476b1967196b76194617496b176b196b76194617476b196b7617476b151b9b197b194b49696b776b1b194))).map Grid.toRows)
private def box8141_13_gram65_run0 : Option (Grid 12) := box8141_13_gram65_run0Rows.map Grid.ofRows
private theorem box8141_13_gram65_run0_eq : (box8141_13_gram64_left.bind (run row8141Orientation.signs 32 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864816476b1967187b9a9b8519896b7819661949864816476b1967196b76194617496b176b196b76194617476b196b7617476b151b9b197b194b49696b776b1b194)) = box8141_13_gram65_run0 := by decide +kernel

private def box8141_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram65_run0.bind (run row8141Orientation.signs 32 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864))).map Grid.toRows)
private def box8141_13_gram65_run32 : Option (Grid 12) := box8141_13_gram65_run32Rows.map Grid.ofRows
private theorem box8141_13_gram65_run32_eq : (box8141_13_gram65_run0.bind (run row8141Orientation.signs 32 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864)) = box8141_13_gram65_run32 := by decide +kernel

private def box8141_13_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram65_run32.bind (run row8141Orientation.signs 16 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684))).map Grid.toRows)
private def box8141_13_gram65_run64 : Option (Grid 12) := box8141_13_gram65_run64Rows.map Grid.ofRows
private theorem box8141_13_gram65_run64_eq : (box8141_13_gram65_run32.bind (run row8141Orientation.signs 16 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684)) = box8141_13_gram65_run64 := by decide +kernel

private theorem box8141_13_gram65_run : box8141_13_gram64_left.bind (run row8141Orientation.signs 80 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864816476b1967187b9a9b8519896b7819661949864816476b1967196b76194617496b176b196b76194617476b196b7617476b151b9b197b194b49696b776b1b194) = box8141_13_gram65_run64 :=
  run_from_eq row8141Orientation.signs 32 48 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864816476b1967187b9a9b8519896b7819661949864816476b1967196b76194617496b176b196b76194617476b196b7617476b151b9b197b194b49696b776b1b194 box8141_13_gram65_run0_eq (run_from_eq row8141Orientation.signs 32 16 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864 box8141_13_gram65_run32_eq (box8141_13_gram65_run64_eq))

private def box8141_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram65_run64 0 0 1 7 (33659008913495) false).map Grid.toRows)
private def box8141_13_gram65_left : Option (Grid 12) := box8141_13_gram65_leftRows.map Grid.ofRows
private theorem box8141_13_gram65_left_eq : splitChild? row8141Orientation.signs box8141_13_gram65_run64 0 0 1 7 (33659008913495) false = box8141_13_gram65_left := by decide +kernel

private def box8141_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram65_run64 0 0 1 7 (33659008913495) true).map Grid.toRows)
private def box8141_13_gram65_right : Option (Grid 12) := box8141_13_gram65_rightRows.map Grid.ofRows
private theorem box8141_13_gram65_right_eq : splitChild? row8141Orientation.signs box8141_13_gram65_run64 0 0 1 7 (33659008913495) true = box8141_13_gram65_right := by decide +kernel

private def box8141_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram65_left.bind (run row8141Orientation.signs 2 0x64a8a671))).map Grid.toRows)
private def box8141_13_gram66_run0 : Option (Grid 12) := box8141_13_gram66_run0Rows.map Grid.ofRows
private theorem box8141_13_gram66_run0_eq : (box8141_13_gram65_left.bind (run row8141Orientation.signs 2 0x64a8a671)) = box8141_13_gram66_run0 := by decide +kernel

private theorem box8141_13_gram66_run : box8141_13_gram65_left.bind (run row8141Orientation.signs 2 0x64a8a671) = box8141_13_gram66_run0 :=
  box8141_13_gram66_run0_eq

def box8141_13_gram66 : Tree 12 := .close 2 0x64a8a671
private theorem box8141_13_gram66_checked : box8141_13_gram66.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram66_run (by decide +kernel)

private def box8141_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram65_right.bind (run row8141Orientation.signs 11 0x40a7a486a684a062a2b1ba71a6716071407170312130))).map Grid.toRows)
private def box8141_13_gram67_run0 : Option (Grid 12) := box8141_13_gram67_run0Rows.map Grid.ofRows
private theorem box8141_13_gram67_run0_eq : (box8141_13_gram65_right.bind (run row8141Orientation.signs 11 0x40a7a486a684a062a2b1ba71a6716071407170312130)) = box8141_13_gram67_run0 := by decide +kernel

private theorem box8141_13_gram67_run : box8141_13_gram65_right.bind (run row8141Orientation.signs 11 0x40a7a486a684a062a2b1ba71a6716071407170312130) = box8141_13_gram67_run0 :=
  box8141_13_gram67_run0_eq

def box8141_13_gram67 : Tree 12 := .close 11 0x40a7a486a684a062a2b1ba71a6716071407170312130
private theorem box8141_13_gram67_checked : box8141_13_gram67.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram67_run (by decide +kernel)

def box8141_13_gram65 : Tree 12 := .split 80 0xa4866194a684a184a1746174816476b1a671a1b874a896b7a486b2766194a684a1846174816476b1a6717240324087b9a1b874a896b7a4866194a684a18461749864816476b1a67196714371407187b9a1b874a8a49896b7a1b56194a1849864816476b1967187b9a9b8519896b7819661949864816476b1967196b76194617496b176b196b76194617476b196b7617476b151b9b197b194b49696b776b1b194 1 7 (33659008913495) box8141_13_gram66 box8141_13_gram67
private theorem box8141_13_gram65_checked : box8141_13_gram65.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram65_run box8141_13_gram65_left_eq box8141_13_gram65_right_eq box8141_13_gram66_checked box8141_13_gram67_checked

private def box8141_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram64_right.bind (run row8141Orientation.signs 13 0xb194617476b1b471b194617476b1b471b194b49696b776b1b197))).map Grid.toRows)
private def box8141_13_gram68_run0 : Option (Grid 12) := box8141_13_gram68_run0Rows.map Grid.ofRows
private theorem box8141_13_gram68_run0_eq : (box8141_13_gram64_right.bind (run row8141Orientation.signs 13 0xb194617476b1b471b194617476b1b471b194b49696b776b1b197)) = box8141_13_gram68_run0 := by decide +kernel

private theorem box8141_13_gram68_run : box8141_13_gram64_right.bind (run row8141Orientation.signs 13 0xb194617476b1b471b194617476b1b471b194b49696b776b1b197) = box8141_13_gram68_run0 :=
  box8141_13_gram68_run0_eq

private def box8141_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram68_run0 0 0 1 7 (33659008913495) false).map Grid.toRows)
private def box8141_13_gram68_left : Option (Grid 12) := box8141_13_gram68_leftRows.map Grid.ofRows
private theorem box8141_13_gram68_left_eq : splitChild? row8141Orientation.signs box8141_13_gram68_run0 0 0 1 7 (33659008913495) false = box8141_13_gram68_left := by decide +kernel

private def box8141_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram68_run0 0 0 1 7 (33659008913495) true).map Grid.toRows)
private def box8141_13_gram68_right : Option (Grid 12) := box8141_13_gram68_rightRows.map Grid.ofRows
private theorem box8141_13_gram68_right_eq : splitChild? row8141Orientation.signs box8141_13_gram68_run0 0 0 1 7 (33659008913495) true = box8141_13_gram68_right := by decide +kernel

private def box8141_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram68_left.bind (run row8141Orientation.signs 32 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a2716071a1b88196a486a684a174a486a684816476b1a671213096b7a486a1b5b194617476b1a671b47172403240431051b8b197a1b561748164a17376b140717031))).map Grid.toRows)
private def box8141_13_gram69_run0 : Option (Grid 12) := box8141_13_gram69_run0Rows.map Grid.ofRows
private theorem box8141_13_gram69_run0_eq : (box8141_13_gram68_left.bind (run row8141Orientation.signs 32 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a2716071a1b88196a486a684a174a486a684816476b1a671213096b7a486a1b5b194617476b1a671b47172403240431051b8b197a1b561748164a17376b140717031)) = box8141_13_gram69_run0 := by decide +kernel

private def box8141_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram69_run0.bind (run row8141Orientation.signs 27 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a271))).map Grid.toRows)
private def box8141_13_gram69_run32 : Option (Grid 12) := box8141_13_gram69_run32Rows.map Grid.ofRows
private theorem box8141_13_gram69_run32_eq : (box8141_13_gram69_run0.bind (run row8141Orientation.signs 27 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a271)) = box8141_13_gram69_run32 := by decide +kernel

private theorem box8141_13_gram69_run : box8141_13_gram68_left.bind (run row8141Orientation.signs 59 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a2716071a1b88196a486a684a174a486a684816476b1a671213096b7a486a1b5b194617476b1a671b47172403240431051b8b197a1b561748164a17376b140717031) = box8141_13_gram69_run32 :=
  run_from_eq row8141Orientation.signs 32 27 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a2716071a1b88196a486a684a174a486a684816476b1a671213096b7a486a1b5b194617476b1a671b47172403240431051b8b197a1b561748164a17376b140717031 box8141_13_gram69_run0_eq (box8141_13_gram69_run32_eq)

def box8141_13_gram69 : Tree 12 := .close 59 0x72b6b2a6b2a5a295a68476a1ba71a971a671a271ba61a170a486a176a684a174a074a062a486a684a27472b6a486b2a5a684a671a2716071a1b88196a486a684a174a486a684816476b1a671213096b7a486a1b5b194617476b1a671b47172403240431051b8b197a1b561748164a17376b140717031
private theorem box8141_13_gram69_checked : box8141_13_gram69.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram69_run (by decide +kernel)

private def box8141_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram68_right.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671b471213051b896b7a486a1b5a6846174816476b1a6717240324051b8a486a1b5b1946174816476b1a671b4714371407151b8b197a1746174816476b174917031))).map Grid.toRows)
private def box8141_13_gram70_run0 : Option (Grid 12) := box8141_13_gram70_run0Rows.map Grid.ofRows
private theorem box8141_13_gram70_run0_eq : (box8141_13_gram68_right.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671b471213051b896b7a486a1b5a6846174816476b1a6717240324051b8a486a1b5b1946174816476b1a671b4714371407151b8b197a1746174816476b174917031)) = box8141_13_gram70_run0 := by decide +kernel

private def box8141_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram70_run0.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671))).map Grid.toRows)
private def box8141_13_gram70_run32 : Option (Grid 12) := box8141_13_gram70_run32Rows.map Grid.ofRows
private theorem box8141_13_gram70_run32_eq : (box8141_13_gram70_run0.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671)) = box8141_13_gram70_run32 := by decide +kernel

private def box8141_13_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram70_run32.bind (run row8141Orientation.signs 27 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486))).map Grid.toRows)
private def box8141_13_gram70_run64 : Option (Grid 12) := box8141_13_gram70_run64Rows.map Grid.ofRows
private theorem box8141_13_gram70_run64_eq : (box8141_13_gram70_run32.bind (run row8141Orientation.signs 27 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486)) = box8141_13_gram70_run64 := by decide +kernel

private theorem box8141_13_gram70_run : box8141_13_gram68_right.bind (run row8141Orientation.signs 91 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671b471213051b896b7a486a1b5a6846174816476b1a6717240324051b8a486a1b5b1946174816476b1a671b4714371407151b8b197a1746174816476b174917031) = box8141_13_gram70_run64 :=
  run_from_eq row8141Orientation.signs 32 59 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671b471213051b896b7a486a1b5a6846174816476b1a6717240324051b8a486a1b5b1946174816476b1a671b4714371407151b8b197a1746174816476b174917031 box8141_13_gram70_run0_eq (run_from_eq row8141Orientation.signs 32 27 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671 box8141_13_gram70_run32_eq (box8141_13_gram70_run64_eq))

def box8141_13_gram70 : Tree 12 := .close 91 0x40a7a486a684a062a671a271a170217072b621b6a486b2a5a684a062a671a271a071a1b8a486a684a174a671a486a684a174a671a486a684a174a0738196a486a684a486a684a342a671607172b6a486a1b5b2a5a285a684617476b1a671217051b882b6a486b276a1b5b194a6846174816476b1a671b471213051b896b7a486a1b5a6846174816476b1a6717240324051b8a486a1b5b1946174816476b1a671b4714371407151b8b197a1746174816476b174917031
private theorem box8141_13_gram70_checked : box8141_13_gram70.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram70_run (by decide +kernel)

def box8141_13_gram68 : Tree 12 := .split 13 0xb194617476b1b471b194617476b1b471b194b49696b776b1b197 1 7 (33659008913495) box8141_13_gram69 box8141_13_gram70
private theorem box8141_13_gram68_checked : box8141_13_gram68.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram68_run box8141_13_gram68_left_eq box8141_13_gram68_right_eq box8141_13_gram69_checked box8141_13_gram70_checked

def box8141_13_gram64 : Tree 12 := .split 3 0xb197a1737031 1 9 (153241419878423) box8141_13_gram65 box8141_13_gram68
private theorem box8141_13_gram64_checked : box8141_13_gram64.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram64_run box8141_13_gram64_left_eq box8141_13_gram64_right_eq box8141_13_gram65_checked box8141_13_gram68_checked

private def box8141_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram63_right.bind (run row8141Orientation.signs 20 0xb49696b776b1b194b49696b776b1b194b49696b776b1b194b470b062b0717240b197607140717031))).map Grid.toRows)
private def box8141_13_gram71_run0 : Option (Grid 12) := box8141_13_gram71_run0Rows.map Grid.ofRows
private theorem box8141_13_gram71_run0_eq : (box8141_13_gram63_right.bind (run row8141Orientation.signs 20 0xb49696b776b1b194b49696b776b1b194b49696b776b1b194b470b062b0717240b197607140717031)) = box8141_13_gram71_run0 := by decide +kernel

private theorem box8141_13_gram71_run : box8141_13_gram63_right.bind (run row8141Orientation.signs 20 0xb49696b776b1b194b49696b776b1b194b49696b776b1b194b470b062b0717240b197607140717031) = box8141_13_gram71_run0 :=
  box8141_13_gram71_run0_eq

private def box8141_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram71_run0 0 0 1 9 (153241419878423) false).map Grid.toRows)
private def box8141_13_gram71_left : Option (Grid 12) := box8141_13_gram71_leftRows.map Grid.ofRows
private theorem box8141_13_gram71_left_eq : splitChild? row8141Orientation.signs box8141_13_gram71_run0 0 0 1 9 (153241419878423) false = box8141_13_gram71_left := by decide +kernel

private def box8141_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram71_run0 0 0 1 9 (153241419878423) true).map Grid.toRows)
private def box8141_13_gram71_right : Option (Grid 12) := box8141_13_gram71_rightRows.map Grid.ofRows
private theorem box8141_13_gram71_right_eq : splitChild? row8141Orientation.signs box8141_13_gram71_run0 0 0 1 9 (153241419878423) true = box8141_13_gram71_right := by decide +kernel

private def box8141_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram71_left.bind (run row8141Orientation.signs 3 0xb194b471b194))).map Grid.toRows)
private def box8141_13_gram72_run0 : Option (Grid 12) := box8141_13_gram72_run0Rows.map Grid.ofRows
private theorem box8141_13_gram72_run0_eq : (box8141_13_gram71_left.bind (run row8141Orientation.signs 3 0xb194b471b194)) = box8141_13_gram72_run0 := by decide +kernel

private theorem box8141_13_gram72_run : box8141_13_gram71_left.bind (run row8141Orientation.signs 3 0xb194b471b194) = box8141_13_gram72_run0 :=
  box8141_13_gram72_run0_eq

private def box8141_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram72_run0 0 0 1 7 (45612442535829) false).map Grid.toRows)
private def box8141_13_gram72_left : Option (Grid 12) := box8141_13_gram72_leftRows.map Grid.ofRows
private theorem box8141_13_gram72_left_eq : splitChild? row8141Orientation.signs box8141_13_gram72_run0 0 0 1 7 (45612442535829) false = box8141_13_gram72_left := by decide +kernel

private def box8141_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram72_run0 0 0 1 7 (45612442535829) true).map Grid.toRows)
private def box8141_13_gram72_right : Option (Grid 12) := box8141_13_gram72_rightRows.map Grid.ofRows
private theorem box8141_13_gram72_right_eq : splitChild? row8141Orientation.signs box8141_13_gram72_run0 0 0 1 7 (45612442535829) true = box8141_13_gram72_right := by decide +kernel

private def box8141_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram72_left.bind (run row8141Orientation.signs 24 0x51b896b7619476b196b782b66194617476b196b78196b2766194617476b16370724096b7b197617476b1607140717031))).map Grid.toRows)
private def box8141_13_gram73_run0 : Option (Grid 12) := box8141_13_gram73_run0Rows.map Grid.ofRows
private theorem box8141_13_gram73_run0_eq : (box8141_13_gram72_left.bind (run row8141Orientation.signs 24 0x51b896b7619476b196b782b66194617476b196b78196b2766194617476b16370724096b7b197617476b1607140717031)) = box8141_13_gram73_run0 := by decide +kernel

private theorem box8141_13_gram73_run : box8141_13_gram72_left.bind (run row8141Orientation.signs 24 0x51b896b7619476b196b782b66194617476b196b78196b2766194617476b16370724096b7b197617476b1607140717031) = box8141_13_gram73_run0 :=
  box8141_13_gram73_run0_eq

private def box8141_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram73_run0 0 0 1 9 (148291754345028) false).map Grid.toRows)
private def box8141_13_gram73_left : Option (Grid 12) := box8141_13_gram73_leftRows.map Grid.ofRows
private theorem box8141_13_gram73_left_eq : splitChild? row8141Orientation.signs box8141_13_gram73_run0 0 0 1 9 (148291754345028) false = box8141_13_gram73_left := by decide +kernel

private def box8141_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram73_run0 0 0 1 9 (148291754345028) true).map Grid.toRows)
private def box8141_13_gram73_right : Option (Grid 12) := box8141_13_gram73_rightRows.map Grid.ofRows
private theorem box8141_13_gram73_right_eq : splitChild? row8141Orientation.signs box8141_13_gram73_run0 0 0 1 9 (148291754345028) true = box8141_13_gram73_right := by decide +kernel

private def box8141_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram73_left.bind (run row8141Orientation.signs 29 0xb2a5a2959263a2b1ba71637121703240a9b8a1b896b772b6b276a1b5b2a5a285a1849864816476b196714371724051b9b1976194967461747491))).map Grid.toRows)
private def box8141_13_gram74_run0 : Option (Grid 12) := box8141_13_gram74_run0Rows.map Grid.ofRows
private theorem box8141_13_gram74_run0_eq : (box8141_13_gram73_left.bind (run row8141Orientation.signs 29 0xb2a5a2959263a2b1ba71637121703240a9b8a1b896b772b6b276a1b5b2a5a285a1849864816476b196714371724051b9b1976194967461747491)) = box8141_13_gram74_run0 := by decide +kernel

private theorem box8141_13_gram74_run : box8141_13_gram73_left.bind (run row8141Orientation.signs 29 0xb2a5a2959263a2b1ba71637121703240a9b8a1b896b772b6b276a1b5b2a5a285a1849864816476b196714371724051b9b1976194967461747491) = box8141_13_gram74_run0 :=
  box8141_13_gram74_run0_eq

def box8141_13_gram74 : Tree 12 := .close 29 0xb2a5a2959263a2b1ba71637121703240a9b8a1b896b772b6b276a1b5b2a5a285a1849864816476b196714371724051b9b1976194967461747491
private theorem box8141_13_gram74_checked : box8141_13_gram74.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram74_run (by decide +kernel)

private def box8141_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram73_right.bind (run row8141Orientation.signs 32 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b163714371807160714071549053403240a9b851b874a8509896b790b782b6b27661749864876481648062506276b14371b07160714071b197b194967461747491509193719071))).map Grid.toRows)
private def box8141_13_gram75_run0 : Option (Grid 12) := box8141_13_gram75_run0Rows.map Grid.ofRows
private theorem box8141_13_gram75_run0_eq : (box8141_13_gram73_right.bind (run row8141Orientation.signs 32 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b163714371807160714071549053403240a9b851b874a8509896b790b782b6b27661749864876481648062506276b14371b07160714071b197b194967461747491509193719071)) = box8141_13_gram75_run0 := by decide +kernel

private def box8141_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram75_run0.bind (run row8141Orientation.signs 32 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b1637143718071))).map Grid.toRows)
private def box8141_13_gram75_run32 : Option (Grid 12) := box8141_13_gram75_run32Rows.map Grid.ofRows
private theorem box8141_13_gram75_run32_eq : (box8141_13_gram75_run0.bind (run row8141Orientation.signs 32 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b1637143718071)) = box8141_13_gram75_run32 := by decide +kernel

private def box8141_13_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram75_run32.bind (run row8141Orientation.signs 25 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a1849674))).map Grid.toRows)
private def box8141_13_gram75_run64 : Option (Grid 12) := box8141_13_gram75_run64Rows.map Grid.ofRows
private theorem box8141_13_gram75_run64_eq : (box8141_13_gram75_run32.bind (run row8141Orientation.signs 25 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a1849674)) = box8141_13_gram75_run64 := by decide +kernel

private theorem box8141_13_gram75_run : box8141_13_gram73_right.bind (run row8141Orientation.signs 89 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b163714371807160714071549053403240a9b851b874a8509896b790b782b6b27661749864876481648062506276b14371b07160714071b197b194967461747491509193719071) = box8141_13_gram75_run64 :=
  run_from_eq row8141Orientation.signs 32 57 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b163714371807160714071549053403240a9b851b874a8509896b790b782b6b27661749864876481648062506276b14371b07160714071b197b194967461747491509193719071 box8141_13_gram75_run0_eq (run_from_eq row8141Orientation.signs 32 25 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b1637143718071 box8141_13_gram75_run32_eq (box8141_13_gram75_run64_eq))

def box8141_13_gram75 : Tree 12 := .close 89 0xa27121707210a1b872b621b6b2a5a29561748164926376b16371a271217072403240a9b874a896b7a1b572956194a18496746174986487648164926376b163714371407151907540324074a85198509896b792a5a285619496746174986487648164549353628062506276b163714371807160714071549053403240a9b851b874a8509896b790b782b6b27661749864876481648062506276b14371b07160714071b197b194967461747491509193719071
private theorem box8141_13_gram75_checked : box8141_13_gram75.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram75_run (by decide +kernel)

def box8141_13_gram73 : Tree 12 := .split 24 0x51b896b7619476b196b782b66194617476b196b78196b2766194617476b16370724096b7b197617476b1607140717031 1 9 (148291754345028) box8141_13_gram74 box8141_13_gram75
private theorem box8141_13_gram73_checked : box8141_13_gram73.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram73_run box8141_13_gram73_left_eq box8141_13_gram73_right_eq box8141_13_gram74_checked box8141_13_gram75_checked

private def box8141_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram72_right.bind (run row8141Orientation.signs 32 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5a285619461749864806276b196b78196b276617476b15091437163707240324051b896b790b7b19782b6b2769674617476b174914371b0719071607140717031))).map Grid.toRows)
private def box8141_13_gram76_run0 : Option (Grid 12) := box8141_13_gram76_run0Rows.map Grid.ofRows
private theorem box8141_13_gram76_run0_eq : (box8141_13_gram72_right.bind (run row8141Orientation.signs 32 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5a285619461749864806276b196b78196b276617476b15091437163707240324051b896b790b7b19782b6b2769674617476b174914371b0719071607140717031)) = box8141_13_gram76_run0 := by decide +kernel

private def box8141_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram76_run0.bind (run row8141Orientation.signs 21 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5))).map Grid.toRows)
private def box8141_13_gram76_run32 : Option (Grid 12) := box8141_13_gram76_run32Rows.map Grid.ofRows
private theorem box8141_13_gram76_run32_eq : (box8141_13_gram76_run0.bind (run row8141Orientation.signs 21 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5)) = box8141_13_gram76_run32 := by decide +kernel

private theorem box8141_13_gram76_run : box8141_13_gram72_right.bind (run row8141Orientation.signs 53 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5a285619461749864806276b196b78196b276617476b15091437163707240324051b896b790b7b19782b6b2769674617476b174914371b0719071607140717031) = box8141_13_gram76_run32 :=
  run_from_eq row8141Orientation.signs 32 21 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5a285619461749864806276b196b78196b276617476b15091437163707240324051b896b790b7b19782b6b2769674617476b174914371b0719071607140717031 box8141_13_gram76_run0_eq (box8141_13_gram76_run32_eq)

private def box8141_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram76_run32 0 0 1 9 (148291754345028) false).map Grid.toRows)
private def box8141_13_gram76_left : Option (Grid 12) := box8141_13_gram76_leftRows.map Grid.ofRows
private theorem box8141_13_gram76_left_eq : splitChild? row8141Orientation.signs box8141_13_gram76_run32 0 0 1 9 (148291754345028) false = box8141_13_gram76_left := by decide +kernel

private def box8141_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram76_run32 0 0 1 9 (148291754345028) true).map Grid.toRows)
private def box8141_13_gram76_right : Option (Grid 12) := box8141_13_gram76_rightRows.map Grid.ofRows
private theorem box8141_13_gram76_right_eq : splitChild? row8141Orientation.signs box8141_13_gram76_run32 0 0 1 9 (148291754345028) true = box8141_13_gram76_right := by decide +kernel

private def box8141_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram76_left.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b561946174986487648164549353628062506276b163716071534032406520509896b7b2766174986476b14371b19461949674a374617474918091937190719041))).map Grid.toRows)
private def box8141_13_gram77_run0 : Option (Grid 12) := box8141_13_gram77_run0Rows.map Grid.ofRows
private theorem box8141_13_gram77_run0_eq : (box8141_13_gram76_left.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b561946174986487648164549353628062506276b163716071534032406520509896b7b2766174986476b14371b19461949674a374617474918091937190719041)) = box8141_13_gram77_run0 := by decide +kernel

private def box8141_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram77_run0.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b5))).map Grid.toRows)
private def box8141_13_gram77_run32 : Option (Grid 12) := box8141_13_gram77_run32Rows.map Grid.ofRows
private theorem box8141_13_gram77_run32_eq : (box8141_13_gram77_run0.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b5)) = box8141_13_gram77_run32 := by decide +kernel

private def box8141_13_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram77_run32.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340))).map Grid.toRows)
private def box8141_13_gram77_run64 : Option (Grid 12) := box8141_13_gram77_run64Rows.map Grid.ofRows
private theorem box8141_13_gram77_run64_eq : (box8141_13_gram77_run32.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340)) = box8141_13_gram77_run64 := by decide +kernel

private def box8141_13_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram77_run64.bind (run row8141Orientation.signs 8 0xa684a671a470a170a1b8a486a684a052))).map Grid.toRows)
private def box8141_13_gram77_run96 : Option (Grid 12) := box8141_13_gram77_run96Rows.map Grid.ofRows
private theorem box8141_13_gram77_run96_eq : (box8141_13_gram77_run64.bind (run row8141Orientation.signs 8 0xa684a671a470a170a1b8a486a684a052)) = box8141_13_gram77_run96 := by decide +kernel

private theorem box8141_13_gram77_run : box8141_13_gram76_left.bind (run row8141Orientation.signs 104 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b561946174986487648164549353628062506276b163716071534032406520509896b7b2766174986476b14371b19461949674a374617474918091937190719041) = box8141_13_gram77_run96 :=
  run_from_eq row8141Orientation.signs 32 72 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b561946174986487648164549353628062506276b163716071534032406520509896b7b2766174986476b14371b19461949674a374617474918091937190719041 box8141_13_gram77_run0_eq (run_from_eq row8141Orientation.signs 32 40 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b5 box8141_13_gram77_run32_eq (run_from_eq row8141Orientation.signs 32 8 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340 box8141_13_gram77_run64_eq (box8141_13_gram77_run96_eq)))

def box8141_13_gram77 : Tree 12 := .close 104 0xa684a671a470a170a1b8a486a684a0525091ba71a671a271a071a1b8a486a1b5a68451b221705198a486b276b2a572a576b1a671a2712170754072a5619481645493a0735062a2716071217075405340a1b572a5a285a184617454935190754053405198509882b59864549380625062807160715340509896b7b276816454938062506276b1807160715340509882b561946174986487648164549353628062506276b163716071534032406520509896b7b2766174986476b14371b19461949674a374617474918091937190719041
private theorem box8141_13_gram77_checked : box8141_13_gram77.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram77_run (by decide +kernel)

private def box8141_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram76_right.bind (run row8141Orientation.signs 32 0xba52ba71a271b2612170a1b8a1b5b2a5a295729561748164924351b276b14371519021707540724081b951b874a85098b197b19461748764549374918091937190715340))).map Grid.toRows)
private def box8141_13_gram78_run0 : Option (Grid 12) := box8141_13_gram78_run0Rows.map Grid.ofRows
private theorem box8141_13_gram78_run0_eq : (box8141_13_gram76_right.bind (run row8141Orientation.signs 32 0xba52ba71a271b2612170a1b8a1b5b2a5a295729561748164924351b276b14371519021707540724081b951b874a85098b197b19461748764549374918091937190715340)) = box8141_13_gram78_run0 := by decide +kernel

private def box8141_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram78_run0.bind (run row8141Orientation.signs 2 0xba52ba71))).map Grid.toRows)
private def box8141_13_gram78_run32 : Option (Grid 12) := box8141_13_gram78_run32Rows.map Grid.ofRows
private theorem box8141_13_gram78_run32_eq : (box8141_13_gram78_run0.bind (run row8141Orientation.signs 2 0xba52ba71)) = box8141_13_gram78_run32 := by decide +kernel

private theorem box8141_13_gram78_run : box8141_13_gram76_right.bind (run row8141Orientation.signs 34 0xba52ba71a271b2612170a1b8a1b5b2a5a295729561748164924351b276b14371519021707540724081b951b874a85098b197b19461748764549374918091937190715340) = box8141_13_gram78_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0xba52ba71a271b2612170a1b8a1b5b2a5a295729561748164924351b276b14371519021707540724081b951b874a85098b197b19461748764549374918091937190715340 box8141_13_gram78_run0_eq (box8141_13_gram78_run32_eq)

def box8141_13_gram78 : Tree 12 := .close 34 0xba52ba71a271b2612170a1b8a1b5b2a5a295729561748164924351b276b14371519021707540724081b951b874a85098b197b19461748764549374918091937190715340
private theorem box8141_13_gram78_checked : box8141_13_gram78.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram78_run (by decide +kernel)

def box8141_13_gram76 : Tree 12 := .split 53 0x509880715490509872b6b276b2a592a5a2858764816453628062506276b1637180716071a9b882b5b2a5a285619461749864806276b196b78196b276617476b15091437163707240324051b896b790b7b19782b6b2769674617476b174914371b0719071607140717031 1 9 (148291754345028) box8141_13_gram77 box8141_13_gram78
private theorem box8141_13_gram76_checked : box8141_13_gram76.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram76_run box8141_13_gram76_left_eq box8141_13_gram76_right_eq box8141_13_gram77_checked box8141_13_gram78_checked

def box8141_13_gram72 : Tree 12 := .split 3 0xb194b471b194 1 7 (45612442535829) box8141_13_gram73 box8141_13_gram76
private theorem box8141_13_gram72_checked : box8141_13_gram72.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram72_run box8141_13_gram72_left_eq box8141_13_gram72_right_eq box8141_13_gram73_checked box8141_13_gram76_checked

private def box8141_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram71_right.bind (run row8141Orientation.signs 32 0xa486a684a486a684a486a684a486a671a1b592a5a9b851b8a2859864816476b196b782b6b276b1946374617476b1b491b194b47143716370b197b194a1747491))).map Grid.toRows)
private def box8141_13_gram79_run0 : Option (Grid 12) := box8141_13_gram79_run0Rows.map Grid.ofRows
private theorem box8141_13_gram79_run0_eq : (box8141_13_gram71_right.bind (run row8141Orientation.signs 32 0xa486a684a486a684a486a684a486a671a1b592a5a9b851b8a2859864816476b196b782b6b276b1946374617476b1b491b194b47143716370b197b194a1747491)) = box8141_13_gram79_run0 := by decide +kernel

private theorem box8141_13_gram79_run : box8141_13_gram71_right.bind (run row8141Orientation.signs 32 0xa486a684a486a684a486a684a486a671a1b592a5a9b851b8a2859864816476b196b782b6b276b1946374617476b1b491b194b47143716370b197b194a1747491) = box8141_13_gram79_run0 :=
  box8141_13_gram79_run0_eq

private def box8141_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram79_run0 0 0 1 7 (45612442535829) false).map Grid.toRows)
private def box8141_13_gram79_left : Option (Grid 12) := box8141_13_gram79_leftRows.map Grid.ofRows
private theorem box8141_13_gram79_left_eq : splitChild? row8141Orientation.signs box8141_13_gram79_run0 0 0 1 7 (45612442535829) false = box8141_13_gram79_left := by decide +kernel

private def box8141_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram79_run0 0 0 1 7 (45612442535829) true).map Grid.toRows)
private def box8141_13_gram79_right : Option (Grid 12) := box8141_13_gram79_rightRows.map Grid.ofRows
private theorem box8141_13_gram79_right_eq : splitChild? row8141Orientation.signs box8141_13_gram79_run0 0 0 1 7 (45612442535829) true = box8141_13_gram79_right := by decide +kernel

private def box8141_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram79_left.bind (run row8141Orientation.signs 32 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194a684967461749864876476b1a671b47143714071924074a8759896b790b7b197a486b194a6849674a1746174876476b17491a671b4719371b071907140717031))).map Grid.toRows)
private def box8141_13_gram80_run0 : Option (Grid 12) := box8141_13_gram80_run0Rows.map Grid.ofRows
private theorem box8141_13_gram80_run0_eq : (box8141_13_gram79_left.bind (run row8141Orientation.signs 32 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194a684967461749864876476b1a671b47143714071924074a8759896b790b7b197a486b194a6849674a1746174876476b17491a671b4719371b071907140717031)) = box8141_13_gram80_run0 := by decide +kernel

private def box8141_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram80_run0.bind (run row8141Orientation.signs 22 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194))).map Grid.toRows)
private def box8141_13_gram80_run32 : Option (Grid 12) := box8141_13_gram80_run32Rows.map Grid.ofRows
private theorem box8141_13_gram80_run32_eq : (box8141_13_gram80_run0.bind (run row8141Orientation.signs 22 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194)) = box8141_13_gram80_run32 := by decide +kernel

private theorem box8141_13_gram80_run : box8141_13_gram79_left.bind (run row8141Orientation.signs 54 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194a684967461749864876476b1a671b47143714071924074a8759896b790b7b197a486b194a6849674a1746174876476b17491a671b4719371b071907140717031) = box8141_13_gram80_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194a684967461749864876476b1a671b47143714071924074a8759896b790b7b197a486b194a6849674a1746174876476b17491a671b4719371b071907140717031 box8141_13_gram80_run0_eq (box8141_13_gram80_run32_eq)

def box8141_13_gram80 : Tree 12 := .close 54 0x72a882a7a28772b68276b2a5a295a2748764926376b16371a271217072403240a9b874a896b7a4867295b194a684967461749864876476b1a671b47143714071924074a8759896b790b7b197a486b194a6849674a1746174876476b17491a671b4719371b071907140717031
private theorem box8141_13_gram80_checked : box8141_13_gram80.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram80_run (by decide +kernel)

private def box8141_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram79_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram81_run0 : Option (Grid 12) := box8141_13_gram81_run0Rows.map Grid.ofRows
private theorem box8141_13_gram81_run0_eq : (box8141_13_gram79_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram81_run0 := by decide +kernel

private theorem box8141_13_gram81_run : box8141_13_gram79_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram81_run0 :=
  box8141_13_gram81_run0_eq

def box8141_13_gram81 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram81_checked : box8141_13_gram81.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram81_run (by decide +kernel)

def box8141_13_gram79 : Tree 12 := .split 32 0xa486a684a486a684a486a684a486a671a1b592a5a9b851b8a2859864816476b196b782b6b276b1946374617476b1b491b194b47143716370b197b194a1747491 1 7 (45612442535829) box8141_13_gram80 box8141_13_gram81
private theorem box8141_13_gram79_checked : box8141_13_gram79.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram79_run box8141_13_gram79_left_eq box8141_13_gram79_right_eq box8141_13_gram80_checked box8141_13_gram81_checked

def box8141_13_gram71 : Tree 12 := .split 20 0xb49696b776b1b194b49696b776b1b194b49696b776b1b194b470b062b0717240b197607140717031 1 9 (153241419878423) box8141_13_gram72 box8141_13_gram79
private theorem box8141_13_gram71_checked : box8141_13_gram71.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram71_run box8141_13_gram71_left_eq box8141_13_gram71_right_eq box8141_13_gram72_checked box8141_13_gram79_checked

def box8141_13_gram63 : Tree 12 := .split 1 0xb194 1 7 (39635725724662) box8141_13_gram64 box8141_13_gram71
theorem box8141_13_gram63_checked : box8141_13_gram63.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram63_run box8141_13_gram63_left_eq box8141_13_gram63_right_eq box8141_13_gram64_checked box8141_13_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
