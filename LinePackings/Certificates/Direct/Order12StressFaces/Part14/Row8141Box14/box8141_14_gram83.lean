module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_14_gram83_run : box8141_14_gram73_right.bind (run row8141Orientation.signs 0 0x0) = box8141_14_gram73_right :=
  run_from_zero row8141Orientation.signs 0 box8141_14_gram73_right

private def box8141_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram73_right 0 0 1 7 (40437787244052) false).map Grid.toRows)
private def box8141_14_gram83_left : Option (Grid 12) := box8141_14_gram83_leftRows.map Grid.ofRows
private theorem box8141_14_gram83_left_eq : splitChild? row8141Orientation.signs box8141_14_gram73_right 0 0 1 7 (40437787244052) false = box8141_14_gram83_left := by decide +kernel

private def box8141_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram73_right 0 0 1 7 (40437787244052) true).map Grid.toRows)
private def box8141_14_gram83_right : Option (Grid 12) := box8141_14_gram83_rightRows.map Grid.ofRows
private theorem box8141_14_gram83_right_eq : splitChild? row8141Orientation.signs box8141_14_gram73_right 0 0 1 7 (40437787244052) true = box8141_14_gram83_right := by decide +kernel

private def box8141_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram83_left.bind (run row8141Orientation.signs 4 0x2140b19740717031))).map Grid.toRows)
private def box8141_14_gram84_run0 : Option (Grid 12) := box8141_14_gram84_run0Rows.map Grid.ofRows
private theorem box8141_14_gram84_run0_eq : (box8141_14_gram83_left.bind (run row8141Orientation.signs 4 0x2140b19740717031)) = box8141_14_gram84_run0 := by decide +kernel

private theorem box8141_14_gram84_run : box8141_14_gram83_left.bind (run row8141Orientation.signs 4 0x2140b19740717031) = box8141_14_gram84_run0 :=
  box8141_14_gram84_run0_eq

private def box8141_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram84_run0 0 0 1 9 (153360216550787) false).map Grid.toRows)
private def box8141_14_gram84_left : Option (Grid 12) := box8141_14_gram84_leftRows.map Grid.ofRows
private theorem box8141_14_gram84_left_eq : splitChild? row8141Orientation.signs box8141_14_gram84_run0 0 0 1 9 (153360216550787) false = box8141_14_gram84_left := by decide +kernel

private def box8141_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram84_run0 0 0 1 9 (153360216550787) true).map Grid.toRows)
private def box8141_14_gram84_right : Option (Grid 12) := box8141_14_gram84_rightRows.map Grid.ofRows
private theorem box8141_14_gram84_right_eq : splitChild? row8141Orientation.signs box8141_14_gram84_run0 0 0 1 9 (153360216550787) true = box8141_14_gram84_right := by decide +kernel

private def box8141_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram84_left.bind (run row8141Orientation.signs 12 0x96b776b1b197b194617476b1b471b194b49696b776b1b194))).map Grid.toRows)
private def box8141_14_gram85_run0 : Option (Grid 12) := box8141_14_gram85_run0Rows.map Grid.ofRows
private theorem box8141_14_gram85_run0_eq : (box8141_14_gram84_left.bind (run row8141Orientation.signs 12 0x96b776b1b197b194617476b1b471b194b49696b776b1b194)) = box8141_14_gram85_run0 := by decide +kernel

private theorem box8141_14_gram85_run : box8141_14_gram84_left.bind (run row8141Orientation.signs 12 0x96b776b1b197b194617476b1b471b194b49696b776b1b194) = box8141_14_gram85_run0 :=
  box8141_14_gram85_run0_eq

private def box8141_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram85_run0 0 0 1 7 (34608074751381) false).map Grid.toRows)
private def box8141_14_gram85_left : Option (Grid 12) := box8141_14_gram85_leftRows.map Grid.ofRows
private theorem box8141_14_gram85_left_eq : splitChild? row8141Orientation.signs box8141_14_gram85_run0 0 0 1 7 (34608074751381) false = box8141_14_gram85_left := by decide +kernel

private def box8141_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram85_run0 0 0 1 7 (34608074751381) true).map Grid.toRows)
private def box8141_14_gram85_right : Option (Grid 12) := box8141_14_gram85_rightRows.map Grid.ofRows
private theorem box8141_14_gram85_right_eq : splitChild? row8141Orientation.signs box8141_14_gram85_run0 0 0 1 7 (34608074751381) true = box8141_14_gram85_right := by decide +kernel

private def box8141_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram85_left.bind (run row8141Orientation.signs 11 0x64a8a671a1b8a184816476b1b19781966194a1739671))).map Grid.toRows)
private def box8141_14_gram86_run0 : Option (Grid 12) := box8141_14_gram86_run0Rows.map Grid.ofRows
private theorem box8141_14_gram86_run0_eq : (box8141_14_gram85_left.bind (run row8141Orientation.signs 11 0x64a8a671a1b8a184816476b1b19781966194a1739671)) = box8141_14_gram86_run0 := by decide +kernel

private theorem box8141_14_gram86_run : box8141_14_gram85_left.bind (run row8141Orientation.signs 11 0x64a8a671a1b8a184816476b1b19781966194a1739671) = box8141_14_gram86_run0 :=
  box8141_14_gram86_run0_eq

def box8141_14_gram86 : Tree 12 := .close 11 0x64a8a671a1b8a184816476b1b19781966194a1739671
private theorem box8141_14_gram86_checked : box8141_14_gram86.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram86_run (by decide +kernel)

private def box8141_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram85_right.bind (run row8141Orientation.signs 32 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a872b6a486b2a576b1ba71a671a271724087b9a1b8a1b5a18481645198619498648164a07376b1967196b78196617496b176b151b9b19761946174749140717031))).map Grid.toRows)
private def box8141_14_gram87_run0 : Option (Grid 12) := box8141_14_gram87_run0Rows.map Grid.ofRows
private theorem box8141_14_gram87_run0_eq : (box8141_14_gram85_right.bind (run row8141Orientation.signs 32 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a872b6a486b2a576b1ba71a671a271724087b9a1b8a1b5a18481645198619498648164a07376b1967196b78196617496b176b151b9b19761946174749140717031)) = box8141_14_gram87_run0 := by decide +kernel

private def box8141_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram87_run0.bind (run row8141Orientation.signs 27 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a8))).map Grid.toRows)
private def box8141_14_gram87_run32 : Option (Grid 12) := box8141_14_gram87_run32Rows.map Grid.ofRows
private theorem box8141_14_gram87_run32_eq : (box8141_14_gram87_run0.bind (run row8141Orientation.signs 27 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a8)) = box8141_14_gram87_run32 := by decide +kernel

private theorem box8141_14_gram87_run : box8141_14_gram85_right.bind (run row8141Orientation.signs 59 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a872b6a486b2a576b1ba71a671a271724087b9a1b8a1b5a18481645198619498648164a07376b1967196b78196617496b176b151b9b19761946174749140717031) = box8141_14_gram87_run32 :=
  run_from_eq row8141Orientation.signs 32 27 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a872b6a486b2a576b1ba71a671a271724087b9a1b8a1b5a18481645198619498648164a07376b1967196b78196617496b176b151b9b19761946174749140717031 box8141_14_gram87_run0_eq (box8141_14_gram87_run32_eq)

def box8141_14_gram87 : Tree 12 := .close 59 0x10a7a176a684a174a074a06276b1a671a2716071a1702170724072b6a486b2a5a684a1746174a074a042ba71a671a271a071a1b874a872b6a486b2a576b1ba71a671a271724087b9a1b8a1b5a18481645198619498648164a07376b1967196b78196617496b176b151b9b19761946174749140717031
private theorem box8141_14_gram87_checked : box8141_14_gram87.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram87_run (by decide +kernel)

def box8141_14_gram85 : Tree 12 := .split 12 0x96b776b1b197b194617476b1b471b194b49696b776b1b194 1 7 (34608074751381) box8141_14_gram86 box8141_14_gram87
private theorem box8141_14_gram85_checked : box8141_14_gram85.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram85_run box8141_14_gram85_left_eq box8141_14_gram85_right_eq box8141_14_gram86_checked box8141_14_gram87_checked

private def box8141_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram84_right.bind (run row8141Orientation.signs 19 0x51b8b1946174816476b1617476b1b471b194b471b49696b776b1b194b49696b776b1b197b194))).map Grid.toRows)
private def box8141_14_gram88_run0 : Option (Grid 12) := box8141_14_gram88_run0Rows.map Grid.ofRows
private theorem box8141_14_gram88_run0_eq : (box8141_14_gram84_right.bind (run row8141Orientation.signs 19 0x51b8b1946174816476b1617476b1b471b194b471b49696b776b1b194b49696b776b1b197b194)) = box8141_14_gram88_run0 := by decide +kernel

private theorem box8141_14_gram88_run : box8141_14_gram84_right.bind (run row8141Orientation.signs 19 0x51b8b1946174816476b1617476b1b471b194b471b49696b776b1b194b49696b776b1b197b194) = box8141_14_gram88_run0 :=
  box8141_14_gram88_run0_eq

private def box8141_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram88_run0 0 0 1 7 (34608074751381) false).map Grid.toRows)
private def box8141_14_gram88_left : Option (Grid 12) := box8141_14_gram88_leftRows.map Grid.ofRows
private theorem box8141_14_gram88_left_eq : splitChild? row8141Orientation.signs box8141_14_gram88_run0 0 0 1 7 (34608074751381) false = box8141_14_gram88_left := by decide +kernel

private def box8141_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram88_run0 0 0 1 7 (34608074751381) true).map Grid.toRows)
private def box8141_14_gram88_right : Option (Grid 12) := box8141_14_gram88_rightRows.map Grid.ofRows
private theorem box8141_14_gram88_right_eq : splitChild? row8141Orientation.signs box8141_14_gram88_run0 0 0 1 7 (34608074751381) true = box8141_14_gram88_right := by decide +kernel

private def box8141_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram88_left.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a6846174816476b1a671b47196b7a486a1b5a684617476b1a67151b8a486a1b5b1946174816476b1a671b4717240723051b8b197a1b5b19461748164a17376b1b47140717031))).map Grid.toRows)
private def box8141_14_gram89_run0 : Option (Grid 12) := box8141_14_gram89_run0Rows.map Grid.ofRows
private theorem box8141_14_gram89_run0_eq : (box8141_14_gram88_left.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a6846174816476b1a671b47196b7a486a1b5a684617476b1a67151b8a486a1b5b1946174816476b1a671b4717240723051b8b197a1b5b19461748164a17376b1b47140717031)) = box8141_14_gram89_run0 := by decide +kernel

private def box8141_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram89_run0.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a68461748164))).map Grid.toRows)
private def box8141_14_gram89_run32 : Option (Grid 12) := box8141_14_gram89_run32Rows.map Grid.ofRows
private theorem box8141_14_gram89_run32_eq : (box8141_14_gram89_run0.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a68461748164)) = box8141_14_gram89_run32 := by decide +kernel

private def box8141_14_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram89_run32.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671))).map Grid.toRows)
private def box8141_14_gram89_run64 : Option (Grid 12) := box8141_14_gram89_run64Rows.map Grid.ofRows
private theorem box8141_14_gram89_run64_eq : (box8141_14_gram89_run32.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671)) = box8141_14_gram89_run64 := by decide +kernel

private def box8141_14_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram89_run64.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a240))).map Grid.toRows)
private def box8141_14_gram89_run96 : Option (Grid 12) := box8141_14_gram89_run96Rows.map Grid.ofRows
private theorem box8141_14_gram89_run96_eq : (box8141_14_gram89_run64.bind (run row8141Orientation.signs 32 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a240)) = box8141_14_gram89_run96 := by decide +kernel

private def box8141_14_gram89_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram89_run96.bind (run row8141Orientation.signs 1 0xa671))).map Grid.toRows)
private def box8141_14_gram89_run128 : Option (Grid 12) := box8141_14_gram89_run128Rows.map Grid.ofRows
private theorem box8141_14_gram89_run128_eq : (box8141_14_gram89_run96.bind (run row8141Orientation.signs 1 0xa671)) = box8141_14_gram89_run128 := by decide +kernel

private theorem box8141_14_gram89_run : box8141_14_gram88_left.bind (run row8141Orientation.signs 129 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a6846174816476b1a671b47196b7a486a1b5a684617476b1a67151b8a486a1b5b1946174816476b1a671b4717240723051b8b197a1b5b19461748164a17376b1b47140717031) = box8141_14_gram89_run128 :=
  run_from_eq row8141Orientation.signs 32 97 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a6846174816476b1a671b47196b7a486a1b5a684617476b1a67151b8a486a1b5b1946174816476b1a671b4717240723051b8b197a1b5b19461748164a17376b1b47140717031 box8141_14_gram89_run0_eq (run_from_eq row8141Orientation.signs 32 65 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a68461748164 box8141_14_gram89_run32_eq (run_from_eq row8141Orientation.signs 32 33 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671 box8141_14_gram89_run64_eq (run_from_eq row8141Orientation.signs 32 1 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a240 box8141_14_gram89_run96_eq (box8141_14_gram89_run128_eq))))

def box8141_14_gram89 : Tree 12 := .close 129 0xa671a621a1702130321021b6a176b2a5a295a6846184a06276b1a971a6716071ba61a170b198ba978196a486a176a29581a4a6846184a062a971a671a071a940a24096b790b78196a486a176a1b581a4a684a1746174a0749864b062a0626071a24051baa486b2a5a684a274a174a074a04276b1a671a486a1b5a684617476b1a671a27151baa1b896b7a486a1b5b194a684a1746174816476b1a671b4968196a486a1b5b194a684a174617476b1a67151b896b7b496a486a1b5b194a6846174816476b1a671b47196b7a486a1b5a684617476b1a67151b8a486a1b5b1946174816476b1a671b4717240723051b8b197a1b5b19461748164a17376b1b47140717031
private theorem box8141_14_gram89_checked : box8141_14_gram89.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram89_run (by decide +kernel)

private def box8141_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram88_right.bind (run row8141Orientation.signs 21 0xa486a684a486a684a486a684a486a684a486a671a1b576b151b8b1948164617476b1b471b197a1747491))).map Grid.toRows)
private def box8141_14_gram90_run0 : Option (Grid 12) := box8141_14_gram90_run0Rows.map Grid.ofRows
private theorem box8141_14_gram90_run0_eq : (box8141_14_gram88_right.bind (run row8141Orientation.signs 21 0xa486a684a486a684a486a684a486a684a486a671a1b576b151b8b1948164617476b1b471b197a1747491)) = box8141_14_gram90_run0 := by decide +kernel

private theorem box8141_14_gram90_run : box8141_14_gram88_right.bind (run row8141Orientation.signs 21 0xa486a684a486a684a486a684a486a684a486a671a1b576b151b8b1948164617476b1b471b197a1747491) = box8141_14_gram90_run0 :=
  box8141_14_gram90_run0_eq

private def box8141_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram90_run0 0 0 1 9 (158202399541597) false).map Grid.toRows)
private def box8141_14_gram90_left : Option (Grid 12) := box8141_14_gram90_leftRows.map Grid.ofRows
private theorem box8141_14_gram90_left_eq : splitChild? row8141Orientation.signs box8141_14_gram90_run0 0 0 1 9 (158202399541597) false = box8141_14_gram90_left := by decide +kernel

private def box8141_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram90_run0 0 0 1 9 (158202399541597) true).map Grid.toRows)
private def box8141_14_gram90_right : Option (Grid 12) := box8141_14_gram90_rightRows.map Grid.ofRows
private theorem box8141_14_gram90_right_eq : splitChild? row8141Orientation.signs box8141_14_gram90_run0 0 0 1 9 (158202399541597) true = box8141_14_gram90_right := by decide +kernel

private def box8141_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram90_left.bind (run row8141Orientation.signs 25 0x64a8a671a1b8819661949674a1746174816474a896b7a486a6846174876476b1a67174a8a486b194a684a174617487647491))).map Grid.toRows)
private def box8141_14_gram91_run0 : Option (Grid 12) := box8141_14_gram91_run0Rows.map Grid.ofRows
private theorem box8141_14_gram91_run0_eq : (box8141_14_gram90_left.bind (run row8141Orientation.signs 25 0x64a8a671a1b8819661949674a1746174816474a896b7a486a6846174876476b1a67174a8a486b194a684a174617487647491)) = box8141_14_gram91_run0 := by decide +kernel

private theorem box8141_14_gram91_run : box8141_14_gram90_left.bind (run row8141Orientation.signs 25 0x64a8a671a1b8819661949674a1746174816474a896b7a486a6846174876476b1a67174a8a486b194a684a174617487647491) = box8141_14_gram91_run0 :=
  box8141_14_gram91_run0_eq

def box8141_14_gram91 : Tree 12 := .close 25 0x64a8a671a1b8819661949674a1746174816474a896b7a486a6846174876476b1a67174a8a486b194a684a174617487647491
private theorem box8141_14_gram91_checked : box8141_14_gram91.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram91_run (by decide +kernel)

private def box8141_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram90_right.bind (run row8141Orientation.signs 8 0x917474a8876476b174a8b19787647491))).map Grid.toRows)
private def box8141_14_gram92_run0 : Option (Grid 12) := box8141_14_gram92_run0Rows.map Grid.ofRows
private theorem box8141_14_gram92_run0_eq : (box8141_14_gram90_right.bind (run row8141Orientation.signs 8 0x917474a8876476b174a8b19787647491)) = box8141_14_gram92_run0 := by decide +kernel

private theorem box8141_14_gram92_run : box8141_14_gram90_right.bind (run row8141Orientation.signs 8 0x917474a8876476b174a8b19787647491) = box8141_14_gram92_run0 :=
  box8141_14_gram92_run0_eq

def box8141_14_gram92 : Tree 12 := .close 8 0x917474a8876476b174a8b19787647491
private theorem box8141_14_gram92_checked : box8141_14_gram92.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram92_run (by decide +kernel)

def box8141_14_gram90 : Tree 12 := .split 21 0xa486a684a486a684a486a684a486a684a486a671a1b576b151b8b1948164617476b1b471b197a1747491 1 9 (158202399541597) box8141_14_gram91 box8141_14_gram92
private theorem box8141_14_gram90_checked : box8141_14_gram90.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram90_run box8141_14_gram90_left_eq box8141_14_gram90_right_eq box8141_14_gram91_checked box8141_14_gram92_checked

def box8141_14_gram88 : Tree 12 := .split 19 0x51b8b1946174816476b1617476b1b471b194b471b49696b776b1b194b49696b776b1b197b194 1 7 (34608074751381) box8141_14_gram89 box8141_14_gram90
private theorem box8141_14_gram88_checked : box8141_14_gram88.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram88_run box8141_14_gram88_left_eq box8141_14_gram88_right_eq box8141_14_gram89_checked box8141_14_gram90_checked

def box8141_14_gram84 : Tree 12 := .split 4 0x2140b19740717031 1 9 (153360216550787) box8141_14_gram85 box8141_14_gram88
private theorem box8141_14_gram84_checked : box8141_14_gram84.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram84_run box8141_14_gram84_left_eq box8141_14_gram84_right_eq box8141_14_gram85_checked box8141_14_gram88_checked

private def box8141_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram83_right.bind (run row8141Orientation.signs 17 0xb194b471b194b49696b776b1b194b470b071b194b470b062b071b197607140717031))).map Grid.toRows)
private def box8141_14_gram93_run0 : Option (Grid 12) := box8141_14_gram93_run0Rows.map Grid.ofRows
private theorem box8141_14_gram93_run0_eq : (box8141_14_gram83_right.bind (run row8141Orientation.signs 17 0xb194b471b194b49696b776b1b194b470b071b194b470b062b071b197607140717031)) = box8141_14_gram93_run0 := by decide +kernel

private theorem box8141_14_gram93_run : box8141_14_gram83_right.bind (run row8141Orientation.signs 17 0xb194b471b194b49696b776b1b194b470b071b194b470b062b071b197607140717031) = box8141_14_gram93_run0 :=
  box8141_14_gram93_run0_eq

private def box8141_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram93_run0 0 0 1 9 (153360216550787) false).map Grid.toRows)
private def box8141_14_gram93_left : Option (Grid 12) := box8141_14_gram93_leftRows.map Grid.ofRows
private theorem box8141_14_gram93_left_eq : splitChild? row8141Orientation.signs box8141_14_gram93_run0 0 0 1 9 (153360216550787) false = box8141_14_gram93_left := by decide +kernel

private def box8141_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram93_run0 0 0 1 9 (153360216550787) true).map Grid.toRows)
private def box8141_14_gram93_right : Option (Grid 12) := box8141_14_gram93_rightRows.map Grid.ofRows
private theorem box8141_14_gram93_right_eq : splitChild? row8141Orientation.signs box8141_14_gram93_run0 0 0 1 9 (153360216550787) true = box8141_14_gram93_right := by decide +kernel

private def box8141_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram93_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_14_gram94_run0 : Option (Grid 12) := box8141_14_gram94_run0Rows.map Grid.ofRows
private theorem box8141_14_gram94_run0_eq : (box8141_14_gram93_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_14_gram94_run0 := by decide +kernel

private theorem box8141_14_gram94_run : box8141_14_gram93_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_14_gram94_run0 :=
  box8141_14_gram94_run0_eq

private def box8141_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram94_run0 0 0 1 7 (46267499736723) false).map Grid.toRows)
private def box8141_14_gram94_left : Option (Grid 12) := box8141_14_gram94_leftRows.map Grid.ofRows
private theorem box8141_14_gram94_left_eq : splitChild? row8141Orientation.signs box8141_14_gram94_run0 0 0 1 7 (46267499736723) false = box8141_14_gram94_left := by decide +kernel

private def box8141_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram94_run0 0 0 1 7 (46267499736723) true).map Grid.toRows)
private def box8141_14_gram94_right : Option (Grid 12) := box8141_14_gram94_rightRows.map Grid.ofRows
private theorem box8141_14_gram94_right_eq : splitChild? row8141Orientation.signs box8141_14_gram94_run0 0 0 1 7 (46267499736723) true = box8141_14_gram94_right := by decide +kernel

private def box8141_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram94_left.bind (run row8141Orientation.signs 15 0x619451b896b78196806476b1b4716370724096b7b197617476b160717031))).map Grid.toRows)
private def box8141_14_gram95_run0 : Option (Grid 12) := box8141_14_gram95_run0Rows.map Grid.ofRows
private theorem box8141_14_gram95_run0_eq : (box8141_14_gram94_left.bind (run row8141Orientation.signs 15 0x619451b896b78196806476b1b4716370724096b7b197617476b160717031)) = box8141_14_gram95_run0 := by decide +kernel

private theorem box8141_14_gram95_run : box8141_14_gram94_left.bind (run row8141Orientation.signs 15 0x619451b896b78196806476b1b4716370724096b7b197617476b160717031) = box8141_14_gram95_run0 :=
  box8141_14_gram95_run0_eq

private def box8141_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram95_run0 0 0 1 9 (148518033559977) false).map Grid.toRows)
private def box8141_14_gram95_left : Option (Grid 12) := box8141_14_gram95_leftRows.map Grid.ofRows
private theorem box8141_14_gram95_left_eq : splitChild? row8141Orientation.signs box8141_14_gram95_run0 0 0 1 9 (148518033559977) false = box8141_14_gram95_left := by decide +kernel

private def box8141_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram95_run0 0 0 1 9 (148518033559977) true).map Grid.toRows)
private def box8141_14_gram95_right : Option (Grid 12) := box8141_14_gram95_rightRows.map Grid.ofRows
private theorem box8141_14_gram95_right_eq : splitChild? row8141Orientation.signs box8141_14_gram95_run0 0 0 1 9 (148518033559977) true = box8141_14_gram95_right := by decide +kernel

private def box8141_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram95_left.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba716371a2712170a9b8a1b896b7b276a1b572956194617498648164926376b1967163717240324074a87598519896b7a184617498648764816476b143714071b19761949674617474919371))).map Grid.toRows)
private def box8141_14_gram96_run0 : Option (Grid 12) := box8141_14_gram96_run0Rows.map Grid.ofRows
private theorem box8141_14_gram96_run0_eq : (box8141_14_gram95_left.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba716371a2712170a9b8a1b896b7b276a1b572956194617498648164926376b1967163717240324074a87598519896b7a184617498648764816476b143714071b19761949674617474919371)) = box8141_14_gram96_run0 := by decide +kernel

private def box8141_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram96_run0.bind (run row8141Orientation.signs 9 0xb2a5a2959263ba716371a2712170a9b8a1b8))).map Grid.toRows)
private def box8141_14_gram96_run32 : Option (Grid 12) := box8141_14_gram96_run32Rows.map Grid.ofRows
private theorem box8141_14_gram96_run32_eq : (box8141_14_gram96_run0.bind (run row8141Orientation.signs 9 0xb2a5a2959263ba716371a2712170a9b8a1b8)) = box8141_14_gram96_run32 := by decide +kernel

private theorem box8141_14_gram96_run : box8141_14_gram95_left.bind (run row8141Orientation.signs 41 0xb2a5a2959263ba716371a2712170a9b8a1b896b7b276a1b572956194617498648164926376b1967163717240324074a87598519896b7a184617498648764816476b143714071b19761949674617474919371) = box8141_14_gram96_run32 :=
  run_from_eq row8141Orientation.signs 32 9 0xb2a5a2959263ba716371a2712170a9b8a1b896b7b276a1b572956194617498648164926376b1967163717240324074a87598519896b7a184617498648764816476b143714071b19761949674617474919371 box8141_14_gram96_run0_eq (box8141_14_gram96_run32_eq)

def box8141_14_gram96 : Tree 12 := .close 41 0xb2a5a2959263ba716371a2712170a9b8a1b896b7b276a1b572956194617498648164926376b1967163717240324074a87598519896b7a184617498648764816476b143714071b19761949674617474919371
private theorem box8141_14_gram96_checked : box8141_14_gram96.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram96_run (by decide +kernel)

private def box8141_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram95_right.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b7827661949674617498648764806276b14371807140715490724051b874a896b790b78276617487648164506276b1b07160714071b197b194967461747491509193719071))).map Grid.toRows)
private def box8141_14_gram97_run0 : Option (Grid 12) := box8141_14_gram97_run0Rows.map Grid.ofRows
private theorem box8141_14_gram97_run0_eq : (box8141_14_gram95_right.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b7827661949674617498648764806276b14371807140715490724051b874a896b790b78276617487648164506276b1b07160714071b197b194967461747491509193719071)) = box8141_14_gram97_run0 := by decide +kernel

private def box8141_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram97_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b782766194))).map Grid.toRows)
private def box8141_14_gram97_run32 : Option (Grid 12) := box8141_14_gram97_run32Rows.map Grid.ofRows
private theorem box8141_14_gram97_run32_eq : (box8141_14_gram97_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b782766194)) = box8141_14_gram97_run32 := by decide +kernel

private def box8141_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram97_run32.bind (run row8141Orientation.signs 22 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371))).map Grid.toRows)
private def box8141_14_gram97_run64 : Option (Grid 12) := box8141_14_gram97_run64Rows.map Grid.ofRows
private theorem box8141_14_gram97_run64_eq : (box8141_14_gram97_run32.bind (run row8141Orientation.signs 22 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371)) = box8141_14_gram97_run64 := by decide +kernel

private theorem box8141_14_gram97_run : box8141_14_gram95_right.bind (run row8141Orientation.signs 86 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b7827661949674617498648764806276b14371807140715490724051b874a896b790b78276617487648164506276b1b07160714071b197b194967461747491509193719071) = box8141_14_gram97_run64 :=
  run_from_eq row8141Orientation.signs 32 54 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b7827661949674617498648764806276b14371807140715490724051b874a896b790b78276617487648164506276b1b07160714071b197b194967461747491509193719071 box8141_14_gram97_run0_eq (run_from_eq row8141Orientation.signs 32 22 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b782766194 box8141_14_gram97_run32_eq (box8141_14_gram97_run64_eq))

def box8141_14_gram97 : Tree 12 := .close 86 0xb2a5a2959263ba71a9716371a271b26121703240a1b896b7a1b572956194a184967461748164926376b16371437140717540324074a85198509896b792a5a28561949674617498648764549353628062506276b1637143716071407153403240a9b874a8509896b7827661949674617498648764806276b14371807140715490724051b874a896b790b78276617487648164506276b1b07160714071b197b194967461747491509193719071
private theorem box8141_14_gram97_checked : box8141_14_gram97.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram97_run (by decide +kernel)

def box8141_14_gram95 : Tree 12 := .split 15 0x619451b896b78196806476b1b4716370724096b7b197617476b160717031 1 9 (148518033559977) box8141_14_gram96 box8141_14_gram97
private theorem box8141_14_gram95_checked : box8141_14_gram95.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram95_run box8141_14_gram95_left_eq box8141_14_gram95_right_eq box8141_14_gram96_checked box8141_14_gram97_checked

private def box8141_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram94_right.bind (run row8141Orientation.signs 18 0x90b78196a073506276b15091b0716071637051b896b7b197617476b17491907160717031))).map Grid.toRows)
private def box8141_14_gram98_run0 : Option (Grid 12) := box8141_14_gram98_run0Rows.map Grid.ofRows
private theorem box8141_14_gram98_run0_eq : (box8141_14_gram94_right.bind (run row8141Orientation.signs 18 0x90b78196a073506276b15091b0716071637051b896b7b197617476b17491907160717031)) = box8141_14_gram98_run0 := by decide +kernel

private theorem box8141_14_gram98_run : box8141_14_gram94_right.bind (run row8141Orientation.signs 18 0x90b78196a073506276b15091b0716071637051b896b7b197617476b17491907160717031) = box8141_14_gram98_run0 :=
  box8141_14_gram98_run0_eq

private def box8141_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram98_run0 0 0 1 9 (148518033559977) false).map Grid.toRows)
private def box8141_14_gram98_left : Option (Grid 12) := box8141_14_gram98_leftRows.map Grid.ofRows
private theorem box8141_14_gram98_left_eq : splitChild? row8141Orientation.signs box8141_14_gram98_run0 0 0 1 9 (148518033559977) false = box8141_14_gram98_left := by decide +kernel

private def box8141_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram98_run0 0 0 1 9 (148518033559977) true).map Grid.toRows)
private def box8141_14_gram98_right : Option (Grid 12) := box8141_14_gram98_rightRows.map Grid.ofRows
private theorem box8141_14_gram98_right_eq : splitChild? row8141Orientation.signs box8141_14_gram98_run0 0 0 1 9 (148518033559977) true = box8141_14_gram98_right := by decide +kernel

private def box8141_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram98_left.bind (run row8141Orientation.signs 28 0x50986194807196b76174816476b16194617498645490b370324096b78062506276b14371b07160714071b1946194967461748764b4917491))).map Grid.toRows)
private def box8141_14_gram99_run0 : Option (Grid 12) := box8141_14_gram99_run0Rows.map Grid.ofRows
private theorem box8141_14_gram99_run0_eq : (box8141_14_gram98_left.bind (run row8141Orientation.signs 28 0x50986194807196b76174816476b16194617498645490b370324096b78062506276b14371b07160714071b1946194967461748764b4917491)) = box8141_14_gram99_run0 := by decide +kernel

private theorem box8141_14_gram99_run : box8141_14_gram98_left.bind (run row8141Orientation.signs 28 0x50986194807196b76174816476b16194617498645490b370324096b78062506276b14371b07160714071b1946194967461748764b4917491) = box8141_14_gram99_run0 :=
  box8141_14_gram99_run0_eq

private def box8141_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram99_run0 0 0 1 7 (49182355983059) false).map Grid.toRows)
private def box8141_14_gram99_left : Option (Grid 12) := box8141_14_gram99_leftRows.map Grid.ofRows
private theorem box8141_14_gram99_left_eq : splitChild? row8141Orientation.signs box8141_14_gram99_run0 0 0 1 7 (49182355983059) false = box8141_14_gram99_left := by decide +kernel

private def box8141_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram99_run0 0 0 1 7 (49182355983059) true).map Grid.toRows)
private def box8141_14_gram99_right : Option (Grid 12) := box8141_14_gram99_rightRows.map Grid.ofRows
private theorem box8141_14_gram99_right_eq : splitChild? row8141Orientation.signs box8141_14_gram99_run0 0 0 1 7 (49182355983059) true = box8141_14_gram99_right := by decide +kernel

private def box8141_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram99_left.bind (run row8141Orientation.signs 32 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b07180716071407151907540324051b874a8509896b793b790b7b19796746174876454935362506276b17491b371937163714371b071907160714071703153406520))).map Grid.toRows)
private def box8141_14_gram100_run0 : Option (Grid 12) := box8141_14_gram100_run0Rows.map Grid.ofRows
private theorem box8141_14_gram100_run0_eq : (box8141_14_gram99_left.bind (run row8141Orientation.signs 32 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b07180716071407151907540324051b874a8509896b793b790b7b19796746174876454935362506276b17491b371937163714371b071907160714071703153406520)) = box8141_14_gram100_run0 := by decide +kernel

private def box8141_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram100_run0.bind (run row8141Orientation.signs 32 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b071))).map Grid.toRows)
private def box8141_14_gram100_run32 : Option (Grid 12) := box8141_14_gram100_run32Rows.map Grid.ofRows
private theorem box8141_14_gram100_run32_eq : (box8141_14_gram100_run0.bind (run row8141Orientation.signs 32 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b071)) = box8141_14_gram100_run32 := by decide +kernel

private def box8141_14_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram100_run32.bind (run row8141Orientation.signs 12 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a184))).map Grid.toRows)
private def box8141_14_gram100_run64 : Option (Grid 12) := box8141_14_gram100_run64Rows.map Grid.ofRows
private theorem box8141_14_gram100_run64_eq : (box8141_14_gram100_run32.bind (run row8141Orientation.signs 12 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a184)) = box8141_14_gram100_run64 := by decide +kernel

private theorem box8141_14_gram100_run : box8141_14_gram99_left.bind (run row8141Orientation.signs 76 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b07180716071407151907540324051b874a8509896b793b790b7b19796746174876454935362506276b17491b371937163714371b071907160714071703153406520) = box8141_14_gram100_run64 :=
  run_from_eq row8141Orientation.signs 32 44 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b07180716071407151907540324051b874a8509896b793b790b7b19796746174876454935362506276b17491b371937163714371b071907160714071703153406520 box8141_14_gram100_run0_eq (run_from_eq row8141Orientation.signs 32 12 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b071 box8141_14_gram100_run32_eq (box8141_14_gram100_run64_eq))

def box8141_14_gram100 : Tree 12 := .close 76 0xba52ba71a271b261a1702170a1b872b6a1b5b2a5a295a18461748164a073926351b2a0526371a271b26121707240a9b874a8509896b790b7a387a1b572956194a374617498648764836492639243506276b163714371b07180716071407151907540324051b874a8509896b793b790b7b19796746174876454935362506276b17491b371937163714371b071907160714071703153406520
private theorem box8141_14_gram100_checked : box8141_14_gram100.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram100_run (by decide +kernel)

private def box8141_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram99_right.bind (run row8141Orientation.signs 30 0x2195924351b2b261519021707240324090b7729561749243506243717540324074a887645493536276b1749193716371437190716071407170315340))).map Grid.toRows)
private def box8141_14_gram101_run0 : Option (Grid 12) := box8141_14_gram101_run0Rows.map Grid.ofRows
private theorem box8141_14_gram101_run0_eq : (box8141_14_gram99_right.bind (run row8141Orientation.signs 30 0x2195924351b2b261519021707240324090b7729561749243506243717540324074a887645493536276b1749193716371437190716071407170315340)) = box8141_14_gram101_run0 := by decide +kernel

private theorem box8141_14_gram101_run : box8141_14_gram99_right.bind (run row8141Orientation.signs 30 0x2195924351b2b261519021707240324090b7729561749243506243717540324074a887645493536276b1749193716371437190716071407170315340) = box8141_14_gram101_run0 :=
  box8141_14_gram101_run0_eq

def box8141_14_gram101 : Tree 12 := .close 30 0x2195924351b2b261519021707240324090b7729561749243506243717540324074a887645493536276b1749193716371437190716071407170315340
private theorem box8141_14_gram101_checked : box8141_14_gram101.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram101_run (by decide +kernel)

def box8141_14_gram99 : Tree 12 := .split 28 0x50986194807196b76174816476b16194617498645490b370324096b78062506276b14371b07160714071b1946194967461748764b4917491 1 7 (49182355983059) box8141_14_gram100 box8141_14_gram101
private theorem box8141_14_gram99_checked : box8141_14_gram99.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram99_run box8141_14_gram99_left_eq box8141_14_gram99_right_eq box8141_14_gram100_checked box8141_14_gram101_checked

private def box8141_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram98_right.bind (run row8141Orientation.signs 32 0xa095506265b1a971a0716071519051baa1b8509890b78076a1b580956174986487648164a043506296b176b150914371b07180716071519081b951b874a8b197a487b1949674a37461748764b49174919071))).map Grid.toRows)
private def box8141_14_gram102_run0 : Option (Grid 12) := box8141_14_gram102_run0Rows.map Grid.ofRows
private theorem box8141_14_gram102_run0_eq : (box8141_14_gram98_right.bind (run row8141Orientation.signs 32 0xa095506265b1a971a0716071519051baa1b8509890b78076a1b580956174986487648164a043506296b176b150914371b07180716071519081b951b874a8b197a487b1949674a37461748764b49174919071)) = box8141_14_gram102_run0 := by decide +kernel

private def box8141_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram102_run0.bind (run row8141Orientation.signs 9 0xa095506265b1a971a0716071519051baa1b8))).map Grid.toRows)
private def box8141_14_gram102_run32 : Option (Grid 12) := box8141_14_gram102_run32Rows.map Grid.ofRows
private theorem box8141_14_gram102_run32_eq : (box8141_14_gram102_run0.bind (run row8141Orientation.signs 9 0xa095506265b1a971a0716071519051baa1b8)) = box8141_14_gram102_run32 := by decide +kernel

private theorem box8141_14_gram102_run : box8141_14_gram98_right.bind (run row8141Orientation.signs 41 0xa095506265b1a971a0716071519051baa1b8509890b78076a1b580956174986487648164a043506296b176b150914371b07180716071519081b951b874a8b197a487b1949674a37461748764b49174919071) = box8141_14_gram102_run32 :=
  run_from_eq row8141Orientation.signs 32 9 0xa095506265b1a971a0716071519051baa1b8509890b78076a1b580956174986487648164a043506296b176b150914371b07180716071519081b951b874a8b197a487b1949674a37461748764b49174919071 box8141_14_gram102_run0_eq (box8141_14_gram102_run32_eq)

def box8141_14_gram102 : Tree 12 := .close 41 0xa095506265b1a971a0716071519051baa1b8509890b78076a1b580956174986487648164a043506296b176b150914371b07180716071519081b951b874a8b197a487b1949674a37461748764b49174919071
private theorem box8141_14_gram102_checked : box8141_14_gram102.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram102_run (by decide +kernel)

def box8141_14_gram98 : Tree 12 := .split 18 0x90b78196a073506276b15091b0716071637051b896b7b197617476b17491907160717031 1 9 (148518033559977) box8141_14_gram99 box8141_14_gram102
private theorem box8141_14_gram98_checked : box8141_14_gram98.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram98_run box8141_14_gram98_left_eq box8141_14_gram98_right_eq box8141_14_gram99_checked box8141_14_gram102_checked

def box8141_14_gram94 : Tree 12 := .split 1 0xb194 1 7 (46267499736723) box8141_14_gram95 box8141_14_gram98
private theorem box8141_14_gram94_checked : box8141_14_gram94.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram94_run box8141_14_gram94_left_eq box8141_14_gram94_right_eq box8141_14_gram95_checked box8141_14_gram98_checked

private def box8141_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram93_right.bind (run row8141Orientation.signs 32 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a861748764816476b1437174a882766174876476b174a86174876476b1724074a8b1946174876476b1b491b194617476b1b491b197b194617476b17491b4719071))).map Grid.toRows)
private def box8141_14_gram103_run0 : Option (Grid 12) := box8141_14_gram103_run0Rows.map Grid.ofRows
private theorem box8141_14_gram103_run0_eq : (box8141_14_gram93_right.bind (run row8141Orientation.signs 32 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a861748764816476b1437174a882766174876476b174a86174876476b1724074a8b1946174876476b1b491b194617476b1b491b197b194617476b17491b4719071)) = box8141_14_gram103_run0 := by decide +kernel

private def box8141_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram103_run0.bind (run row8141Orientation.signs 31 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a8))).map Grid.toRows)
private def box8141_14_gram103_run32 : Option (Grid 12) := box8141_14_gram103_run32Rows.map Grid.ofRows
private theorem box8141_14_gram103_run32_eq : (box8141_14_gram103_run0.bind (run row8141Orientation.signs 31 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a8)) = box8141_14_gram103_run32 := by decide +kernel

private theorem box8141_14_gram103_run : box8141_14_gram93_right.bind (run row8141Orientation.signs 63 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a861748764816476b1437174a882766174876476b174a86174876476b1724074a8b1946174876476b1b491b194617476b1b491b197b194617476b17491b4719071) = box8141_14_gram103_run32 :=
  run_from_eq row8141Orientation.signs 32 31 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a861748764816476b1437174a882766174876476b174a86174876476b1724074a8b1946174876476b1b491b194617476b1b491b197b194617476b17491b4719071 box8141_14_gram103_run0_eq (box8141_14_gram103_run32_eq)

def box8141_14_gram103 : Tree 12 := .close 63 0x703170212170712072b621b6b2a5a29561949674a971a271924072402130a1b874a8819772b6a1b5b2a5a285a17490748764816476b14071324051b874a861748764816476b1437174a882766174876476b174a86174876476b1724074a8b1946174876476b1b491b194617476b1b491b197b194617476b17491b4719071
private theorem box8141_14_gram103_checked : box8141_14_gram103.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram103_run (by decide +kernel)

def box8141_14_gram93 : Tree 12 := .split 17 0xb194b471b194b49696b776b1b194b470b071b194b470b062b071b197607140717031 1 9 (153360216550787) box8141_14_gram94 box8141_14_gram103
private theorem box8141_14_gram93_checked : box8141_14_gram93.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram93_run box8141_14_gram93_left_eq box8141_14_gram93_right_eq box8141_14_gram94_checked box8141_14_gram103_checked

def box8141_14_gram83 : Tree 12 := .split 0 0x0 1 7 (40437787244052) box8141_14_gram84 box8141_14_gram93
theorem box8141_14_gram83_checked : box8141_14_gram83.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram83_run box8141_14_gram83_left_eq box8141_14_gram83_right_eq box8141_14_gram84_checked box8141_14_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
