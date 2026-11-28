module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram95_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_15_gram96_run0 : Option (Grid 12) := box8141_15_gram96_run0Rows.map Grid.ofRows
private theorem box8141_15_gram96_run0_eq : (box8141_15_gram95_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_15_gram96_run0 := by decide +kernel

private theorem box8141_15_gram96_run : box8141_15_gram95_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_15_gram96_run0 :=
  box8141_15_gram96_run0_eq

private def box8141_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram96_run0 0 0 1 7 (41234037614814) false).map Grid.toRows)
private def box8141_15_gram96_left : Option (Grid 12) := box8141_15_gram96_leftRows.map Grid.ofRows
private theorem box8141_15_gram96_left_eq : splitChild? row8141Orientation.signs box8141_15_gram96_run0 0 0 1 7 (41234037614814) false = box8141_15_gram96_left := by decide +kernel

private def box8141_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram96_run0 0 0 1 7 (41234037614814) true).map Grid.toRows)
private def box8141_15_gram96_right : Option (Grid 12) := box8141_15_gram96_rightRows.map Grid.ofRows
private theorem box8141_15_gram96_right_eq : splitChild? row8141Orientation.signs box8141_15_gram96_run0 0 0 1 7 (41234037614814) true = box8141_15_gram96_right := by decide +kernel

private def box8141_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram96_left.bind (run row8141Orientation.signs 32 0x64a8a67176b9a1b896b7b896b196a1b56194a18498648164967176b9519896b78194619498648164967176b996b76194967176b996b76194967176b996b796b176b151b9b197))).map Grid.toRows)
private def box8141_15_gram97_run0 : Option (Grid 12) := box8141_15_gram97_run0Rows.map Grid.ofRows
private theorem box8141_15_gram97_run0_eq : (box8141_15_gram96_left.bind (run row8141Orientation.signs 32 0x64a8a67176b9a1b896b7b896b196a1b56194a18498648164967176b9519896b78194619498648164967176b996b76194967176b996b76194967176b996b796b176b151b9b197)) = box8141_15_gram97_run0 := by decide +kernel

private def box8141_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram97_run0.bind (run row8141Orientation.signs 3 0x64a8a67176b9))).map Grid.toRows)
private def box8141_15_gram97_run32 : Option (Grid 12) := box8141_15_gram97_run32Rows.map Grid.ofRows
private theorem box8141_15_gram97_run32_eq : (box8141_15_gram97_run0.bind (run row8141Orientation.signs 3 0x64a8a67176b9)) = box8141_15_gram97_run32 := by decide +kernel

private theorem box8141_15_gram97_run : box8141_15_gram96_left.bind (run row8141Orientation.signs 35 0x64a8a67176b9a1b896b7b896b196a1b56194a18498648164967176b9519896b78194619498648164967176b996b76194967176b996b76194967176b996b796b176b151b9b197) = box8141_15_gram97_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x64a8a67176b9a1b896b7b896b196a1b56194a18498648164967176b9519896b78194619498648164967176b996b76194967176b996b76194967176b996b796b176b151b9b197 box8141_15_gram97_run0_eq (box8141_15_gram97_run32_eq)

def box8141_15_gram97 : Tree 12 := .close 35 0x64a8a67176b9a1b896b7b896b196a1b56194a18498648164967176b9519896b78194619498648164967176b996b76194967176b996b76194967176b996b796b176b151b9b197
private theorem box8141_15_gram97_checked : box8141_15_gram97.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram97_run (by decide +kernel)

private def box8141_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram96_right.bind (run row8141Orientation.signs 4 0x6370b06260717031))).map Grid.toRows)
private def box8141_15_gram98_run0 : Option (Grid 12) := box8141_15_gram98_run0Rows.map Grid.ofRows
private theorem box8141_15_gram98_run0_eq : (box8141_15_gram96_right.bind (run row8141Orientation.signs 4 0x6370b06260717031)) = box8141_15_gram98_run0 := by decide +kernel

private theorem box8141_15_gram98_run : box8141_15_gram96_right.bind (run row8141Orientation.signs 4 0x6370b06260717031) = box8141_15_gram98_run0 :=
  box8141_15_gram98_run0_eq

private def box8141_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram98_run0 0 0 1 9 (134560222657433) false).map Grid.toRows)
private def box8141_15_gram98_left : Option (Grid 12) := box8141_15_gram98_leftRows.map Grid.ofRows
private theorem box8141_15_gram98_left_eq : splitChild? row8141Orientation.signs box8141_15_gram98_run0 0 0 1 9 (134560222657433) false = box8141_15_gram98_left := by decide +kernel

private def box8141_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram98_run0 0 0 1 9 (134560222657433) true).map Grid.toRows)
private def box8141_15_gram98_right : Option (Grid 12) := box8141_15_gram98_rightRows.map Grid.ofRows
private theorem box8141_15_gram98_right_eq : splitChild? row8141Orientation.signs box8141_15_gram98_run0 0 0 1 9 (134560222657433) true = box8141_15_gram98_right := by decide +kernel

private def box8141_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram98_left.bind (run row8141Orientation.signs 32 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b896b7a487b276a1b56194a18481649671213087b976b9519896b78194619463749864816496717240324076b996b7617496b176b14371407151b9b197b1947491))).map Grid.toRows)
private def box8141_15_gram99_run0 : Option (Grid 12) := box8141_15_gram99_run0Rows.map Grid.ofRows
private theorem box8141_15_gram99_run0_eq : (box8141_15_gram98_left.bind (run row8141Orientation.signs 32 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b896b7a487b276a1b56194a18481649671213087b976b9519896b78194619463749864816496717240324076b996b7617496b176b14371407151b9b197b1947491)) = box8141_15_gram99_run0 := by decide +kernel

private def box8141_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram99_run0.bind (run row8141Orientation.signs 32 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b8))).map Grid.toRows)
private def box8141_15_gram99_run32 : Option (Grid 12) := box8141_15_gram99_run32Rows.map Grid.ofRows
private theorem box8141_15_gram99_run32_eq : (box8141_15_gram99_run0.bind (run row8141Orientation.signs 32 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b8)) = box8141_15_gram99_run32 := by decide +kernel

private def box8141_15_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram99_run32.bind (run row8141Orientation.signs 7 0xa29792b672b6b296a986b276b2a5))).map Grid.toRows)
private def box8141_15_gram99_run64 : Option (Grid 12) := box8141_15_gram99_run64Rows.map Grid.ofRows
private theorem box8141_15_gram99_run64_eq : (box8141_15_gram99_run32.bind (run row8141Orientation.signs 7 0xa29792b672b6b296a986b276b2a5)) = box8141_15_gram99_run64 := by decide +kernel

private theorem box8141_15_gram99_run : box8141_15_gram98_left.bind (run row8141Orientation.signs 71 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b896b7a487b276a1b56194a18481649671213087b976b9519896b78194619463749864816496717240324076b996b7617496b176b14371407151b9b197b1947491) = box8141_15_gram99_run64 :=
  run_from_eq row8141Orientation.signs 32 39 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b896b7a487b276a1b56194a18481649671213087b976b9519896b78194619463749864816496717240324076b996b7617496b176b14371407151b9b197b1947491 box8141_15_gram99_run0_eq (run_from_eq row8141Orientation.signs 32 7 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b8 box8141_15_gram99_run32_eq (box8141_15_gram99_run64_eq))

def box8141_15_gram99 : Tree 12 := .close 71 0xa29792b672b6b296a986b276b2a592a5a295a684a974a27498649263a67196716371724076b974b9a9b8a1b874a896b772b6b896b496b196a486b2a56194a68498648764a2b1a671967176b9a1b896b7a487b276a1b56194a18481649671213087b976b9519896b78194619463749864816496717240324076b996b7617496b176b14371407151b9b197b1947491
private theorem box8141_15_gram99_checked : box8141_15_gram99.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram99_run (by decide +kernel)

private theorem box8141_15_gram100_run : box8141_15_gram98_right.bind (run row8141Orientation.signs 0 0x0) = box8141_15_gram98_right :=
  run_from_zero row8141Orientation.signs 0 box8141_15_gram98_right

private def box8141_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram98_right 0 0 1 7 (46912870445420) false).map Grid.toRows)
private def box8141_15_gram100_left : Option (Grid 12) := box8141_15_gram100_leftRows.map Grid.ofRows
private theorem box8141_15_gram100_left_eq : splitChild? row8141Orientation.signs box8141_15_gram98_right 0 0 1 7 (46912870445420) false = box8141_15_gram100_left := by decide +kernel

private def box8141_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram98_right 0 0 1 7 (46912870445420) true).map Grid.toRows)
private def box8141_15_gram100_right : Option (Grid 12) := box8141_15_gram100_rightRows.map Grid.ofRows
private theorem box8141_15_gram100_right_eq : splitChild? row8141Orientation.signs box8141_15_gram98_right 0 0 1 7 (46912870445420) true = box8141_15_gram100_right := by decide +kernel

private def box8141_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram100_left.bind (run row8141Orientation.signs 32 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8519896b78196827661946174986487648164806476b196b76174a07396b176b1907190417240213051b9b197b1944071b4703240b09774914371907140717031))).map Grid.toRows)
private def box8141_15_gram101_run0 : Option (Grid 12) := box8141_15_gram101_run0Rows.map Grid.ofRows
private theorem box8141_15_gram101_run0_eq : (box8141_15_gram100_left.bind (run row8141Orientation.signs 32 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8519896b78196827661946174986487648164806476b196b76174a07396b176b1907190417240213051b9b197b1944071b4703240b09774914371907140717031)) = box8141_15_gram101_run0 := by decide +kernel

private def box8141_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram101_run0.bind (run row8141Orientation.signs 32 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8))).map Grid.toRows)
private def box8141_15_gram101_run32 : Option (Grid 12) := box8141_15_gram101_run32Rows.map Grid.ofRows
private theorem box8141_15_gram101_run32_eq : (box8141_15_gram101_run0.bind (run row8141Orientation.signs 32 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8)) = box8141_15_gram101_run32 := by decide +kernel

private theorem box8141_15_gram101_run : box8141_15_gram100_left.bind (run row8141Orientation.signs 64 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8519896b78196827661946174986487648164806476b196b76174a07396b176b1907190417240213051b9b197b1944071b4703240b09774914371907140717031) = box8141_15_gram101_run32 :=
  run_from_eq row8141Orientation.signs 32 32 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8519896b78196827661946174986487648164806476b196b76174a07396b176b1907190417240213051b9b197b1944071b4703240b09774914371907140717031 box8141_15_gram101_run0_eq (box8141_15_gram101_run32_eq)

def box8141_15_gram101 : Tree 12 := .close 64 0xa684a671a470a17076b974a896b7a187a486a684a052a2b1ba71a67187b976b9a1b8a4985098a097b276a1b5a184986481648062506296718071607187b9a9b8519896b78196827661946174986487648164806476b196b76174a07396b176b1907190417240213051b9b197b1944071b4703240b09774914371907140717031
private theorem box8141_15_gram101_checked : box8141_15_gram101.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram101_run (by decide +kernel)

private def box8141_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram100_right.bind (run row8141Orientation.signs 18 0x96b7819676b1b071637096b7b197b19476b1b471b194b4702140b197b097907140717031))).map Grid.toRows)
private def box8141_15_gram102_run0 : Option (Grid 12) := box8141_15_gram102_run0Rows.map Grid.ofRows
private theorem box8141_15_gram102_run0_eq : (box8141_15_gram100_right.bind (run row8141Orientation.signs 18 0x96b7819676b1b071637096b7b197b19476b1b471b194b4702140b197b097907140717031)) = box8141_15_gram102_run0 := by decide +kernel

private theorem box8141_15_gram102_run : box8141_15_gram100_right.bind (run row8141Orientation.signs 18 0x96b7819676b1b071637096b7b197b19476b1b471b194b4702140b197b097907140717031) = box8141_15_gram102_run0 :=
  box8141_15_gram102_run0_eq

private def box8141_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram102_run0 0 0 1 9 (139292486126155) false).map Grid.toRows)
private def box8141_15_gram102_left : Option (Grid 12) := box8141_15_gram102_leftRows.map Grid.ofRows
private theorem box8141_15_gram102_left_eq : splitChild? row8141Orientation.signs box8141_15_gram102_run0 0 0 1 9 (139292486126155) false = box8141_15_gram102_left := by decide +kernel

private def box8141_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram102_run0 0 0 1 9 (139292486126155) true).map Grid.toRows)
private def box8141_15_gram102_right : Option (Grid 12) := box8141_15_gram102_rightRows.map Grid.ofRows
private theorem box8141_15_gram102_right_eq : splitChild? row8141Orientation.signs box8141_15_gram102_run0 0 0 1 9 (139292486126155) true = box8141_15_gram102_right := by decide +kernel

private def box8141_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram102_left.bind (run row8141Orientation.signs 31 0x72b6b2a5a2959263a2b1ba719371637172403240a9b8a1b874a896b7b276a1b5a184617498648764816476b1967143714071724051b9b197619461747491))).map Grid.toRows)
private def box8141_15_gram103_run0 : Option (Grid 12) := box8141_15_gram103_run0Rows.map Grid.ofRows
private theorem box8141_15_gram103_run0_eq : (box8141_15_gram102_left.bind (run row8141Orientation.signs 31 0x72b6b2a5a2959263a2b1ba719371637172403240a9b8a1b874a896b7b276a1b5a184617498648764816476b1967143714071724051b9b197619461747491)) = box8141_15_gram103_run0 := by decide +kernel

private theorem box8141_15_gram103_run : box8141_15_gram102_left.bind (run row8141Orientation.signs 31 0x72b6b2a5a2959263a2b1ba719371637172403240a9b8a1b874a896b7b276a1b5a184617498648764816476b1967143714071724051b9b197619461747491) = box8141_15_gram103_run0 :=
  box8141_15_gram103_run0_eq

def box8141_15_gram103 : Tree 12 := .close 31 0x72b6b2a5a2959263a2b1ba719371637172403240a9b8a1b874a896b7b276a1b5a184617498648764816476b1967143714071724051b9b197619461747491
private theorem box8141_15_gram103_checked : box8141_15_gram103.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram103_run (by decide +kernel)

private def box8141_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram102_right.bind (run row8141Orientation.signs 29 0x6194a184617481647598519896b7619498648764816496b176b196b76194617476b196b7619476b1324096b7617476b14371b37051b9b1977491))).map Grid.toRows)
private def box8141_15_gram104_run0 : Option (Grid 12) := box8141_15_gram104_run0Rows.map Grid.ofRows
private theorem box8141_15_gram104_run0_eq : (box8141_15_gram102_right.bind (run row8141Orientation.signs 29 0x6194a184617481647598519896b7619498648764816496b176b196b76194617476b196b7619476b1324096b7617476b14371b37051b9b1977491)) = box8141_15_gram104_run0 := by decide +kernel

private theorem box8141_15_gram104_run : box8141_15_gram102_right.bind (run row8141Orientation.signs 29 0x6194a184617481647598519896b7619498648764816496b176b196b76194617476b196b7619476b1324096b7617476b14371b37051b9b1977491) = box8141_15_gram104_run0 :=
  box8141_15_gram104_run0_eq

private def box8141_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram104_run0 0 0 1 7 (49752286860723) false).map Grid.toRows)
private def box8141_15_gram104_left : Option (Grid 12) := box8141_15_gram104_leftRows.map Grid.ofRows
private theorem box8141_15_gram104_left_eq : splitChild? row8141Orientation.signs box8141_15_gram104_run0 0 0 1 7 (49752286860723) false = box8141_15_gram104_left := by decide +kernel

private def box8141_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram104_run0 0 0 1 7 (49752286860723) true).map Grid.toRows)
private def box8141_15_gram104_right : Option (Grid 12) := box8141_15_gram104_rightRows.map Grid.ofRows
private theorem box8141_15_gram104_right_eq : splitChild? row8141Orientation.signs box8141_15_gram104_run0 0 0 1 7 (49752286860723) true = box8141_15_gram104_right := by decide +kernel

private def box8141_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram104_left.bind (run row8141Orientation.signs 32 0xb276b2a5a295926376b1ba7196716371a271217072403240a9b8a1b874a896b793b7b197a1b57295617498648764926376b174919671b37193716371437140717031))).map Grid.toRows)
private def box8141_15_gram105_run0 : Option (Grid 12) := box8141_15_gram105_run0Rows.map Grid.ofRows
private theorem box8141_15_gram105_run0_eq : (box8141_15_gram104_left.bind (run row8141Orientation.signs 32 0xb276b2a5a295926376b1ba7196716371a271217072403240a9b8a1b874a896b793b7b197a1b57295617498648764926376b174919671b37193716371437140717031)) = box8141_15_gram105_run0 := by decide +kernel

private def box8141_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram105_run0.bind (run row8141Orientation.signs 1 0xb276))).map Grid.toRows)
private def box8141_15_gram105_run32 : Option (Grid 12) := box8141_15_gram105_run32Rows.map Grid.ofRows
private theorem box8141_15_gram105_run32_eq : (box8141_15_gram105_run0.bind (run row8141Orientation.signs 1 0xb276)) = box8141_15_gram105_run32 := by decide +kernel

private theorem box8141_15_gram105_run : box8141_15_gram104_left.bind (run row8141Orientation.signs 33 0xb276b2a5a295926376b1ba7196716371a271217072403240a9b8a1b874a896b793b7b197a1b57295617498648764926376b174919671b37193716371437140717031) = box8141_15_gram105_run32 :=
  run_from_eq row8141Orientation.signs 32 1 0xb276b2a5a295926376b1ba7196716371a271217072403240a9b8a1b874a896b793b7b197a1b57295617498648764926376b174919671b37193716371437140717031 box8141_15_gram105_run0_eq (box8141_15_gram105_run32_eq)

def box8141_15_gram105 : Tree 12 := .close 33 0xb276b2a5a295926376b1ba7196716371a271217072403240a9b8a1b874a896b793b7b197a1b57295617498648764926376b174919671b37193716371437140717031
private theorem box8141_15_gram105_checked : box8141_15_gram105.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram105_run (by decide +kernel)

private def box8141_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram104_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8b197a1b5617476b17491))).map Grid.toRows)
private def box8141_15_gram106_run0 : Option (Grid 12) := box8141_15_gram106_run0Rows.map Grid.ofRows
private theorem box8141_15_gram106_run0_eq : (box8141_15_gram104_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8b197a1b5617476b17491)) = box8141_15_gram106_run0 := by decide +kernel

private theorem box8141_15_gram106_run : box8141_15_gram104_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8b197a1b5617476b17491) = box8141_15_gram106_run0 :=
  box8141_15_gram106_run0_eq

def box8141_15_gram106 : Tree 12 := .close 8 0x64a8a671a1b8b197a1b5617476b17491
private theorem box8141_15_gram106_checked : box8141_15_gram106.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram106_run (by decide +kernel)

def box8141_15_gram104 : Tree 12 := .split 29 0x6194a184617481647598519896b7619498648764816496b176b196b76194617476b196b7619476b1324096b7617476b14371b37051b9b1977491 1 7 (49752286860723) box8141_15_gram105 box8141_15_gram106
private theorem box8141_15_gram104_checked : box8141_15_gram104.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram104_run box8141_15_gram104_left_eq box8141_15_gram104_right_eq box8141_15_gram105_checked box8141_15_gram106_checked

def box8141_15_gram102 : Tree 12 := .split 18 0x96b7819676b1b071637096b7b197b19476b1b471b194b4702140b197b097907140717031 1 9 (139292486126155) box8141_15_gram103 box8141_15_gram104
private theorem box8141_15_gram102_checked : box8141_15_gram102.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram100_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram102_run box8141_15_gram102_left_eq box8141_15_gram102_right_eq box8141_15_gram103_checked box8141_15_gram104_checked

def box8141_15_gram100 : Tree 12 := .split 0 0x0 1 7 (46912870445420) box8141_15_gram101 box8141_15_gram102
private theorem box8141_15_gram100_checked : box8141_15_gram100.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram100_run box8141_15_gram100_left_eq box8141_15_gram100_right_eq box8141_15_gram101_checked box8141_15_gram102_checked

def box8141_15_gram98 : Tree 12 := .split 4 0x6370b06260717031 1 9 (134560222657433) box8141_15_gram99 box8141_15_gram100
private theorem box8141_15_gram98_checked : box8141_15_gram98.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram98_run box8141_15_gram98_left_eq box8141_15_gram98_right_eq box8141_15_gram99_checked box8141_15_gram100_checked

def box8141_15_gram96 : Tree 12 := .split 1 0xb194 1 7 (41234037614814) box8141_15_gram97 box8141_15_gram98
theorem box8141_15_gram96_checked : box8141_15_gram96.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram96_run box8141_15_gram96_left_eq box8141_15_gram96_right_eq box8141_15_gram97_checked box8141_15_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
