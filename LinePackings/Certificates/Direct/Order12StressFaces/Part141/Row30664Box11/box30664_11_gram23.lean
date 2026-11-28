module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds

/-! # Gram checks for row 30664 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram5_right.bind (run row30664Orientation.signs 3 0x92b6b2765276))).map Grid.toRows)
private def box30664_11_gram23_run0 : Option (Grid 12) := box30664_11_gram23_run0Rows.map Grid.ofRows
private theorem box30664_11_gram23_run0_eq : (box30664_11_gram5_right.bind (run row30664Orientation.signs 3 0x92b6b2765276)) = box30664_11_gram23_run0 := by decide +kernel

private theorem box30664_11_gram23_run : box30664_11_gram5_right.bind (run row30664Orientation.signs 3 0x92b6b2765276) = box30664_11_gram23_run0 :=
  box30664_11_gram23_run0_eq

private def box30664_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram23_run0 0 0 9 11 (-189842522594356) false).map Grid.toRows)
private def box30664_11_gram23_left : Option (Grid 12) := box30664_11_gram23_leftRows.map Grid.ofRows
private theorem box30664_11_gram23_left_eq : splitChild? row30664Orientation.signs box30664_11_gram23_run0 0 0 9 11 (-189842522594356) false = box30664_11_gram23_left := by decide +kernel

private def box30664_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram23_run0 0 0 9 11 (-189842522594356) true).map Grid.toRows)
private def box30664_11_gram23_right : Option (Grid 12) := box30664_11_gram23_rightRows.map Grid.ofRows
private theorem box30664_11_gram23_right_eq : splitChild? row30664Orientation.signs box30664_11_gram23_run0 0 0 9 11 (-189842522594356) true = box30664_11_gram23_right := by decide +kernel

private def box30664_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram23_left.bind (run row30664Orientation.signs 9 0x50415492409242b7b47373b6b3a952b6b596))).map Grid.toRows)
private def box30664_11_gram24_run0 : Option (Grid 12) := box30664_11_gram24_run0Rows.map Grid.ofRows
private theorem box30664_11_gram24_run0_eq : (box30664_11_gram23_left.bind (run row30664Orientation.signs 9 0x50415492409242b7b47373b6b3a952b6b596)) = box30664_11_gram24_run0 := by decide +kernel

private theorem box30664_11_gram24_run : box30664_11_gram23_left.bind (run row30664Orientation.signs 9 0x50415492409242b7b47373b6b3a952b6b596) = box30664_11_gram24_run0 :=
  box30664_11_gram24_run0_eq

private def box30664_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram24_run0 0 0 6 7 (107769450782870) false).map Grid.toRows)
private def box30664_11_gram24_left : Option (Grid 12) := box30664_11_gram24_leftRows.map Grid.ofRows
private theorem box30664_11_gram24_left_eq : splitChild? row30664Orientation.signs box30664_11_gram24_run0 0 0 6 7 (107769450782870) false = box30664_11_gram24_left := by decide +kernel

private def box30664_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram24_run0 0 0 6 7 (107769450782870) true).map Grid.toRows)
private def box30664_11_gram24_right : Option (Grid 12) := box30664_11_gram24_rightRows.map Grid.ofRows
private theorem box30664_11_gram24_right_eq : splitChild? row30664Orientation.signs box30664_11_gram24_run0 0 0 6 7 (107769450782870) true = box30664_11_gram24_right := by decide +kernel

private def box30664_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram24_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_11_gram25_run0 : Option (Grid 12) := box30664_11_gram25_run0Rows.map Grid.ofRows
private theorem box30664_11_gram25_run0_eq : (box30664_11_gram24_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_11_gram25_run0 := by decide +kernel

private theorem box30664_11_gram25_run : box30664_11_gram24_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_11_gram25_run0 :=
  box30664_11_gram25_run0_eq

private def box30664_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram25_run0 0 0 9 11 (-199585972168431) false).map Grid.toRows)
private def box30664_11_gram25_left : Option (Grid 12) := box30664_11_gram25_leftRows.map Grid.ofRows
private theorem box30664_11_gram25_left_eq : splitChild? row30664Orientation.signs box30664_11_gram25_run0 0 0 9 11 (-199585972168431) false = box30664_11_gram25_left := by decide +kernel

private def box30664_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram25_run0 0 0 9 11 (-199585972168431) true).map Grid.toRows)
private def box30664_11_gram25_right : Option (Grid 12) := box30664_11_gram25_rightRows.map Grid.ofRows
private theorem box30664_11_gram25_right_eq : splitChild? row30664Orientation.signs box30664_11_gram25_run0 0 0 9 11 (-199585972168431) true = box30664_11_gram25_right := by decide +kernel

private def box30664_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram25_left.bind (run row30664Orientation.signs 24 0xb38773b67386b87686a576b38673b863a86363b773b6738686a5a86363b773b6738686a5a863a6b9a5b963b9b3a9b596))).map Grid.toRows)
private def box30664_11_gram26_run0 : Option (Grid 12) := box30664_11_gram26_run0Rows.map Grid.ofRows
private theorem box30664_11_gram26_run0_eq : (box30664_11_gram25_left.bind (run row30664Orientation.signs 24 0xb38773b67386b87686a576b38673b863a86363b773b6738686a5a86363b773b6738686a5a863a6b9a5b963b9b3a9b596)) = box30664_11_gram26_run0 := by decide +kernel

private theorem box30664_11_gram26_run : box30664_11_gram25_left.bind (run row30664Orientation.signs 24 0xb38773b67386b87686a576b38673b863a86363b773b6738686a5a86363b773b6738686a5a863a6b9a5b963b9b3a9b596) = box30664_11_gram26_run0 :=
  box30664_11_gram26_run0_eq

def box30664_11_gram26 : Tree 12 := .close 24 0xb38773b67386b87686a576b38673b863a86363b773b6738686a5a86363b773b6738686a5a863a6b9a5b963b9b3a9b596
private theorem box30664_11_gram26_checked : box30664_11_gram26.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box30664_11_gram26_run (by decide +kernel)

private def box30664_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram25_right.bind (run row30664Orientation.signs 17 0x805282b7b2878276b8a586a582a5a863a2b586a5a863a6b9a5b963b9b3a952b6b596))).map Grid.toRows)
private def box30664_11_gram27_run0 : Option (Grid 12) := box30664_11_gram27_run0Rows.map Grid.ofRows
private theorem box30664_11_gram27_run0_eq : (box30664_11_gram25_right.bind (run row30664Orientation.signs 17 0x805282b7b2878276b8a586a582a5a863a2b586a5a863a6b9a5b963b9b3a952b6b596)) = box30664_11_gram27_run0 := by decide +kernel

private theorem box30664_11_gram27_run : box30664_11_gram25_right.bind (run row30664Orientation.signs 17 0x805282b7b2878276b8a586a582a5a863a2b586a5a863a6b9a5b963b9b3a952b6b596) = box30664_11_gram27_run0 :=
  box30664_11_gram27_run0_eq

def box30664_11_gram27 : Tree 12 := .close 17 0x805282b7b2878276b8a586a582a5a863a2b586a5a863a6b9a5b963b9b3a952b6b596
private theorem box30664_11_gram27_checked : box30664_11_gram27.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box30664_11_gram27_run (by decide +kernel)

def box30664_11_gram25 : Tree 12 := .split 1 0xb276 9 11 (-199585972168431) box30664_11_gram26 box30664_11_gram27
private theorem box30664_11_gram25_checked : box30664_11_gram25.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box30664_11_gram25_run box30664_11_gram25_left_eq box30664_11_gram25_right_eq box30664_11_gram26_checked box30664_11_gram27_checked

private def box30664_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram24_right.bind (run row30664Orientation.signs 14 0x98b5a2b5a0b5987042b780b3b49254927092b05297b692b652b6b276))).map Grid.toRows)
private def box30664_11_gram28_run0 : Option (Grid 12) := box30664_11_gram28_run0Rows.map Grid.ofRows
private theorem box30664_11_gram28_run0_eq : (box30664_11_gram24_right.bind (run row30664Orientation.signs 14 0x98b5a2b5a0b5987042b780b3b49254927092b05297b692b652b6b276)) = box30664_11_gram28_run0 := by decide +kernel

private theorem box30664_11_gram28_run : box30664_11_gram24_right.bind (run row30664Orientation.signs 14 0x98b5a2b5a0b5987042b780b3b49254927092b05297b692b652b6b276) = box30664_11_gram28_run0 :=
  box30664_11_gram28_run0_eq

private def box30664_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram28_run0 0 0 9 11 (-199585972168431) false).map Grid.toRows)
private def box30664_11_gram28_left : Option (Grid 12) := box30664_11_gram28_leftRows.map Grid.ofRows
private theorem box30664_11_gram28_left_eq : splitChild? row30664Orientation.signs box30664_11_gram28_run0 0 0 9 11 (-199585972168431) false = box30664_11_gram28_left := by decide +kernel

private def box30664_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram28_run0 0 0 9 11 (-199585972168431) true).map Grid.toRows)
private def box30664_11_gram28_right : Option (Grid 12) := box30664_11_gram28_rightRows.map Grid.ofRows
private theorem box30664_11_gram28_right_eq : splitChild? row30664Orientation.signs box30664_11_gram28_run0 0 0 9 11 (-199585972168431) true = box30664_11_gram28_right := by decide +kernel

private def box30664_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram28_left.bind (run row30664Orientation.signs 32 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295a86394a2409298729052504163a998b5a6b5a2b586a582959875a86354925092409290525041a6b9a5b963b9b3a997b675b692b652b6b596869598b394a24092))).map Grid.toRows)
private def box30664_11_gram29_run0 : Option (Grid 12) := box30664_11_gram29_run0Rows.map Grid.ofRows
private theorem box30664_11_gram29_run0_eq : (box30664_11_gram28_left.bind (run row30664Orientation.signs 32 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295a86394a2409298729052504163a998b5a6b5a2b586a582959875a86354925092409290525041a6b9a5b963b9b3a997b675b692b652b6b596869598b394a24092)) = box30664_11_gram29_run0 := by decide +kernel

private def box30664_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram29_run0.bind (run row30664Orientation.signs 32 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295))).map Grid.toRows)
private def box30664_11_gram29_run32 : Option (Grid 12) := box30664_11_gram29_run32Rows.map Grid.ofRows
private theorem box30664_11_gram29_run32_eq : (box30664_11_gram29_run0.bind (run row30664Orientation.signs 32 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295)) = box30664_11_gram29_run32 := by decide +kernel

private def box30664_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram29_run32.bind (run row30664Orientation.signs 19 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b7))).map Grid.toRows)
private def box30664_11_gram29_run64 : Option (Grid 12) := box30664_11_gram29_run64Rows.map Grid.ofRows
private theorem box30664_11_gram29_run64_eq : (box30664_11_gram29_run32.bind (run row30664Orientation.signs 19 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b7)) = box30664_11_gram29_run64 := by decide +kernel

private theorem box30664_11_gram29_run : box30664_11_gram28_left.bind (run row30664Orientation.signs 83 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295a86394a2409298729052504163a998b5a6b5a2b586a582959875a86354925092409290525041a6b9a5b963b9b3a997b675b692b652b6b596869598b394a24092) = box30664_11_gram29_run64 :=
  run_from_eq row30664Orientation.signs 32 51 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295a86394a2409298729052504163a998b5a6b5a2b586a582959875a86354925092409290525041a6b9a5b963b9b3a997b675b692b652b6b596869598b394a24092 box30664_11_gram29_run0_eq (run_from_eq row30664Orientation.signs 32 19 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295 box30664_11_gram29_run32_eq (box30664_11_gram29_run64_eq))

def box30664_11_gram29 : Tree 12 := .close 83 0x90859865806580b350b3b07360739853b87286727062b05260525041532053b852a863b782b732b7b28773b67386b876a2b5b8a586a5829598a3a893a5939873a863549250924092867290525041532053b852a863b782b773b632b67386b876b8a586a58295a86394a2409298729052504163a998b5a6b5a2b586a582959875a86354925092409290525041a6b9a5b963b9b3a997b675b692b652b6b596869598b394a24092
private theorem box30664_11_gram29_checked : box30664_11_gram29.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box30664_11_gram29_run (by decide +kernel)

private def box30664_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram28_right.bind (run row30664Orientation.signs 32 0x529052a882b7b287b8a5829598a3a8939873a8635041a23063a973b632b67386a6b586a5a093a863549240929052504194ba54baa6b9a5b963b9b3a997b692b652b6b596869598b394a24092))).map Grid.toRows)
private def box30664_11_gram30_run0 : Option (Grid 12) := box30664_11_gram30_run0Rows.map Grid.ofRows
private theorem box30664_11_gram30_run0_eq : (box30664_11_gram28_right.bind (run row30664Orientation.signs 32 0x529052a882b7b287b8a5829598a3a8939873a8635041a23063a973b632b67386a6b586a5a093a863549240929052504194ba54baa6b9a5b963b9b3a997b692b652b6b596869598b394a24092)) = box30664_11_gram30_run0 := by decide +kernel

private def box30664_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram30_run0.bind (run row30664Orientation.signs 6 0x529052a882b7b287b8a58295))).map Grid.toRows)
private def box30664_11_gram30_run32 : Option (Grid 12) := box30664_11_gram30_run32Rows.map Grid.ofRows
private theorem box30664_11_gram30_run32_eq : (box30664_11_gram30_run0.bind (run row30664Orientation.signs 6 0x529052a882b7b287b8a58295)) = box30664_11_gram30_run32 := by decide +kernel

private theorem box30664_11_gram30_run : box30664_11_gram28_right.bind (run row30664Orientation.signs 38 0x529052a882b7b287b8a5829598a3a8939873a8635041a23063a973b632b67386a6b586a5a093a863549240929052504194ba54baa6b9a5b963b9b3a997b692b652b6b596869598b394a24092) = box30664_11_gram30_run32 :=
  run_from_eq row30664Orientation.signs 32 6 0x529052a882b7b287b8a5829598a3a8939873a8635041a23063a973b632b67386a6b586a5a093a863549240929052504194ba54baa6b9a5b963b9b3a997b692b652b6b596869598b394a24092 box30664_11_gram30_run0_eq (box30664_11_gram30_run32_eq)

def box30664_11_gram30 : Tree 12 := .close 38 0x529052a882b7b287b8a5829598a3a8939873a8635041a23063a973b632b67386a6b586a5a093a863549240929052504194ba54baa6b9a5b963b9b3a997b692b652b6b596869598b394a24092
private theorem box30664_11_gram30_checked : box30664_11_gram30.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box30664_11_gram30_run (by decide +kernel)

def box30664_11_gram28 : Tree 12 := .split 14 0x98b5a2b5a0b5987042b780b3b49254927092b05297b692b652b6b276 9 11 (-199585972168431) box30664_11_gram29 box30664_11_gram30
private theorem box30664_11_gram28_checked : box30664_11_gram28.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box30664_11_gram28_run box30664_11_gram28_left_eq box30664_11_gram28_right_eq box30664_11_gram29_checked box30664_11_gram30_checked

def box30664_11_gram24 : Tree 12 := .split 9 0x50415492409242b7b47373b6b3a952b6b596 6 7 (107769450782870) box30664_11_gram25 box30664_11_gram28
private theorem box30664_11_gram24_checked : box30664_11_gram24.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box30664_11_gram24_run box30664_11_gram24_left_eq box30664_11_gram24_right_eq box30664_11_gram25_checked box30664_11_gram28_checked

private def box30664_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram23_right.bind (run row30664Orientation.signs 22 0xb174504163a953b8b49698b5a6b52194409294ba54baa6b9a5b9b3a964b742b7649798b697b692b6b596b492))).map Grid.toRows)
private def box30664_11_gram31_run0 : Option (Grid 12) := box30664_11_gram31_run0Rows.map Grid.ofRows
private theorem box30664_11_gram31_run0_eq : (box30664_11_gram23_right.bind (run row30664Orientation.signs 22 0xb174504163a953b8b49698b5a6b52194409294ba54baa6b9a5b9b3a964b742b7649798b697b692b6b596b492)) = box30664_11_gram31_run0 := by decide +kernel

private theorem box30664_11_gram31_run : box30664_11_gram23_right.bind (run row30664Orientation.signs 22 0xb174504163a953b8b49698b5a6b52194409294ba54baa6b9a5b9b3a964b742b7649798b697b692b6b596b492) = box30664_11_gram31_run0 :=
  box30664_11_gram31_run0_eq

private def box30664_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram31_run0 0 0 6 7 (107769450782870) false).map Grid.toRows)
private def box30664_11_gram31_left : Option (Grid 12) := box30664_11_gram31_leftRows.map Grid.ofRows
private theorem box30664_11_gram31_left_eq : splitChild? row30664Orientation.signs box30664_11_gram31_run0 0 0 6 7 (107769450782870) false = box30664_11_gram31_left := by decide +kernel

private def box30664_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_11_gram31_run0 0 0 6 7 (107769450782870) true).map Grid.toRows)
private def box30664_11_gram31_right : Option (Grid 12) := box30664_11_gram31_rightRows.map Grid.ofRows
private theorem box30664_11_gram31_right_eq : splitChild? row30664Orientation.signs box30664_11_gram31_run0 0 0 6 7 (107769450782870) true = box30664_11_gram31_right := by decide +kernel

private def box30664_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram31_left.bind (run row30664Orientation.signs 26 0xb287b8a58295a893a5939853529053205041529054925092504152904092905250415492409242b7429797b692b652b632b6b276))).map Grid.toRows)
private def box30664_11_gram32_run0 : Option (Grid 12) := box30664_11_gram32_run0Rows.map Grid.ofRows
private theorem box30664_11_gram32_run0_eq : (box30664_11_gram31_left.bind (run row30664Orientation.signs 26 0xb287b8a58295a893a5939853529053205041529054925092504152904092905250415492409242b7429797b692b652b632b6b276)) = box30664_11_gram32_run0 := by decide +kernel

private theorem box30664_11_gram32_run : box30664_11_gram31_left.bind (run row30664Orientation.signs 26 0xb287b8a58295a893a5939853529053205041529054925092504152904092905250415492409242b7429797b692b652b632b6b276) = box30664_11_gram32_run0 :=
  box30664_11_gram32_run0_eq

def box30664_11_gram32 : Tree 12 := .close 26 0xb287b8a58295a893a5939853529053205041529054925092504152904092905250415492409242b7429797b692b652b632b6b276
private theorem box30664_11_gram32_checked : box30664_11_gram32.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box30664_11_gram32_run (by decide +kernel)

private def box30664_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram31_right.bind (run row30664Orientation.signs 32 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152914243915341524154212190312081b591657194219461b3b143914361435492b15291529052439152902190312042b74397429797b673b692b652b632b6b276))).map Grid.toRows)
private def box30664_11_gram33_run0 : Option (Grid 12) := box30664_11_gram33_run0Rows.map Grid.ofRows
private theorem box30664_11_gram33_run0_eq : (box30664_11_gram31_right.bind (run row30664Orientation.signs 32 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152914243915341524154212190312081b591657194219461b3b143914361435492b15291529052439152902190312042b74397429797b673b692b652b632b6b276)) = box30664_11_gram33_run0 := by decide +kernel

private def box30664_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram33_run0.bind (run row30664Orientation.signs 26 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152))).map Grid.toRows)
private def box30664_11_gram33_run32 : Option (Grid 12) := box30664_11_gram33_run32Rows.map Grid.ofRows
private theorem box30664_11_gram33_run32_eq : (box30664_11_gram33_run0.bind (run row30664Orientation.signs 26 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152)) = box30664_11_gram33_run32 := by decide +kernel

private theorem box30664_11_gram33_run : box30664_11_gram31_right.bind (run row30664Orientation.signs 58 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152914243915341524154212190312081b591657194219461b3b143914361435492b15291529052439152902190312042b74397429797b673b692b652b632b6b276) = box30664_11_gram33_run32 :=
  run_from_eq row30664Orientation.signs 32 26 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152914243915341524154212190312081b591657194219461b3b143914361435492b15291529052439152902190312042b74397429797b673b692b652b632b6b276 box30664_11_gram33_run0_eq (box30664_11_gram33_run32_eq)

def box30664_11_gram33 : Tree 12 := .close 58 0x321031b821b882b732b781b7b387b287b1877386b8768276b8a586958295819581b3a893a5939853b14391437192b452b1529152914243915341524154212190312081b591657194219461b3b143914361435492b15291529052439152902190312042b74397429797b673b692b652b632b6b276
private theorem box30664_11_gram33_checked : box30664_11_gram33.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box30664_11_gram33_run (by decide +kernel)

def box30664_11_gram31 : Tree 12 := .split 22 0xb174504163a953b8b49698b5a6b52194409294ba54baa6b9a5b9b3a964b742b7649798b697b692b6b596b492 6 7 (107769450782870) box30664_11_gram32 box30664_11_gram33
private theorem box30664_11_gram31_checked : box30664_11_gram31.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box30664_11_gram31_run box30664_11_gram31_left_eq box30664_11_gram31_right_eq box30664_11_gram32_checked box30664_11_gram33_checked

def box30664_11_gram23 : Tree 12 := .split 3 0x92b6b2765276 9 11 (-189842522594356) box30664_11_gram24 box30664_11_gram31
theorem box30664_11_gram23_checked : box30664_11_gram23.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_11_gram23_run box30664_11_gram23_left_eq box30664_11_gram23_right_eq box30664_11_gram24_checked box30664_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
