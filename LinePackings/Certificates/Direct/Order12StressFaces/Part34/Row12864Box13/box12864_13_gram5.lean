module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13.Bounds

/-! # Gram checks for row 12864 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12864_13_gram5_run : box12864_13_gram4_left.bind (run row12864Orientation.signs 0 0x0) = box12864_13_gram4_left :=
  run_from_zero row12864Orientation.signs 0 box12864_13_gram4_left

private def box12864_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram4_left 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box12864_13_gram5_left : Option (Grid 12) := box12864_13_gram5_leftRows.map Grid.ofRows
private theorem box12864_13_gram5_left_eq : splitChild? row12864Orientation.signs box12864_13_gram4_left 0 0 4 6 (-73001715535640) false = box12864_13_gram5_left := by decide +kernel

private def box12864_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram4_left 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box12864_13_gram5_right : Option (Grid 12) := box12864_13_gram5_rightRows.map Grid.ofRows
private theorem box12864_13_gram5_right_eq : splitChild? row12864Orientation.signs box12864_13_gram4_left 0 0 4 6 (-73001715535640) true = box12864_13_gram5_right := by decide +kernel

private def box12864_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram5_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_13_gram6_run0 : Option (Grid 12) := box12864_13_gram6_run0Rows.map Grid.ofRows
private theorem box12864_13_gram6_run0_eq : (box12864_13_gram5_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_13_gram6_run0 := by decide +kernel

private theorem box12864_13_gram6_run : box12864_13_gram5_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_13_gram6_run0 :=
  box12864_13_gram6_run0_eq

private def box12864_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram6_run0 0 0 5 6 (64933217643737) false).map Grid.toRows)
private def box12864_13_gram6_left : Option (Grid 12) := box12864_13_gram6_leftRows.map Grid.ofRows
private theorem box12864_13_gram6_left_eq : splitChild? row12864Orientation.signs box12864_13_gram6_run0 0 0 5 6 (64933217643737) false = box12864_13_gram6_left := by decide +kernel

private def box12864_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram6_run0 0 0 5 6 (64933217643737) true).map Grid.toRows)
private def box12864_13_gram6_right : Option (Grid 12) := box12864_13_gram6_rightRows.map Grid.ofRows
private theorem box12864_13_gram6_right_eq : splitChild? row12864Orientation.signs box12864_13_gram6_run0 0 0 5 6 (64933217643737) true = box12864_13_gram6_right := by decide +kernel

private def box12864_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram6_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_13_gram7_run0 : Option (Grid 12) := box12864_13_gram7_run0Rows.map Grid.ofRows
private theorem box12864_13_gram7_run0_eq : (box12864_13_gram6_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_13_gram7_run0 := by decide +kernel

private theorem box12864_13_gram7_run : box12864_13_gram6_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_13_gram7_run0 :=
  box12864_13_gram7_run0_eq

def box12864_13_gram7 : Tree 12 := .close 1 0xb652
private theorem box12864_13_gram7_checked : box12864_13_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram7_run (by decide +kernel)

private def box12864_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram6_right.bind (run row12864Orientation.signs 4 0x91a2b265a964a654))).map Grid.toRows)
private def box12864_13_gram8_run0 : Option (Grid 12) := box12864_13_gram8_run0Rows.map Grid.ofRows
private theorem box12864_13_gram8_run0_eq : (box12864_13_gram6_right.bind (run row12864Orientation.signs 4 0x91a2b265a964a654)) = box12864_13_gram8_run0 := by decide +kernel

private theorem box12864_13_gram8_run : box12864_13_gram6_right.bind (run row12864Orientation.signs 4 0x91a2b265a964a654) = box12864_13_gram8_run0 :=
  box12864_13_gram8_run0_eq

private def box12864_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram8_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box12864_13_gram8_left : Option (Grid 12) := box12864_13_gram8_leftRows.map Grid.ofRows
private theorem box12864_13_gram8_left_eq : splitChild? row12864Orientation.signs box12864_13_gram8_run0 0 0 4 6 (-95661427252296) false = box12864_13_gram8_left := by decide +kernel

private def box12864_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram8_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box12864_13_gram8_right : Option (Grid 12) := box12864_13_gram8_rightRows.map Grid.ofRows
private theorem box12864_13_gram8_right_eq : splitChild? row12864Orientation.signs box12864_13_gram8_run0 0 0 4 6 (-95661427252296) true = box12864_13_gram8_right := by decide +kernel

private def box12864_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram8_left.bind (run row12864Orientation.signs 29 0x645353626352321021b661b4b1646354b1a253622130321021b6ba7561b475a46194b164b1a291a22130321021a9746591a46194a9645364a654))).map Grid.toRows)
private def box12864_13_gram9_run0 : Option (Grid 12) := box12864_13_gram9_run0Rows.map Grid.ofRows
private theorem box12864_13_gram9_run0_eq : (box12864_13_gram8_left.bind (run row12864Orientation.signs 29 0x645353626352321021b661b4b1646354b1a253622130321021b6ba7561b475a46194b164b1a291a22130321021a9746591a46194a9645364a654)) = box12864_13_gram9_run0 := by decide +kernel

private theorem box12864_13_gram9_run : box12864_13_gram8_left.bind (run row12864Orientation.signs 29 0x645353626352321021b661b4b1646354b1a253622130321021b6ba7561b475a46194b164b1a291a22130321021a9746591a46194a9645364a654) = box12864_13_gram9_run0 :=
  box12864_13_gram9_run0_eq

def box12864_13_gram9 : Tree 12 := .close 29 0x645353626352321021b661b4b1646354b1a253622130321021b6ba7561b475a46194b164b1a291a22130321021a9746591a46194a9645364a654
private theorem box12864_13_gram9_checked : box12864_13_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram9_run (by decide +kernel)

private def box12864_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram8_right.bind (run row12864Orientation.signs 7 0x91a2a964a671619491a2a964a654))).map Grid.toRows)
private def box12864_13_gram10_run0 : Option (Grid 12) := box12864_13_gram10_run0Rows.map Grid.ofRows
private theorem box12864_13_gram10_run0_eq : (box12864_13_gram8_right.bind (run row12864Orientation.signs 7 0x91a2a964a671619491a2a964a654)) = box12864_13_gram10_run0 := by decide +kernel

private theorem box12864_13_gram10_run : box12864_13_gram8_right.bind (run row12864Orientation.signs 7 0x91a2a964a671619491a2a964a654) = box12864_13_gram10_run0 :=
  box12864_13_gram10_run0_eq

private def box12864_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram10_run0 0 0 5 6 (83558680414441) false).map Grid.toRows)
private def box12864_13_gram10_left : Option (Grid 12) := box12864_13_gram10_leftRows.map Grid.ofRows
private theorem box12864_13_gram10_left_eq : splitChild? row12864Orientation.signs box12864_13_gram10_run0 0 0 5 6 (83558680414441) false = box12864_13_gram10_left := by decide +kernel

private def box12864_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram10_run0 0 0 5 6 (83558680414441) true).map Grid.toRows)
private def box12864_13_gram10_right : Option (Grid 12) := box12864_13_gram10_rightRows.map Grid.ofRows
private theorem box12864_13_gram10_right_eq : splitChild? row12864Orientation.signs box12864_13_gram10_run0 0 0 5 6 (83558680414441) true = box12864_13_gram10_right := by decide +kernel

private def box12864_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram10_left.bind (run row12864Orientation.signs 6 0xb1a2b95242b6b465b2659564))).map Grid.toRows)
private def box12864_13_gram11_run0 : Option (Grid 12) := box12864_13_gram11_run0Rows.map Grid.ofRows
private theorem box12864_13_gram11_run0_eq : (box12864_13_gram10_left.bind (run row12864Orientation.signs 6 0xb1a2b95242b6b465b2659564)) = box12864_13_gram11_run0 := by decide +kernel

private theorem box12864_13_gram11_run : box12864_13_gram10_left.bind (run row12864Orientation.signs 6 0xb1a2b95242b6b465b2659564) = box12864_13_gram11_run0 :=
  box12864_13_gram11_run0_eq

private def box12864_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram11_run0 0 0 4 6 (-84331571393968) false).map Grid.toRows)
private def box12864_13_gram11_left : Option (Grid 12) := box12864_13_gram11_leftRows.map Grid.ofRows
private theorem box12864_13_gram11_left_eq : splitChild? row12864Orientation.signs box12864_13_gram11_run0 0 0 4 6 (-84331571393968) false = box12864_13_gram11_left := by decide +kernel

private def box12864_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram11_run0 0 0 4 6 (-84331571393968) true).map Grid.toRows)
private def box12864_13_gram11_right : Option (Grid 12) := box12864_13_gram11_rightRows.map Grid.ofRows
private theorem box12864_13_gram11_right_eq : splitChild? row12864Orientation.signs box12864_13_gram11_run0 0 0 4 6 (-84331571393968) true = box12864_13_gram11_right := by decide +kernel

private def box12864_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram11_left.bind (run row12864Orientation.signs 29 0x716371b26352615272b172a172612130321021b6b1645362615251422130321021a992b6a295b965426563b46194b964a964956453645164a654))).map Grid.toRows)
private def box12864_13_gram12_run0 : Option (Grid 12) := box12864_13_gram12_run0Rows.map Grid.ofRows
private theorem box12864_13_gram12_run0_eq : (box12864_13_gram11_left.bind (run row12864Orientation.signs 29 0x716371b26352615272b172a172612130321021b6b1645362615251422130321021a992b6a295b965426563b46194b964a964956453645164a654)) = box12864_13_gram12_run0 := by decide +kernel

private theorem box12864_13_gram12_run : box12864_13_gram11_left.bind (run row12864Orientation.signs 29 0x716371b26352615272b172a172612130321021b6b1645362615251422130321021a992b6a295b965426563b46194b964a964956453645164a654) = box12864_13_gram12_run0 :=
  box12864_13_gram12_run0_eq

def box12864_13_gram12 : Tree 12 := .close 29 0x716371b26352615272b172a172612130321021b6b1645362615251422130321021a992b6a295b965426563b46194b964a964956453645164a654
private theorem box12864_13_gram12_checked : box12864_13_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram12_run (by decide +kernel)

private def box12864_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram11_right.bind (run row12864Orientation.signs 27 0x921090b8b96595a4a9649164b042a67190414031432140212130321061a721b64265b964b164a164b062a67161a742b6b4656194a654))).map Grid.toRows)
private def box12864_13_gram13_run0 : Option (Grid 12) := box12864_13_gram13_run0Rows.map Grid.ofRows
private theorem box12864_13_gram13_run0_eq : (box12864_13_gram11_right.bind (run row12864Orientation.signs 27 0x921090b8b96595a4a9649164b042a67190414031432140212130321061a721b64265b964b164a164b062a67161a742b6b4656194a654)) = box12864_13_gram13_run0 := by decide +kernel

private theorem box12864_13_gram13_run : box12864_13_gram11_right.bind (run row12864Orientation.signs 27 0x921090b8b96595a4a9649164b042a67190414031432140212130321061a721b64265b964b164a164b062a67161a742b6b4656194a654) = box12864_13_gram13_run0 :=
  box12864_13_gram13_run0_eq

def box12864_13_gram13 : Tree 12 := .close 27 0x921090b8b96595a4a9649164b042a67190414031432140212130321061a721b64265b964b164a164b062a67161a742b6b4656194a654
private theorem box12864_13_gram13_checked : box12864_13_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram13_run (by decide +kernel)

def box12864_13_gram11 : Tree 12 := .split 6 0xb1a2b95242b6b465b2659564 4 6 (-84331571393968) box12864_13_gram12 box12864_13_gram13
private theorem box12864_13_gram11_checked : box12864_13_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram11_run box12864_13_gram11_left_eq box12864_13_gram11_right_eq box12864_13_gram12_checked box12864_13_gram13_checked

private def box12864_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265))).map Grid.toRows)
private def box12864_13_gram14_run0 : Option (Grid 12) := box12864_13_gram14_run0Rows.map Grid.ofRows
private theorem box12864_13_gram14_run0_eq : (box12864_13_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265)) = box12864_13_gram14_run0 := by decide +kernel

private theorem box12864_13_gram14_run : box12864_13_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265) = box12864_13_gram14_run0 :=
  box12864_13_gram14_run0_eq

private def box12864_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram14_run0 0 0 4 6 (-84331571393968) false).map Grid.toRows)
private def box12864_13_gram14_left : Option (Grid 12) := box12864_13_gram14_leftRows.map Grid.ofRows
private theorem box12864_13_gram14_left_eq : splitChild? row12864Orientation.signs box12864_13_gram14_run0 0 0 4 6 (-84331571393968) false = box12864_13_gram14_left := by decide +kernel

private def box12864_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram14_run0 0 0 4 6 (-84331571393968) true).map Grid.toRows)
private def box12864_13_gram14_right : Option (Grid 12) := box12864_13_gram14_rightRows.map Grid.ofRows
private theorem box12864_13_gram14_right_eq : splitChild? row12864Orientation.signs box12864_13_gram14_run0 0 0 4 6 (-84331571393968) true = box12864_13_gram14_right := by decide +kernel

private def box12864_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654))).map Grid.toRows)
private def box12864_13_gram15_run0 : Option (Grid 12) := box12864_13_gram15_run0Rows.map Grid.ofRows
private theorem box12864_13_gram15_run0_eq : (box12864_13_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654)) = box12864_13_gram15_run0 := by decide +kernel

private theorem box12864_13_gram15_run : box12864_13_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654) = box12864_13_gram15_run0 :=
  box12864_13_gram15_run0_eq

def box12864_13_gram15 : Tree 12 := .close 9 0x53626352321021a992b6b964a9645364a654
private theorem box12864_13_gram15_checked : box12864_13_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram15_run (by decide +kernel)

private def box12864_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram14_right.bind (run row12864Orientation.signs 28 0x72b1b26172612130321021b6b7963265b164635461a2536261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2))).map Grid.toRows)
private def box12864_13_gram16_run0 : Option (Grid 12) := box12864_13_gram16_run0Rows.map Grid.ofRows
private theorem box12864_13_gram16_run0_eq : (box12864_13_gram14_right.bind (run row12864Orientation.signs 28 0x72b1b26172612130321021b6b7963265b164635461a2536261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2)) = box12864_13_gram16_run0 := by decide +kernel

private theorem box12864_13_gram16_run : box12864_13_gram14_right.bind (run row12864Orientation.signs 28 0x72b1b26172612130321021b6b7963265b164635461a2536261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2) = box12864_13_gram16_run0 :=
  box12864_13_gram16_run0_eq

def box12864_13_gram16 : Tree 12 := .close 28 0x72b1b26172612130321021b6b7963265b164635461a2536261522130321021a992b6a295b96592656194b964a964956453645164a654b1a2
private theorem box12864_13_gram16_checked : box12864_13_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram16_run (by decide +kernel)

def box12864_13_gram14 : Tree 12 := .split 3 0xb9879765b265 4 6 (-84331571393968) box12864_13_gram15 box12864_13_gram16
private theorem box12864_13_gram14_checked : box12864_13_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram14_run box12864_13_gram14_left_eq box12864_13_gram14_right_eq box12864_13_gram15_checked box12864_13_gram16_checked

def box12864_13_gram10 : Tree 12 := .split 7 0x91a2a964a671619491a2a964a654 5 6 (83558680414441) box12864_13_gram11 box12864_13_gram14
private theorem box12864_13_gram10_checked : box12864_13_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram10_run box12864_13_gram10_left_eq box12864_13_gram10_right_eq box12864_13_gram11_checked box12864_13_gram14_checked

def box12864_13_gram8 : Tree 12 := .split 4 0x91a2b265a964a654 4 6 (-95661427252296) box12864_13_gram9 box12864_13_gram10
private theorem box12864_13_gram8_checked : box12864_13_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram8_run box12864_13_gram8_left_eq box12864_13_gram8_right_eq box12864_13_gram9_checked box12864_13_gram10_checked

def box12864_13_gram6 : Tree 12 := .split 1 0x63b4 5 6 (64933217643737) box12864_13_gram7 box12864_13_gram8
private theorem box12864_13_gram6_checked : box12864_13_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram6_run box12864_13_gram6_left_eq box12864_13_gram6_right_eq box12864_13_gram7_checked box12864_13_gram8_checked

private theorem box12864_13_gram17_run : box12864_13_gram5_right.bind (run row12864Orientation.signs 0 0x0) = box12864_13_gram5_right :=
  run_from_zero row12864Orientation.signs 0 box12864_13_gram5_right

private def box12864_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram5_right 0 0 5 6 (64933217643737) false).map Grid.toRows)
private def box12864_13_gram17_left : Option (Grid 12) := box12864_13_gram17_leftRows.map Grid.ofRows
private theorem box12864_13_gram17_left_eq : splitChild? row12864Orientation.signs box12864_13_gram5_right 0 0 5 6 (64933217643737) false = box12864_13_gram17_left := by decide +kernel

private def box12864_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram5_right 0 0 5 6 (64933217643737) true).map Grid.toRows)
private def box12864_13_gram17_right : Option (Grid 12) := box12864_13_gram17_rightRows.map Grid.ofRows
private theorem box12864_13_gram17_right_eq : splitChild? row12864Orientation.signs box12864_13_gram5_right 0 0 5 6 (64933217643737) true = box12864_13_gram17_right := by decide +kernel

private def box12864_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram17_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_13_gram18_run0 : Option (Grid 12) := box12864_13_gram18_run0Rows.map Grid.ofRows
private theorem box12864_13_gram18_run0_eq : (box12864_13_gram17_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_13_gram18_run0 := by decide +kernel

private theorem box12864_13_gram18_run : box12864_13_gram17_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_13_gram18_run0 :=
  box12864_13_gram18_run0_eq

def box12864_13_gram18 : Tree 12 := .close 1 0xb652
private theorem box12864_13_gram18_checked : box12864_13_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram18_run (by decide +kernel)

private def box12864_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265))).map Grid.toRows)
private def box12864_13_gram19_run0 : Option (Grid 12) := box12864_13_gram19_run0Rows.map Grid.ofRows
private theorem box12864_13_gram19_run0_eq : (box12864_13_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265)) = box12864_13_gram19_run0 := by decide +kernel

private theorem box12864_13_gram19_run : box12864_13_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265) = box12864_13_gram19_run0 :=
  box12864_13_gram19_run0_eq

private def box12864_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram19_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box12864_13_gram19_left : Option (Grid 12) := box12864_13_gram19_leftRows.map Grid.ofRows
private theorem box12864_13_gram19_left_eq : splitChild? row12864Orientation.signs box12864_13_gram19_run0 0 0 4 6 (-50342003818984) false = box12864_13_gram19_left := by decide +kernel

private def box12864_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram19_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box12864_13_gram19_right : Option (Grid 12) := box12864_13_gram19_rightRows.map Grid.ofRows
private theorem box12864_13_gram19_right_eq : splitChild? row12864Orientation.signs box12864_13_gram19_run0 0 0 4 6 (-50342003818984) true = box12864_13_gram19_right := by decide +kernel

private def box12864_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram19_left.bind (run row12864Orientation.signs 6 0x619491a242b661b4a964a654))).map Grid.toRows)
private def box12864_13_gram20_run0 : Option (Grid 12) := box12864_13_gram20_run0Rows.map Grid.ofRows
private theorem box12864_13_gram20_run0_eq : (box12864_13_gram19_left.bind (run row12864Orientation.signs 6 0x619491a242b661b4a964a654)) = box12864_13_gram20_run0 := by decide +kernel

private theorem box12864_13_gram20_run : box12864_13_gram19_left.bind (run row12864Orientation.signs 6 0x619491a242b661b4a964a654) = box12864_13_gram20_run0 :=
  box12864_13_gram20_run0_eq

private def box12864_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram20_run0 0 0 5 6 (83558680414441) false).map Grid.toRows)
private def box12864_13_gram20_left : Option (Grid 12) := box12864_13_gram20_leftRows.map Grid.ofRows
private theorem box12864_13_gram20_left_eq : splitChild? row12864Orientation.signs box12864_13_gram20_run0 0 0 5 6 (83558680414441) false = box12864_13_gram20_left := by decide +kernel

private def box12864_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram20_run0 0 0 5 6 (83558680414441) true).map Grid.toRows)
private def box12864_13_gram20_right : Option (Grid 12) := box12864_13_gram20_rightRows.map Grid.ofRows
private theorem box12864_13_gram20_right_eq : splitChild? row12864Orientation.signs box12864_13_gram20_run0 0 0 5 6 (83558680414441) true = box12864_13_gram20_right := by decide +kernel

private def box12864_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram20_left.bind (run row12864Orientation.signs 32 0x32414031432063a74031a32121402130432032414031402121304320324140312130432091656194324140312130432091655164a25451423241403143204265403161a742b6b465b2659564a654))).map Grid.toRows)
private def box12864_13_gram21_run0 : Option (Grid 12) := box12864_13_gram21_run0Rows.map Grid.ofRows
private theorem box12864_13_gram21_run0_eq : (box12864_13_gram20_left.bind (run row12864Orientation.signs 32 0x32414031432063a74031a32121402130432032414031402121304320324140312130432091656194324140312130432091655164a25451423241403143204265403161a742b6b465b2659564a654)) = box12864_13_gram21_run0 := by decide +kernel

private def box12864_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram21_run0.bind (run row12864Orientation.signs 7 0x32414031432063a74031a3212140))).map Grid.toRows)
private def box12864_13_gram21_run32 : Option (Grid 12) := box12864_13_gram21_run32Rows.map Grid.ofRows
private theorem box12864_13_gram21_run32_eq : (box12864_13_gram21_run0.bind (run row12864Orientation.signs 7 0x32414031432063a74031a3212140)) = box12864_13_gram21_run32 := by decide +kernel

private theorem box12864_13_gram21_run : box12864_13_gram20_left.bind (run row12864Orientation.signs 39 0x32414031432063a74031a32121402130432032414031402121304320324140312130432091656194324140312130432091655164a25451423241403143204265403161a742b6b465b2659564a654) = box12864_13_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 7 0x32414031432063a74031a32121402130432032414031402121304320324140312130432091656194324140312130432091655164a25451423241403143204265403161a742b6b465b2659564a654 box12864_13_gram21_run0_eq (box12864_13_gram21_run32_eq)

private def box12864_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram21_run32 0 0 4 6 (-61671859677312) false).map Grid.toRows)
private def box12864_13_gram21_left : Option (Grid 12) := box12864_13_gram21_leftRows.map Grid.ofRows
private theorem box12864_13_gram21_left_eq : splitChild? row12864Orientation.signs box12864_13_gram21_run32 0 0 4 6 (-61671859677312) false = box12864_13_gram21_left := by decide +kernel

private def box12864_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram21_run32 0 0 4 6 (-61671859677312) true).map Grid.toRows)
private def box12864_13_gram21_right : Option (Grid 12) := box12864_13_gram21_rightRows.map Grid.ofRows
private theorem box12864_13_gram21_right_eq : splitChild? row12864Orientation.signs box12864_13_gram21_run32 0 0 4 6 (-61671859677312) true = box12864_13_gram21_right := by decide +kernel

private def box12864_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram21_left.bind (run row12864Orientation.signs 31 0x921090b892b6b96595a465a4a964b062a671904160414031402121304320321061a721b6a1946194b164916461a79165b9a495a46194b964a964a164a654))).map Grid.toRows)
private def box12864_13_gram22_run0 : Option (Grid 12) := box12864_13_gram22_run0Rows.map Grid.ofRows
private theorem box12864_13_gram22_run0_eq : (box12864_13_gram21_left.bind (run row12864Orientation.signs 31 0x921090b892b6b96595a465a4a964b062a671904160414031402121304320321061a721b6a1946194b164916461a79165b9a495a46194b964a964a164a654)) = box12864_13_gram22_run0 := by decide +kernel

private theorem box12864_13_gram22_run : box12864_13_gram21_left.bind (run row12864Orientation.signs 31 0x921090b892b6b96595a465a4a964b062a671904160414031402121304320321061a721b6a1946194b164916461a79165b9a495a46194b964a964a164a654) = box12864_13_gram22_run0 :=
  box12864_13_gram22_run0_eq

def box12864_13_gram22 : Tree 12 := .close 31 0x921090b892b6b96595a465a4a964b062a671904160414031402121304320321061a721b6a1946194b164916461a79165b9a495a46194b964a964a164a654
private theorem box12864_13_gram22_checked : box12864_13_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram22_run (by decide +kernel)

private def box12864_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram21_right.bind (run row12864Orientation.signs 32 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a364516491a2b0625042a67190414031402121402130432063a761a792b674a6b965b4654265b9a495a4a1946194ba64a9645364a654604332414031a321214021304320))).map Grid.toRows)
private def box12864_13_gram23_run0 : Option (Grid 12) := box12864_13_gram23_run0Rows.map Grid.ofRows
private theorem box12864_13_gram23_run0_eq : (box12864_13_gram21_right.bind (run row12864Orientation.signs 32 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a364516491a2b0625042a67190414031402121402130432063a761a792b674a6b965b4654265b9a495a4a1946194ba64a9645364a654604332414031a321214021304320)) = box12864_13_gram23_run0 := by decide +kernel

private def box12864_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram23_run0.bind (run row12864Orientation.signs 32 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a3645164))).map Grid.toRows)
private def box12864_13_gram23_run32 : Option (Grid 12) := box12864_13_gram23_run32Rows.map Grid.ofRows
private theorem box12864_13_gram23_run32_eq : (box12864_13_gram23_run0.bind (run row12864Orientation.signs 32 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a3645164)) = box12864_13_gram23_run32 := by decide +kernel

private theorem box12864_13_gram23_run : box12864_13_gram21_right.bind (run row12864Orientation.signs 64 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a364516491a2b0625042a67190414031402121402130432063a761a792b674a6b965b4654265b9a495a4a1946194ba64a9645364a654604332414031a321214021304320) = box12864_13_gram23_run32 :=
  run_from_eq row12864Orientation.signs 32 32 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a364516491a2b0625042a67190414031402121402130432063a761a792b674a6b965b4654265b9a495a4a1946194ba64a9645364a654604332414031a321214021304320 box12864_13_gram23_run0_eq (box12864_13_gram23_run32_eq)

def box12864_13_gram23 : Tree 12 := .close 64 0x9075976595a4a964976450735092536275a1a67174619051324121304320321090b863a761a792b674a6b9659165216570b495a4a1946194b964a964a364516491a2b0625042a67190414031402121402130432063a761a792b674a6b965b4654265b9a495a4a1946194ba64a9645364a654604332414031a321214021304320
private theorem box12864_13_gram23_checked : box12864_13_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram23_run (by decide +kernel)

def box12864_13_gram21 : Tree 12 := .split 39 0x32414031432063a74031a32121402130432032414031402121304320324140312130432091656194324140312130432091655164a25451423241403143204265403161a742b6b465b2659564a654 4 6 (-61671859677312) box12864_13_gram22 box12864_13_gram23
private theorem box12864_13_gram21_checked : box12864_13_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram21_run box12864_13_gram21_left_eq box12864_13_gram21_right_eq box12864_13_gram22_checked box12864_13_gram23_checked

private def box12864_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram20_right.bind (run row12864Orientation.signs 32 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320639591a2536232414031213043206395619491a2536232414031213043203241403121304320324140312130432063b43241403143b7b465b2654265a964a654))).map Grid.toRows)
private def box12864_13_gram24_run0 : Option (Grid 12) := box12864_13_gram24_run0Rows.map Grid.ofRows
private theorem box12864_13_gram24_run0_eq : (box12864_13_gram20_right.bind (run row12864Orientation.signs 32 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320639591a2536232414031213043206395619491a2536232414031213043203241403121304320324140312130432063b43241403143b7b465b2654265a964a654)) = box12864_13_gram24_run0 := by decide +kernel

private def box12864_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram24_run0.bind (run row12864Orientation.signs 26 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320))).map Grid.toRows)
private def box12864_13_gram24_run32 : Option (Grid 12) := box12864_13_gram24_run32Rows.map Grid.ofRows
private theorem box12864_13_gram24_run32_eq : (box12864_13_gram24_run0.bind (run row12864Orientation.signs 26 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320)) = box12864_13_gram24_run32 := by decide +kernel

private theorem box12864_13_gram24_run : box12864_13_gram20_right.bind (run row12864Orientation.signs 58 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320639591a2536232414031213043206395619491a2536232414031213043203241403121304320324140312130432063b43241403143b7b465b2654265a964a654) = box12864_13_gram24_run32 :=
  run_from_eq row12864Orientation.signs 32 26 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320639591a2536232414031213043206395619491a2536232414031213043203241403121304320324140312130432063b43241403143b7b465b2654265a964a654 box12864_13_gram24_run0_eq (box12864_13_gram24_run32_eq)

private def box12864_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram24_run32 0 0 4 6 (-61671859677312) false).map Grid.toRows)
private def box12864_13_gram24_left : Option (Grid 12) := box12864_13_gram24_leftRows.map Grid.ofRows
private theorem box12864_13_gram24_left_eq : splitChild? row12864Orientation.signs box12864_13_gram24_run32 0 0 4 6 (-61671859677312) false = box12864_13_gram24_left := by decide +kernel

private def box12864_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram24_run32 0 0 4 6 (-61671859677312) true).map Grid.toRows)
private def box12864_13_gram24_right : Option (Grid 12) := box12864_13_gram24_rightRows.map Grid.ofRows
private theorem box12864_13_gram24_right_eq : splitChild? row12864Orientation.signs box12864_13_gram24_run32 0 0 4 6 (-61671859677312) true = box12864_13_gram24_right := by decide +kernel

private def box12864_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram24_left.bind (run row12864Orientation.signs 21 0x7163635261522130321021656194516491a26152213061945364a164516491a253626152324121304320))).map Grid.toRows)
private def box12864_13_gram25_run0 : Option (Grid 12) := box12864_13_gram25_run0Rows.map Grid.ofRows
private theorem box12864_13_gram25_run0_eq : (box12864_13_gram24_left.bind (run row12864Orientation.signs 21 0x7163635261522130321021656194516491a26152213061945364a164516491a253626152324121304320)) = box12864_13_gram25_run0 := by decide +kernel

private theorem box12864_13_gram25_run : box12864_13_gram24_left.bind (run row12864Orientation.signs 21 0x7163635261522130321021656194516491a26152213061945364a164516491a253626152324121304320) = box12864_13_gram25_run0 :=
  box12864_13_gram25_run0_eq

def box12864_13_gram25 : Tree 12 := .close 21 0x7163635261522130321021656194516491a26152213061945364a164516491a253626152324121304320
private theorem box12864_13_gram25_checked : box12864_13_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram25_run (by decide +kernel)

private def box12864_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram24_right.bind (run row12864Orientation.signs 32 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194b964a1649164516491a25362b062615290414031402121304320321092b6b965b46542652165b9a495a46194a96453645164a654604391a26152403121304320))).map Grid.toRows)
private def box12864_13_gram26_run0 : Option (Grid 12) := box12864_13_gram26_run0Rows.map Grid.ofRows
private theorem box12864_13_gram26_run0_eq : (box12864_13_gram24_right.bind (run row12864Orientation.signs 32 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194b964a1649164516491a25362b062615290414031402121304320321092b6b965b46542652165b9a495a46194a96453645164a654604391a26152403121304320)) = box12864_13_gram26_run0 := by decide +kernel

private def box12864_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram26_run0.bind (run row12864Orientation.signs 18 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194))).map Grid.toRows)
private def box12864_13_gram26_run32 : Option (Grid 12) := box12864_13_gram26_run32Rows.map Grid.ofRows
private theorem box12864_13_gram26_run32_eq : (box12864_13_gram26_run0.bind (run row12864Orientation.signs 18 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194)) = box12864_13_gram26_run32 := by decide +kernel

private theorem box12864_13_gram26_run : box12864_13_gram24_right.bind (run row12864Orientation.signs 50 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194b964a1649164516491a25362b062615290414031402121304320321092b6b965b46542652165b9a495a46194a96453645164a654604391a26152403121304320) = box12864_13_gram26_run32 :=
  run_from_eq row12864Orientation.signs 32 18 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194b964a1649164516491a25362b062615290414031402121304320321092b6b965b46542652165b9a495a46194a96453645164a654604391a26152403121304320 box12864_13_gram26_run0_eq (box12864_13_gram26_run32_eq)

def box12864_13_gram26 : Tree 12 := .close 50 0x70637053605350925362635275a190414031402121304320321090b892b6639521656194b964a1649164516491a25362b062615290414031402121304320321092b6b965b46542652165b9a495a46194a96453645164a654604391a26152403121304320
private theorem box12864_13_gram26_checked : box12864_13_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram26_run (by decide +kernel)

def box12864_13_gram24 : Tree 12 := .split 58 0x6194a164516491a26152324151646152619451646152214021305120506232414031402121304320516460433241403121304320639591a2536232414031213043206395619491a2536232414031213043203241403121304320324140312130432063b43241403143b7b465b2654265a964a654 4 6 (-61671859677312) box12864_13_gram25 box12864_13_gram26
private theorem box12864_13_gram24_checked : box12864_13_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram24_run box12864_13_gram24_left_eq box12864_13_gram24_right_eq box12864_13_gram25_checked box12864_13_gram26_checked

def box12864_13_gram20 : Tree 12 := .split 6 0x619491a242b661b4a964a654 5 6 (83558680414441) box12864_13_gram21 box12864_13_gram24
private theorem box12864_13_gram20_checked : box12864_13_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram20_run box12864_13_gram20_left_eq box12864_13_gram20_right_eq box12864_13_gram21_checked box12864_13_gram24_checked

private def box12864_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram19_right.bind (run row12864Orientation.signs 32 0x60434031432063955362639553623241403140212130432063955362603232414031213043206395536232414031213043206395324140312130432032414031213043203241403143204265403142b661b46194b3645364))).map Grid.toRows)
private def box12864_13_gram27_run0 : Option (Grid 12) := box12864_13_gram27_run0Rows.map Grid.ofRows
private theorem box12864_13_gram27_run0_eq : (box12864_13_gram19_right.bind (run row12864Orientation.signs 32 0x60434031432063955362639553623241403140212130432063955362603232414031213043206395536232414031213043206395324140312130432032414031213043203241403143204265403142b661b46194b3645364)) = box12864_13_gram27_run0 := by decide +kernel

private def box12864_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram27_run0.bind (run row12864Orientation.signs 12 0x604340314320639553626395536232414031402121304320))).map Grid.toRows)
private def box12864_13_gram27_run32 : Option (Grid 12) := box12864_13_gram27_run32Rows.map Grid.ofRows
private theorem box12864_13_gram27_run32_eq : (box12864_13_gram27_run0.bind (run row12864Orientation.signs 12 0x604340314320639553626395536232414031402121304320)) = box12864_13_gram27_run32 := by decide +kernel

private theorem box12864_13_gram27_run : box12864_13_gram19_right.bind (run row12864Orientation.signs 44 0x60434031432063955362639553623241403140212130432063955362603232414031213043206395536232414031213043206395324140312130432032414031213043203241403143204265403142b661b46194b3645364) = box12864_13_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 12 0x60434031432063955362639553623241403140212130432063955362603232414031213043206395536232414031213043206395324140312130432032414031213043203241403143204265403142b661b46194b3645364 box12864_13_gram27_run0_eq (box12864_13_gram27_run32_eq)

private def box12864_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram27_run32 0 0 5 6 (83558680414441) false).map Grid.toRows)
private def box12864_13_gram27_left : Option (Grid 12) := box12864_13_gram27_leftRows.map Grid.ofRows
private theorem box12864_13_gram27_left_eq : splitChild? row12864Orientation.signs box12864_13_gram27_run32 0 0 5 6 (83558680414441) false = box12864_13_gram27_left := by decide +kernel

private def box12864_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_13_gram27_run32 0 0 5 6 (83558680414441) true).map Grid.toRows)
private def box12864_13_gram27_right : Option (Grid 12) := box12864_13_gram27_rightRows.map Grid.ofRows
private theorem box12864_13_gram27_right_eq : splitChild? row12864Orientation.signs box12864_13_gram27_run32 0 0 5 6 (83558680414441) true = box12864_13_gram27_right := by decide +kernel

private def box12864_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram27_left.bind (run row12864Orientation.signs 32 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a32140212140743021304320421063a782b670b4b06232414031a3214021214082302130432032414031402121402130432061a774a68695b265426595a4a964a6543241403121304320))).map Grid.toRows)
private def box12864_13_gram28_run0 : Option (Grid 12) := box12864_13_gram28_run0Rows.map Grid.ofRows
private theorem box12864_13_gram28_run0_eq : (box12864_13_gram27_left.bind (run row12864Orientation.signs 32 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a32140212140743021304320421063a782b670b4b06232414031a3214021214082302130432032414031402121402130432061a774a68695b265426595a4a964a6543241403121304320)) = box12864_13_gram28_run0 := by decide +kernel

private def box12864_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram28_run0.bind (run row12864Orientation.signs 32 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a3214021214074302130))).map Grid.toRows)
private def box12864_13_gram28_run32 : Option (Grid 12) := box12864_13_gram28_run32Rows.map Grid.ofRows
private theorem box12864_13_gram28_run32_eq : (box12864_13_gram28_run0.bind (run row12864Orientation.signs 32 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a3214021214074302130)) = box12864_13_gram28_run32 := by decide +kernel

private def box12864_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram28_run32.bind (run row12864Orientation.signs 11 0x806386b28652823185b021402130632060a785b68695))).map Grid.toRows)
private def box12864_13_gram28_run64 : Option (Grid 12) := box12864_13_gram28_run64Rows.map Grid.ofRows
private theorem box12864_13_gram28_run64_eq : (box12864_13_gram28_run32.bind (run row12864Orientation.signs 11 0x806386b28652823185b021402130632060a785b68695)) = box12864_13_gram28_run64 := by decide +kernel

private theorem box12864_13_gram28_run : box12864_13_gram27_left.bind (run row12864Orientation.signs 75 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a32140212140743021304320421063a782b670b4b06232414031a3214021214082302130432032414031402121402130432061a774a68695b265426595a4a964a6543241403121304320) = box12864_13_gram28_run64 :=
  run_from_eq row12864Orientation.signs 32 43 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a32140212140743021304320421063a782b670b4b06232414031a3214021214082302130432032414031402121402130432061a774a68695b265426595a4a964a6543241403121304320 box12864_13_gram28_run0_eq (run_from_eq row12864Orientation.signs 32 11 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a3214021214074302130 box12864_13_gram28_run32_eq (box12864_13_gram28_run64_eq))

def box12864_13_gram28 : Tree 12 := .close 75 0x806386b28652823185b021402130632060a785b68695a0548573a07386437043604381a2a8925362b0625062603275a132414031a3212130432084b763a75164a254a8736043613232414031a32140212140743021304320421063a782b670b4b06232414031a3214021214082302130432032414031402121402130432061a774a68695b265426595a4a964a6543241403121304320
private theorem box12864_13_gram28_checked : box12864_13_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box12864_13_gram28_run (by decide +kernel)

private def box12864_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram27_right.bind (run row12864Orientation.signs 32 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b06250626152613275a132414031402121402130432063955164604353626152324140314021214021304320512085b686956395b465b26542655364536250623241403121304320))).map Grid.toRows)
private def box12864_13_gram29_run0 : Option (Grid 12) := box12864_13_gram29_run0Rows.map Grid.ofRows
private theorem box12864_13_gram29_run0_eq : (box12864_13_gram27_right.bind (run row12864Orientation.signs 32 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b06250626152613275a132414031402121402130432063955164604353626152324140314021214021304320512085b686956395b465b26542655364536250623241403121304320)) = box12864_13_gram29_run0 := by decide +kernel

private def box12864_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram29_run0.bind (run row12864Orientation.signs 32 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b062506261526132))).map Grid.toRows)
private def box12864_13_gram29_run32 : Option (Grid 12) := box12864_13_gram29_run32Rows.map Grid.ofRows
private theorem box12864_13_gram29_run32_eq : (box12864_13_gram29_run0.bind (run row12864Orientation.signs 32 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b062506261526132)) = box12864_13_gram29_run32 := by decide +kernel

private def box12864_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_13_gram29_run32.bind (run row12864Orientation.signs 1 0x8520))).map Grid.toRows)
private def box12864_13_gram29_run64 : Option (Grid 12) := box12864_13_gram29_run64Rows.map Grid.ofRows
private theorem box12864_13_gram29_run64_eq : (box12864_13_gram29_run32.bind (run row12864Orientation.signs 1 0x8520)) = box12864_13_gram29_run64 := by decide +kernel

private theorem box12864_13_gram29_run : box12864_13_gram27_right.bind (run row12864Orientation.signs 65 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b06250626152613275a132414031402121402130432063955164604353626152324140314021214021304320512085b686956395b465b26542655364536250623241403121304320) = box12864_13_gram29_run64 :=
  run_from_eq row12864Orientation.signs 32 33 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b06250626152613275a132414031402121402130432063955164604353626152324140314021214021304320512085b686956395b465b26542655364536250623241403121304320 box12864_13_gram29_run0_eq (run_from_eq row12864Orientation.signs 32 1 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b062506261526132 box12864_13_gram29_run32_eq (box12864_13_gram29_run64_eq))

def box12864_13_gram29 : Tree 12 := .close 65 0x852080b7508785b682b686b586957085b783758385738753b36253625062635275a13241823185b0213043206395516481738753b04360435362b06250626152613275a132414031402121402130432063955164604353626152324140314021214021304320512085b686956395b465b26542655364536250623241403121304320
private theorem box12864_13_gram29_checked : box12864_13_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box12864_13_gram29_run (by decide +kernel)

def box12864_13_gram27 : Tree 12 := .split 44 0x60434031432063955362639553623241403140212130432063955362603232414031213043206395536232414031213043206395324140312130432032414031213043203241403143204265403142b661b46194b3645364 5 6 (83558680414441) box12864_13_gram28 box12864_13_gram29
private theorem box12864_13_gram27_checked : box12864_13_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram27_run box12864_13_gram27_left_eq box12864_13_gram27_right_eq box12864_13_gram28_checked box12864_13_gram29_checked

def box12864_13_gram19 : Tree 12 := .split 2 0xb1a2b265 4 6 (-50342003818984) box12864_13_gram20 box12864_13_gram27
private theorem box12864_13_gram19_checked : box12864_13_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram19_run box12864_13_gram19_left_eq box12864_13_gram19_right_eq box12864_13_gram20_checked box12864_13_gram27_checked

def box12864_13_gram17 : Tree 12 := .split 0 0x0 5 6 (64933217643737) box12864_13_gram18 box12864_13_gram19
private theorem box12864_13_gram17_checked : box12864_13_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12864_13_gram17_run box12864_13_gram17_left_eq box12864_13_gram17_right_eq box12864_13_gram18_checked box12864_13_gram19_checked

def box12864_13_gram5 : Tree 12 := .split 0 0x0 4 6 (-73001715535640) box12864_13_gram6 box12864_13_gram17
theorem box12864_13_gram5_checked : box12864_13_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12864_13_gram5_run box12864_13_gram5_left_eq box12864_13_gram5_right_eq box12864_13_gram6_checked box12864_13_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
