module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.Bounds

/-! # Gram checks for row 22839 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram0_left.bind (run row22839Orientation.signs 2 0x95415021))).map Grid.toRows)
private def box22839_3_gram1_run0 : Option (Grid 12) := box22839_3_gram1_run0Rows.map Grid.ofRows
private theorem box22839_3_gram1_run0_eq : (box22839_3_gram0_left.bind (run row22839Orientation.signs 2 0x95415021)) = box22839_3_gram1_run0 := by decide +kernel

private theorem box22839_3_gram1_run : box22839_3_gram0_left.bind (run row22839Orientation.signs 2 0x95415021) = box22839_3_gram1_run0 :=
  box22839_3_gram1_run0_eq

private def box22839_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram1_run0 0 0 4 5 (67434296973385) false).map Grid.toRows)
private def box22839_3_gram1_left : Option (Grid 12) := box22839_3_gram1_leftRows.map Grid.ofRows
private theorem box22839_3_gram1_left_eq : splitChild? row22839Orientation.signs box22839_3_gram1_run0 0 0 4 5 (67434296973385) false = box22839_3_gram1_left := by decide +kernel

private def box22839_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram1_run0 0 0 4 5 (67434296973385) true).map Grid.toRows)
private def box22839_3_gram1_right : Option (Grid 12) := box22839_3_gram1_rightRows.map Grid.ofRows
private theorem box22839_3_gram1_right_eq : splitChild? row22839Orientation.signs box22839_3_gram1_run0 0 0 4 5 (67434296973385) true = box22839_3_gram1_right := by decide +kernel

private def box22839_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram1_left.bind (run row22839Orientation.signs 3 0xa574a7434351))).map Grid.toRows)
private def box22839_3_gram2_run0 : Option (Grid 12) := box22839_3_gram2_run0Rows.map Grid.ofRows
private theorem box22839_3_gram2_run0_eq : (box22839_3_gram1_left.bind (run row22839Orientation.signs 3 0xa574a7434351)) = box22839_3_gram2_run0 := by decide +kernel

private theorem box22839_3_gram2_run : box22839_3_gram1_left.bind (run row22839Orientation.signs 3 0xa574a7434351) = box22839_3_gram2_run0 :=
  box22839_3_gram2_run0_eq

private def box22839_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram2_run0 0 0 0 5 (174748552144400) false).map Grid.toRows)
private def box22839_3_gram2_left : Option (Grid 12) := box22839_3_gram2_leftRows.map Grid.ofRows
private theorem box22839_3_gram2_left_eq : splitChild? row22839Orientation.signs box22839_3_gram2_run0 0 0 0 5 (174748552144400) false = box22839_3_gram2_left := by decide +kernel

private def box22839_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram2_run0 0 0 0 5 (174748552144400) true).map Grid.toRows)
private def box22839_3_gram2_right : Option (Grid 12) := box22839_3_gram2_rightRows.map Grid.ofRows
private theorem box22839_3_gram2_right_eq : splitChild? row22839Orientation.signs box22839_3_gram2_run0 0 0 0 5 (174748552144400) true = box22839_3_gram2_right := by decide +kernel

private def box22839_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram2_left.bind (run row22839Orientation.signs 4 0x54bab46554606540))).map Grid.toRows)
private def box22839_3_gram3_run0 : Option (Grid 12) := box22839_3_gram3_run0Rows.map Grid.ofRows
private theorem box22839_3_gram3_run0_eq : (box22839_3_gram2_left.bind (run row22839Orientation.signs 4 0x54bab46554606540)) = box22839_3_gram3_run0 := by decide +kernel

private theorem box22839_3_gram3_run : box22839_3_gram2_left.bind (run row22839Orientation.signs 4 0x54bab46554606540) = box22839_3_gram3_run0 :=
  box22839_3_gram3_run0_eq

def box22839_3_gram3 : Tree 12 := .close 4 0x54bab46554606540
private theorem box22839_3_gram3_checked : box22839_3_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram3_run (by decide +kernel)

private def box22839_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram2_right.bind (run row22839Orientation.signs 18 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b0626052a690b265b054a0546540))).map Grid.toRows)
private def box22839_3_gram4_run0 : Option (Grid 12) := box22839_3_gram4_run0Rows.map Grid.ofRows
private theorem box22839_3_gram4_run0_eq : (box22839_3_gram2_right.bind (run row22839Orientation.signs 18 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b0626052a690b265b054a0546540)) = box22839_3_gram4_run0 := by decide +kernel

private theorem box22839_3_gram4_run : box22839_3_gram2_right.bind (run row22839Orientation.signs 18 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b0626052a690b265b054a0546540) = box22839_3_gram4_run0 :=
  box22839_3_gram4_run0_eq

def box22839_3_gram4 : Tree 12 := .close 18 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b0626052a690b265b054a0546540
private theorem box22839_3_gram4_checked : box22839_3_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram4_run (by decide +kernel)

def box22839_3_gram2 : Tree 12 := .split 3 0xa574a7434351 0 5 (174748552144400) box22839_3_gram3 box22839_3_gram4
private theorem box22839_3_gram2_checked : box22839_3_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram2_run box22839_3_gram2_left_eq box22839_3_gram2_right_eq box22839_3_gram3_checked box22839_3_gram4_checked

private theorem box22839_3_gram5_run : box22839_3_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_3_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_3_gram1_right

private def box22839_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram1_right 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box22839_3_gram5_left : Option (Grid 12) := box22839_3_gram5_leftRows.map Grid.ofRows
private theorem box22839_3_gram5_left_eq : splitChild? row22839Orientation.signs box22839_3_gram1_right 0 0 0 5 (162140989275806) false = box22839_3_gram5_left := by decide +kernel

private def box22839_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram1_right 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box22839_3_gram5_right : Option (Grid 12) := box22839_3_gram5_rightRows.map Grid.ofRows
private theorem box22839_3_gram5_right_eq : splitChild? row22839Orientation.signs box22839_3_gram1_right 0 0 0 5 (162140989275806) true = box22839_3_gram5_right := by decide +kernel

private def box22839_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram5_left.bind (run row22839Orientation.signs 31 0xa5b6a6b5a674a574a743764275327351435142515460426021506540531032107385a5735021649021502130321060527532735185315021215065405310))).map Grid.toRows)
private def box22839_3_gram6_run0 : Option (Grid 12) := box22839_3_gram6_run0Rows.map Grid.ofRows
private theorem box22839_3_gram6_run0_eq : (box22839_3_gram5_left.bind (run row22839Orientation.signs 31 0xa5b6a6b5a674a574a743764275327351435142515460426021506540531032107385a5735021649021502130321060527532735185315021215065405310)) = box22839_3_gram6_run0 := by decide +kernel

private theorem box22839_3_gram6_run : box22839_3_gram5_left.bind (run row22839Orientation.signs 31 0xa5b6a6b5a674a574a743764275327351435142515460426021506540531032107385a5735021649021502130321060527532735185315021215065405310) = box22839_3_gram6_run0 :=
  box22839_3_gram6_run0_eq

def box22839_3_gram6 : Tree 12 := .close 31 0xa5b6a6b5a674a574a743764275327351435142515460426021506540531032107385a5735021649021502130321060527532735185315021215065405310
private theorem box22839_3_gram6_checked : box22839_3_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram6_run (by decide +kernel)

private theorem box22839_3_gram7_run : box22839_3_gram5_right.bind (run row22839Orientation.signs 0 0x0) = box22839_3_gram5_right :=
  run_from_zero row22839Orientation.signs 0 box22839_3_gram5_right

private def box22839_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram5_right 0 0 4 5 (90406185272195) false).map Grid.toRows)
private def box22839_3_gram7_left : Option (Grid 12) := box22839_3_gram7_leftRows.map Grid.ofRows
private theorem box22839_3_gram7_left_eq : splitChild? row22839Orientation.signs box22839_3_gram5_right 0 0 4 5 (90406185272195) false = box22839_3_gram7_left := by decide +kernel

private def box22839_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram5_right 0 0 4 5 (90406185272195) true).map Grid.toRows)
private def box22839_3_gram7_right : Option (Grid 12) := box22839_3_gram7_rightRows.map Grid.ofRows
private theorem box22839_3_gram7_right_eq : splitChild? row22839Orientation.signs box22839_3_gram5_right 0 0 4 5 (90406185272195) true = box22839_3_gram7_right := by decide +kernel

private def box22839_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram7_left.bind (run row22839Orientation.signs 5 0xb465b265654064904051))).map Grid.toRows)
private def box22839_3_gram8_run0 : Option (Grid 12) := box22839_3_gram8_run0Rows.map Grid.ofRows
private theorem box22839_3_gram8_run0_eq : (box22839_3_gram7_left.bind (run row22839Orientation.signs 5 0xb465b265654064904051)) = box22839_3_gram8_run0 := by decide +kernel

private theorem box22839_3_gram8_run : box22839_3_gram7_left.bind (run row22839Orientation.signs 5 0xb465b265654064904051) = box22839_3_gram8_run0 :=
  box22839_3_gram8_run0_eq

private def box22839_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram8_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22839_3_gram8_left : Option (Grid 12) := box22839_3_gram8_leftRows.map Grid.ofRows
private theorem box22839_3_gram8_left_eq : splitChild? row22839Orientation.signs box22839_3_gram8_run0 0 0 0 5 (183703308021025) false = box22839_3_gram8_left := by decide +kernel

private def box22839_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram8_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22839_3_gram8_right : Option (Grid 12) := box22839_3_gram8_rightRows.map Grid.ofRows
private theorem box22839_3_gram8_right_eq : splitChild? row22839Orientation.signs box22839_3_gram8_run0 0 0 0 5 (183703308021025) true = box22839_3_gram8_right := by decide +kernel

private def box22839_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram8_left.bind (run row22839Orientation.signs 28 0xa1b5b1a4a574a164a754a154615475326490b460321054baa6b5b465a574b054a743b0626152605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_3_gram9_run0 : Option (Grid 12) := box22839_3_gram9_run0Rows.map Grid.ofRows
private theorem box22839_3_gram9_run0_eq : (box22839_3_gram8_left.bind (run row22839Orientation.signs 28 0xa1b5b1a4a574a164a754a154615475326490b460321054baa6b5b465a574b054a743b0626152605275327351435140513250215065405310)) = box22839_3_gram9_run0 := by decide +kernel

private theorem box22839_3_gram9_run : box22839_3_gram8_left.bind (run row22839Orientation.signs 28 0xa1b5b1a4a574a164a754a154615475326490b460321054baa6b5b465a574b054a743b0626152605275327351435140513250215065405310) = box22839_3_gram9_run0 :=
  box22839_3_gram9_run0_eq

def box22839_3_gram9 : Tree 12 := .close 28 0xa1b5b1a4a574a164a754a154615475326490b460321054baa6b5b465a574b054a743b0626152605275327351435140513250215065405310
private theorem box22839_3_gram9_checked : box22839_3_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram9_run (by decide +kernel)

private def box22839_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram8_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b062b26595406540605240516540))).map Grid.toRows)
private def box22839_3_gram10_run0 : Option (Grid 12) := box22839_3_gram10_run0Rows.map Grid.ofRows
private theorem box22839_3_gram10_run0_eq : (box22839_3_gram8_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b062b26595406540605240516540)) = box22839_3_gram10_run0 := by decide +kernel

private theorem box22839_3_gram10_run : box22839_3_gram8_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b062b26595406540605240516540) = box22839_3_gram10_run0 :=
  box22839_3_gram10_run0_eq

def box22839_3_gram10 : Tree 12 := .close 15 0x54baa574a78484bab895b960b460b054b062b26595406540605240516540
private theorem box22839_3_gram10_checked : box22839_3_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram10_run (by decide +kernel)

def box22839_3_gram8 : Tree 12 := .split 5 0xb465b265654064904051 0 5 (183703308021025) box22839_3_gram9 box22839_3_gram10
private theorem box22839_3_gram8_checked : box22839_3_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram8_run box22839_3_gram8_left_eq box22839_3_gram8_right_eq box22839_3_gram9_checked box22839_3_gram10_checked

private def box22839_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram7_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_3_gram11_run0 : Option (Grid 12) := box22839_3_gram11_run0Rows.map Grid.ofRows
private theorem box22839_3_gram11_run0_eq : (box22839_3_gram7_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_3_gram11_run0 := by decide +kernel

private theorem box22839_3_gram11_run : box22839_3_gram7_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_3_gram11_run0 :=
  box22839_3_gram11_run0_eq

private def box22839_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram11_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22839_3_gram11_left : Option (Grid 12) := box22839_3_gram11_leftRows.map Grid.ofRows
private theorem box22839_3_gram11_left_eq : splitChild? row22839Orientation.signs box22839_3_gram11_run0 0 0 0 5 (183703308021025) false = box22839_3_gram11_left := by decide +kernel

private def box22839_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram11_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22839_3_gram11_right : Option (Grid 12) := box22839_3_gram11_rightRows.map Grid.ofRows
private theorem box22839_3_gram11_right_eq : splitChild? row22839Orientation.signs box22839_3_gram11_run0 0 0 0 5 (183703308021025) true = box22839_3_gram11_right := by decide +kernel

private def box22839_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram11_left.bind (run row22839Orientation.signs 28 0x54baa5747532a784b460321084bab895b054b8906490b960b460b065b054a5732153b0628475b26560527351805140518531954065405310))).map Grid.toRows)
private def box22839_3_gram12_run0 : Option (Grid 12) := box22839_3_gram12_run0Rows.map Grid.ofRows
private theorem box22839_3_gram12_run0_eq : (box22839_3_gram11_left.bind (run row22839Orientation.signs 28 0x54baa5747532a784b460321084bab895b054b8906490b960b460b065b054a5732153b0628475b26560527351805140518531954065405310)) = box22839_3_gram12_run0 := by decide +kernel

private theorem box22839_3_gram12_run : box22839_3_gram11_left.bind (run row22839Orientation.signs 28 0x54baa5747532a784b460321084bab895b054b8906490b960b460b065b054a5732153b0628475b26560527351805140518531954065405310) = box22839_3_gram12_run0 :=
  box22839_3_gram12_run0_eq

def box22839_3_gram12 : Tree 12 := .close 28 0x54baa5747532a784b460321084bab895b054b8906490b960b460b065b054a5732153b0628475b26560527351805140518531954065405310
private theorem box22839_3_gram12_checked : box22839_3_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram12_run (by decide +kernel)

private def box22839_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram11_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_3_gram13_run0 : Option (Grid 12) := box22839_3_gram13_run0Rows.map Grid.ofRows
private theorem box22839_3_gram13_run0_eq : (box22839_3_gram11_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_3_gram13_run0 := by decide +kernel

private theorem box22839_3_gram13_run : box22839_3_gram11_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_3_gram13_run0 :=
  box22839_3_gram13_run0_eq

private def box22839_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram13_run0 0 0 4 5 (101892129421600) false).map Grid.toRows)
private def box22839_3_gram13_left : Option (Grid 12) := box22839_3_gram13_leftRows.map Grid.ofRows
private theorem box22839_3_gram13_left_eq : splitChild? row22839Orientation.signs box22839_3_gram13_run0 0 0 4 5 (101892129421600) false = box22839_3_gram13_left := by decide +kernel

private def box22839_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram13_run0 0 0 4 5 (101892129421600) true).map Grid.toRows)
private def box22839_3_gram13_right : Option (Grid 12) := box22839_3_gram13_rightRows.map Grid.ofRows
private theorem box22839_3_gram13_right_eq : splitChild? row22839Orientation.signs box22839_3_gram13_run0 0 0 4 5 (101892129421600) true = box22839_3_gram13_right := by decide +kernel

private def box22839_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram13_left.bind (run row22839Orientation.signs 32 0xb185b17585b4b8a4b7a4b1a4b784b8548541b46084bab4a8a1878475a784b854b054854184bab895b960b460b054b062b465b2659540654084757154605240516540))).map Grid.toRows)
private def box22839_3_gram14_run0 : Option (Grid 12) := box22839_3_gram14_run0Rows.map Grid.ofRows
private theorem box22839_3_gram14_run0_eq : (box22839_3_gram13_left.bind (run row22839Orientation.signs 32 0xb185b17585b4b8a4b7a4b1a4b784b8548541b46084bab4a8a1878475a784b854b054854184bab895b960b460b054b062b465b2659540654084757154605240516540)) = box22839_3_gram14_run0 := by decide +kernel

private def box22839_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram14_run0.bind (run row22839Orientation.signs 1 0xb185))).map Grid.toRows)
private def box22839_3_gram14_run32 : Option (Grid 12) := box22839_3_gram14_run32Rows.map Grid.ofRows
private theorem box22839_3_gram14_run32_eq : (box22839_3_gram14_run0.bind (run row22839Orientation.signs 1 0xb185)) = box22839_3_gram14_run32 := by decide +kernel

private theorem box22839_3_gram14_run : box22839_3_gram13_left.bind (run row22839Orientation.signs 33 0xb185b17585b4b8a4b7a4b1a4b784b8548541b46084bab4a8a1878475a784b854b054854184bab895b960b460b054b062b465b2659540654084757154605240516540) = box22839_3_gram14_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0xb185b17585b4b8a4b7a4b1a4b784b8548541b46084bab4a8a1878475a784b854b054854184bab895b960b460b054b062b465b2659540654084757154605240516540 box22839_3_gram14_run0_eq (box22839_3_gram14_run32_eq)

def box22839_3_gram14 : Tree 12 := .close 33 0xb185b17585b4b8a4b7a4b1a4b784b8548541b46084bab4a8a1878475a784b854b054854184bab895b960b460b054b062b465b2659540654084757154605240516540
private theorem box22839_3_gram14_checked : box22839_3_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram14_run (by decide +kernel)

private theorem box22839_3_gram15_run : box22839_3_gram13_right.bind (run row22839Orientation.signs 0 0x0) = box22839_3_gram13_right :=
  run_from_zero row22839Orientation.signs 0 box22839_3_gram13_right

private def box22839_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram13_right 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box22839_3_gram15_left : Option (Grid 12) := box22839_3_gram15_leftRows.map Grid.ofRows
private theorem box22839_3_gram15_left_eq : splitChild? row22839Orientation.signs box22839_3_gram13_right 0 0 0 5 (194484467393635) false = box22839_3_gram15_left := by decide +kernel

private def box22839_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram13_right 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box22839_3_gram15_right : Option (Grid 12) := box22839_3_gram15_rightRows.map Grid.ofRows
private theorem box22839_3_gram15_right_eq : splitChild? row22839Orientation.signs box22839_3_gram13_right 0 0 0 5 (194484467393635) true = box22839_3_gram15_right := by decide +kernel

private def box22839_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram15_left.bind (run row22839Orientation.signs 28 0x82438432824084bab895985385718271b960b4607154b0544253b0626052954065403210b265753273514351805140518531215065405310))).map Grid.toRows)
private def box22839_3_gram16_run0 : Option (Grid 12) := box22839_3_gram16_run0Rows.map Grid.ofRows
private theorem box22839_3_gram16_run0_eq : (box22839_3_gram15_left.bind (run row22839Orientation.signs 28 0x82438432824084bab895985385718271b960b4607154b0544253b0626052954065403210b265753273514351805140518531215065405310)) = box22839_3_gram16_run0 := by decide +kernel

private theorem box22839_3_gram16_run : box22839_3_gram15_left.bind (run row22839Orientation.signs 28 0x82438432824084bab895985385718271b960b4607154b0544253b0626052954065403210b265753273514351805140518531215065405310) = box22839_3_gram16_run0 :=
  box22839_3_gram16_run0_eq

def box22839_3_gram16 : Tree 12 := .close 28 0x82438432824084bab895985385718271b960b4607154b0544253b0626052954065403210b265753273514351805140518531215065405310
private theorem box22839_3_gram16_checked : box22839_3_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram16_run (by decide +kernel)

private def box22839_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram15_right.bind (run row22839Orientation.signs 14 0x321021536052654032102153a0436052435140513250215065405310))).map Grid.toRows)
private def box22839_3_gram17_run0 : Option (Grid 12) := box22839_3_gram17_run0Rows.map Grid.ofRows
private theorem box22839_3_gram17_run0_eq : (box22839_3_gram15_right.bind (run row22839Orientation.signs 14 0x321021536052654032102153a0436052435140513250215065405310)) = box22839_3_gram17_run0 := by decide +kernel

private theorem box22839_3_gram17_run : box22839_3_gram15_right.bind (run row22839Orientation.signs 14 0x321021536052654032102153a0436052435140513250215065405310) = box22839_3_gram17_run0 :=
  box22839_3_gram17_run0_eq

private def box22839_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram17_run0 0 0 4 5 (107635101496302) false).map Grid.toRows)
private def box22839_3_gram17_left : Option (Grid 12) := box22839_3_gram17_leftRows.map Grid.ofRows
private theorem box22839_3_gram17_left_eq : splitChild? row22839Orientation.signs box22839_3_gram17_run0 0 0 4 5 (107635101496302) false = box22839_3_gram17_left := by decide +kernel

private def box22839_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram17_run0 0 0 4 5 (107635101496302) true).map Grid.toRows)
private def box22839_3_gram17_right : Option (Grid 12) := box22839_3_gram17_rightRows.map Grid.ofRows
private theorem box22839_3_gram17_right_eq : splitChild? row22839Orientation.signs box22839_3_gram17_run0 0 0 4 5 (107635101496302) true = box22839_3_gram17_right := by decide +kernel

private def box22839_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram17_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b6b895b8a4a532b960b460a674a274a354b054a743a243b06260527642a5328532843282718430b465b265a274a354735471544253a743a24343514051425095406540))).map Grid.toRows)
private def box22839_3_gram18_run0 : Option (Grid 12) := box22839_3_gram18_run0Rows.map Grid.ofRows
private theorem box22839_3_gram18_run0_eq : (box22839_3_gram17_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b6b895b8a4a532b960b460a674a274a354b054a743a243b06260527642a5328532843282718430b465b265a274a354735471544253a743a24343514051425095406540)) = box22839_3_gram18_run0 := by decide +kernel

private def box22839_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram18_run0.bind (run row22839Orientation.signs 6 0x854185ba84baa5b9a5b6b895))).map Grid.toRows)
private def box22839_3_gram18_run32 : Option (Grid 12) := box22839_3_gram18_run32Rows.map Grid.ofRows
private theorem box22839_3_gram18_run32_eq : (box22839_3_gram18_run0.bind (run row22839Orientation.signs 6 0x854185ba84baa5b9a5b6b895)) = box22839_3_gram18_run32 := by decide +kernel

private theorem box22839_3_gram18_run : box22839_3_gram17_left.bind (run row22839Orientation.signs 38 0x854185ba84baa5b9a5b6b895b8a4a532b960b460a674a274a354b054a743a243b06260527642a5328532843282718430b465b265a274a354735471544253a743a24343514051425095406540) = box22839_3_gram18_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0x854185ba84baa5b9a5b6b895b8a4a532b960b460a674a274a354b054a743a243b06260527642a5328532843282718430b465b265a274a354735471544253a743a24343514051425095406540 box22839_3_gram18_run0_eq (box22839_3_gram18_run32_eq)

def box22839_3_gram18 : Tree 12 := .close 38 0x854185ba84baa5b9a5b6b895b8a4a532b960b460a674a274a354b054a743a243b06260527642a5328532843282718430b465b265a274a354735471544253a743a24343514051425095406540
private theorem box22839_3_gram18_checked : box22839_3_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram18_run (by decide +kernel)

private def box22839_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram17_right.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795a0546052a5326540a398a5b6a674a27497549853a743a24360527642853282719541a0416490a64095406540a3547354a1544253914390436052435140516540))).map Grid.toRows)
private def box22839_3_gram19_run0 : Option (Grid 12) := box22839_3_gram19_run0Rows.map Grid.ofRows
private theorem box22839_3_gram19_run0_eq : (box22839_3_gram17_right.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795a0546052a5326540a398a5b6a674a27497549853a743a24360527642853282719541a0416490a64095406540a3547354a1544253914390436052435140516540)) = box22839_3_gram19_run0 := by decide +kernel

private def box22839_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram19_run0.bind (run row22839Orientation.signs 22 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795))).map Grid.toRows)
private def box22839_3_gram19_run32 : Option (Grid 12) := box22839_3_gram19_run32Rows.map Grid.ofRows
private theorem box22839_3_gram19_run32_eq : (box22839_3_gram19_run0.bind (run row22839Orientation.signs 22 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795)) = box22839_3_gram19_run32 := by decide +kernel

private theorem box22839_3_gram19_run : box22839_3_gram17_right.bind (run row22839Orientation.signs 54 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795a0546052a5326540a398a5b6a674a27497549853a743a24360527642853282719541a0416490a64095406540a3547354a1544253914390436052435140516540) = box22839_3_gram19_run32 :=
  run_from_eq row22839Orientation.signs 32 22 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795a0546052a5326540a398a5b6a674a27497549853a743a24360527642853282719541a0416490a64095406540a3547354a1544253914390436052435140516540 box22839_3_gram19_run0_eq (box22839_3_gram19_run32_eq)

def box22839_3_gram19 : Tree 12 := .close 54 0xa5b6a6b5a674a574a754a753a532a24073a8a5b6a6b5a795a674a274a354a054a5326540a240a5b6a6b5a795a0546052a5326540a398a5b6a674a27497549853a743a24360527642853282719541a0416490a64095406540a3547354a1544253914390436052435140516540
private theorem box22839_3_gram19_checked : box22839_3_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram19_run (by decide +kernel)

def box22839_3_gram17 : Tree 12 := .split 14 0x321021536052654032102153a0436052435140513250215065405310 4 5 (107635101496302) box22839_3_gram18 box22839_3_gram19
private theorem box22839_3_gram17_checked : box22839_3_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram17_run box22839_3_gram17_left_eq box22839_3_gram17_right_eq box22839_3_gram18_checked box22839_3_gram19_checked

def box22839_3_gram15 : Tree 12 := .split 0 0x0 0 5 (194484467393635) box22839_3_gram16 box22839_3_gram17
private theorem box22839_3_gram15_checked : box22839_3_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram15_run box22839_3_gram15_left_eq box22839_3_gram15_right_eq box22839_3_gram16_checked box22839_3_gram17_checked

def box22839_3_gram13 : Tree 12 := .split 1 0x4051 4 5 (101892129421600) box22839_3_gram14 box22839_3_gram15
private theorem box22839_3_gram13_checked : box22839_3_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram13_run box22839_3_gram13_left_eq box22839_3_gram13_right_eq box22839_3_gram14_checked box22839_3_gram15_checked

def box22839_3_gram11 : Tree 12 := .split 2 0x64904051 0 5 (183703308021025) box22839_3_gram12 box22839_3_gram13
private theorem box22839_3_gram11_checked : box22839_3_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram11_run box22839_3_gram11_left_eq box22839_3_gram11_right_eq box22839_3_gram12_checked box22839_3_gram13_checked

def box22839_3_gram7 : Tree 12 := .split 0 0x0 4 5 (90406185272195) box22839_3_gram8 box22839_3_gram11
private theorem box22839_3_gram7_checked : box22839_3_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram7_run box22839_3_gram7_left_eq box22839_3_gram7_right_eq box22839_3_gram8_checked box22839_3_gram11_checked

def box22839_3_gram5 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box22839_3_gram6 box22839_3_gram7
private theorem box22839_3_gram5_checked : box22839_3_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram5_run box22839_3_gram5_left_eq box22839_3_gram5_right_eq box22839_3_gram6_checked box22839_3_gram7_checked

def box22839_3_gram1 : Tree 12 := .split 2 0x95415021 4 5 (67434296973385) box22839_3_gram2 box22839_3_gram5
theorem box22839_3_gram1_checked : box22839_3_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram1_run box22839_3_gram1_left_eq box22839_3_gram1_right_eq box22839_3_gram2_checked box22839_3_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
