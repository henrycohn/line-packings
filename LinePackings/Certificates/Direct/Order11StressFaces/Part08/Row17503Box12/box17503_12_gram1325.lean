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
private theorem box17503_12_gram1325_run : box17503_12_gram1324_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1324_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1324_left

private def box17503_12_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1324_left 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1325_left : Option (Grid 11) := box17503_12_gram1325_leftRows.map Grid.ofRows
private theorem box17503_12_gram1325_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1324_left 0 0 8 10 (-87961694398549) false = box17503_12_gram1325_left := by decide +kernel

private def box17503_12_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1324_left 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1325_right : Option (Grid 11) := box17503_12_gram1325_rightRows.map Grid.ofRows
private theorem box17503_12_gram1325_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1324_left 0 0 8 10 (-87961694398549) true = box17503_12_gram1325_right := by decide +kernel

private def box17503_12_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1325_left.bind (run row17503Orientation.signs 8 0x903175a154a19381a94175a891a851a8))).map Grid.toRows)
private def box17503_12_gram1326_run0 : Option (Grid 11) := box17503_12_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1326_run0_eq : (box17503_12_gram1325_left.bind (run row17503Orientation.signs 8 0x903175a154a19381a94175a891a851a8)) = box17503_12_gram1326_run0 := by decide +kernel

private theorem box17503_12_gram1326_run : box17503_12_gram1325_left.bind (run row17503Orientation.signs 8 0x903175a154a19381a94175a891a851a8) = box17503_12_gram1326_run0 :=
  box17503_12_gram1326_run0_eq

private def box17503_12_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1326_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1326_left : Option (Grid 11) := box17503_12_gram1326_leftRows.map Grid.ofRows
private theorem box17503_12_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1326_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1326_left := by decide +kernel

private def box17503_12_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1326_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1326_right : Option (Grid 11) := box17503_12_gram1326_rightRows.map Grid.ofRows
private theorem box17503_12_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1326_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1326_right := by decide +kernel

private def box17503_12_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1326_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a090a1a081a251a03151a8a3818031))).map Grid.toRows)
private def box17503_12_gram1327_run0 : Option (Grid 11) := box17503_12_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1327_run0_eq : (box17503_12_gram1326_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a090a1a081a251a03151a8a3818031)) = box17503_12_gram1327_run0 := by decide +kernel

private def box17503_12_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1327_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_12_gram1327_run8 : Option (Grid 11) := box17503_12_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1327_run8_eq : (box17503_12_gram1327_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_12_gram1327_run8 := by decide +kernel

private theorem box17503_12_gram1327_run : box17503_12_gram1326_left.bind (run row17503Orientation.signs 13 0xa25121a0a25121a0a25121a090a1a081a251a03151a8a3818031) = box17503_12_gram1327_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25121a090a1a081a251a03151a8a3818031 box17503_12_gram1327_run0_eq (box17503_12_gram1327_run8_eq)

private def box17503_12_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1327_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1327_left : Option (Grid 11) := box17503_12_gram1327_leftRows.map Grid.ofRows
private theorem box17503_12_gram1327_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1327_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1327_left := by decide +kernel

private def box17503_12_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1327_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1327_right : Option (Grid 11) := box17503_12_gram1327_rightRows.map Grid.ofRows
private theorem box17503_12_gram1327_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1327_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1327_right := by decide +kernel

private def box17503_12_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1327_left.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184908475a184a170a140a1a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1328_run0 : Option (Grid 11) := box17503_12_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1328_run0_eq : (box17503_12_gram1327_left.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184908475a184a170a140a1a081a25121a0)) = box17503_12_gram1328_run0 := by decide +kernel

private def box17503_12_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1328_run0.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184))).map Grid.toRows)
private def box17503_12_gram1328_run8 : Option (Grid 11) := box17503_12_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1328_run8_eq : (box17503_12_gram1328_run0.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184)) = box17503_12_gram1328_run8 := by decide +kernel

private def box17503_12_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1328_run8.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a1))).map Grid.toRows)
private def box17503_12_gram1328_run16 : Option (Grid 11) := box17503_12_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1328_run16_eq : (box17503_12_gram1328_run8.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a1)) = box17503_12_gram1328_run16 := by decide +kernel

private def box17503_12_gram1328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1328_run16.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a2517251))).map Grid.toRows)
private def box17503_12_gram1328_run24 : Option (Grid 11) := box17503_12_gram1328_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1328_run24_eq : (box17503_12_gram1328_run16.bind (run row17503Orientation.signs 8 0x709390a270929762905292a1a271a2517251)) = box17503_12_gram1328_run24 := by decide +kernel

private def box17503_12_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1328_run24.bind (run row17503Orientation.signs 1 0x7093))).map Grid.toRows)
private def box17503_12_gram1328_run32 : Option (Grid 11) := box17503_12_gram1328_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1328_run32_eq : (box17503_12_gram1328_run24.bind (run row17503Orientation.signs 1 0x7093)) = box17503_12_gram1328_run32 := by decide +kernel

private theorem box17503_12_gram1328_run : box17503_12_gram1327_left.bind (run row17503Orientation.signs 33 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184908475a184a170a140a1a081a25121a0) = box17503_12_gram1328_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184908475a184a170a140a1a081a25121a0 box17503_12_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184 box17503_12_gram1328_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a1 box17503_12_gram1328_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x709390a270929762905292a1a271a2517251 box17503_12_gram1328_run24_eq (box17503_12_gram1328_run32_eq))))

def box17503_12_gram1328 : Tree 11 := .close 33 0x709390a270929762905292a1a271a251725121a021a972969276938497a175a192a14381a2517251a94121a051a850a89184908475a184a170a140a1a081a25121a0
private theorem box17503_12_gram1328_checked : box17503_12_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1327_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1328_run (by decide +kernel)

private def box17503_12_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1327_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a251a94121a091a851a891a4a081))).map Grid.toRows)
private def box17503_12_gram1329_run0 : Option (Grid 11) := box17503_12_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1329_run0_eq : (box17503_12_gram1327_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a251a94121a091a851a891a4a081)) = box17503_12_gram1329_run0 := by decide +kernel

private def box17503_12_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1329_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_12_gram1329_run8 : Option (Grid 11) := box17503_12_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1329_run8_eq : (box17503_12_gram1329_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_12_gram1329_run8 := by decide +kernel

private theorem box17503_12_gram1329_run : box17503_12_gram1327_right.bind (run row17503Orientation.signs 10 0xa25121a075a1a251a94121a091a851a891a4a081) = box17503_12_gram1329_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a075a1a251a94121a091a851a891a4a081 box17503_12_gram1329_run0_eq (box17503_12_gram1329_run8_eq)

private def box17503_12_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1329_run8 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1329_left : Option (Grid 11) := box17503_12_gram1329_leftRows.map Grid.ofRows
private theorem box17503_12_gram1329_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1329_run8 0 0 8 10 (-94175265809090) false = box17503_12_gram1329_left := by decide +kernel

private def box17503_12_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1329_run8 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1329_right : Option (Grid 11) := box17503_12_gram1329_rightRows.map Grid.ofRows
private theorem box17503_12_gram1329_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1329_run8 0 0 8 10 (-94175265809090) true = box17503_12_gram1329_right := by decide +kernel

private def box17503_12_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1329_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a94121a053a891a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1330_run0 : Option (Grid 11) := box17503_12_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1330_run0_eq : (box17503_12_gram1329_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a94121a053a891a851a884a140a1a381a081)) = box17503_12_gram1330_run0 := by decide +kernel

private def box17503_12_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1330_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a941))).map Grid.toRows)
private def box17503_12_gram1330_run8 : Option (Grid 11) := box17503_12_gram1330_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1330_run8_eq : (box17503_12_gram1330_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a941)) = box17503_12_gram1330_run8 := by decide +kernel

private def box17503_12_gram1330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1330_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a251725132512130))).map Grid.toRows)
private def box17503_12_gram1330_run16 : Option (Grid 11) := box17503_12_gram1330_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1330_run16_eq : (box17503_12_gram1330_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a251725132512130)) = box17503_12_gram1330_run16 := by decide +kernel

private def box17503_12_gram1330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1330_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276))).map Grid.toRows)
private def box17503_12_gram1330_run24 : Option (Grid 11) := box17503_12_gram1330_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1330_run24_eq : (box17503_12_gram1330_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276)) = box17503_12_gram1330_run24 := by decide +kernel

private def box17503_12_gram1330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1330_run24.bind (run row17503Orientation.signs 7 0x21766194645391a26592637292a1))).map Grid.toRows)
private def box17503_12_gram1330_run32 : Option (Grid 11) := box17503_12_gram1330_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1330_run32_eq : (box17503_12_gram1330_run24.bind (run row17503Orientation.signs 7 0x21766194645391a26592637292a1)) = box17503_12_gram1330_run32 := by decide +kernel

private theorem box17503_12_gram1330_run : box17503_12_gram1329_left.bind (run row17503Orientation.signs 39 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a94121a053a891a851a884a140a1a381a081) = box17503_12_gram1330_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a94121a053a891a851a884a140a1a381a081 box17503_12_gram1330_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a941 box17503_12_gram1330_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a251725132512130 box17503_12_gram1330_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194645391a26592637292a1a2517251325121306120321072969276 box17503_12_gram1330_run24_eq (box17503_12_gram1330_run32_eq))))

def box17503_12_gram1330 : Tree 11 := .close 39 0x21766194645391a26592637292a1a25172513251213061203210729692769762605297a192a1a25172513251213032109543504375a154a143813251a94121a053a891a851a884a140a1a381a081
private theorem box17503_12_gram1330_checked : box17503_12_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1329_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1330_run (by decide +kernel)

private def box17503_12_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1329_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a851a8918487a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1331_run0 : Option (Grid 11) := box17503_12_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1331_run0_eq : (box17503_12_gram1329_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a851a8918487a384a1a381a081a25121a0)) = box17503_12_gram1331_run0 := by decide +kernel

private def box17503_12_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1331_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a8))).map Grid.toRows)
private def box17503_12_gram1331_run8 : Option (Grid 11) := box17503_12_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1331_run8_eq : (box17503_12_gram1331_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a8)) = box17503_12_gram1331_run8 := by decide +kernel

private def box17503_12_gram1331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1331_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927682a5a94397a1))).map Grid.toRows)
private def box17503_12_gram1331_run16 : Option (Grid 11) := box17503_12_gram1331_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1331_run16_eq : (box17503_12_gram1331_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927682a5a94397a1)) = box17503_12_gram1331_run16 := by decide +kernel

private def box17503_12_gram1331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1331_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_12_gram1331_run24 : Option (Grid 11) := box17503_12_gram1331_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1331_run24_eq : (box17503_12_gram1331_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_12_gram1331_run24 := by decide +kernel

private theorem box17503_12_gram1331_run : box17503_12_gram1329_right.bind (run row17503Orientation.signs 28 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a851a8918487a384a1a381a081a25121a0) = box17503_12_gram1331_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a851a8918487a384a1a381a081a25121a0 box17503_12_gram1331_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a8 box17503_12_gram1331_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a29882a721a77296927682a5a94397a1 box17503_12_gram1331_run16_eq (box17503_12_gram1331_run24_eq)))

def box17503_12_gram1331 : Tree 11 := .close 28 0x321032a921a993a8a29882a721a77296927682a5a94397a192a14381a2517251a94121a093a891a851a8918487a384a1a381a081a25121a0
private theorem box17503_12_gram1331_checked : box17503_12_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1329_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1331_run (by decide +kernel)

def box17503_12_gram1329 : Tree 11 := .split 10 0xa25121a075a1a251a94121a091a851a891a4a081 8 10 (-94175265809090) box17503_12_gram1330 box17503_12_gram1331
private theorem box17503_12_gram1329_checked : box17503_12_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1327_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1329_run box17503_12_gram1329_left_eq box17503_12_gram1329_right_eq box17503_12_gram1330_checked box17503_12_gram1331_checked

def box17503_12_gram1327 : Tree 11 := .split 13 0xa25121a0a25121a0a25121a090a1a081a251a03151a8a3818031 1 10 (106602408630171) box17503_12_gram1328 box17503_12_gram1329
private theorem box17503_12_gram1327_checked : box17503_12_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1326_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1327_run box17503_12_gram1327_left_eq box17503_12_gram1327_right_eq box17503_12_gram1328_checked box17503_12_gram1329_checked

private def box17503_12_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1326_right.bind (run row17503Orientation.signs 8 0x954354a193814381745153a891a851a8a381a08184318031))).map Grid.toRows)
private def box17503_12_gram1332_run0 : Option (Grid 11) := box17503_12_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1332_run0_eq : (box17503_12_gram1326_right.bind (run row17503Orientation.signs 8 0x954354a193814381745153a891a851a8a381a08184318031)) = box17503_12_gram1332_run0 := by decide +kernel

private def box17503_12_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1332_run0.bind (run row17503Orientation.signs 4 0x954354a193814381))).map Grid.toRows)
private def box17503_12_gram1332_run8 : Option (Grid 11) := box17503_12_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1332_run8_eq : (box17503_12_gram1332_run0.bind (run row17503Orientation.signs 4 0x954354a193814381)) = box17503_12_gram1332_run8 := by decide +kernel

private theorem box17503_12_gram1332_run : box17503_12_gram1326_right.bind (run row17503Orientation.signs 12 0x954354a193814381745153a891a851a8a381a08184318031) = box17503_12_gram1332_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a193814381745153a891a851a8a381a08184318031 box17503_12_gram1332_run0_eq (box17503_12_gram1332_run8_eq)

private def box17503_12_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1332_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1332_left : Option (Grid 11) := box17503_12_gram1332_leftRows.map Grid.ofRows
private theorem box17503_12_gram1332_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1332_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1332_left := by decide +kernel

private def box17503_12_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1332_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1332_right : Option (Grid 11) := box17503_12_gram1332_rightRows.map Grid.ofRows
private theorem box17503_12_gram1332_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1332_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1332_right := by decide +kernel

private def box17503_12_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1332_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a04140314381a25151a897a184a174a1a941))).map Grid.toRows)
private def box17503_12_gram1333_run0 : Option (Grid 11) := box17503_12_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1333_run0_eq : (box17503_12_gram1332_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a04140314381a25151a897a184a174a1a941)) = box17503_12_gram1333_run0 := by decide +kernel

private def box17503_12_gram1333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1333_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a041))).map Grid.toRows)
private def box17503_12_gram1333_run8 : Option (Grid 11) := box17503_12_gram1333_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1333_run8_eq : (box17503_12_gram1333_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a041)) = box17503_12_gram1333_run8 := by decide +kernel

private theorem box17503_12_gram1333_run : box17503_12_gram1332_left.bind (run row17503Orientation.signs 15 0xa25121a0a25121a0a25121a0a04140314381a25151a897a184a174a1a941) = box17503_12_gram1333_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a0a04140314381a25151a897a184a174a1a941 box17503_12_gram1333_run0_eq (box17503_12_gram1333_run8_eq)

private def box17503_12_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1333_run8 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1333_left : Option (Grid 11) := box17503_12_gram1333_leftRows.map Grid.ofRows
private theorem box17503_12_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1333_run8 0 0 8 10 (-94175265809090) false = box17503_12_gram1333_left := by decide +kernel

private def box17503_12_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1333_run8 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1333_right : Option (Grid 11) := box17503_12_gram1333_rightRows.map Grid.ofRows
private theorem box17503_12_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1333_run8 0 0 8 10 (-94175265809090) true = box17503_12_gram1333_right := by decide +kernel

private def box17503_12_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1333_left.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a13251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_12_gram1334_run0 : Option (Grid 11) := box17503_12_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1334_run0_eq : (box17503_12_gram1333_left.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a13251a94121a053a891a851a8a381a081)) = box17503_12_gram1334_run0 := by decide +kernel

private def box17503_12_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1334_run0.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a1))).map Grid.toRows)
private def box17503_12_gram1334_run8 : Option (Grid 11) := box17503_12_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1334_run8_eq : (box17503_12_gram1334_run0.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a1)) = box17503_12_gram1334_run8 := by decide +kernel

private def box17503_12_gram1334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1334_run8.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351))).map Grid.toRows)
private def box17503_12_gram1334_run16 : Option (Grid 11) := box17503_12_gram1334_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1334_run16_eq : (box17503_12_gram1334_run8.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351)) = box17503_12_gram1334_run16 := by decide +kernel

private def box17503_12_gram1334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1334_run16.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a25172514251))).map Grid.toRows)
private def box17503_12_gram1334_run24 : Option (Grid 11) := box17503_12_gram1334_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1334_run24_eq : (box17503_12_gram1334_run16.bind (run row17503Orientation.signs 8 0x842082a9927642768295a28564536592637292a142a1a25172514251)) = box17503_12_gram1334_run24 := by decide +kernel

private def box17503_12_gram1334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1334_run24.bind (run row17503Orientation.signs 6 0x842082a9927642768295a285))).map Grid.toRows)
private def box17503_12_gram1334_run32 : Option (Grid 11) := box17503_12_gram1334_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1334_run32_eq : (box17503_12_gram1334_run24.bind (run row17503Orientation.signs 6 0x842082a9927642768295a285)) = box17503_12_gram1334_run32 := by decide +kernel

private theorem box17503_12_gram1334_run : box17503_12_gram1333_left.bind (run row17503Orientation.signs 38 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a13251a94121a053a891a851a8a381a081) = box17503_12_gram1334_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a13251a94121a053a891a851a8a381a081 box17503_12_gram1334_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a1 box17503_12_gram1334_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351 box17503_12_gram1334_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x842082a9927642768295a28564536592637292a142a1a25172514251 box17503_12_gram1334_run24_eq (box17503_12_gram1334_run32_eq))))

def box17503_12_gram1334 : Tree 11 := .close 38 0x842082a9927642768295a28564536592637292a142a1a2517251425132518231213032107296927692a14351a251725132512130321095a875a154a13251a94121a053a891a851a8a381a081
private theorem box17503_12_gram1334_checked : box17503_12_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1333_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1334_run (by decide +kernel)

private def box17503_12_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1333_right.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a851a890a850a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1335_run0 : Option (Grid 11) := box17503_12_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1335_run0_eq : (box17503_12_gram1333_right.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a851a890a850a884a1a381a081a25121a0)) = box17503_12_gram1335_run0 := by decide +kernel

private def box17503_12_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1335_run0.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a8))).map Grid.toRows)
private def box17503_12_gram1335_run8 : Option (Grid 11) := box17503_12_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1335_run8_eq : (box17503_12_gram1335_run0.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a8)) = box17503_12_gram1335_run8 := by decide +kernel

private def box17503_12_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1335_run8.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a8))).map Grid.toRows)
private def box17503_12_gram1335_run16 : Option (Grid 11) := box17503_12_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1335_run16_eq : (box17503_12_gram1335_run8.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a8)) = box17503_12_gram1335_run16 := by decide +kernel

private def box17503_12_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1335_run16.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130))).map Grid.toRows)
private def box17503_12_gram1335_run24 : Option (Grid 11) := box17503_12_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1335_run24_eq : (box17503_12_gram1335_run16.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130)) = box17503_12_gram1335_run24 := by decide +kernel

private def box17503_12_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1335_run24.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294))).map Grid.toRows)
private def box17503_12_gram1335_run32 : Option (Grid 11) := box17503_12_gram1335_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1335_run32_eq : (box17503_12_gram1335_run24.bind (run row17503Orientation.signs 8 0x82944293924342a1a251823184902130321092763294)) = box17503_12_gram1335_run32 := by decide +kernel

private def box17503_12_gram1335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1335_run32.bind (run row17503Orientation.signs 3 0x829442939243))).map Grid.toRows)
private def box17503_12_gram1335_run40 : Option (Grid 11) := box17503_12_gram1335_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1335_run40_eq : (box17503_12_gram1335_run32.bind (run row17503Orientation.signs 3 0x829442939243)) = box17503_12_gram1335_run40 := by decide +kernel

private theorem box17503_12_gram1335_run : box17503_12_gram1333_right.bind (run row17503Orientation.signs 43 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a851a890a850a884a1a381a081a25121a0) = box17503_12_gram1335_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a851a890a850a884a1a381a081a25121a0 box17503_12_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a8 box17503_12_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a8 box17503_12_gram1335_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130 box17503_12_gram1335_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x82944293924342a1a251823184902130321092763294 box17503_12_gram1335_run32_eq (box17503_12_gram1335_run40_eq)))))

def box17503_12_gram1335 : Tree 11 := .close 43 0x82944293924342a1a251823184902130321092763294905292a142a1a2517251425150212130321092764351725132512130321095a893a875a154a13251a94121a053a891a851a890a850a884a1a381a081a25121a0
private theorem box17503_12_gram1335_checked : box17503_12_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1333_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1335_run (by decide +kernel)

def box17503_12_gram1333 : Tree 11 := .split 15 0xa25121a0a25121a0a25121a0a04140314381a25151a897a184a174a1a941 8 10 (-94175265809090) box17503_12_gram1334 box17503_12_gram1335
private theorem box17503_12_gram1333_checked : box17503_12_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1332_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1333_run box17503_12_gram1333_left_eq box17503_12_gram1333_right_eq box17503_12_gram1334_checked box17503_12_gram1335_checked

private def box17503_12_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1332_right.bind (run row17503Orientation.signs 8 0xa25154a1a0414031519897a1438195a891a851a891a484a174a140a1a081a941))).map Grid.toRows)
private def box17503_12_gram1336_run0 : Option (Grid 11) := box17503_12_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1336_run0_eq : (box17503_12_gram1332_right.bind (run row17503Orientation.signs 8 0xa25154a1a0414031519897a1438195a891a851a891a484a174a140a1a081a941)) = box17503_12_gram1336_run0 := by decide +kernel

private def box17503_12_gram1336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1336_run0.bind (run row17503Orientation.signs 8 0xa25154a1a0414031519897a1438195a8))).map Grid.toRows)
private def box17503_12_gram1336_run8 : Option (Grid 11) := box17503_12_gram1336_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1336_run8_eq : (box17503_12_gram1336_run0.bind (run row17503Orientation.signs 8 0xa25154a1a0414031519897a1438195a8)) = box17503_12_gram1336_run8 := by decide +kernel

private theorem box17503_12_gram1336_run : box17503_12_gram1332_right.bind (run row17503Orientation.signs 16 0xa25154a1a0414031519897a1438195a891a851a891a484a174a140a1a081a941) = box17503_12_gram1336_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25154a1a0414031519897a1438195a891a851a891a484a174a140a1a081a941 box17503_12_gram1336_run0_eq (box17503_12_gram1336_run8_eq)

private def box17503_12_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1336_run8 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1336_left : Option (Grid 11) := box17503_12_gram1336_leftRows.map Grid.ofRows
private theorem box17503_12_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1336_run8 0 0 8 10 (-94175265809090) false = box17503_12_gram1336_left := by decide +kernel

private def box17503_12_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1336_run8 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1336_right : Option (Grid 11) := box17503_12_gram1336_rightRows.map Grid.ofRows
private theorem box17503_12_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1336_run8 0 0 8 10 (-94175265809090) true = box17503_12_gram1336_right := by decide +kernel

private def box17503_12_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1336_left.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a886a787a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1337_run0 : Option (Grid 11) := box17503_12_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run0_eq : (box17503_12_gram1336_left.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a886a787a184a140a1a381a081a25121a0)) = box17503_12_gram1337_run0 := by decide +kernel

private def box17503_12_gram1337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run0.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a8))).map Grid.toRows)
private def box17503_12_gram1337_run8 : Option (Grid 11) := box17503_12_gram1337_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run8_eq : (box17503_12_gram1337_run0.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a8)) = box17503_12_gram1337_run8 := by decide +kernel

private def box17503_12_gram1337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run8.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a19381))).map Grid.toRows)
private def box17503_12_gram1337_run16 : Option (Grid 11) := box17503_12_gram1337_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run16_eq : (box17503_12_gram1337_run8.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a19381)) = box17503_12_gram1337_run16 := by decide +kernel

private def box17503_12_gram1337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run16.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341))).map Grid.toRows)
private def box17503_12_gram1337_run24 : Option (Grid 11) := box17503_12_gram1337_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run24_eq : (box17503_12_gram1337_run16.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341)) = box17503_12_gram1337_run24 := by decide +kernel

private def box17503_12_gram1337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run24.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a86598))).map Grid.toRows)
private def box17503_12_gram1337_run32 : Option (Grid 11) := box17503_12_gram1337_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run32_eq : (box17503_12_gram1337_run24.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a86598)) = box17503_12_gram1337_run32 := by decide +kernel

private def box17503_12_gram1337_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run32.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a285))).map Grid.toRows)
private def box17503_12_gram1337_run40 : Option (Grid 11) := box17503_12_gram1337_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run40_eq : (box17503_12_gram1337_run32.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a285)) = box17503_12_gram1337_run40 := by decide +kernel

private def box17503_12_gram1337_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run40.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a251))).map Grid.toRows)
private def box17503_12_gram1337_run48 : Option (Grid 11) := box17503_12_gram1337_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run48_eq : (box17503_12_gram1337_run40.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a251)) = box17503_12_gram1337_run48 := by decide +kernel

private def box17503_12_gram1337_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run48.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a8))).map Grid.toRows)
private def box17503_12_gram1337_run56 : Option (Grid 11) := box17503_12_gram1337_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run56_eq : (box17503_12_gram1337_run48.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a8)) = box17503_12_gram1337_run56 := by decide +kernel

private def box17503_12_gram1337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run56.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296))).map Grid.toRows)
private def box17503_12_gram1337_run64 : Option (Grid 11) := box17503_12_gram1337_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run64_eq : (box17503_12_gram1337_run56.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296)) = box17503_12_gram1337_run64 := by decide +kernel

private def box17503_12_gram1337_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run64.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a1))).map Grid.toRows)
private def box17503_12_gram1337_run72 : Option (Grid 11) := box17503_12_gram1337_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run72_eq : (box17503_12_gram1337_run64.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a1)) = box17503_12_gram1337_run72 := by decide +kernel

private def box17503_12_gram1337_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1337_run72.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a2517251))).map Grid.toRows)
private def box17503_12_gram1337_run80 : Option (Grid 11) := box17503_12_gram1337_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1337_run80_eq : (box17503_12_gram1337_run72.bind (run row17503Orientation.signs 8 0x217661946492648292a142a1a2517251)) = box17503_12_gram1337_run80 := by decide +kernel

private theorem box17503_12_gram1337_run : box17503_12_gram1336_left.bind (run row17503Orientation.signs 88 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a886a787a184a140a1a381a081a25121a0) = box17503_12_gram1337_run80 :=
  run_from_eq row17503Orientation.signs 8 80 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a886a787a184a140a1a381a081a25121a0 box17503_12_gram1337_run0_eq (run_from_eq row17503Orientation.signs 8 72 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a8 box17503_12_gram1337_run8_eq (run_from_eq row17503Orientation.signs 8 64 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a19381 box17503_12_gram1337_run16_eq (run_from_eq row17503Orientation.signs 8 56 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341 box17503_12_gram1337_run24_eq (run_from_eq row17503Orientation.signs 8 48 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a86598 box17503_12_gram1337_run32_eq (run_from_eq row17503Orientation.signs 8 40 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a285 box17503_12_gram1337_run40_eq (run_from_eq row17503Orientation.signs 8 32 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a251 box17503_12_gram1337_run48_eq (run_from_eq row17503Orientation.signs 8 24 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a8 box17503_12_gram1337_run56_eq (run_from_eq row17503Orientation.signs 8 16 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296 box17503_12_gram1337_run64_eq (run_from_eq row17503Orientation.signs 8 8 0x217661946492648292a142a1a251725182312130321032a84276a285869292a1 box17503_12_gram1337_run72_eq (box17503_12_gram1337_run80_eq))))))))))

def box17503_12_gram1337 : Tree 11 := .close 88 0x217661946492648292a142a1a251725182312130321032a84276a285869292a17261a251725182312130612032107296924360524351325142802130321053a832a8429682a54253504392a14351a2514251a3414031502121a0321053a8a2854351a251a341a041403121a053a865988295619475a154a192a14351a251a341a041403121a064a995a8519854a193814351a251a94121a0a21053a891a851a886a787a184a140a1a381a081a25121a0
private theorem box17503_12_gram1337_checked : box17503_12_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1336_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1337_run (by decide +kernel)

private def box17503_12_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1336_right.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1338_run0 : Option (Grid 11) := box17503_12_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run0_eq : (box17503_12_gram1336_right.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a94121a053a891a851a8a381a081a25121a0)) = box17503_12_gram1338_run0 := by decide +kernel

private def box17503_12_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1338_run0.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a941))).map Grid.toRows)
private def box17503_12_gram1338_run8 : Option (Grid 11) := box17503_12_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run8_eq : (box17503_12_gram1338_run0.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a941)) = box17503_12_gram1338_run8 := by decide +kernel

private def box17503_12_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1338_run8.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a0))).map Grid.toRows)
private def box17503_12_gram1338_run16 : Option (Grid 11) := box17503_12_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run16_eq : (box17503_12_gram1338_run8.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a0)) = box17503_12_gram1338_run16 := by decide +kernel

private def box17503_12_gram1338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1338_run16.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a0))).map Grid.toRows)
private def box17503_12_gram1338_run24 : Option (Grid 11) := box17503_12_gram1338_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run24_eq : (box17503_12_gram1338_run16.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a0)) = box17503_12_gram1338_run24 := by decide +kernel

private def box17503_12_gram1338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1338_run24.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251))).map Grid.toRows)
private def box17503_12_gram1338_run32 : Option (Grid 11) := box17503_12_gram1338_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run32_eq : (box17503_12_gram1338_run24.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251)) = box17503_12_gram1338_run32 := by decide +kernel

private def box17503_12_gram1338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1338_run32.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296))).map Grid.toRows)
private def box17503_12_gram1338_run40 : Option (Grid 11) := box17503_12_gram1338_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run40_eq : (box17503_12_gram1338_run32.bind (run row17503Orientation.signs 8 0x217661946453637272513251652191802130612032107296)) = box17503_12_gram1338_run40 := by decide +kernel

private def box17503_12_gram1338_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1338_run40.bind (run row17503Orientation.signs 4 0x2176619464536372))).map Grid.toRows)
private def box17503_12_gram1338_run48 : Option (Grid 11) := box17503_12_gram1338_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1338_run48_eq : (box17503_12_gram1338_run40.bind (run row17503Orientation.signs 4 0x2176619464536372)) = box17503_12_gram1338_run48 := by decide +kernel

private theorem box17503_12_gram1338_run : box17503_12_gram1336_right.bind (run row17503Orientation.signs 52 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a94121a053a891a851a8a381a081a25121a0) = box17503_12_gram1338_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a94121a053a891a851a8a381a081a25121a0 box17503_12_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a941 box17503_12_gram1338_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a0 box17503_12_gram1338_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a0 box17503_12_gram1338_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251 box17503_12_gram1338_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x217661946453637272513251652191802130612032107296 box17503_12_gram1338_run40_eq (box17503_12_gram1338_run48_eq))))))

def box17503_12_gram1338 : Tree 11 := .close 52 0x217661946453637272513251652191802130612032107296659297629052605292a1a25172513251502121303210325121303210325121a06194904350434351a251a041403121a064a995a893a875a154a14351a251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_12_gram1338_checked : box17503_12_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1336_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1338_run (by decide +kernel)

def box17503_12_gram1336 : Tree 11 := .split 16 0xa25154a1a0414031519897a1438195a891a851a891a484a174a140a1a081a941 8 10 (-94175265809090) box17503_12_gram1337 box17503_12_gram1338
private theorem box17503_12_gram1336_checked : box17503_12_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1332_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1336_run box17503_12_gram1336_left_eq box17503_12_gram1336_right_eq box17503_12_gram1337_checked box17503_12_gram1338_checked

def box17503_12_gram1332 : Tree 11 := .split 12 0x954354a193814381745153a891a851a8a381a08184318031 1 10 (106602408630171) box17503_12_gram1333 box17503_12_gram1336
private theorem box17503_12_gram1332_checked : box17503_12_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1326_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1332_run box17503_12_gram1332_left_eq box17503_12_gram1332_right_eq box17503_12_gram1333_checked box17503_12_gram1336_checked

def box17503_12_gram1326 : Tree 11 := .split 8 0x903175a154a19381a94175a891a851a8 1 8 (187740317091245) box17503_12_gram1327 box17503_12_gram1332
private theorem box17503_12_gram1326_checked : box17503_12_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1325_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1326_run box17503_12_gram1326_left_eq box17503_12_gram1326_right_eq box17503_12_gram1327_checked box17503_12_gram1332_checked

private def box17503_12_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1325_right.bind (run row17503Orientation.signs 8 0xa0419031403193814381a94191a884a1))).map Grid.toRows)
private def box17503_12_gram1339_run0 : Option (Grid 11) := box17503_12_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1339_run0_eq : (box17503_12_gram1325_right.bind (run row17503Orientation.signs 8 0xa0419031403193814381a94191a884a1)) = box17503_12_gram1339_run0 := by decide +kernel

private theorem box17503_12_gram1339_run : box17503_12_gram1325_right.bind (run row17503Orientation.signs 8 0xa0419031403193814381a94191a884a1) = box17503_12_gram1339_run0 :=
  box17503_12_gram1339_run0_eq

private def box17503_12_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1339_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1339_left : Option (Grid 11) := box17503_12_gram1339_leftRows.map Grid.ofRows
private theorem box17503_12_gram1339_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1339_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1339_left := by decide +kernel

private def box17503_12_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1339_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1339_right : Option (Grid 11) := box17503_12_gram1339_rightRows.map Grid.ofRows
private theorem box17503_12_gram1339_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1339_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1339_right := by decide +kernel

private def box17503_12_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1339_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a25121a075a1a25151a890a1a0818031))).map Grid.toRows)
private def box17503_12_gram1340_run0 : Option (Grid 11) := box17503_12_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1340_run0_eq : (box17503_12_gram1339_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a25121a075a1a25151a890a1a0818031)) = box17503_12_gram1340_run0 := by decide +kernel

private def box17503_12_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1340_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1340_run8 : Option (Grid 11) := box17503_12_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1340_run8_eq : (box17503_12_gram1340_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a0a28582a0)) = box17503_12_gram1340_run8 := by decide +kernel

private theorem box17503_12_gram1340_run : box17503_12_gram1339_left.bind (run row17503Orientation.signs 13 0x82a0a28582a0a28582a0a25121a075a1a25151a890a1a0818031) = box17503_12_gram1340_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a28582a0a28582a0a25121a075a1a25151a890a1a0818031 box17503_12_gram1340_run0_eq (box17503_12_gram1340_run8_eq)

private def box17503_12_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1340_run8 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1340_left : Option (Grid 11) := box17503_12_gram1340_leftRows.map Grid.ofRows
private theorem box17503_12_gram1340_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1340_run8 0 0 8 10 (-81748122988008) false = box17503_12_gram1340_left := by decide +kernel

private def box17503_12_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1340_run8 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1340_right : Option (Grid 11) := box17503_12_gram1340_rightRows.map Grid.ofRows
private theorem box17503_12_gram1340_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1340_run8 0 0 8 10 (-81748122988008) true = box17503_12_gram1340_right := by decide +kernel

private def box17503_12_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1340_left.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a851a850a8a285918484a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1341_run0 : Option (Grid 11) := box17503_12_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1341_run0_eq : (box17503_12_gram1340_left.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a851a850a8a285918484a140a1a381a081)) = box17503_12_gram1341_run0 := by decide +kernel

private def box17503_12_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1341_run0.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a8))).map Grid.toRows)
private def box17503_12_gram1341_run8 : Option (Grid 11) := box17503_12_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1341_run8_eq : (box17503_12_gram1341_run0.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a8)) = box17503_12_gram1341_run8 := by decide +kernel

private def box17503_12_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1341_run8.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a1))).map Grid.toRows)
private def box17503_12_gram1341_run16 : Option (Grid 11) := box17503_12_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1341_run16_eq : (box17503_12_gram1341_run8.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a1)) = box17503_12_gram1341_run16 := by decide +kernel

private def box17503_12_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1341_run16.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1))).map Grid.toRows)
private def box17503_12_gram1341_run24 : Option (Grid 11) := box17503_12_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1341_run24_eq : (box17503_12_gram1341_run16.bind (run row17503Orientation.signs 8 0x849090a2905292a1a94192769172976297a192a1)) = box17503_12_gram1341_run24 := by decide +kernel

private def box17503_12_gram1341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1341_run24.bind (run row17503Orientation.signs 2 0x849090a2))).map Grid.toRows)
private def box17503_12_gram1341_run32 : Option (Grid 11) := box17503_12_gram1341_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1341_run32_eq : (box17503_12_gram1341_run24.bind (run row17503Orientation.signs 2 0x849090a2)) = box17503_12_gram1341_run32 := by decide +kernel

private theorem box17503_12_gram1341_run : box17503_12_gram1340_left.bind (run row17503Orientation.signs 34 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a851a850a8a285918484a140a1a381a081) = box17503_12_gram1341_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a851a850a8a285918484a140a1a381a081 box17503_12_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a8 box17503_12_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a1 box17503_12_gram1341_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x849090a2905292a1a94192769172976297a192a1 box17503_12_gram1341_run24_eq (box17503_12_gram1341_run32_eq))))

def box17503_12_gram1341 : Tree 11 := .close 34 0x849090a2905292a1a94192769172976297a192a1725121a072969276a285a94397a175a192a1938143817251a94182a021a091a851a850a8a285918484a140a1a381a081
private theorem box17503_12_gram1341_checked : box17503_12_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1340_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1341_run (by decide +kernel)

private def box17503_12_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1340_right.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a890a8a2859184908484a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1342_run0 : Option (Grid 11) := box17503_12_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1342_run0_eq : (box17503_12_gram1340_right.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a890a8a2859184908484a140a1a381a081)) = box17503_12_gram1342_run0 := by decide +kernel

private def box17503_12_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1342_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a8))).map Grid.toRows)
private def box17503_12_gram1342_run8 : Option (Grid 11) := box17503_12_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1342_run8_eq : (box17503_12_gram1342_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a8)) = box17503_12_gram1342_run8 := by decide +kernel

private def box17503_12_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1342_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a19381))).map Grid.toRows)
private def box17503_12_gram1342_run16 : Option (Grid 11) := box17503_12_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1342_run16_eq : (box17503_12_gram1342_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a19381)) = box17503_12_gram1342_run16 := by decide +kernel

private def box17503_12_gram1342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1342_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276))).map Grid.toRows)
private def box17503_12_gram1342_run24 : Option (Grid 11) := box17503_12_gram1342_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1342_run24_eq : (box17503_12_gram1342_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1725121a0a92021a972969276)) = box17503_12_gram1342_run24 := by decide +kernel

private def box17503_12_gram1342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1342_run24.bind (run row17503Orientation.signs 2 0x71929762))).map Grid.toRows)
private def box17503_12_gram1342_run32 : Option (Grid 11) := box17503_12_gram1342_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1342_run32_eq : (box17503_12_gram1342_run24.bind (run row17503Orientation.signs 2 0x71929762)) = box17503_12_gram1342_run32 := by decide +kernel

private theorem box17503_12_gram1342_run : box17503_12_gram1340_right.bind (run row17503Orientation.signs 34 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a890a8a2859184908484a140a1a381a081) = box17503_12_gram1342_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a890a8a2859184908484a140a1a381a081 box17503_12_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a8 box17503_12_gram1342_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a19381 box17503_12_gram1342_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x7192976297a192a1725121a0a92021a972969276 box17503_12_gram1342_run24_eq (box17503_12_gram1342_run32_eq))))

def box17503_12_gram1342 : Tree 11 := .close 34 0x7192976297a192a1725121a0a92021a972969276a2859285a943954397a175a154a1938143817251a94182a021a053a891a851a890a8a2859184908484a140a1a381a081
private theorem box17503_12_gram1342_checked : box17503_12_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1340_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1342_run (by decide +kernel)

def box17503_12_gram1340 : Tree 11 := .split 13 0x82a0a28582a0a28582a0a25121a075a1a25151a890a1a0818031 8 10 (-81748122988008) box17503_12_gram1341 box17503_12_gram1342
private theorem box17503_12_gram1340_checked : box17503_12_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1339_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1340_run box17503_12_gram1340_left_eq box17503_12_gram1340_right_eq box17503_12_gram1341_checked box17503_12_gram1342_checked

private def box17503_12_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1339_right.bind (run row17503Orientation.signs 8 0x745375a154a190a153a891a851a8a083a38143818031))).map Grid.toRows)
private def box17503_12_gram1343_run0 : Option (Grid 11) := box17503_12_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1343_run0_eq : (box17503_12_gram1339_right.bind (run row17503Orientation.signs 8 0x745375a154a190a153a891a851a8a083a38143818031)) = box17503_12_gram1343_run0 := by decide +kernel

private def box17503_12_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1343_run0.bind (run row17503Orientation.signs 3 0x745375a154a1))).map Grid.toRows)
private def box17503_12_gram1343_run8 : Option (Grid 11) := box17503_12_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1343_run8_eq : (box17503_12_gram1343_run0.bind (run row17503Orientation.signs 3 0x745375a154a1)) = box17503_12_gram1343_run8 := by decide +kernel

private theorem box17503_12_gram1343_run : box17503_12_gram1339_right.bind (run row17503Orientation.signs 11 0x745375a154a190a153a891a851a8a083a38143818031) = box17503_12_gram1343_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x745375a154a190a153a891a851a8a083a38143818031 box17503_12_gram1343_run0_eq (box17503_12_gram1343_run8_eq)

private def box17503_12_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1343_run8 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1343_left : Option (Grid 11) := box17503_12_gram1343_leftRows.map Grid.ofRows
private theorem box17503_12_gram1343_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1343_run8 0 0 8 10 (-81748122988008) false = box17503_12_gram1343_left := by decide +kernel

private def box17503_12_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1343_run8 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1343_right : Option (Grid 11) := box17503_12_gram1343_rightRows.map Grid.ofRows
private theorem box17503_12_gram1343_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1343_run8 0 0 8 10 (-81748122988008) true = box17503_12_gram1343_right := by decide +kernel

private def box17503_12_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1343_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251215091a851a850a8a081))).map Grid.toRows)
private def box17503_12_gram1344_run0 : Option (Grid 11) := box17503_12_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1344_run0_eq : (box17503_12_gram1343_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251215091a851a850a8a081)) = box17503_12_gram1344_run0 := by decide +kernel

private def box17503_12_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1344_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_12_gram1344_run8 : Option (Grid 11) := box17503_12_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1344_run8_eq : (box17503_12_gram1344_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_12_gram1344_run8 := by decide +kernel

private theorem box17503_12_gram1344_run : box17503_12_gram1343_left.bind (run row17503Orientation.signs 12 0xa25121a0a25121a0a25121a0a251215091a851a850a8a081) = box17503_12_gram1344_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a251215091a851a850a8a081 box17503_12_gram1344_run0_eq (box17503_12_gram1344_run8_eq)

private def box17503_12_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1344_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1344_left : Option (Grid 11) := box17503_12_gram1344_leftRows.map Grid.ofRows
private theorem box17503_12_gram1344_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1344_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1344_left := by decide +kernel

private def box17503_12_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1344_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1344_right : Option (Grid 11) := box17503_12_gram1344_rightRows.map Grid.ofRows
private theorem box17503_12_gram1344_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1344_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1344_right := by decide +kernel

private def box17503_12_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1344_left.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8918475a184a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_12_gram1345_run0 : Option (Grid 11) := box17503_12_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1345_run0_eq : (box17503_12_gram1344_left.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8918475a184a1a381a081a251a94121a0)) = box17503_12_gram1345_run0 := by decide +kernel

private def box17503_12_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1345_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram1345_run8 : Option (Grid 11) := box17503_12_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1345_run8_eq : (box17503_12_gram1345_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8)) = box17503_12_gram1345_run8 := by decide +kernel

private def box17503_12_gram1345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1345_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a251))).map Grid.toRows)
private def box17503_12_gram1345_run16 : Option (Grid 11) := box17503_12_gram1345_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1345_run16_eq : (box17503_12_gram1345_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a251)) = box17503_12_gram1345_run16 := by decide +kernel

private def box17503_12_gram1345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1345_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a842989276))).map Grid.toRows)
private def box17503_12_gram1345_run24 : Option (Grid 11) := box17503_12_gram1345_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1345_run24_eq : (box17503_12_gram1345_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121305120a210321032a921a993a842989276)) = box17503_12_gram1345_run24 := by decide +kernel

private def box17503_12_gram1345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1345_run24.bind (run row17503Orientation.signs 4 0x934242a1a2512130))).map Grid.toRows)
private def box17503_12_gram1345_run32 : Option (Grid 11) := box17503_12_gram1345_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1345_run32_eq : (box17503_12_gram1345_run24.bind (run row17503Orientation.signs 4 0x934242a1a2512130)) = box17503_12_gram1345_run32 := by decide +kernel

private theorem box17503_12_gram1345_run : box17503_12_gram1344_left.bind (run row17503Orientation.signs 36 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8918475a184a1a381a081a251a94121a0) = box17503_12_gram1345_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8918475a184a1a381a081a251a94121a0 box17503_12_gram1345_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8 box17503_12_gram1345_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a251 box17503_12_gram1345_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x934242a1a25121305120a210321032a921a993a842989276 box17503_12_gram1345_run24_eq (box17503_12_gram1345_run32_eq))))

def box17503_12_gram1345 : Tree 11 := .close 36 0x934242a1a25121305120a210321032a921a993a84298927682a58295954397a154a192a14381a25172514251a94121a093a853a851a850a8918475a184a1a381a081a251a94121a0
private theorem box17503_12_gram1345_checked : box17503_12_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1344_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1345_run (by decide +kernel)

private def box17503_12_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1344_right.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a851a891a487a174a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1346_run0 : Option (Grid 11) := box17503_12_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run0_eq : (box17503_12_gram1344_right.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a851a891a487a174a1a381a081a25121a0)) = box17503_12_gram1346_run0 := by decide +kernel

private def box17503_12_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run0.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a8))).map Grid.toRows)
private def box17503_12_gram1346_run8 : Option (Grid 11) := box17503_12_gram1346_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run8_eq : (box17503_12_gram1346_run0.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a8)) = box17503_12_gram1346_run8 := by decide +kernel

private def box17503_12_gram1346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run8.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a59543))).map Grid.toRows)
private def box17503_12_gram1346_run16 : Option (Grid 11) := box17503_12_gram1346_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run16_eq : (box17503_12_gram1346_run8.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a59543)) = box17503_12_gram1346_run16 := by decide +kernel

private def box17503_12_gram1346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run16.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a251725132512130321032512130321070834351))).map Grid.toRows)
private def box17503_12_gram1346_run24 : Option (Grid 11) := box17503_12_gram1346_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run24_eq : (box17503_12_gram1346_run16.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a251725132512130321032512130321070834351)) = box17503_12_gram1346_run24 := by decide +kernel

private def box17503_12_gram1346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run24.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a2517251))).map Grid.toRows)
private def box17503_12_gram1346_run32 : Option (Grid 11) := box17503_12_gram1346_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run32_eq : (box17503_12_gram1346_run24.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a2517251)) = box17503_12_gram1346_run32 := by decide +kernel

private def box17503_12_gram1346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run32.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a25172514251))).map Grid.toRows)
private def box17503_12_gram1346_run40 : Option (Grid 11) := box17503_12_gram1346_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run40_eq : (box17503_12_gram1346_run32.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a25172514251)) = box17503_12_gram1346_run40 := by decide +kernel

private def box17503_12_gram1346_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run40.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210))).map Grid.toRows)
private def box17503_12_gram1346_run48 : Option (Grid 11) := box17503_12_gram1346_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run48_eq : (box17503_12_gram1346_run40.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210)) = box17503_12_gram1346_run48 := by decide +kernel

private def box17503_12_gram1346_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run48.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a25172516521213061203210729661943254429392436592))).map Grid.toRows)
private def box17503_12_gram1346_run56 : Option (Grid 11) := box17503_12_gram1346_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run56_eq : (box17503_12_gram1346_run48.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a25172516521213061203210729661943254429392436592)) = box17503_12_gram1346_run56 := by decide +kernel

private def box17503_12_gram1346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run56.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130))).map Grid.toRows)
private def box17503_12_gram1346_run64 : Option (Grid 11) := box17503_12_gram1346_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run64_eq : (box17503_12_gram1346_run56.bind (run row17503Orientation.signs 8 0x21646154649261726542643292a142a1a251725165212130)) = box17503_12_gram1346_run64 := by decide +kernel

private def box17503_12_gram1346_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1346_run64.bind (run row17503Orientation.signs 4 0x2164615464926172))).map Grid.toRows)
private def box17503_12_gram1346_run72 : Option (Grid 11) := box17503_12_gram1346_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1346_run72_eq : (box17503_12_gram1346_run64.bind (run row17503Orientation.signs 4 0x2164615464926172)) = box17503_12_gram1346_run72 := by decide +kernel

private theorem box17503_12_gram1346_run : box17503_12_gram1344_right.bind (run row17503Orientation.signs 76 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a851a891a487a174a1a381a081a25121a0) = box17503_12_gram1346_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a851a891a487a174a1a381a081a25121a0 box17503_12_gram1346_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a8 box17503_12_gram1346_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a59543 box17503_12_gram1346_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a251725132512130321032512130321070834351 box17503_12_gram1346_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a2517251 box17503_12_gram1346_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a25172514251 box17503_12_gram1346_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210 box17503_12_gram1346_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x21646154649261726542643292a142a1a25172516521213061203210729661943254429392436592 box17503_12_gram1346_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x21646154649261726542643292a142a1a251725165212130 box17503_12_gram1346_run64_eq (box17503_12_gram1346_run72_eq)))))))))

def box17503_12_gram1346 : Tree 11 := .close 76 0x21646154649261726542643292a142a1a251725165212130612032107296619432544293924365926372607292a142a1a251725121303210649772964276976292a1a251725142513251213032107296976292a1a25172513251213032103251213032107083435132512130321064a993a870a887a5954397a175a154a13251a94121a053a891a851a891a487a174a1a381a081a25121a0
private theorem box17503_12_gram1346_checked : box17503_12_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1344_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1346_run (by decide +kernel)

def box17503_12_gram1344 : Tree 11 := .split 12 0xa25121a0a25121a0a25121a0a251215091a851a850a8a081 1 10 (106602408630171) box17503_12_gram1345 box17503_12_gram1346
private theorem box17503_12_gram1344_checked : box17503_12_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1343_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1344_run box17503_12_gram1344_left_eq box17503_12_gram1344_right_eq box17503_12_gram1345_checked box17503_12_gram1346_checked

private def box17503_12_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1343_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25187a575a151a8a081))).map Grid.toRows)
private def box17503_12_gram1347_run0 : Option (Grid 11) := box17503_12_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1347_run0_eq : (box17503_12_gram1343_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25187a575a151a8a081)) = box17503_12_gram1347_run0 := by decide +kernel

private def box17503_12_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1347_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_12_gram1347_run8 : Option (Grid 11) := box17503_12_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1347_run8_eq : (box17503_12_gram1347_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_12_gram1347_run8 := by decide +kernel

private theorem box17503_12_gram1347_run : box17503_12_gram1343_right.bind (run row17503Orientation.signs 11 0xa25121a0a25121a0a25121a0a25187a575a151a8a081) = box17503_12_gram1347_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25187a575a151a8a081 box17503_12_gram1347_run0_eq (box17503_12_gram1347_run8_eq)

private def box17503_12_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1347_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1347_left : Option (Grid 11) := box17503_12_gram1347_leftRows.map Grid.ofRows
private theorem box17503_12_gram1347_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1347_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1347_left := by decide +kernel

private def box17503_12_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1347_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1347_right : Option (Grid 11) := box17503_12_gram1347_rightRows.map Grid.ofRows
private theorem box17503_12_gram1347_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1347_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1347_right := by decide +kernel

private def box17503_12_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1347_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a1a25172514251a94121a051a8918487a175a184a174a1a081))).map Grid.toRows)
private def box17503_12_gram1348_run0 : Option (Grid 11) := box17503_12_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1348_run0_eq : (box17503_12_gram1347_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a1a25172514251a94121a051a8918487a175a184a174a1a081)) = box17503_12_gram1348_run0 := by decide +kernel

private def box17503_12_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1348_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a1a25172514251a941))).map Grid.toRows)
private def box17503_12_gram1348_run8 : Option (Grid 11) := box17503_12_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1348_run8_eq : (box17503_12_gram1348_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a1a25172514251a941)) = box17503_12_gram1348_run8 := by decide +kernel

private def box17503_12_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1348_run8.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_12_gram1348_run16 : Option (Grid 11) := box17503_12_gram1348_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1348_run16_eq : (box17503_12_gram1348_run8.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_12_gram1348_run16 := by decide +kernel

private theorem box17503_12_gram1348_run : box17503_12_gram1347_left.bind (run row17503Orientation.signs 19 0x429882a742a77296927697a192a1a25172514251a94121a051a8918487a175a184a174a1a081) = box17503_12_gram1348_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x429882a742a77296927697a192a1a25172514251a94121a051a8918487a175a184a174a1a081 box17503_12_gram1348_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a77296927697a192a1a25172514251a941 box17503_12_gram1348_run8_eq (box17503_12_gram1348_run16_eq))

def box17503_12_gram1348 : Tree 11 := .close 19 0x429882a742a77296927697a192a1a25172514251a94121a051a8918487a175a184a174a1a081
private theorem box17503_12_gram1348_checked : box17503_12_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1347_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1348_run (by decide +kernel)

private def box17503_12_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1347_right.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184908487a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1349_run0 : Option (Grid 11) := box17503_12_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run0_eq : (box17503_12_gram1347_right.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184908487a184a140a1a381a081a25121a0)) = box17503_12_gram1349_run0 := by decide +kernel

private def box17503_12_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1349_run0.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184))).map Grid.toRows)
private def box17503_12_gram1349_run8 : Option (Grid 11) := box17503_12_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run8_eq : (box17503_12_gram1349_run0.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184)) = box17503_12_gram1349_run8 := by decide +kernel

private def box17503_12_gram1349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1349_run8.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251))).map Grid.toRows)
private def box17503_12_gram1349_run16 : Option (Grid 11) := box17503_12_gram1349_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run16_eq : (box17503_12_gram1349_run8.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251)) = box17503_12_gram1349_run16 := by decide +kernel

private def box17503_12_gram1349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1349_run16.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a8))).map Grid.toRows)
private def box17503_12_gram1349_run24 : Option (Grid 11) := box17503_12_gram1349_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run24_eq : (box17503_12_gram1349_run16.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a8)) = box17503_12_gram1349_run24 := by decide +kernel

private def box17503_12_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1349_run24.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a5829595439052))).map Grid.toRows)
private def box17503_12_gram1349_run32 : Option (Grid 11) := box17503_12_gram1349_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run32_eq : (box17503_12_gram1349_run24.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a921a942987296927682a5829595439052)) = box17503_12_gram1349_run32 := by decide +kernel

private def box17503_12_gram1349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1349_run32.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a9))).map Grid.toRows)
private def box17503_12_gram1349_run40 : Option (Grid 11) := box17503_12_gram1349_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run40_eq : (box17503_12_gram1349_run32.bind (run row17503Orientation.signs 8 0x90525042953292a1a271a251329021309520321032a9)) = box17503_12_gram1349_run40 := by decide +kernel

private def box17503_12_gram1349_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1349_run40.bind (run row17503Orientation.signs 3 0x905250429532))).map Grid.toRows)
private def box17503_12_gram1349_run48 : Option (Grid 11) := box17503_12_gram1349_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1349_run48_eq : (box17503_12_gram1349_run40.bind (run row17503Orientation.signs 3 0x905250429532)) = box17503_12_gram1349_run48 := by decide +kernel

private theorem box17503_12_gram1349_run : box17503_12_gram1347_right.bind (run row17503Orientation.signs 51 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184908487a184a140a1a381a081a25121a0) = box17503_12_gram1349_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184908487a184a140a1a381a081a25121a0 box17503_12_gram1349_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184 box17503_12_gram1349_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251 box17503_12_gram1349_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a8 box17503_12_gram1349_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x90525042953292a1a271a251329021309520321032a921a942987296927682a5829595439052 box17503_12_gram1349_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x90525042953292a1a271a251329021309520321032a9 box17503_12_gram1349_run40_eq (box17503_12_gram1349_run48_eq))))))

def box17503_12_gram1349 : Tree 11 := .close 51 0x90525042953292a1a271a251329021309520321032a921a942987296927682a582959543905292a1a2517251425121a097a895a893a89276954397a175a154a14381a2517251a941502121a053a891a851a850a89184908487a184a140a1a381a081a25121a0
private theorem box17503_12_gram1349_checked : box17503_12_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1347_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1349_run (by decide +kernel)

def box17503_12_gram1347 : Tree 11 := .split 11 0xa25121a0a25121a0a25121a0a25187a575a151a8a081 1 10 (106602408630171) box17503_12_gram1348 box17503_12_gram1349
private theorem box17503_12_gram1347_checked : box17503_12_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1343_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1347_run box17503_12_gram1347_left_eq box17503_12_gram1347_right_eq box17503_12_gram1348_checked box17503_12_gram1349_checked

def box17503_12_gram1343 : Tree 11 := .split 11 0x745375a154a190a153a891a851a8a083a38143818031 8 10 (-81748122988008) box17503_12_gram1344 box17503_12_gram1347
private theorem box17503_12_gram1343_checked : box17503_12_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1339_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1343_run box17503_12_gram1343_left_eq box17503_12_gram1343_right_eq box17503_12_gram1344_checked box17503_12_gram1347_checked

def box17503_12_gram1339 : Tree 11 := .split 8 0xa0419031403193814381a94191a884a1 1 8 (187740317091245) box17503_12_gram1340 box17503_12_gram1343
private theorem box17503_12_gram1339_checked : box17503_12_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1325_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1339_run box17503_12_gram1339_left_eq box17503_12_gram1339_right_eq box17503_12_gram1340_checked box17503_12_gram1343_checked

def box17503_12_gram1325 : Tree 11 := .split 0 0x0 8 10 (-87961694398549) box17503_12_gram1326 box17503_12_gram1339
theorem box17503_12_gram1325_checked : box17503_12_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1324_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1325_run box17503_12_gram1325_left_eq box17503_12_gram1325_right_eq box17503_12_gram1326_checked box17503_12_gram1339_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
