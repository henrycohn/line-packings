module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10459_7_start : Option (Grid 12) := box10459_7_startRows.map Grid.ofRows
private theorem box10459_7_start_eq : (some (angleStart row10459Pattern row10459Cuts (206373934487043, 206743370393976))) = box10459_7_start := by decide +kernel

private def box10459_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270))).map Grid.toRows)
private def box10459_7_gram0_run0 : Option (Grid 12) := box10459_7_gram0_run0Rows.map Grid.ofRows
private theorem box10459_7_gram0_run0_eq : (box10459_7_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270)) = box10459_7_gram0_run0 := by decide +kernel

private theorem box10459_7_gram0_run : box10459_7_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270) = box10459_7_gram0_run0 :=
  box10459_7_gram0_run0_eq

private def box10459_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram0_run0 0 0 4 7 (-117875591131236) false).map Grid.toRows)
private def box10459_7_gram0_left : Option (Grid 12) := box10459_7_gram0_leftRows.map Grid.ofRows
private theorem box10459_7_gram0_left_eq : splitChild? row10459Orientation.signs box10459_7_gram0_run0 0 0 4 7 (-117875591131236) false = box10459_7_gram0_left := by decide +kernel

private def box10459_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram0_run0 0 0 4 7 (-117875591131236) true).map Grid.toRows)
private def box10459_7_gram0_right : Option (Grid 12) := box10459_7_gram0_rightRows.map Grid.ofRows
private theorem box10459_7_gram0_right_eq : splitChild? row10459Orientation.signs box10459_7_gram0_run0 0 0 4 7 (-117875591131236) true = box10459_7_gram0_right := by decide +kernel

private def box10459_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_7_gram1_run0 : Option (Grid 12) := box10459_7_gram1_run0Rows.map Grid.ofRows
private theorem box10459_7_gram1_run0_eq : (box10459_7_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_7_gram1_run0 := by decide +kernel

private theorem box10459_7_gram1_run : box10459_7_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_7_gram1_run0 :=
  box10459_7_gram1_run0_eq

def box10459_7_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_7_gram1_checked : box10459_7_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_7_gram1_run (by decide +kernel)

private def box10459_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram0_right.bind (run row10459Orientation.signs 15 0x74954031431054a7749540314380431040314380431054a7749540314380))).map Grid.toRows)
private def box10459_7_gram2_run0 : Option (Grid 12) := box10459_7_gram2_run0Rows.map Grid.ofRows
private theorem box10459_7_gram2_run0_eq : (box10459_7_gram0_right.bind (run row10459Orientation.signs 15 0x74954031431054a7749540314380431040314380431054a7749540314380)) = box10459_7_gram2_run0 := by decide +kernel

private theorem box10459_7_gram2_run : box10459_7_gram0_right.bind (run row10459Orientation.signs 15 0x74954031431054a7749540314380431040314380431054a7749540314380) = box10459_7_gram2_run0 :=
  box10459_7_gram2_run0_eq

private def box10459_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram2_run0 0 0 3 4 (93671218233740) false).map Grid.toRows)
private def box10459_7_gram2_left : Option (Grid 12) := box10459_7_gram2_leftRows.map Grid.ofRows
private theorem box10459_7_gram2_left_eq : splitChild? row10459Orientation.signs box10459_7_gram2_run0 0 0 3 4 (93671218233740) false = box10459_7_gram2_left := by decide +kernel

private def box10459_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram2_run0 0 0 3 4 (93671218233740) true).map Grid.toRows)
private def box10459_7_gram2_right : Option (Grid 12) := box10459_7_gram2_rightRows.map Grid.ofRows
private theorem box10459_7_gram2_right_eq : splitChild? row10459Orientation.signs box10459_7_gram2_run0 0 0 3 4 (93671218233740) true = box10459_7_gram2_right := by decide +kernel

private def box10459_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram2_left.bind (run row10459Orientation.signs 6 0x438040314380403143804031))).map Grid.toRows)
private def box10459_7_gram3_run0 : Option (Grid 12) := box10459_7_gram3_run0Rows.map Grid.ofRows
private theorem box10459_7_gram3_run0_eq : (box10459_7_gram2_left.bind (run row10459Orientation.signs 6 0x438040314380403143804031)) = box10459_7_gram3_run0 := by decide +kernel

private theorem box10459_7_gram3_run : box10459_7_gram2_left.bind (run row10459Orientation.signs 6 0x438040314380403143804031) = box10459_7_gram3_run0 :=
  box10459_7_gram3_run0_eq

private def box10459_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram3_run0 0 0 4 7 (-79813922380292) false).map Grid.toRows)
private def box10459_7_gram3_left : Option (Grid 12) := box10459_7_gram3_leftRows.map Grid.ofRows
private theorem box10459_7_gram3_left_eq : splitChild? row10459Orientation.signs box10459_7_gram3_run0 0 0 4 7 (-79813922380292) false = box10459_7_gram3_left := by decide +kernel

private def box10459_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram3_run0 0 0 4 7 (-79813922380292) true).map Grid.toRows)
private def box10459_7_gram3_right : Option (Grid 12) := box10459_7_gram3_rightRows.map Grid.ofRows
private theorem box10459_7_gram3_right_eq : splitChild? row10459Orientation.signs box10459_7_gram3_run0 0 0 4 7 (-79813922380292) true = box10459_7_gram3_right := by decide +kernel

private def box10459_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram3_left.bind (run row10459Orientation.signs 3 0xa054705454a7))).map Grid.toRows)
private def box10459_7_gram4_run0 : Option (Grid 12) := box10459_7_gram4_run0Rows.map Grid.ofRows
private theorem box10459_7_gram4_run0_eq : (box10459_7_gram3_left.bind (run row10459Orientation.signs 3 0xa054705454a7)) = box10459_7_gram4_run0 := by decide +kernel

private theorem box10459_7_gram4_run : box10459_7_gram3_left.bind (run row10459Orientation.signs 3 0xa054705454a7) = box10459_7_gram4_run0 :=
  box10459_7_gram4_run0_eq

private def box10459_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram4_run0 0 0 3 4 (70545787231155) false).map Grid.toRows)
private def box10459_7_gram4_left : Option (Grid 12) := box10459_7_gram4_leftRows.map Grid.ofRows
private theorem box10459_7_gram4_left_eq : splitChild? row10459Orientation.signs box10459_7_gram4_run0 0 0 3 4 (70545787231155) false = box10459_7_gram4_left := by decide +kernel

private def box10459_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram4_run0 0 0 3 4 (70545787231155) true).map Grid.toRows)
private def box10459_7_gram4_right : Option (Grid 12) := box10459_7_gram4_rightRows.map Grid.ofRows
private theorem box10459_7_gram4_right_eq : splitChild? row10459Orientation.signs box10459_7_gram4_run0 0 0 3 4 (70545787231155) true = box10459_7_gram4_right := by decide +kernel

private def box10459_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram4_left.bind (run row10459Orientation.signs 32 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031b74032402130b4a8b0a8b18453745074b4a37083874381437143a0437043504343804270a840324082305374a043804370434380427032404210408380437043))).map Grid.toRows)
private def box10459_7_gram5_run0 : Option (Grid 12) := box10459_7_gram5_run0Rows.map Grid.ofRows
private theorem box10459_7_gram5_run0_eq : (box10459_7_gram4_left.bind (run row10459Orientation.signs 32 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031b74032402130b4a8b0a8b18453745074b4a37083874381437143a0437043504343804270a840324082305374a043804370434380427032404210408380437043)) = box10459_7_gram5_run0 := by decide +kernel

private def box10459_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram5_run0.bind (run row10459Orientation.signs 32 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031))).map Grid.toRows)
private def box10459_7_gram5_run32 : Option (Grid 12) := box10459_7_gram5_run32Rows.map Grid.ofRows
private theorem box10459_7_gram5_run32_eq : (box10459_7_gram5_run0.bind (run row10459Orientation.signs 32 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031)) = box10459_7_gram5_run32 := by decide +kernel

private def box10459_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram5_run32.bind (run row10459Orientation.signs 32 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130))).map Grid.toRows)
private def box10459_7_gram5_run64 : Option (Grid 12) := box10459_7_gram5_run64Rows.map Grid.ofRows
private theorem box10459_7_gram5_run64_eq : (box10459_7_gram5_run32.bind (run row10459Orientation.signs 32 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130)) = box10459_7_gram5_run64 := by decide +kernel

private def box10459_7_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram5_run64.bind (run row10459Orientation.signs 2 0xb052b042))).map Grid.toRows)
private def box10459_7_gram5_run96 : Option (Grid 12) := box10459_7_gram5_run96Rows.map Grid.ofRows
private theorem box10459_7_gram5_run96_eq : (box10459_7_gram5_run64.bind (run row10459Orientation.signs 2 0xb052b042)) = box10459_7_gram5_run96 := by decide +kernel

private theorem box10459_7_gram5_run : box10459_7_gram4_left.bind (run row10459Orientation.signs 98 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031b74032402130b4a8b0a8b18453745074b4a37083874381437143a0437043504343804270a840324082305374a043804370434380427032404210408380437043) = box10459_7_gram5_run96 :=
  run_from_eq row10459Orientation.signs 32 66 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031b74032402130b4a8b0a8b18453745074b4a37083874381437143a0437043504343804270a840324082305374a043804370434380427032404210408380437043 box10459_7_gram5_run0_eq (run_from_eq row10459Orientation.signs 32 34 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031 box10459_7_gram5_run32_eq (run_from_eq row10459Orientation.signs 32 2 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130 box10459_7_gram5_run64_eq (box10459_7_gram5_run96_eq)))

def box10459_7_gram5 : Tree 12 := .close 98 0xb052b04250424231b4a0b2a042a0b4804380a280a8402130a0b882b5a254b2a3b0525042b2718031324042a5b184a2b0b4a0a28082b581437143b052b271b74085402130b4a8b3a8b0a8b184a25470838743b4a05043b052b2714270a840b74032402130b4a8b0a8b18453745074a043704350434271b4a043804270a840b052b2718031b74032402130b4a8b0a8b18453745074b4a37083874381437143a0437043504343804270a840324082305374a043804370434380427032404210408380437043
private theorem box10459_7_gram5_checked : box10459_7_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_7_gram5_run (by decide +kernel)

private def box10459_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram4_right.bind (run row10459Orientation.signs 9 0xa84053403240421042738143a04380434031))).map Grid.toRows)
private def box10459_7_gram6_run0 : Option (Grid 12) := box10459_7_gram6_run0Rows.map Grid.ofRows
private theorem box10459_7_gram6_run0_eq : (box10459_7_gram4_right.bind (run row10459Orientation.signs 9 0xa84053403240421042738143a04380434031)) = box10459_7_gram6_run0 := by decide +kernel

private theorem box10459_7_gram6_run : box10459_7_gram4_right.bind (run row10459Orientation.signs 9 0xa84053403240421042738143a04380434031) = box10459_7_gram6_run0 :=
  box10459_7_gram6_run0_eq

private def box10459_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram6_run0 0 0 4 7 (-98844756755764) false).map Grid.toRows)
private def box10459_7_gram6_left : Option (Grid 12) := box10459_7_gram6_leftRows.map Grid.ofRows
private theorem box10459_7_gram6_left_eq : splitChild? row10459Orientation.signs box10459_7_gram6_run0 0 0 4 7 (-98844756755764) false = box10459_7_gram6_left := by decide +kernel

private def box10459_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram6_run0 0 0 4 7 (-98844756755764) true).map Grid.toRows)
private def box10459_7_gram6_right : Option (Grid 12) := box10459_7_gram6_rightRows.map Grid.ofRows
private theorem box10459_7_gram6_right_eq : splitChild? row10459Orientation.signs box10459_7_gram6_run0 0 0 4 7 (-98844756755764) true = box10459_7_gram6_right := by decide +kernel

private def box10459_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram6_left.bind (run row10459Orientation.signs 27 0x40828231423121303210218782b5b2a3874085403240213054a774a5a2548254423185403240421054a7507470544273874370432130))).map Grid.toRows)
private def box10459_7_gram7_run0 : Option (Grid 12) := box10459_7_gram7_run0Rows.map Grid.ofRows
private theorem box10459_7_gram7_run0_eq : (box10459_7_gram6_left.bind (run row10459Orientation.signs 27 0x40828231423121303210218782b5b2a3874085403240213054a774a5a2548254423185403240421054a7507470544273874370432130)) = box10459_7_gram7_run0 := by decide +kernel

private theorem box10459_7_gram7_run : box10459_7_gram6_left.bind (run row10459Orientation.signs 27 0x40828231423121303210218782b5b2a3874085403240213054a774a5a2548254423185403240421054a7507470544273874370432130) = box10459_7_gram7_run0 :=
  box10459_7_gram7_run0_eq

def box10459_7_gram7 : Tree 12 := .close 27 0x40828231423121303210218782b5b2a3874085403240213054a774a5a2548254423185403240421054a7507470544273874370432130
private theorem box10459_7_gram7_checked : box10459_7_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box10459_7_gram7_run (by decide +kernel)

private def box10459_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram6_right.bind (run row10459Orientation.signs 32 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271b4a0854032402130b4a8b0a8b795b295b0849374537450749354b4a3b083b0524271a840874032404210b3a895a754a7a974a3745374a0745074714370432130))).map Grid.toRows)
private def box10459_7_gram8_run0 : Option (Grid 12) := box10459_7_gram8_run0Rows.map Grid.ofRows
private theorem box10459_7_gram8_run0_eq : (box10459_7_gram6_right.bind (run row10459Orientation.signs 32 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271b4a0854032402130b4a8b0a8b795b295b0849374537450749354b4a3b083b0524271a840874032404210b3a895a754a7a974a3745374a0745074714370432130)) = box10459_7_gram8_run0 := by decide +kernel

private def box10459_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram8_run0.bind (run row10459Orientation.signs 32 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271))).map Grid.toRows)
private def box10459_7_gram8_run32 : Option (Grid 12) := box10459_7_gram8_run32Rows.map Grid.ofRows
private theorem box10459_7_gram8_run32_eq : (box10459_7_gram8_run0.bind (run row10459Orientation.signs 32 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271)) = box10459_7_gram8_run32 := by decide +kernel

private def box10459_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram8_run32.bind (run row10459Orientation.signs 32 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a28032402130))).map Grid.toRows)
private def box10459_7_gram8_run64 : Option (Grid 12) := box10459_7_gram8_run64Rows.map Grid.ofRows
private theorem box10459_7_gram8_run64_eq : (box10459_7_gram8_run32.bind (run row10459Orientation.signs 32 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a28032402130)) = box10459_7_gram8_run64 := by decide +kernel

private def box10459_7_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram8_run64.bind (run row10459Orientation.signs 18 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a342832183))).map Grid.toRows)
private def box10459_7_gram8_run96 : Option (Grid 12) := box10459_7_gram8_run96Rows.map Grid.ofRows
private theorem box10459_7_gram8_run96_eq : (box10459_7_gram8_run64.bind (run row10459Orientation.signs 18 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a342832183)) = box10459_7_gram8_run96 := by decide +kernel

private theorem box10459_7_gram8_run : box10459_7_gram6_right.bind (run row10459Orientation.signs 114 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271b4a0854032402130b4a8b0a8b795b295b0849374537450749354b4a3b083b0524271a840874032404210b3a895a754a7a974a3745374a0745074714370432130) = box10459_7_gram8_run96 :=
  run_from_eq row10459Orientation.signs 32 82 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271b4a0854032402130b4a8b0a8b795b295b0849374537450749354b4a3b083b0524271a840874032404210b3a895a754a7a974a3745374a0745074714370432130 box10459_7_gram8_run0_eq (run_from_eq row10459Orientation.signs 32 50 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271 box10459_7_gram8_run32_eq (run_from_eq row10459Orientation.signs 32 18 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a28032402130 box10459_7_gram8_run64_eq (box10459_7_gram8_run96_eq)))

def box10459_7_gram8 : Tree 12 := .close 114 0xb743b782b482b382b4528742873282413241423142802130321072a5a254b2a3428321834231a28082403240213082b542a5a254b2a342a382714231a2803240213082b5b2a342a34231a2b0a2803240213082b5a25442a3b052b2714231a2803240213082b5b18442a3b2714271b4a0a2803240213082b5b184b052b2714271b4a032402130b184b052b27142718231b4a032402130b3a8a397b18493548254b0524271b4a0854032402130b4a8b0a8b795b295b0849374537450749354b4a3b083b0524271a840874032404210b3a895a754a7a974a3745374a0745074714370432130
private theorem box10459_7_gram8_checked : box10459_7_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box10459_7_gram8_run (by decide +kernel)

def box10459_7_gram6 : Tree 12 := .split 9 0xa84053403240421042738143a04380434031 4 7 (-98844756755764) box10459_7_gram7 box10459_7_gram8
private theorem box10459_7_gram6_checked : box10459_7_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_7_gram6_run box10459_7_gram6_left_eq box10459_7_gram6_right_eq box10459_7_gram7_checked box10459_7_gram8_checked

def box10459_7_gram4 : Tree 12 := .split 3 0xa054705454a7 3 4 (70545787231155) box10459_7_gram5 box10459_7_gram6
private theorem box10459_7_gram4_checked : box10459_7_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_7_gram4_run box10459_7_gram4_left_eq box10459_7_gram4_right_eq box10459_7_gram5_checked box10459_7_gram6_checked

private def box10459_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram3_right.bind (run row10459Orientation.signs 29 0x8740b3a8a3975397b7957495935495a7a97453745397935442707495425195a7a974537451747043749551a47054a041534095a75497a197a974))).map Grid.toRows)
private def box10459_7_gram9_run0 : Option (Grid 12) := box10459_7_gram9_run0Rows.map Grid.ofRows
private theorem box10459_7_gram9_run0_eq : (box10459_7_gram3_right.bind (run row10459Orientation.signs 29 0x8740b3a8a3975397b7957495935495a7a97453745397935442707495425195a7a974537451747043749551a47054a041534095a75497a197a974)) = box10459_7_gram9_run0 := by decide +kernel

private theorem box10459_7_gram9_run : box10459_7_gram3_right.bind (run row10459Orientation.signs 29 0x8740b3a8a3975397b7957495935495a7a97453745397935442707495425195a7a974537451747043749551a47054a041534095a75497a197a974) = box10459_7_gram9_run0 :=
  box10459_7_gram9_run0_eq

private def box10459_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram9_run0 0 0 3 4 (70545787231155) false).map Grid.toRows)
private def box10459_7_gram9_left : Option (Grid 12) := box10459_7_gram9_leftRows.map Grid.ofRows
private theorem box10459_7_gram9_left_eq : splitChild? row10459Orientation.signs box10459_7_gram9_run0 0 0 3 4 (70545787231155) false = box10459_7_gram9_left := by decide +kernel

private def box10459_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_7_gram9_run0 0 0 3 4 (70545787231155) true).map Grid.toRows)
private def box10459_7_gram9_right : Option (Grid 12) := box10459_7_gram9_rightRows.map Grid.ofRows
private theorem box10459_7_gram9_right_eq : splitChild? row10459Orientation.signs box10459_7_gram9_run0 0 0 3 4 (70545787231155) true = box10459_7_gram9_right := by decide +kernel

private def box10459_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram9_left.bind (run row10459Orientation.signs 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043))).map Grid.toRows)
private def box10459_7_gram10_run0 : Option (Grid 12) := box10459_7_gram10_run0Rows.map Grid.ofRows
private theorem box10459_7_gram10_run0_eq : (box10459_7_gram9_left.bind (run row10459Orientation.signs 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043)) = box10459_7_gram10_run0 := by decide +kernel

private theorem box10459_7_gram10_run : box10459_7_gram9_left.bind (run row10459Orientation.signs 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043) = box10459_7_gram10_run0 :=
  box10459_7_gram10_run0_eq

def box10459_7_gram10 : Tree 12 := .close 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043
private theorem box10459_7_gram10_checked : box10459_7_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box10459_7_gram10_run (by decide +kernel)

private def box10459_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram9_right.bind (run row10459Orientation.signs 32 0xa052a2b0b2a0ba80a280a84080baa0b8b0a882b5a254b2a3a243b052b27142702170a84085403240b3a8a397b184a074507493547183b073b45387438143a043804370434031))).map Grid.toRows)
private def box10459_7_gram11_run0 : Option (Grid 12) := box10459_7_gram11_run0Rows.map Grid.ofRows
private theorem box10459_7_gram11_run0_eq : (box10459_7_gram9_right.bind (run row10459Orientation.signs 32 0xa052a2b0b2a0ba80a280a84080baa0b8b0a882b5a254b2a3a243b052b27142702170a84085403240b3a8a397b184a074507493547183b073b45387438143a043804370434031)) = box10459_7_gram11_run0 := by decide +kernel

private def box10459_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram11_run0.bind (run row10459Orientation.signs 3 0xa052a2b0b2a0))).map Grid.toRows)
private def box10459_7_gram11_run32 : Option (Grid 12) := box10459_7_gram11_run32Rows.map Grid.ofRows
private theorem box10459_7_gram11_run32_eq : (box10459_7_gram11_run0.bind (run row10459Orientation.signs 3 0xa052a2b0b2a0)) = box10459_7_gram11_run32 := by decide +kernel

private theorem box10459_7_gram11_run : box10459_7_gram9_right.bind (run row10459Orientation.signs 35 0xa052a2b0b2a0ba80a280a84080baa0b8b0a882b5a254b2a3a243b052b27142702170a84085403240b3a8a397b184a074507493547183b073b45387438143a043804370434031) = box10459_7_gram11_run32 :=
  run_from_eq row10459Orientation.signs 32 3 0xa052a2b0b2a0ba80a280a84080baa0b8b0a882b5a254b2a3a243b052b27142702170a84085403240b3a8a397b184a074507493547183b073b45387438143a043804370434031 box10459_7_gram11_run0_eq (box10459_7_gram11_run32_eq)

def box10459_7_gram11 : Tree 12 := .close 35 0xa052a2b0b2a0ba80a280a84080baa0b8b0a882b5a254b2a3a243b052b27142702170a84085403240b3a8a397b184a074507493547183b073b45387438143a043804370434031
private theorem box10459_7_gram11_checked : box10459_7_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box10459_7_gram11_run (by decide +kernel)

def box10459_7_gram9 : Tree 12 := .split 29 0x8740b3a8a3975397b7957495935495a7a97453745397935442707495425195a7a974537451747043749551a47054a041534095a75497a197a974 3 4 (70545787231155) box10459_7_gram10 box10459_7_gram11
private theorem box10459_7_gram9_checked : box10459_7_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_7_gram9_run box10459_7_gram9_left_eq box10459_7_gram9_right_eq box10459_7_gram10_checked box10459_7_gram11_checked

def box10459_7_gram3 : Tree 12 := .split 6 0x438040314380403143804031 4 7 (-79813922380292) box10459_7_gram4 box10459_7_gram9
private theorem box10459_7_gram3_checked : box10459_7_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_7_gram3_run box10459_7_gram3_left_eq box10459_7_gram3_right_eq box10459_7_gram4_checked box10459_7_gram9_checked

private def box10459_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram2_right.bind (run row10459Orientation.signs 32 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3a243a043804370435043b05242314031a840324021304310539793a4a04380435043a04142314031324043104210539793a4a18381434031431042a340314310))).map Grid.toRows)
private def box10459_7_gram12_run0 : Option (Grid 12) := box10459_7_gram12_run0Rows.map Grid.ofRows
private theorem box10459_7_gram12_run0_eq : (box10459_7_gram2_right.bind (run row10459Orientation.signs 32 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3a243a043804370435043b05242314031a840324021304310539793a4a04380435043a04142314031324043104210539793a4a18381434031431042a340314310)) = box10459_7_gram12_run0 := by decide +kernel

private def box10459_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram12_run0.bind (run row10459Orientation.signs 32 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3))).map Grid.toRows)
private def box10459_7_gram12_run32 : Option (Grid 12) := box10459_7_gram12_run32Rows.map Grid.ofRows
private theorem box10459_7_gram12_run32_eq : (box10459_7_gram12_run0.bind (run row10459Orientation.signs 32 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3)) = box10459_7_gram12_run32 := by decide +kernel

private def box10459_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_7_gram12_run32.bind (run row10459Orientation.signs 1 0x40b8))).map Grid.toRows)
private def box10459_7_gram12_run64 : Option (Grid 12) := box10459_7_gram12_run64Rows.map Grid.ofRows
private theorem box10459_7_gram12_run64_eq : (box10459_7_gram12_run32.bind (run row10459Orientation.signs 1 0x40b8)) = box10459_7_gram12_run64 := by decide +kernel

private theorem box10459_7_gram12_run : box10459_7_gram2_right.bind (run row10459Orientation.signs 65 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3a243a043804370435043b05242314031a840324021304310539793a4a04380435043a04142314031324043104210539793a4a18381434031431042a340314310) = box10459_7_gram12_run64 :=
  run_from_eq row10459Orientation.signs 32 33 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3a243a043804370435043b05242314031a840324021304310539793a4a04380435043a04142314031324043104210539793a4a18381434031431042a340314310 box10459_7_gram12_run0_eq (run_from_eq row10459Orientation.signs 32 1 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3 box10459_7_gram12_run32_eq (box10459_7_gram12_run64_eq))

def box10459_7_gram12 : Tree 12 := .close 65 0x40b88043b062b4324231403142a0b24032402130b4204310b4a8b3a8b0a8a2b3b2a342a3a243a04380436072b05242314031a2b0a840324021304310b3a8b0a8b2a3a243a043804370435043b05242314031a840324021304310539793a4a04380435043a04142314031324043104210539793a4a18381434031431042a340314310
private theorem box10459_7_gram12_checked : box10459_7_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_7_gram12_run (by decide +kernel)

def box10459_7_gram2 : Tree 12 := .split 15 0x74954031431054a7749540314380431040314380431054a7749540314380 3 4 (93671218233740) box10459_7_gram3 box10459_7_gram12
private theorem box10459_7_gram2_checked : box10459_7_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_7_gram2_run box10459_7_gram2_left_eq box10459_7_gram2_right_eq box10459_7_gram3_checked box10459_7_gram12_checked

def box10459_7_gram0 : Tree 12 := .split 6 0xb0832130b3a8429692763270 4 7 (-117875591131236) box10459_7_gram1 box10459_7_gram2
private theorem box10459_7_gram0_checked : box10459_7_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_7_start = true :=
  Tree.checkToFrom_split_eq box10459_7_gram0_run box10459_7_gram0_left_eq box10459_7_gram0_right_eq box10459_7_gram1_checked box10459_7_gram2_checked

def box10459_7 : CoherenceTree 12 := .box box10459_7_gram0

theorem box10459_7_checked : box10459_7.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10459_7_gram0)
    box10459_7_start_eq box10459_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
