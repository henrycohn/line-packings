module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1419_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_17_gram1443_run0 : Option (Grid 12) := box27686_17_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1443_run0_eq : (box27686_17_gram1419_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_17_gram1443_run0 := by decide +kernel

private theorem box27686_17_gram1443_run : box27686_17_gram1419_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_17_gram1443_run0 :=
  box27686_17_gram1443_run0_eq

private def box27686_17_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1443_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram1443_left : Option (Grid 12) := box27686_17_gram1443_leftRows.map Grid.ofRows
private theorem box27686_17_gram1443_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1443_run0 0 0 3 7 (99804057662636) false = box27686_17_gram1443_left := by decide +kernel

private def box27686_17_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1443_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram1443_right : Option (Grid 12) := box27686_17_gram1443_rightRows.map Grid.ofRows
private theorem box27686_17_gram1443_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1443_run0 0 0 3 7 (99804057662636) true = box27686_17_gram1443_right := by decide +kernel

private def box27686_17_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1443_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_17_gram1444_run0 : Option (Grid 12) := box27686_17_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1444_run0_eq : (box27686_17_gram1443_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_17_gram1444_run0 := by decide +kernel

private theorem box27686_17_gram1444_run : box27686_17_gram1443_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_17_gram1444_run0 :=
  box27686_17_gram1444_run0_eq

private def box27686_17_gram1444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1444_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1444_left : Option (Grid 12) := box27686_17_gram1444_leftRows.map Grid.ofRows
private theorem box27686_17_gram1444_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1444_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1444_left := by decide +kernel

private def box27686_17_gram1444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1444_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1444_right : Option (Grid 12) := box27686_17_gram1444_rightRows.map Grid.ofRows
private theorem box27686_17_gram1444_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1444_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1444_right := by decide +kernel

private def box27686_17_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1444_left.bind (run row27686Orientation.signs 15 0x213032705371705195419731403132a7a273504375a15471a37143717031))).map Grid.toRows)
private def box27686_17_gram1445_run0 : Option (Grid 12) := box27686_17_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1445_run0_eq : (box27686_17_gram1444_left.bind (run row27686Orientation.signs 15 0x213032705371705195419731403132a7a273504375a15471a37143717031)) = box27686_17_gram1445_run0 := by decide +kernel

private theorem box27686_17_gram1445_run : box27686_17_gram1444_left.bind (run row27686Orientation.signs 15 0x213032705371705195419731403132a7a273504375a15471a37143717031) = box27686_17_gram1445_run0 :=
  box27686_17_gram1445_run0_eq

private def box27686_17_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1445_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1445_left : Option (Grid 12) := box27686_17_gram1445_leftRows.map Grid.ofRows
private theorem box27686_17_gram1445_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1445_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1445_left := by decide +kernel

private def box27686_17_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1445_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1445_right : Option (Grid 12) := box27686_17_gram1445_rightRows.map Grid.ofRows
private theorem box27686_17_gram1445_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1445_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1445_right := by decide +kernel

private def box27686_17_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1445_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a086b961a596758193a6719571a271762198a0a94097409540213082a732a761a587a38073a351a0515031a6213270632061a591435471537170514031a62143a775a1a471a371a271))).map Grid.toRows)
private def box27686_17_gram1446_run0 : Option (Grid 12) := box27686_17_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1446_run0_eq : (box27686_17_gram1445_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762182a086b961a596758193a6719571a271762198a0a94097409540213082a732a761a587a38073a351a0515031a6213270632061a591435471537170514031a62143a775a1a471a371a271)) = box27686_17_gram1446_run0 := by decide +kernel

private def box27686_17_gram1446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1446_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6637596718621762182a086b961a596758193))).map Grid.toRows)
private def box27686_17_gram1446_run32 : Option (Grid 12) := box27686_17_gram1446_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1446_run32_eq : (box27686_17_gram1446_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6637596718621762182a086b961a596758193)) = box27686_17_gram1446_run32 := by decide +kernel

private theorem box27686_17_gram1446_run : box27686_17_gram1445_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6637596718621762182a086b961a596758193a6719571a271762198a0a94097409540213082a732a761a587a38073a351a0515031a6213270632061a591435471537170514031a62143a775a1a471a371a271) = box27686_17_gram1446_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6637596718621762182a086b961a596758193a6719571a271762198a0a94097409540213082a732a761a587a38073a351a0515031a6213270632061a591435471537170514031a62143a775a1a471a371a271 box27686_17_gram1446_run0_eq (box27686_17_gram1446_run32_eq)

def box27686_17_gram1446 : Tree 12 := .close 45 0x63b996b8b39898b6637596718621762182a086b961a596758193a6719571a271762198a0a94097409540213082a732a761a587a38073a351a0515031a6213270632061a591435471537170514031a62143a775a1a471a371a271
private theorem box27686_17_gram1446_checked : box27686_17_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1445_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1446_run (by decide +kernel)

private def box27686_17_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1445_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a94097402130321061a521748573a0738073a653a3726352703254715371427152314231632132a02130632042a732a7a2735273a37287a175a1a471a271a351a051))).map Grid.toRows)
private def box27686_17_gram1447_run0 : Option (Grid 12) := box27686_17_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1447_run0_eq : (box27686_17_gram1445_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a94097402130321061a521748573a0738073a653a3726352703254715371427152314231632132a02130632042a732a7a2735273a37287a175a1a471a271a351a051)) = box27686_17_gram1447_run0 := by decide +kernel

private def box27686_17_gram1447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1447_run0.bind (run row27686Orientation.signs 24 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a940))).map Grid.toRows)
private def box27686_17_gram1447_run32 : Option (Grid 12) := box27686_17_gram1447_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1447_run32_eq : (box27686_17_gram1447_run0.bind (run row27686Orientation.signs 24 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a940)) = box27686_17_gram1447_run32 := by decide +kernel

private theorem box27686_17_gram1447_run : box27686_17_gram1445_right.bind (run row27686Orientation.signs 56 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a94097402130321061a521748573a0738073a653a3726352703254715371427152314231632132a02130632042a732a7a2735273a37287a175a1a471a271a351a051) = box27686_17_gram1447_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a94097402130321061a521748573a0738073a653a3726352703254715371427152314231632132a02130632042a732a7a2735273a37287a175a1a471a271a351a051 box27686_17_gram1447_run0_eq (box27686_17_gram1447_run32_eq)

def box27686_17_gram1447 : Tree 12 := .close 56 0x63b996b898b6b3a696758675637597a387a395a385a3a983a673a6539543a372a271a351435154317621632198a0a94097402130321061a521748573a0738073a653a3726352703254715371427152314231632132a02130632042a732a7a2735273a37287a175a1a471a271a351a051
private theorem box27686_17_gram1447_checked : box27686_17_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1445_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1447_run (by decide +kernel)

def box27686_17_gram1445 : Tree 12 := .split 15 0x213032705371705195419731403132a7a273504375a15471a37143717031 1 10 (149506922515527) box27686_17_gram1446 box27686_17_gram1447
private theorem box27686_17_gram1445_checked : box27686_17_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1444_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1445_run box27686_17_gram1445_left_eq box27686_17_gram1445_right_eq box27686_17_gram1446_checked box27686_17_gram1447_checked

private def box27686_17_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1444_right.bind (run row27686Orientation.signs 32 0x218661a582a381a3a6738673a273a3727621a32163212130321021a76175a273a372a27176212130321021a761a5a2738273a372a271a62121306320321021a7a273a372a2713270213032a7a273a3717031))).map Grid.toRows)
private def box27686_17_gram1448_run0 : Option (Grid 12) := box27686_17_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1448_run0_eq : (box27686_17_gram1444_right.bind (run row27686Orientation.signs 32 0x218661a582a381a3a6738673a273a3727621a32163212130321021a76175a273a372a27176212130321021a761a5a2738273a372a271a62121306320321021a7a273a372a2713270213032a7a273a3717031)) = box27686_17_gram1448_run0 := by decide +kernel

private def box27686_17_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1448_run0.bind (run row27686Orientation.signs 9 0x218661a582a381a3a6738673a273a3727621))).map Grid.toRows)
private def box27686_17_gram1448_run32 : Option (Grid 12) := box27686_17_gram1448_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1448_run32_eq : (box27686_17_gram1448_run0.bind (run row27686Orientation.signs 9 0x218661a582a381a3a6738673a273a3727621)) = box27686_17_gram1448_run32 := by decide +kernel

private theorem box27686_17_gram1448_run : box27686_17_gram1444_right.bind (run row27686Orientation.signs 41 0x218661a582a381a3a6738673a273a3727621a32163212130321021a76175a273a372a27176212130321021a761a5a2738273a372a271a62121306320321021a7a273a372a2713270213032a7a273a3717031) = box27686_17_gram1448_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x218661a582a381a3a6738673a273a3727621a32163212130321021a76175a273a372a27176212130321021a761a5a2738273a372a271a62121306320321021a7a273a372a2713270213032a7a273a3717031 box27686_17_gram1448_run0_eq (box27686_17_gram1448_run32_eq)

def box27686_17_gram1448 : Tree 12 := .close 41 0x218661a582a381a3a6738673a273a3727621a32163212130321021a76175a273a372a27176212130321021a761a5a2738273a372a271a62121306320321021a7a273a372a2713270213032a7a273a3717031
private theorem box27686_17_gram1448_checked : box27686_17_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1444_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1448_run (by decide +kernel)

def box27686_17_gram1444 : Tree 12 := .split 2 0x32707031 1 7 (-57337508458919) box27686_17_gram1445 box27686_17_gram1448
private theorem box27686_17_gram1444_checked : box27686_17_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1443_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1444_run box27686_17_gram1444_left_eq box27686_17_gram1444_right_eq box27686_17_gram1445_checked box27686_17_gram1448_checked

private def box27686_17_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1443_right.bind (run row27686Orientation.signs 11 0x213032102130321032a7a351213032a7a273a3715371))).map Grid.toRows)
private def box27686_17_gram1449_run0 : Option (Grid 12) := box27686_17_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1449_run0_eq : (box27686_17_gram1443_right.bind (run row27686Orientation.signs 11 0x213032102130321032a7a351213032a7a273a3715371)) = box27686_17_gram1449_run0 := by decide +kernel

private theorem box27686_17_gram1449_run : box27686_17_gram1443_right.bind (run row27686Orientation.signs 11 0x213032102130321032a7a351213032a7a273a3715371) = box27686_17_gram1449_run0 :=
  box27686_17_gram1449_run0_eq

private def box27686_17_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1449_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1449_left : Option (Grid 12) := box27686_17_gram1449_leftRows.map Grid.ofRows
private theorem box27686_17_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1449_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1449_left := by decide +kernel

private def box27686_17_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1449_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1449_right : Option (Grid 12) := box27686_17_gram1449_rightRows.map Grid.ofRows
private theorem box27686_17_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1449_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1449_right := by decide +kernel

private def box27686_17_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1449_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_17_gram1450_run0 : Option (Grid 12) := box27686_17_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1450_run0_eq : (box27686_17_gram1449_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_17_gram1450_run0 := by decide +kernel

private theorem box27686_17_gram1450_run : box27686_17_gram1449_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_17_gram1450_run0 :=
  box27686_17_gram1450_run0_eq

def box27686_17_gram1450 : Tree 12 := .close 2 0x71a57531
private theorem box27686_17_gram1450_checked : box27686_17_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1449_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1450_run (by decide +kernel)

private def box27686_17_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1449_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_17_gram1451_run0 : Option (Grid 12) := box27686_17_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1451_run0_eq : (box27686_17_gram1449_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271)) = box27686_17_gram1451_run0 := by decide +kernel

private theorem box27686_17_gram1451_run : box27686_17_gram1449_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271) = box27686_17_gram1451_run0 :=
  box27686_17_gram1451_run0_eq

def box27686_17_gram1451 : Tree 12 := .close 12 0x321021a7a273a372a27132712130321032a721a7a371a271
private theorem box27686_17_gram1451_checked : box27686_17_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1449_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1451_run (by decide +kernel)

def box27686_17_gram1449 : Tree 12 := .split 11 0x213032102130321032a7a351213032a7a273a3715371 1 7 (-57337508458919) box27686_17_gram1450 box27686_17_gram1451
private theorem box27686_17_gram1449_checked : box27686_17_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1443_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1449_run box27686_17_gram1449_left_eq box27686_17_gram1449_right_eq box27686_17_gram1450_checked box27686_17_gram1451_checked

def box27686_17_gram1443 : Tree 12 := .split 2 0x61a575a1 3 7 (99804057662636) box27686_17_gram1444 box27686_17_gram1449
theorem box27686_17_gram1443_checked : box27686_17_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1419_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1443_run box27686_17_gram1443_left_eq box27686_17_gram1443_right_eq box27686_17_gram1444_checked box27686_17_gram1449_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
