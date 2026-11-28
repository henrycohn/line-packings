module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box25292_3_start : Option (Grid 12) := box25292_3_startRows.map Grid.ofRows
private theorem box25292_3_start_eq : (some (angleStart row25292Pattern row25292Cuts (204896190859312, 205265626766245))) = box25292_3_start := by decide +kernel

private def box25292_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_start.bind (run row25292Orientation.signs 32 0x8261617460749864748380738721762121809640617460747483807382618721762121806174748380738761826176212180617474838073826187217621218061748261762121806174926482617621428021808261218096408261213032103271213032105493915390539043608132712160))).map Grid.toRows)
private def box25292_3_gram0_run0 : Option (Grid 12) := box25292_3_gram0_run0Rows.map Grid.ofRows
private theorem box25292_3_gram0_run0_eq : (box25292_3_start.bind (run row25292Orientation.signs 32 0x8261617460749864748380738721762121809640617460747483807382618721762121806174748380738761826176212180617474838073826187217621218061748261762121806174926482617621428021808261218096408261213032103271213032105493915390539043608132712160)) = box25292_3_gram0_run0 := by decide +kernel

private def box25292_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram0_run0.bind (run row25292Orientation.signs 26 0x82616174607498647483807387217621218096406174607474838073826187217621218061747483807387618261762121806174))).map Grid.toRows)
private def box25292_3_gram0_run32 : Option (Grid 12) := box25292_3_gram0_run32Rows.map Grid.ofRows
private theorem box25292_3_gram0_run32_eq : (box25292_3_gram0_run0.bind (run row25292Orientation.signs 26 0x82616174607498647483807387217621218096406174607474838073826187217621218061747483807387618261762121806174)) = box25292_3_gram0_run32 := by decide +kernel

private theorem box25292_3_gram0_run : box25292_3_start.bind (run row25292Orientation.signs 58 0x8261617460749864748380738721762121809640617460747483807382618721762121806174748380738761826176212180617474838073826187217621218061748261762121806174926482617621428021808261218096408261213032103271213032105493915390539043608132712160) = box25292_3_gram0_run32 :=
  run_from_eq row25292Orientation.signs 32 26 0x8261617460749864748380738721762121809640617460747483807382618721762121806174748380738761826176212180617474838073826187217621218061748261762121806174926482617621428021808261218096408261213032103271213032105493915390539043608132712160 box25292_3_gram0_run0_eq (box25292_3_gram0_run32_eq)

private def box25292_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_3_gram0_run32 0 0 0 9 (-60732568577350) false).map Grid.toRows)
private def box25292_3_gram0_left : Option (Grid 12) := box25292_3_gram0_leftRows.map Grid.ofRows
private theorem box25292_3_gram0_left_eq : splitChild? row25292Orientation.signs box25292_3_gram0_run32 0 0 0 9 (-60732568577350) false = box25292_3_gram0_left := by decide +kernel

private def box25292_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_3_gram0_run32 0 0 0 9 (-60732568577350) true).map Grid.toRows)
private def box25292_3_gram0_right : Option (Grid 12) := box25292_3_gram0_rightRows.map Grid.ofRows
private theorem box25292_3_gram0_right_eq : splitChild? row25292Orientation.signs box25292_3_gram0_run32 0 0 0 9 (-60732568577350) true = box25292_3_gram0_right := by decide +kernel

private def box25292_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram0_left.bind (run row25292Orientation.signs 22 0x74b9972070929062978192809840914098209864807391829082906292819861826187212180984096409140))).map Grid.toRows)
private def box25292_3_gram1_run0 : Option (Grid 12) := box25292_3_gram1_run0Rows.map Grid.ofRows
private theorem box25292_3_gram1_run0_eq : (box25292_3_gram0_left.bind (run row25292Orientation.signs 22 0x74b9972070929062978192809840914098209864807391829082906292819861826187212180984096409140)) = box25292_3_gram1_run0 := by decide +kernel

private theorem box25292_3_gram1_run : box25292_3_gram0_left.bind (run row25292Orientation.signs 22 0x74b9972070929062978192809840914098209864807391829082906292819861826187212180984096409140) = box25292_3_gram1_run0 :=
  box25292_3_gram1_run0_eq

def box25292_3_gram1 : Tree 12 := .close 22 0x74b9972070929062978192809840914098209864807391829082906292819861826187212180984096409140
private theorem box25292_3_gram1_checked : box25292_3_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box25292_3_gram1_run (by decide +kernel)

private def box25292_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram0_right.bind (run row25292Orientation.signs 24 0x807387618261218061748261762121806174748380738261872176212180617480738261904187217621218091409130))).map Grid.toRows)
private def box25292_3_gram2_run0 : Option (Grid 12) := box25292_3_gram2_run0Rows.map Grid.ofRows
private theorem box25292_3_gram2_run0_eq : (box25292_3_gram0_right.bind (run row25292Orientation.signs 24 0x807387618261218061748261762121806174748380738261872176212180617480738261904187217621218091409130)) = box25292_3_gram2_run0 := by decide +kernel

private theorem box25292_3_gram2_run : box25292_3_gram0_right.bind (run row25292Orientation.signs 24 0x807387618261218061748261762121806174748380738261872176212180617480738261904187217621218091409130) = box25292_3_gram2_run0 :=
  box25292_3_gram2_run0_eq

private def box25292_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_3_gram2_run0 0 0 0 9 (-18154872508473) false).map Grid.toRows)
private def box25292_3_gram2_left : Option (Grid 12) := box25292_3_gram2_leftRows.map Grid.ofRows
private theorem box25292_3_gram2_left_eq : splitChild? row25292Orientation.signs box25292_3_gram2_run0 0 0 0 9 (-18154872508473) false = box25292_3_gram2_left := by decide +kernel

private def box25292_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_3_gram2_run0 0 0 0 9 (-18154872508473) true).map Grid.toRows)
private def box25292_3_gram2_right : Option (Grid 12) := box25292_3_gram2_rightRows.map Grid.ofRows
private theorem box25292_3_gram2_right_eq : splitChild? row25292Orientation.signs box25292_3_gram2_run0 0 0 0 9 (-18154872508473) true = box25292_3_gram2_right := by decide +kernel

private def box25292_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram2_left.bind (run row25292Orientation.signs 9 0x42765210b274504154935491327193409140))).map Grid.toRows)
private def box25292_3_gram3_run0 : Option (Grid 12) := box25292_3_gram3_run0Rows.map Grid.ofRows
private theorem box25292_3_gram3_run0_eq : (box25292_3_gram2_left.bind (run row25292Orientation.signs 9 0x42765210b274504154935491327193409140)) = box25292_3_gram3_run0 := by decide +kernel

private theorem box25292_3_gram3_run : box25292_3_gram2_left.bind (run row25292Orientation.signs 9 0x42765210b274504154935491327193409140) = box25292_3_gram3_run0 :=
  box25292_3_gram3_run0_eq

private def box25292_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_3_gram3_run0 0 0 2 4 (-99973582751398) false).map Grid.toRows)
private def box25292_3_gram3_left : Option (Grid 12) := box25292_3_gram3_leftRows.map Grid.ofRows
private theorem box25292_3_gram3_left_eq : splitChild? row25292Orientation.signs box25292_3_gram3_run0 0 0 2 4 (-99973582751398) false = box25292_3_gram3_left := by decide +kernel

private def box25292_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_3_gram3_run0 0 0 2 4 (-99973582751398) true).map Grid.toRows)
private def box25292_3_gram3_right : Option (Grid 12) := box25292_3_gram3_rightRows.map Grid.ofRows
private theorem box25292_3_gram3_right_eq : splitChild? row25292Orientation.signs box25292_3_gram3_run0 0 0 2 4 (-99973582751398) true = box25292_3_gram3_right := by decide +kernel

private def box25292_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram3_left.bind (run row25292Orientation.signs 32 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a68182618721762185218421964032405230213032104276a18561745293748360826042826187217621b19032409230213032104276b2746174b072746276219280984032402140))).map Grid.toRows)
private def box25292_3_gram4_run0 : Option (Grid 12) := box25292_3_gram4_run0Rows.map Grid.ofRows
private theorem box25292_3_gram4_run0_eq : (box25292_3_gram3_left.bind (run row25292Orientation.signs 32 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a68182618721762185218421964032405230213032104276a18561745293748360826042826187217621b19032409230213032104276b2746174b072746276219280984032402140)) = box25292_3_gram4_run0 := by decide +kernel

private def box25292_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram4_run0.bind (run row25292Orientation.signs 32 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a681826187217621))).map Grid.toRows)
private def box25292_3_gram4_run32 : Option (Grid 12) := box25292_3_gram4_run32Rows.map Grid.ofRows
private theorem box25292_3_gram4_run32_eq : (box25292_3_gram4_run0.bind (run row25292Orientation.signs 32 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a681826187217621)) = box25292_3_gram4_run32 := by decide +kernel

private def box25292_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram4_run32.bind (run row25292Orientation.signs 32 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681))).map Grid.toRows)
private def box25292_3_gram4_run64 : Option (Grid 12) := box25292_3_gram4_run64Rows.map Grid.ofRows
private theorem box25292_3_gram4_run64_eq : (box25292_3_gram4_run32.bind (run row25292Orientation.signs 32 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681)) = box25292_3_gram4_run64 := by decide +kernel

private def box25292_3_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram4_run64.bind (run row25292Orientation.signs 10 0x71baa7b9b1a8a9b7a176a195619497647483b172))).map Grid.toRows)
private def box25292_3_gram4_run96 : Option (Grid 12) := box25292_3_gram4_run96Rows.map Grid.ofRows
private theorem box25292_3_gram4_run96_eq : (box25292_3_gram4_run64.bind (run row25292Orientation.signs 10 0x71baa7b9b1a8a9b7a176a195619497647483b172)) = box25292_3_gram4_run96 := by decide +kernel

private theorem box25292_3_gram4_run : box25292_3_gram3_left.bind (run row25292Orientation.signs 106 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a68182618721762185218421964032405230213032104276a18561745293748360826042826187217621b19032409230213032104276b2746174b072746276219280984032402140) = box25292_3_gram4_run96 :=
  run_from_eq row25292Orientation.signs 32 74 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a68182618721762185218421964032405230213032104276a18561745293748360826042826187217621b19032409230213032104276b2746174b072746276219280984032402140 box25292_3_gram4_run0_eq (run_from_eq row25292Orientation.signs 32 42 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a681826187217621 box25292_3_gram4_run32_eq (run_from_eq row25292Orientation.signs 32 10 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681 box25292_3_gram4_run64_eq (box25292_3_gram4_run96_eq)))

def box25292_3_gram4 : Tree 12 := .close 106 0x71baa7b9b1a8a9b7a176a195619497647483b1728132b2a1a681a281a7618261974187217621b890a980a2809840964021303210b0a8a9b7a2b7a176b1a5a185619497647483847380736082b17260428132a681a081a7618261a051974150418721762185215421b8909840964032405230213032104276a18561945293748380736082b072604281327032a68182618721762185218421964032405230213032104276a18561745293748360826042826187217621b19032409230213032104276b2746174b072746276219280984032402140
private theorem box25292_3_gram4_checked : box25292_3_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box25292_3_gram4_run (by decide +kernel)

private def box25292_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram3_right.bind (run row25292Orientation.signs 1 0x8240))).map Grid.toRows)
private def box25292_3_gram5_run0 : Option (Grid 12) := box25292_3_gram5_run0Rows.map Grid.ofRows
private theorem box25292_3_gram5_run0_eq : (box25292_3_gram3_right.bind (run row25292Orientation.signs 1 0x8240)) = box25292_3_gram5_run0 := by decide +kernel

private theorem box25292_3_gram5_run : box25292_3_gram3_right.bind (run row25292Orientation.signs 1 0x8240) = box25292_3_gram5_run0 :=
  box25292_3_gram5_run0_eq

def box25292_3_gram5 : Tree 12 := .close 1 0x8240
private theorem box25292_3_gram5_checked : box25292_3_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_3_gram5_run (by decide +kernel)

def box25292_3_gram3 : Tree 12 := .split 9 0x42765210b274504154935491327193409140 2 4 (-99973582751398) box25292_3_gram4 box25292_3_gram5
private theorem box25292_3_gram3_checked : box25292_3_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box25292_3_gram3_run box25292_3_gram3_left_eq box25292_3_gram3_right_eq box25292_3_gram4_checked box25292_3_gram5_checked

private def box25292_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram2_right.bind (run row25292Orientation.signs 32 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761826187217621a980218098403210a185617474838073a681a08187618261a051762121808510a185617450937483807385435491826187217621218093409140))).map Grid.toRows)
private def box25292_3_gram6_run0 : Option (Grid 12) := box25292_3_gram6_run0Rows.map Grid.ofRows
private theorem box25292_3_gram6_run0_eq : (box25292_3_gram2_right.bind (run row25292Orientation.signs 32 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761826187217621a980218098403210a185617474838073a681a08187618261a051762121808510a185617450937483807385435491826187217621218093409140)) = box25292_3_gram6_run0 := by decide +kernel

private def box25292_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_3_gram6_run0.bind (run row25292Orientation.signs 27 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761))).map Grid.toRows)
private def box25292_3_gram6_run32 : Option (Grid 12) := box25292_3_gram6_run32Rows.map Grid.ofRows
private theorem box25292_3_gram6_run32_eq : (box25292_3_gram6_run0.bind (run row25292Orientation.signs 27 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761)) = box25292_3_gram6_run32 := by decide +kernel

private theorem box25292_3_gram6_run : box25292_3_gram2_right.bind (run row25292Orientation.signs 59 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761826187217621a980218098403210a185617474838073a681a08187618261a051762121808510a185617450937483807385435491826187217621218093409140) = box25292_3_gram6_run32 :=
  run_from_eq row25292Orientation.signs 32 27 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761826187217621a980218098403210a185617474838073a681a08187618261a051762121808510a185617450937483807385435491826187217621218093409140 box25292_3_gram6_run0_eq (box25292_3_gram6_run32_eq)

def box25292_3_gram6 : Tree 12 := .close 59 0xa06460a2a072a462706276a1a681a281a081a671a471a271a7618261a4512180a2b7a195b27461746074748380737032a6813271a761826187217621a980218098403210a185617474838073a681a08187618261a051762121808510a185617450937483807385435491826187217621218093409140
private theorem box25292_3_gram6_checked : box25292_3_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box25292_3_gram6_run (by decide +kernel)

def box25292_3_gram2 : Tree 12 := .split 24 0x807387618261218061748261762121806174748380738261872176212180617480738261904187217621218091409130 0 9 (-18154872508473) box25292_3_gram3 box25292_3_gram6
private theorem box25292_3_gram2_checked : box25292_3_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_3_gram2_run box25292_3_gram2_left_eq box25292_3_gram2_right_eq box25292_3_gram3_checked box25292_3_gram6_checked

def box25292_3_gram0 : Tree 12 := .split 58 0x8261617460749864748380738721762121809640617460747483807382618721762121806174748380738761826176212180617474838073826187217621218061748261762121806174926482617621428021808261218096408261213032103271213032105493915390539043608132712160 0 9 (-60732568577350) box25292_3_gram1 box25292_3_gram2
private theorem box25292_3_gram0_checked : box25292_3_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_3_start = true :=
  Tree.checkToFrom_split_eq box25292_3_gram0_run box25292_3_gram0_left_eq box25292_3_gram0_right_eq box25292_3_gram1_checked box25292_3_gram2_checked

def box25292_3 : CoherenceTree 12 := .box box25292_3_gram0

theorem box25292_3_checked : box25292_3.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box25292_3_gram0)
    box25292_3_start_eq box25292_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
