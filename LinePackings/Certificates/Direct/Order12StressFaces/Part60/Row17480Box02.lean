module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box17480_2_start : Option (Grid 12) := box17480_2_startRows.map Grid.ofRows
private theorem box17480_2_start_eq : (some (angleStart row17480Pattern row17480Cuts (206743370393976, 207482242207841))) = box17480_2_start := by decide +kernel

private def box17480_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_start.bind (run row17480Orientation.signs 12 0x438151b884b584a5b285a5b4b5742130b5a7427571b43280))).map Grid.toRows)
private def box17480_2_gram0_run0 : Option (Grid 12) := box17480_2_gram0_run0Rows.map Grid.ofRows
private theorem box17480_2_gram0_run0_eq : (box17480_2_start.bind (run row17480Orientation.signs 12 0x438151b884b584a5b285a5b4b5742130b5a7427571b43280)) = box17480_2_gram0_run0 := by decide +kernel

private theorem box17480_2_gram0_run : box17480_2_start.bind (run row17480Orientation.signs 12 0x438151b884b584a5b285a5b4b5742130b5a7427571b43280) = box17480_2_gram0_run0 :=
  box17480_2_gram0_run0_eq

private def box17480_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_2_gram0_run0 0 0 2 4 (103857592981582) false).map Grid.toRows)
private def box17480_2_gram0_left : Option (Grid 12) := box17480_2_gram0_leftRows.map Grid.ofRows
private theorem box17480_2_gram0_left_eq : splitChild? row17480Orientation.signs box17480_2_gram0_run0 0 0 2 4 (103857592981582) false = box17480_2_gram0_left := by decide +kernel

private def box17480_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_2_gram0_run0 0 0 2 4 (103857592981582) true).map Grid.toRows)
private def box17480_2_gram0_right : Option (Grid 12) := box17480_2_gram0_rightRows.map Grid.ofRows
private theorem box17480_2_gram0_right_eq : splitChild? row17480Orientation.signs box17480_2_gram0_run0 0 0 2 4 (103857592981582) true = box17480_2_gram0_right := by decide +kernel

private def box17480_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram0_left.bind (run row17480Orientation.signs 2 0xb6858642))).map Grid.toRows)
private def box17480_2_gram1_run0 : Option (Grid 12) := box17480_2_gram1_run0Rows.map Grid.ofRows
private theorem box17480_2_gram1_run0_eq : (box17480_2_gram0_left.bind (run row17480Orientation.signs 2 0xb6858642)) = box17480_2_gram1_run0 := by decide +kernel

private theorem box17480_2_gram1_run : box17480_2_gram0_left.bind (run row17480Orientation.signs 2 0xb6858642) = box17480_2_gram1_run0 :=
  box17480_2_gram1_run0_eq

private def box17480_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_2_gram1_run0 0 0 2 4 (68359833445949) false).map Grid.toRows)
private def box17480_2_gram1_left : Option (Grid 12) := box17480_2_gram1_leftRows.map Grid.ofRows
private theorem box17480_2_gram1_left_eq : splitChild? row17480Orientation.signs box17480_2_gram1_run0 0 0 2 4 (68359833445949) false = box17480_2_gram1_left := by decide +kernel

private def box17480_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_2_gram1_run0 0 0 2 4 (68359833445949) true).map Grid.toRows)
private def box17480_2_gram1_right : Option (Grid 12) := box17480_2_gram1_rightRows.map Grid.ofRows
private theorem box17480_2_gram1_right_eq : splitChild? row17480Orientation.signs box17480_2_gram1_run0 0 0 2 4 (68359833445949) true = box17480_2_gram1_right := by decide +kernel

private def box17480_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram1_left.bind (run row17480Orientation.signs 11 0x84b6847664858675876587b476b4b674b67284527642))).map Grid.toRows)
private def box17480_2_gram2_run0 : Option (Grid 12) := box17480_2_gram2_run0Rows.map Grid.ofRows
private theorem box17480_2_gram2_run0_eq : (box17480_2_gram1_left.bind (run row17480Orientation.signs 11 0x84b6847664858675876587b476b4b674b67284527642)) = box17480_2_gram2_run0 := by decide +kernel

private theorem box17480_2_gram2_run : box17480_2_gram1_left.bind (run row17480Orientation.signs 11 0x84b6847664858675876587b476b4b674b67284527642) = box17480_2_gram2_run0 :=
  box17480_2_gram2_run0_eq

def box17480_2_gram2 : Tree 12 := .close 11 0x84b6847664858675876587b476b4b674b67284527642
private theorem box17480_2_gram2_checked : box17480_2_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_2_gram2_run (by decide +kernel)

private def box17480_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram1_right.bind (run row17480Orientation.signs 32 0xa052a2b750a7a0965076a07576b4b274b25450a27042604240314310a2b7a096b685a685a075b265a5b4b574a04340727562704260425042403143105076407676b4b6747064b6727642b685b5746452754240314321))).map Grid.toRows)
private def box17480_2_gram3_run0 : Option (Grid 12) := box17480_2_gram3_run0Rows.map Grid.ofRows
private theorem box17480_2_gram3_run0_eq : (box17480_2_gram1_right.bind (run row17480Orientation.signs 32 0xa052a2b750a7a0965076a07576b4b274b25450a27042604240314310a2b7a096b685a685a075b265a5b4b574a04340727562704260425042403143105076407676b4b6747064b6727642b685b5746452754240314321)) = box17480_2_gram3_run0 := by decide +kernel

private def box17480_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram3_run0.bind (run row17480Orientation.signs 11 0xa052a2b750a7a0965076a07576b4b274b25450a27042))).map Grid.toRows)
private def box17480_2_gram3_run32 : Option (Grid 12) := box17480_2_gram3_run32Rows.map Grid.ofRows
private theorem box17480_2_gram3_run32_eq : (box17480_2_gram3_run0.bind (run row17480Orientation.signs 11 0xa052a2b750a7a0965076a07576b4b274b25450a27042)) = box17480_2_gram3_run32 := by decide +kernel

private theorem box17480_2_gram3_run : box17480_2_gram1_right.bind (run row17480Orientation.signs 43 0xa052a2b750a7a0965076a07576b4b274b25450a27042604240314310a2b7a096b685a685a075b265a5b4b574a04340727562704260425042403143105076407676b4b6747064b6727642b685b5746452754240314321) = box17480_2_gram3_run32 :=
  run_from_eq row17480Orientation.signs 32 11 0xa052a2b750a7a0965076a07576b4b274b25450a27042604240314310a2b7a096b685a685a075b265a5b4b574a04340727562704260425042403143105076407676b4b6747064b6727642b685b5746452754240314321 box17480_2_gram3_run0_eq (box17480_2_gram3_run32_eq)

def box17480_2_gram3 : Tree 12 := .close 43 0xa052a2b750a7a0965076a07576b4b274b25450a27042604240314310a2b7a096b685a685a075b265a5b4b574a04340727562704260425042403143105076407676b4b6747064b6727642b685b5746452754240314321
private theorem box17480_2_gram3_checked : box17480_2_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17480_2_gram3_run (by decide +kernel)

def box17480_2_gram1 : Tree 12 := .split 2 0xb6858642 2 4 (68359833445949) box17480_2_gram2 box17480_2_gram3
private theorem box17480_2_gram1_checked : box17480_2_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_2_gram1_run box17480_2_gram1_left_eq box17480_2_gram1_right_eq box17480_2_gram2_checked box17480_2_gram3_checked

private def box17480_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram0_right.bind (run row17480Orientation.signs 32 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b3214021213043207120321053b891a4a17470649243a3b2504292b1a0414031b32143214021946021303210a182b652714240314321402121303210a274b2542154))).map Grid.toRows)
private def box17480_2_gram4_run0 : Option (Grid 12) := box17480_2_gram4_run0Rows.map Grid.ofRows
private theorem box17480_2_gram4_run0_eq : (box17480_2_gram0_right.bind (run row17480Orientation.signs 32 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b3214021213043207120321053b891a4a17470649243a3b2504292b1a0414031b32143214021946021303210a182b652714240314321402121303210a274b2542154)) = box17480_2_gram4_run0 := by decide +kernel

private def box17480_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram4_run0.bind (run row17480Orientation.signs 32 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b321))).map Grid.toRows)
private def box17480_2_gram4_run32 : Option (Grid 12) := box17480_2_gram4_run32Rows.map Grid.ofRows
private theorem box17480_2_gram4_run32_eq : (box17480_2_gram4_run0.bind (run row17480Orientation.signs 32 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b321)) = box17480_2_gram4_run32 := by decide +kernel

private def box17480_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram4_run32.bind (run row17480Orientation.signs 32 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b690213071203210))).map Grid.toRows)
private def box17480_2_gram4_run64 : Option (Grid 12) := box17480_2_gram4_run64Rows.map Grid.ofRows
private theorem box17480_2_gram4_run64_eq : (box17480_2_gram4_run32.bind (run row17480Orientation.signs 32 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b690213071203210)) = box17480_2_gram4_run64 := by decide +kernel

private def box17480_2_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram4_run64.bind (run row17480Orientation.signs 19 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a250428032))).map Grid.toRows)
private def box17480_2_gram4_run96 : Option (Grid 12) := box17480_2_gram4_run96Rows.map Grid.ofRows
private theorem box17480_2_gram4_run96_eq : (box17480_2_gram4_run64.bind (run row17480Orientation.signs 19 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a250428032)) = box17480_2_gram4_run96 := by decide +kernel

private theorem box17480_2_gram4_run : box17480_2_gram0_right.bind (run row17480Orientation.signs 115 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b3214021213043207120321053b891a4a17470649243a3b2504292b1a0414031b32143214021946021303210a182b652714240314321402121303210a274b2542154) = box17480_2_gram4_run96 :=
  run_from_eq row17480Orientation.signs 32 83 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b3214021213043207120321053b891a4a17470649243a3b2504292b1a0414031b32143214021946021303210a182b652714240314321402121303210a274b2542154 box17480_2_gram4_run0_eq (run_from_eq row17480Orientation.signs 32 51 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b321 box17480_2_gram4_run32_eq (run_from_eq row17480Orientation.signs 32 19 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b690213071203210 box17480_2_gram4_run64_eq (box17480_2_gram4_run96_eq)))

private def box17480_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_2_gram4_run96 0 0 2 4 (130266979372657) false).map Grid.toRows)
private def box17480_2_gram4_left : Option (Grid 12) := box17480_2_gram4_leftRows.map Grid.ofRows
private theorem box17480_2_gram4_left_eq : splitChild? row17480Orientation.signs box17480_2_gram4_run96 0 0 2 4 (130266979372657) false = box17480_2_gram4_left := by decide +kernel

private def box17480_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_2_gram4_run96 0 0 2 4 (130266979372657) true).map Grid.toRows)
private def box17480_2_gram4_right : Option (Grid 12) := box17480_2_gram4_rightRows.map Grid.ofRows
private theorem box17480_2_gram4_right_eq : splitChild? row17480Orientation.signs box17480_2_gram4_run96 0 0 2 4 (130266979372657) true = box17480_2_gram4_right := by decide +kernel

private def box17480_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram4_left.bind (run row17480Orientation.signs 12 0x104343524031432140212130321053b8b3a4216464524321))).map Grid.toRows)
private def box17480_2_gram5_run0 : Option (Grid 12) := box17480_2_gram5_run0Rows.map Grid.ofRows
private theorem box17480_2_gram5_run0_eq : (box17480_2_gram4_left.bind (run row17480Orientation.signs 12 0x104343524031432140212130321053b8b3a4216464524321)) = box17480_2_gram5_run0 := by decide +kernel

private theorem box17480_2_gram5_run : box17480_2_gram4_left.bind (run row17480Orientation.signs 12 0x104343524031432140212130321053b8b3a4216464524321) = box17480_2_gram5_run0 :=
  box17480_2_gram5_run0_eq

def box17480_2_gram5 : Tree 12 := .close 12 0x104343524031432140212130321053b8b3a4216464524321
private theorem box17480_2_gram5_checked : box17480_2_gram5.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box17480_2_gram5_run (by decide +kernel)

private def box17480_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_2_gram4_right.bind (run row17480Orientation.signs 5 0x21542143435232414320))).map Grid.toRows)
private def box17480_2_gram6_run0 : Option (Grid 12) := box17480_2_gram6_run0Rows.map Grid.ofRows
private theorem box17480_2_gram6_run0_eq : (box17480_2_gram4_right.bind (run row17480Orientation.signs 5 0x21542143435232414320)) = box17480_2_gram6_run0 := by decide +kernel

private theorem box17480_2_gram6_run : box17480_2_gram4_right.bind (run row17480Orientation.signs 5 0x21542143435232414320) = box17480_2_gram6_run0 :=
  box17480_2_gram6_run0_eq

def box17480_2_gram6 : Tree 12 := .close 5 0x21542143435232414320
private theorem box17480_2_gram6_checked : box17480_2_gram6.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box17480_2_gram6_run (by decide +kernel)

def box17480_2_gram4 : Tree 12 := .split 115 0x61b991b6a395b68586a0a690956061b953b850a8b685a0756152504270a5425380a2504280324031b3214321a296a096a685425386b192314321b690321061b9b685b1a491a4a274a1745174b05442536152504286b1a031403143214021b69021307120321061b953b87095b685b1a491a4a1745174b0546152504297a58653425363524031b321402195609460213043207120321053b8517470646193956263524031b3214021213043207120321053b891a4a17470649243a3b2504292b1a0414031b32143214021946021303210a182b652714240314321402121303210a274b2542154 2 4 (130266979372657) box17480_2_gram5 box17480_2_gram6
private theorem box17480_2_gram4_checked : box17480_2_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17480_2_gram4_run box17480_2_gram4_left_eq box17480_2_gram4_right_eq box17480_2_gram5_checked box17480_2_gram6_checked

def box17480_2_gram0 : Tree 12 := .split 12 0x438151b884b584a5b285a5b4b5742130b5a7427571b43280 2 4 (103857592981582) box17480_2_gram1 box17480_2_gram4
private theorem box17480_2_gram0_checked : box17480_2_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_2_start = true :=
  Tree.checkToFrom_split_eq box17480_2_gram0_run box17480_2_gram0_left_eq box17480_2_gram0_right_eq box17480_2_gram1_checked box17480_2_gram4_checked

def box17480_2 : CoherenceTree 12 := .box box17480_2_gram0

theorem box17480_2_checked : box17480_2.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box17480_2_gram0)
    box17480_2_start_eq box17480_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
