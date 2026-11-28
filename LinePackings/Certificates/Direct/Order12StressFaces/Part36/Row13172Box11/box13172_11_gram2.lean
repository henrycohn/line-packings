module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds

/-! # Gram checks for row 13172 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7))).map Grid.toRows)
private def box13172_11_gram2_run0 : Option (Grid 12) := box13172_11_gram2_run0Rows.map Grid.ofRows
private theorem box13172_11_gram2_run0_eq : (box13172_11_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7)) = box13172_11_gram2_run0 := by decide +kernel

private theorem box13172_11_gram2_run : box13172_11_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7) = box13172_11_gram2_run0 :=
  box13172_11_gram2_run0_eq

private def box13172_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram2_run0 0 0 3 4 (67796111112115) false).map Grid.toRows)
private def box13172_11_gram2_left : Option (Grid 12) := box13172_11_gram2_leftRows.map Grid.ofRows
private theorem box13172_11_gram2_left_eq : splitChild? row13172Orientation.signs box13172_11_gram2_run0 0 0 3 4 (67796111112115) false = box13172_11_gram2_left := by decide +kernel

private def box13172_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram2_run0 0 0 3 4 (67796111112115) true).map Grid.toRows)
private def box13172_11_gram2_right : Option (Grid 12) := box13172_11_gram2_rightRows.map Grid.ofRows
private theorem box13172_11_gram2_right_eq : splitChild? row13172Orientation.signs box13172_11_gram2_run0 0 0 3 4 (67796111112115) true = box13172_11_gram2_right := by decide +kernel

private def box13172_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram2_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_11_gram3_run0 : Option (Grid 12) := box13172_11_gram3_run0Rows.map Grid.ofRows
private theorem box13172_11_gram3_run0_eq : (box13172_11_gram2_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_11_gram3_run0 := by decide +kernel

private theorem box13172_11_gram3_run : box13172_11_gram2_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_11_gram3_run0 :=
  box13172_11_gram3_run0_eq

private def box13172_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram3_run0 0 0 3 10 (-166058424316173) false).map Grid.toRows)
private def box13172_11_gram3_left : Option (Grid 12) := box13172_11_gram3_leftRows.map Grid.ofRows
private theorem box13172_11_gram3_left_eq : splitChild? row13172Orientation.signs box13172_11_gram3_run0 0 0 3 10 (-166058424316173) false = box13172_11_gram3_left := by decide +kernel

private def box13172_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram3_run0 0 0 3 10 (-166058424316173) true).map Grid.toRows)
private def box13172_11_gram3_right : Option (Grid 12) := box13172_11_gram3_rightRows.map Grid.ofRows
private theorem box13172_11_gram3_right_eq : splitChild? row13172Orientation.signs box13172_11_gram3_run0 0 0 3 10 (-166058424316173) true = box13172_11_gram3_right := by decide +kernel

private def box13172_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram3_left.bind (run row13172Orientation.signs 32 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4537454b3b78343a1a13074ba53b8b385537454b3b783875343a1a031a130b385b3a453745483847343a1a03187a053b853a7b3a470a3a873a173a073a831a031))).map Grid.toRows)
private def box13172_11_gram4_run0 : Option (Grid 12) := box13172_11_gram4_run0Rows.map Grid.ofRows
private theorem box13172_11_gram4_run0_eq : (box13172_11_gram3_left.bind (run row13172Orientation.signs 32 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4537454b3b78343a1a13074ba53b8b385537454b3b783875343a1a031a130b385b3a453745483847343a1a03187a053b853a7b3a470a3a873a173a073a831a031)) = box13172_11_gram4_run0 := by decide +kernel

private def box13172_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram4_run0.bind (run row13172Orientation.signs 27 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4))).map Grid.toRows)
private def box13172_11_gram4_run32 : Option (Grid 12) := box13172_11_gram4_run32Rows.map Grid.ofRows
private theorem box13172_11_gram4_run32_eq : (box13172_11_gram4_run0.bind (run row13172Orientation.signs 27 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4)) = box13172_11_gram4_run32 := by decide +kernel

private theorem box13172_11_gram4_run : box13172_11_gram3_left.bind (run row13172Orientation.signs 59 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4537454b3b78343a1a13074ba53b8b385537454b3b783875343a1a031a130b385b3a453745483847343a1a03187a053b853a7b3a470a3a873a173a073a831a031) = box13172_11_gram4_run32 :=
  run_from_eq row13172Orientation.signs 32 27 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4537454b3b78343a1a13074ba53b8b385537454b3b783875343a1a031a130b385b3a453745483847343a1a03187a053b853a7b3a470a3a873a173a073a831a031 box13172_11_gram4_run0_eq (box13172_11_gram4_run32_eq)

def box13172_11_gram4 : Tree 12 := .close 59 0xa37553845374a5b3a5835483a8738473845343ba53a853a7b385a3b4b3a45374a8b3a5b354b3a583a87374ba43ba53b8b385a3b4b3a4537454b3b78343a1a13074ba53b8b385537454b3b783875343a1a031a130b385b3a453745483847343a1a03187a053b853a7b3a470a3a873a173a073a831a031
private theorem box13172_11_gram4_checked : box13172_11_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram4_run (by decide +kernel)

private def box13172_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram3_right.bind (run row13172Orientation.signs 14 0x53745483537454838473875353a7a574548384738730704370a3a073))).map Grid.toRows)
private def box13172_11_gram5_run0 : Option (Grid 12) := box13172_11_gram5_run0Rows.map Grid.ofRows
private theorem box13172_11_gram5_run0_eq : (box13172_11_gram3_right.bind (run row13172Orientation.signs 14 0x53745483537454838473875353a7a574548384738730704370a3a073)) = box13172_11_gram5_run0 := by decide +kernel

private theorem box13172_11_gram5_run : box13172_11_gram3_right.bind (run row13172Orientation.signs 14 0x53745483537454838473875353a7a574548384738730704370a3a073) = box13172_11_gram5_run0 :=
  box13172_11_gram5_run0_eq

private def box13172_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram5_run0 0 0 3 4 (46646040758606) false).map Grid.toRows)
private def box13172_11_gram5_left : Option (Grid 12) := box13172_11_gram5_leftRows.map Grid.ofRows
private theorem box13172_11_gram5_left_eq : splitChild? row13172Orientation.signs box13172_11_gram5_run0 0 0 3 4 (46646040758606) false = box13172_11_gram5_left := by decide +kernel

private def box13172_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram5_run0 0 0 3 4 (46646040758606) true).map Grid.toRows)
private def box13172_11_gram5_right : Option (Grid 12) := box13172_11_gram5_rightRows.map Grid.ofRows
private theorem box13172_11_gram5_right_eq : splitChild? row13172Orientation.signs box13172_11_gram5_run0 0 0 3 4 (46646040758606) true = box13172_11_gram5_right := by decide +kernel

private def box13172_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram5_left.bind (run row13172Orientation.signs 6 0x875353845374548384738453))).map Grid.toRows)
private def box13172_11_gram6_run0 : Option (Grid 12) := box13172_11_gram6_run0Rows.map Grid.ofRows
private theorem box13172_11_gram6_run0_eq : (box13172_11_gram5_left.bind (run row13172Orientation.signs 6 0x875353845374548384738453)) = box13172_11_gram6_run0 := by decide +kernel

private theorem box13172_11_gram6_run : box13172_11_gram5_left.bind (run row13172Orientation.signs 6 0x875353845374548384738453) = box13172_11_gram6_run0 :=
  box13172_11_gram6_run0_eq

def box13172_11_gram6 : Tree 12 := .close 6 0x875353845374548384738453
private theorem box13172_11_gram6_checked : box13172_11_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram6_run (by decide +kernel)

private def box13172_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram5_right.bind (run row13172Orientation.signs 32 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8538742b5938453745483a87387538453b296537454839243324053a842b5b29692869384a574537482545483a873875384534270327053745483847370434031))).map Grid.toRows)
private def box13172_11_gram7_run0 : Option (Grid 12) := box13172_11_gram7_run0Rows.map Grid.ofRows
private theorem box13172_11_gram7_run0_eq : (box13172_11_gram5_right.bind (run row13172Orientation.signs 32 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8538742b5938453745483a87387538453b296537454839243324053a842b5b29692869384a574537482545483a873875384534270327053745483847370434031)) = box13172_11_gram7_run0 := by decide +kernel

private def box13172_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram7_run0.bind (run row13172Orientation.signs 32 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8))).map Grid.toRows)
private def box13172_11_gram7_run32 : Option (Grid 12) := box13172_11_gram7_run32Rows.map Grid.ofRows
private theorem box13172_11_gram7_run32_eq : (box13172_11_gram7_run0.bind (run row13172Orientation.signs 32 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8)) = box13172_11_gram7_run32 := by decide +kernel

private def box13172_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram7_run32.bind (run row13172Orientation.signs 32 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384))).map Grid.toRows)
private def box13172_11_gram7_run64 : Option (Grid 12) := box13172_11_gram7_run64Rows.map Grid.ofRows
private theorem box13172_11_gram7_run64_eq : (box13172_11_gram7_run32.bind (run row13172Orientation.signs 32 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384)) = box13172_11_gram7_run64 := by decide +kernel

private def box13172_11_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram7_run64.bind (run row13172Orientation.signs 9 0xa9b853a860a8a2969384a873875384539243))).map Grid.toRows)
private def box13172_11_gram7_run96 : Option (Grid 12) := box13172_11_gram7_run96Rows.map Grid.ofRows
private theorem box13172_11_gram7_run96_eq : (box13172_11_gram7_run64.bind (run row13172Orientation.signs 9 0xa9b853a860a8a2969384a873875384539243)) = box13172_11_gram7_run96 := by decide +kernel

private theorem box13172_11_gram7_run : box13172_11_gram5_right.bind (run row13172Orientation.signs 105 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8538742b5938453745483a87387538453b296537454839243324053a842b5b29692869384a574537482545483a873875384534270327053745483847370434031) = box13172_11_gram7_run96 :=
  run_from_eq row13172Orientation.signs 32 73 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8538742b5938453745483a87387538453b296537454839243324053a842b5b29692869384a574537482545483a873875384534270327053745483847370434031 box13172_11_gram7_run0_eq (run_from_eq row13172Orientation.signs 32 41 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8 box13172_11_gram7_run32_eq (run_from_eq row13172Orientation.signs 32 9 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384 box13172_11_gram7_run64_eq (box13172_11_gram7_run96_eq)))

private def box13172_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram7_run96 0 0 3 10 (-142553922093580) false).map Grid.toRows)
private def box13172_11_gram7_left : Option (Grid 12) := box13172_11_gram7_leftRows.map Grid.ofRows
private theorem box13172_11_gram7_left_eq : splitChild? row13172Orientation.signs box13172_11_gram7_run96 0 0 3 10 (-142553922093580) false = box13172_11_gram7_left := by decide +kernel

private def box13172_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram7_run96 0 0 3 10 (-142553922093580) true).map Grid.toRows)
private def box13172_11_gram7_right : Option (Grid 12) := box13172_11_gram7_rightRows.map Grid.ofRows
private theorem box13172_11_gram7_right_eq : splitChild? row13172Orientation.signs box13172_11_gram7_run96 0 0 3 10 (-142553922093580) true = box13172_11_gram7_right := by decide +kernel

private def box13172_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram7_left.bind (run row13172Orientation.signs 5 0x432032a742a6a2736420))).map Grid.toRows)
private def box13172_11_gram8_run0 : Option (Grid 12) := box13172_11_gram8_run0Rows.map Grid.ofRows
private theorem box13172_11_gram8_run0_eq : (box13172_11_gram7_left.bind (run row13172Orientation.signs 5 0x432032a742a6a2736420)) = box13172_11_gram8_run0 := by decide +kernel

private theorem box13172_11_gram8_run : box13172_11_gram7_left.bind (run row13172Orientation.signs 5 0x432032a742a6a2736420) = box13172_11_gram8_run0 :=
  box13172_11_gram8_run0_eq

def box13172_11_gram8 : Tree 12 := .close 5 0x432032a742a6a2736420
private theorem box13172_11_gram8_checked : box13172_11_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram8_run (by decide +kernel)

private def box13172_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram7_right.bind (run row13172Orientation.signs 32 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b853a832a792a6a296537454b37483a273a85384539243a962a5326420a9b893b8b3a853a860a8b3a732a7a296b7a55374a5835483a87387539243a962a532a071))).map Grid.toRows)
private def box13172_11_gram9_run0 : Option (Grid 12) := box13172_11_gram9_run0Rows.map Grid.ofRows
private theorem box13172_11_gram9_run0_eq : (box13172_11_gram7_right.bind (run row13172Orientation.signs 32 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b853a832a792a6a296537454b37483a273a85384539243a962a5326420a9b893b8b3a853a860a8b3a732a7a296b7a55374a5835483a87387539243a962a532a071)) = box13172_11_gram9_run0 := by decide +kernel

private def box13172_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram9_run0.bind (run row13172Orientation.signs 15 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b8))).map Grid.toRows)
private def box13172_11_gram9_run32 : Option (Grid 12) := box13172_11_gram9_run32Rows.map Grid.ofRows
private theorem box13172_11_gram9_run32_eq : (box13172_11_gram9_run0.bind (run row13172Orientation.signs 15 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b8)) = box13172_11_gram9_run32 := by decide +kernel

private theorem box13172_11_gram9_run : box13172_11_gram7_right.bind (run row13172Orientation.signs 47 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b853a832a792a6a296537454b37483a273a85384539243a962a5326420a9b893b8b3a853a860a8b3a732a7a296b7a55374a5835483a87387539243a962a532a071) = box13172_11_gram9_run32 :=
  run_from_eq row13172Orientation.signs 32 15 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b853a832a792a6a296537454b37483a273a85384539243a962a5326420a9b893b8b3a853a860a8b3a732a7a296b7a55374a5835483a87387539243a962a532a071 box13172_11_gram9_run0_eq (box13172_11_gram9_run32_eq)

def box13172_11_gram9 : Tree 12 := .close 47 0xa352a5323240423053a732a742a6a296a583a273a962a53232404230a9b853a832a792a6a296537454b37483a273a85384539243a962a5326420a9b893b8b3a853a860a8b3a732a7a296b7a55374a5835483a87387539243a962a532a071
private theorem box13172_11_gram9_checked : box13172_11_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram9_run (by decide +kernel)

def box13172_11_gram7 : Tree 12 := .split 105 0xa9b853a860a8a2969384a873875384539243a372a072a962a9b853a8a2969384a57453745483a873875384539243a372a962a9b853a8a296938453745483a873875384539243a372a962a9b853a8a2969384a873875384539243a372a962a9b85387a2969384a57453745483a87387538453a372a962a9b85387a2969243a962a2969384a873a2738753845392433240a9b8538742b5938453745483a87387538453b296537454839243324053a842b5b29692869384a574537482545483a873875384534270327053745483847370434031 3 10 (-142553922093580) box13172_11_gram8 box13172_11_gram9
private theorem box13172_11_gram7_checked : box13172_11_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram7_run box13172_11_gram7_left_eq box13172_11_gram7_right_eq box13172_11_gram8_checked box13172_11_gram9_checked

def box13172_11_gram5 : Tree 12 := .split 14 0x53745483537454838473875353a7a574548384738730704370a3a073 3 4 (46646040758606) box13172_11_gram6 box13172_11_gram7
private theorem box13172_11_gram5_checked : box13172_11_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram5_run box13172_11_gram5_left_eq box13172_11_gram5_right_eq box13172_11_gram6_checked box13172_11_gram7_checked

def box13172_11_gram3 : Tree 12 := .split 1 0x4031 3 10 (-166058424316173) box13172_11_gram4 box13172_11_gram5
private theorem box13172_11_gram3_checked : box13172_11_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram3_run box13172_11_gram3_left_eq box13172_11_gram3_right_eq box13172_11_gram4_checked box13172_11_gram5_checked

private theorem box13172_11_gram10_run : box13172_11_gram2_right.bind (run row13172Orientation.signs 0 0x0) = box13172_11_gram2_right :=
  run_from_zero row13172Orientation.signs 0 box13172_11_gram2_right

private def box13172_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram2_right 0 0 3 10 (-157223806175153) false).map Grid.toRows)
private def box13172_11_gram10_left : Option (Grid 12) := box13172_11_gram10_leftRows.map Grid.ofRows
private theorem box13172_11_gram10_left_eq : splitChild? row13172Orientation.signs box13172_11_gram2_right 0 0 3 10 (-157223806175153) false = box13172_11_gram10_left := by decide +kernel

private def box13172_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram2_right 0 0 3 10 (-157223806175153) true).map Grid.toRows)
private def box13172_11_gram10_right : Option (Grid 12) := box13172_11_gram10_rightRows.map Grid.ofRows
private theorem box13172_11_gram10_right_eq : splitChild? row13172Orientation.signs box13172_11_gram2_right 0 0 3 10 (-157223806175153) true = box13172_11_gram10_right := by decide +kernel

private def box13172_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram10_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_11_gram11_run0 : Option (Grid 12) := box13172_11_gram11_run0Rows.map Grid.ofRows
private theorem box13172_11_gram11_run0_eq : (box13172_11_gram10_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_11_gram11_run0 := by decide +kernel

private theorem box13172_11_gram11_run : box13172_11_gram10_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_11_gram11_run0 :=
  box13172_11_gram11_run0_eq

def box13172_11_gram11 : Tree 12 := .close 1 0xa043
private theorem box13172_11_gram11_checked : box13172_11_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram11_run (by decide +kernel)

private theorem box13172_11_gram12_run : box13172_11_gram10_right.bind (run row13172Orientation.signs 0 0x0) = box13172_11_gram10_right :=
  run_from_zero row13172Orientation.signs 0 box13172_11_gram10_right

private def box13172_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram10_right 0 0 3 4 (88946181465623) false).map Grid.toRows)
private def box13172_11_gram12_left : Option (Grid 12) := box13172_11_gram12_leftRows.map Grid.ofRows
private theorem box13172_11_gram12_left_eq : splitChild? row13172Orientation.signs box13172_11_gram10_right 0 0 3 4 (88946181465623) false = box13172_11_gram12_left := by decide +kernel

private def box13172_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram10_right 0 0 3 4 (88946181465623) true).map Grid.toRows)
private def box13172_11_gram12_right : Option (Grid 12) := box13172_11_gram12_rightRows.map Grid.ofRows
private theorem box13172_11_gram12_right_eq : splitChild? row13172Orientation.signs box13172_11_gram10_right 0 0 3 4 (88946181465623) true = box13172_11_gram12_right := by decide +kernel

private def box13172_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram12_left.bind (run row13172Orientation.signs 32 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b29654839243324093b8b3a853a842b5a8b3a87384738753b3a753a793b6b2969286a574825454838473847042703270b740874063b860b8b3a4b0a4a04370434031))).map Grid.toRows)
private def box13172_11_gram13_run0 : Option (Grid 12) := box13172_11_gram13_run0Rows.map Grid.ofRows
private theorem box13172_11_gram13_run0_eq : (box13172_11_gram12_left.bind (run row13172Orientation.signs 32 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b29654839243324093b8b3a853a842b5a8b3a87384738753b3a753a793b6b2969286a574825454838473847042703270b740874063b860b8b3a4b0a4a04370434031)) = box13172_11_gram13_run0 := by decide +kernel

private def box13172_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram13_run0.bind (run row13172Orientation.signs 26 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b296))).map Grid.toRows)
private def box13172_11_gram13_run32 : Option (Grid 12) := box13172_11_gram13_run32Rows.map Grid.ofRows
private theorem box13172_11_gram13_run32_eq : (box13172_11_gram13_run0.bind (run row13172Orientation.signs 26 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b296)) = box13172_11_gram13_run32 := by decide +kernel

private theorem box13172_11_gram13_run : box13172_11_gram12_left.bind (run row13172Orientation.signs 58 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b29654839243324093b8b3a853a842b5a8b3a87384738753b3a753a793b6b2969286a574825454838473847042703270b740874063b860b8b3a4b0a4a04370434031) = box13172_11_gram13_run32 :=
  run_from_eq row13172Orientation.signs 32 26 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b29654839243324093b8b3a853a842b5a8b3a87384738753b3a753a793b6b2969286a574825454838473847042703270b740874063b860b8b3a4b0a4a04370434031 box13172_11_gram13_run0_eq (box13172_11_gram13_run32_eq)

def box13172_11_gram13 : Tree 12 := .close 58 0x432032a742a6a296a2739243a962324092a642a6a296a27332406420a9b842b5a8b3b3a7b296b78387539243324042b55374b29654839243324093b8b3a853a842b5a8b3a87384738753b3a753a793b6b2969286a574825454838473847042703270b740874063b860b8b3a4b0a4a04370434031
private theorem box13172_11_gram13_checked : box13172_11_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box13172_11_gram13_run (by decide +kernel)

private def box13172_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_gram12_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_11_gram14_run0 : Option (Grid 12) := box13172_11_gram14_run0Rows.map Grid.ofRows
private theorem box13172_11_gram14_run0_eq : (box13172_11_gram12_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_11_gram14_run0 := by decide +kernel

private theorem box13172_11_gram14_run : box13172_11_gram12_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_11_gram14_run0 :=
  box13172_11_gram14_run0_eq

def box13172_11_gram14 : Tree 12 := .close 1 0xa043
private theorem box13172_11_gram14_checked : box13172_11_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box13172_11_gram14_run (by decide +kernel)

def box13172_11_gram12 : Tree 12 := .split 0 0x0 3 4 (88946181465623) box13172_11_gram13 box13172_11_gram14
private theorem box13172_11_gram12_checked : box13172_11_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram12_run box13172_11_gram12_left_eq box13172_11_gram12_right_eq box13172_11_gram13_checked box13172_11_gram14_checked

def box13172_11_gram10 : Tree 12 := .split 0 0x0 3 10 (-157223806175153) box13172_11_gram11 box13172_11_gram12
private theorem box13172_11_gram10_checked : box13172_11_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram10_run box13172_11_gram10_left_eq box13172_11_gram10_right_eq box13172_11_gram11_checked box13172_11_gram12_checked

def box13172_11_gram2 : Tree 12 := .split 2 0x875353a7 3 4 (67796111112115) box13172_11_gram3 box13172_11_gram10
theorem box13172_11_gram2_checked : box13172_11_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram2_run box13172_11_gram2_left_eq box13172_11_gram2_right_eq box13172_11_gram3_checked box13172_11_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
