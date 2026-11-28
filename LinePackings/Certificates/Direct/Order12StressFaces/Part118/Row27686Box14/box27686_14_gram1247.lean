module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1223_right.bind (run row27686Orientation.signs 3 0x435161a554a1))).map Grid.toRows)
private def box27686_14_gram1247_run0 : Option (Grid 12) := box27686_14_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1247_run0_eq : (box27686_14_gram1223_right.bind (run row27686Orientation.signs 3 0x435161a554a1)) = box27686_14_gram1247_run0 := by decide +kernel

private theorem box27686_14_gram1247_run : box27686_14_gram1223_right.bind (run row27686Orientation.signs 3 0x435161a554a1) = box27686_14_gram1247_run0 :=
  box27686_14_gram1247_run0_eq

private def box27686_14_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1247_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram1247_left : Option (Grid 12) := box27686_14_gram1247_leftRows.map Grid.ofRows
private theorem box27686_14_gram1247_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1247_run0 0 0 3 7 (98866445962621) false = box27686_14_gram1247_left := by decide +kernel

private def box27686_14_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1247_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram1247_right : Option (Grid 12) := box27686_14_gram1247_rightRows.map Grid.ofRows
private theorem box27686_14_gram1247_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1247_run0 0 0 3 7 (98866445962621) true = box27686_14_gram1247_right := by decide +kernel

private def box27686_14_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1247_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_14_gram1248_run0 : Option (Grid 12) := box27686_14_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1248_run0_eq : (box27686_14_gram1247_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_14_gram1248_run0 := by decide +kernel

private theorem box27686_14_gram1248_run : box27686_14_gram1247_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_14_gram1248_run0 :=
  box27686_14_gram1248_run0_eq

private def box27686_14_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1248_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1248_left : Option (Grid 12) := box27686_14_gram1248_leftRows.map Grid.ofRows
private theorem box27686_14_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1248_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1248_left := by decide +kernel

private def box27686_14_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1248_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1248_right : Option (Grid 12) := box27686_14_gram1248_rightRows.map Grid.ofRows
private theorem box27686_14_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1248_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1248_right := by decide +kernel

private def box27686_14_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1248_left.bind (run row27686Orientation.signs 17 0xa273a37232702130a2737051954197314031327032a78073507375a1a37143717031))).map Grid.toRows)
private def box27686_14_gram1249_run0 : Option (Grid 12) := box27686_14_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1249_run0_eq : (box27686_14_gram1248_left.bind (run row27686Orientation.signs 17 0xa273a37232702130a2737051954197314031327032a78073507375a1a37143717031)) = box27686_14_gram1249_run0 := by decide +kernel

private theorem box27686_14_gram1249_run : box27686_14_gram1248_left.bind (run row27686Orientation.signs 17 0xa273a37232702130a2737051954197314031327032a78073507375a1a37143717031) = box27686_14_gram1249_run0 :=
  box27686_14_gram1249_run0_eq

private def box27686_14_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1249_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1249_left : Option (Grid 12) := box27686_14_gram1249_leftRows.map Grid.ofRows
private theorem box27686_14_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1249_run0 0 0 1 10 (148617386513093) false = box27686_14_gram1249_left := by decide +kernel

private def box27686_14_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1249_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1249_right : Option (Grid 12) := box27686_14_gram1249_rightRows.map Grid.ofRows
private theorem box27686_14_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1249_run0 0 0 1 10 (148617386513093) true = box27686_14_gram1249_right := by decide +kernel

private def box27686_14_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1249_left.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a38193a351762182a0327098409740213061a5849380739543914376a254715371705154314031a62184a0984084a743a761a587a375a1a471a371a271a051a621))).map Grid.toRows)
private def box27686_14_gram1250_run0 : Option (Grid 12) := box27686_14_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1250_run0_eq : (box27686_14_gram1249_left.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a38193a351762182a0327098409740213061a5849380739543914376a254715371705154314031a62184a0984084a743a761a587a375a1a471a371a271a051a621)) = box27686_14_gram1250_run0 := by decide +kernel

private def box27686_14_gram1250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1250_run0.bind (run row27686Orientation.signs 21 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a3))).map Grid.toRows)
private def box27686_14_gram1250_run32 : Option (Grid 12) := box27686_14_gram1250_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1250_run32_eq : (box27686_14_gram1250_run0.bind (run row27686Orientation.signs 21 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a3)) = box27686_14_gram1250_run32 := by decide +kernel

private theorem box27686_14_gram1250_run : box27686_14_gram1249_left.bind (run row27686Orientation.signs 53 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a38193a351762182a0327098409740213061a5849380739543914376a254715371705154314031a62184a0984084a743a761a587a375a1a471a371a271a051a621) = box27686_14_gram1250_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a38193a351762182a0327098409740213061a5849380739543914376a254715371705154314031a62184a0984084a743a761a587a375a1a471a371a271a051a621 box27686_14_gram1250_run0_eq (box27686_14_gram1250_run32_eq)

def box27686_14_gram1250 : Tree 12 := .close 53 0x409884a798b686a5967587a385738073a382a671a271876182617621213086b932a795769675617587a38193a351762182a0327098409740213061a5849380739543914376a254715371705154314031a62184a0984084a743a761a587a375a1a471a371a271a051a621
private theorem box27686_14_gram1250_checked : box27686_14_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1249_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1250_run (by decide +kernel)

private def box27686_14_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1249_right.bind (run row27686Orientation.signs 11 0x724121303210217442714231213042a732a7a471a371))).map Grid.toRows)
private def box27686_14_gram1251_run0 : Option (Grid 12) := box27686_14_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1251_run0_eq : (box27686_14_gram1249_right.bind (run row27686Orientation.signs 11 0x724121303210217442714231213042a732a7a471a371)) = box27686_14_gram1251_run0 := by decide +kernel

private theorem box27686_14_gram1251_run : box27686_14_gram1249_right.bind (run row27686Orientation.signs 11 0x724121303210217442714231213042a732a7a471a371) = box27686_14_gram1251_run0 :=
  box27686_14_gram1251_run0_eq

def box27686_14_gram1251 : Tree 12 := .close 11 0x724121303210217442714231213042a732a7a471a371
private theorem box27686_14_gram1251_checked : box27686_14_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1249_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1251_run (by decide +kernel)

def box27686_14_gram1249 : Tree 12 := .split 17 0xa273a37232702130a2737051954197314031327032a78073507375a1a37143717031 1 10 (148617386513093) box27686_14_gram1250 box27686_14_gram1251
private theorem box27686_14_gram1249_checked : box27686_14_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1248_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1249_run box27686_14_gram1249_left_eq box27686_14_gram1249_right_eq box27686_14_gram1250_checked box27686_14_gram1251_checked

private def box27686_14_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1248_right.bind (run row27686Orientation.signs 32 0x218661a582a38193a273a6539143a672a372a27186217621a321632198a082a0a9402130321021a761a580a3a273a073a372a62121306320321021a7a273a372a27140313270213032a7a273a072a471a37143717031))).map Grid.toRows)
private def box27686_14_gram1252_run0 : Option (Grid 12) := box27686_14_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1252_run0_eq : (box27686_14_gram1248_right.bind (run row27686Orientation.signs 32 0x218661a582a38193a273a6539143a672a372a27186217621a321632198a082a0a9402130321021a761a580a3a273a073a372a62121306320321021a7a273a372a27140313270213032a7a273a072a471a37143717031)) = box27686_14_gram1252_run0 := by decide +kernel

private def box27686_14_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1252_run0.bind (run row27686Orientation.signs 11 0x218661a582a38193a273a6539143a672a372a2718621))).map Grid.toRows)
private def box27686_14_gram1252_run32 : Option (Grid 12) := box27686_14_gram1252_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1252_run32_eq : (box27686_14_gram1252_run0.bind (run row27686Orientation.signs 11 0x218661a582a38193a273a6539143a672a372a2718621)) = box27686_14_gram1252_run32 := by decide +kernel

private theorem box27686_14_gram1252_run : box27686_14_gram1248_right.bind (run row27686Orientation.signs 43 0x218661a582a38193a273a6539143a672a372a27186217621a321632198a082a0a9402130321021a761a580a3a273a073a372a62121306320321021a7a273a372a27140313270213032a7a273a072a471a37143717031) = box27686_14_gram1252_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x218661a582a38193a273a6539143a672a372a27186217621a321632198a082a0a9402130321021a761a580a3a273a073a372a62121306320321021a7a273a372a27140313270213032a7a273a072a471a37143717031 box27686_14_gram1252_run0_eq (box27686_14_gram1252_run32_eq)

def box27686_14_gram1252 : Tree 12 := .close 43 0x218661a582a38193a273a6539143a672a372a27186217621a321632198a082a0a9402130321021a761a580a3a273a073a372a62121306320321021a7a273a372a27140313270213032a7a273a072a471a37143717031
private theorem box27686_14_gram1252_checked : box27686_14_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1248_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1252_run (by decide +kernel)

def box27686_14_gram1248 : Tree 12 := .split 2 0x32707031 1 7 (-55911361029230) box27686_14_gram1249 box27686_14_gram1252
private theorem box27686_14_gram1248_checked : box27686_14_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1247_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1248_run box27686_14_gram1248_left_eq box27686_14_gram1248_right_eq box27686_14_gram1249_checked box27686_14_gram1252_checked

private def box27686_14_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1247_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371))).map Grid.toRows)
private def box27686_14_gram1253_run0 : Option (Grid 12) := box27686_14_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1253_run0_eq : (box27686_14_gram1247_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371)) = box27686_14_gram1253_run0 := by decide +kernel

private theorem box27686_14_gram1253_run : box27686_14_gram1247_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371) = box27686_14_gram1253_run0 :=
  box27686_14_gram1253_run0_eq

private def box27686_14_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1253_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1253_left : Option (Grid 12) := box27686_14_gram1253_leftRows.map Grid.ofRows
private theorem box27686_14_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1253_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1253_left := by decide +kernel

private def box27686_14_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1253_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1253_right : Option (Grid 12) := box27686_14_gram1253_rightRows.map Grid.ofRows
private theorem box27686_14_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1253_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1253_right := by decide +kernel

private def box27686_14_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1253_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_14_gram1254_run0 : Option (Grid 12) := box27686_14_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1254_run0_eq : (box27686_14_gram1253_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_14_gram1254_run0 := by decide +kernel

private theorem box27686_14_gram1254_run : box27686_14_gram1253_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_14_gram1254_run0 :=
  box27686_14_gram1254_run0_eq

def box27686_14_gram1254 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_14_gram1254_checked : box27686_14_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1253_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1254_run (by decide +kernel)

private def box27686_14_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1253_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_14_gram1255_run0 : Option (Grid 12) := box27686_14_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1255_run0_eq : (box27686_14_gram1253_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271)) = box27686_14_gram1255_run0 := by decide +kernel

private theorem box27686_14_gram1255_run : box27686_14_gram1253_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271) = box27686_14_gram1255_run0 :=
  box27686_14_gram1255_run0_eq

def box27686_14_gram1255 : Tree 12 := .close 11 0x321021a7a273a37232712130321032a721a7a371a271
private theorem box27686_14_gram1255_checked : box27686_14_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1253_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1255_run (by decide +kernel)

def box27686_14_gram1253 : Tree 12 := .split 6 0x21303210213032a7a273a371 1 7 (-55911361029230) box27686_14_gram1254 box27686_14_gram1255
private theorem box27686_14_gram1253_checked : box27686_14_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1247_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1253_run box27686_14_gram1253_left_eq box27686_14_gram1253_right_eq box27686_14_gram1254_checked box27686_14_gram1255_checked

def box27686_14_gram1247 : Tree 12 := .split 3 0x435161a554a1 3 7 (98866445962621) box27686_14_gram1248 box27686_14_gram1253
theorem box27686_14_gram1247_checked : box27686_14_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1223_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1247_run box27686_14_gram1247_left_eq box27686_14_gram1247_right_eq box27686_14_gram1248_checked box27686_14_gram1253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
