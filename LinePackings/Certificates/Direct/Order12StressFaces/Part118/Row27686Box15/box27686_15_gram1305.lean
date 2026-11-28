module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1281_right.bind (run row27686Orientation.signs 3 0x435161a554a1))).map Grid.toRows)
private def box27686_15_gram1305_run0 : Option (Grid 12) := box27686_15_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1305_run0_eq : (box27686_15_gram1281_right.bind (run row27686Orientation.signs 3 0x435161a554a1)) = box27686_15_gram1305_run0 := by decide +kernel

private theorem box27686_15_gram1305_run : box27686_15_gram1281_right.bind (run row27686Orientation.signs 3 0x435161a554a1) = box27686_15_gram1305_run0 :=
  box27686_15_gram1305_run0_eq

private def box27686_15_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1305_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram1305_left : Option (Grid 12) := box27686_15_gram1305_leftRows.map Grid.ofRows
private theorem box27686_15_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1305_run0 0 0 3 7 (99178382928233) false = box27686_15_gram1305_left := by decide +kernel

private def box27686_15_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1305_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram1305_right : Option (Grid 12) := box27686_15_gram1305_rightRows.map Grid.ofRows
private theorem box27686_15_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1305_run0 0 0 3 7 (99178382928233) true = box27686_15_gram1305_right := by decide +kernel

private def box27686_15_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1305_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_15_gram1306_run0 : Option (Grid 12) := box27686_15_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1306_run0_eq : (box27686_15_gram1305_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_15_gram1306_run0 := by decide +kernel

private theorem box27686_15_gram1306_run : box27686_15_gram1305_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_15_gram1306_run0 :=
  box27686_15_gram1306_run0_eq

private def box27686_15_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1306_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1306_left : Option (Grid 12) := box27686_15_gram1306_leftRows.map Grid.ofRows
private theorem box27686_15_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1306_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1306_left := by decide +kernel

private def box27686_15_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1306_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1306_right : Option (Grid 12) := box27686_15_gram1306_rightRows.map Grid.ofRows
private theorem box27686_15_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1306_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1306_right := by decide +kernel

private def box27686_15_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1306_left.bind (run row27686Orientation.signs 15 0xa2712130327070519541973132a7a273a0738073507375a1a37143717031))).map Grid.toRows)
private def box27686_15_gram1307_run0 : Option (Grid 12) := box27686_15_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1307_run0_eq : (box27686_15_gram1306_left.bind (run row27686Orientation.signs 15 0xa2712130327070519541973132a7a273a0738073507375a1a37143717031)) = box27686_15_gram1307_run0 := by decide +kernel

private theorem box27686_15_gram1307_run : box27686_15_gram1306_left.bind (run row27686Orientation.signs 15 0xa2712130327070519541973132a7a273a0738073507375a1a37143717031) = box27686_15_gram1307_run0 :=
  box27686_15_gram1307_run0_eq

private def box27686_15_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1307_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1307_left : Option (Grid 12) := box27686_15_gram1307_leftRows.map Grid.ofRows
private theorem box27686_15_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1307_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1307_left := by decide +kernel

private def box27686_15_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1307_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1307_right : Option (Grid 12) := box27686_15_gram1307_rightRows.map Grid.ofRows
private theorem box27686_15_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1307_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1307_right := by decide +kernel

private def box27686_15_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1307_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a29571a351a05150317621327098409740632061a584939543914376a25471537170514031a62198a084a0a94084a743a761a587a375a1a471a371a271a051a621))).map Grid.toRows)
private def box27686_15_gram1308_run0 : Option (Grid 12) := box27686_15_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1308_run0_eq : (box27686_15_gram1307_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a29571a351a05150317621327098409740632061a584939543914376a25471537170514031a62198a084a0a94084a743a761a587a375a1a471a371a271a051a621)) = box27686_15_gram1308_run0 := by decide +kernel

private def box27686_15_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1308_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a2))).map Grid.toRows)
private def box27686_15_gram1308_run32 : Option (Grid 12) := box27686_15_gram1308_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1308_run32_eq : (box27686_15_gram1308_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a2)) = box27686_15_gram1308_run32 := by decide +kernel

private theorem box27686_15_gram1308_run : box27686_15_gram1307_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a29571a351a05150317621327098409740632061a584939543914376a25471537170514031a62198a084a0a94084a743a761a587a375a1a471a371a271a051a621) = box27686_15_gram1308_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a29571a351a05150317621327098409740632061a584939543914376a25471537170514031a62198a084a0a94084a743a761a587a375a1a471a371a271a051a621 box27686_15_gram1308_run0_eq (box27686_15_gram1308_run32_eq)

def box27686_15_gram1308 : Tree 12 := .close 53 0x63b996b8b39898b6967563758621762198a082a0a940213086b932a79576967561758193a273807370a29571a351a05150317621327098409740632061a584939543914376a25471537170514031a62198a084a0a94084a743a761a587a375a1a471a371a271a051a621
private theorem box27686_15_gram1308_checked : box27686_15_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1307_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1308_run (by decide +kernel)

private def box27686_15_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1307_right.bind (run row27686Orientation.signs 32 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271a45143517541534154317621a32143212130321061a5217487a3a3725471a27142714231a62132a0a940213042a732a721a7a273a37275a1a471a371a271a051))).map Grid.toRows)
private def box27686_15_gram1309_run0 : Option (Grid 12) := box27686_15_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1309_run0_eq : (box27686_15_gram1307_right.bind (run row27686Orientation.signs 32 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271a45143517541534154317621a32143212130321061a5217487a3a3725471a27142714231a62132a0a940213042a732a721a7a273a37275a1a471a371a271a051)) = box27686_15_gram1309_run0 := by decide +kernel

private def box27686_15_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1309_run0.bind (run row27686Orientation.signs 15 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271))).map Grid.toRows)
private def box27686_15_gram1309_run32 : Option (Grid 12) := box27686_15_gram1309_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1309_run32_eq : (box27686_15_gram1309_run0.bind (run row27686Orientation.signs 15 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271)) = box27686_15_gram1309_run32 := by decide +kernel

private theorem box27686_15_gram1309_run : box27686_15_gram1307_right.bind (run row27686Orientation.signs 47 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271a45143517541534154317621a32143212130321061a5217487a3a3725471a27142714231a62132a0a940213042a732a721a7a273a37275a1a471a371a271a051) = box27686_15_gram1309_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271a45143517541534154317621a32143212130321061a5217487a3a3725471a27142714231a62132a0a940213042a732a721a7a273a37275a1a471a371a271a051 box27686_15_gram1309_run0_eq (box27686_15_gram1309_run32_eq)

def box27686_15_gram1309 : Tree 12 := .close 47 0x98b698a59675867597a387a385a375a38573a9439543a472a372a2714271a45143517541534154317621a32143212130321061a5217487a3a3725471a27142714231a62132a0a940213042a732a721a7a273a37275a1a471a371a271a051
private theorem box27686_15_gram1309_checked : box27686_15_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1307_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1309_run (by decide +kernel)

def box27686_15_gram1307 : Tree 12 := .split 15 0xa2712130327070519541973132a7a273a0738073507375a1a37143717031 1 10 (148913746987458) box27686_15_gram1308 box27686_15_gram1309
private theorem box27686_15_gram1307_checked : box27686_15_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1306_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1307_run box27686_15_gram1307_left_eq box27686_15_gram1307_right_eq box27686_15_gram1308_checked box27686_15_gram1309_checked

private def box27686_15_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1306_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a761a587a380a3a273a073a372a6212130321021a7a2739543a372957154715371a2719541973140313270213042a732a7a2739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1310_run0 : Option (Grid 12) := box27686_15_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1310_run0_eq : (box27686_15_gram1306_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a761a587a380a3a273a073a372a6212130321021a7a2739543a372957154715371a2719541973140313270213042a732a7a2739143a07275a1a471a37143717031)) = box27686_15_gram1310_run0 := by decide +kernel

private def box27686_15_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1310_run0.bind (run row27686Orientation.signs 26 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a7))).map Grid.toRows)
private def box27686_15_gram1310_run32 : Option (Grid 12) := box27686_15_gram1310_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1310_run32_eq : (box27686_15_gram1310_run0.bind (run row27686Orientation.signs 26 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a7)) = box27686_15_gram1310_run32 := by decide +kernel

private theorem box27686_15_gram1310_run : box27686_15_gram1306_right.bind (run row27686Orientation.signs 58 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a761a587a380a3a273a073a372a6212130321021a7a2739543a372957154715371a2719541973140313270213042a732a7a2739143a07275a1a471a37143717031) = box27686_15_gram1310_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a761a587a380a3a273a073a372a6212130321021a7a2739543a372957154715371a2719541973140313270213042a732a7a2739143a07275a1a471a37143717031 box27686_15_gram1310_run0_eq (box27686_15_gram1310_run32_eq)

def box27686_15_gram1310 : Tree 12 := .close 58 0x409884a798b686a5967597a387a385a380a3a9838573a073a672a472a3727032a271427142317621a32198a0a9402130321021a761a587a380a3a273a073a372a6212130321021a7a2739543a372957154715371a2719541973140313270213042a732a7a2739143a07275a1a471a37143717031
private theorem box27686_15_gram1310_checked : box27686_15_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1306_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1310_run (by decide +kernel)

def box27686_15_gram1306 : Tree 12 := .split 2 0x32707031 1 7 (-56386349537031) box27686_15_gram1307 box27686_15_gram1310
private theorem box27686_15_gram1306_checked : box27686_15_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1305_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1306_run box27686_15_gram1306_left_eq box27686_15_gram1306_right_eq box27686_15_gram1307_checked box27686_15_gram1310_checked

private def box27686_15_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1305_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371))).map Grid.toRows)
private def box27686_15_gram1311_run0 : Option (Grid 12) := box27686_15_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1311_run0_eq : (box27686_15_gram1305_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371)) = box27686_15_gram1311_run0 := by decide +kernel

private theorem box27686_15_gram1311_run : box27686_15_gram1305_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a371) = box27686_15_gram1311_run0 :=
  box27686_15_gram1311_run0_eq

private def box27686_15_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1311_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1311_left : Option (Grid 12) := box27686_15_gram1311_leftRows.map Grid.ofRows
private theorem box27686_15_gram1311_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1311_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1311_left := by decide +kernel

private def box27686_15_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1311_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1311_right : Option (Grid 12) := box27686_15_gram1311_rightRows.map Grid.ofRows
private theorem box27686_15_gram1311_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1311_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1311_right := by decide +kernel

private def box27686_15_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1311_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_15_gram1312_run0 : Option (Grid 12) := box27686_15_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1312_run0_eq : (box27686_15_gram1311_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_15_gram1312_run0 := by decide +kernel

private theorem box27686_15_gram1312_run : box27686_15_gram1311_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_15_gram1312_run0 :=
  box27686_15_gram1312_run0_eq

def box27686_15_gram1312 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_15_gram1312_checked : box27686_15_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1311_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1312_run (by decide +kernel)

private def box27686_15_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1311_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_15_gram1313_run0 : Option (Grid 12) := box27686_15_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1313_run0_eq : (box27686_15_gram1311_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271)) = box27686_15_gram1313_run0 := by decide +kernel

private theorem box27686_15_gram1313_run : box27686_15_gram1311_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271) = box27686_15_gram1313_run0 :=
  box27686_15_gram1313_run0_eq

def box27686_15_gram1313 : Tree 12 := .close 12 0x321021a7a273a372a27132712130321032a721a7a371a271
private theorem box27686_15_gram1313_checked : box27686_15_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1311_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1313_run (by decide +kernel)

def box27686_15_gram1311 : Tree 12 := .split 6 0x21303210213032a7a273a371 1 7 (-56386349537031) box27686_15_gram1312 box27686_15_gram1313
private theorem box27686_15_gram1311_checked : box27686_15_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1305_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1311_run box27686_15_gram1311_left_eq box27686_15_gram1311_right_eq box27686_15_gram1312_checked box27686_15_gram1313_checked

def box27686_15_gram1305 : Tree 12 := .split 3 0x435161a554a1 3 7 (99178382928233) box27686_15_gram1306 box27686_15_gram1311
theorem box27686_15_gram1305_checked : box27686_15_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1281_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1305_run box27686_15_gram1305_left_eq box27686_15_gram1305_right_eq box27686_15_gram1306_checked box27686_15_gram1311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
