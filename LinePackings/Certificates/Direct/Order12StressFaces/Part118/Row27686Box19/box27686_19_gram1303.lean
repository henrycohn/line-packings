module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1302_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_19_gram1303_run0 : Option (Grid 12) := box27686_19_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1303_run0_eq : (box27686_19_gram1302_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_19_gram1303_run0 := by decide +kernel

private theorem box27686_19_gram1303_run : box27686_19_gram1302_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_19_gram1303_run0 :=
  box27686_19_gram1303_run0_eq

private def box27686_19_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1303_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram1303_left : Option (Grid 12) := box27686_19_gram1303_leftRows.map Grid.ofRows
private theorem box27686_19_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1303_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1303_left := by decide +kernel

private def box27686_19_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1303_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram1303_right : Option (Grid 12) := box27686_19_gram1303_rightRows.map Grid.ofRows
private theorem box27686_19_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1303_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1303_right := by decide +kernel

private def box27686_19_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1303_left.bind (run row27686Orientation.signs 32 0x61a56471a3714371a6212130321043a761a5a27321737132a371a6212130321021303210a273217321303210213032102173213032102173213032102173a073))).map Grid.toRows)
private def box27686_19_gram1304_run0 : Option (Grid 12) := box27686_19_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1304_run0_eq : (box27686_19_gram1303_left.bind (run row27686Orientation.signs 32 0x61a56471a3714371a6212130321043a761a5a27321737132a371a6212130321021303210a273217321303210213032102173213032102173213032102173a073)) = box27686_19_gram1304_run0 := by decide +kernel

private theorem box27686_19_gram1304_run : box27686_19_gram1303_left.bind (run row27686Orientation.signs 32 0x61a56471a3714371a6212130321043a761a5a27321737132a371a6212130321021303210a273217321303210213032102173213032102173213032102173a073) = box27686_19_gram1304_run0 :=
  box27686_19_gram1304_run0_eq

private def box27686_19_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1304_run0 0 0 1 10 (126988630292871) false).map Grid.toRows)
private def box27686_19_gram1304_left : Option (Grid 12) := box27686_19_gram1304_leftRows.map Grid.ofRows
private theorem box27686_19_gram1304_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1304_run0 0 0 1 10 (126988630292871) false = box27686_19_gram1304_left := by decide +kernel

private def box27686_19_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1304_run0 0 0 1 10 (126988630292871) true).map Grid.toRows)
private def box27686_19_gram1304_right : Option (Grid 12) := box27686_19_gram1304_rightRows.map Grid.ofRows
private theorem box27686_19_gram1304_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1304_run0 0 0 1 10 (126988630292871) true = box27686_19_gram1304_right := by decide +kernel

private def box27686_19_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1304_left.bind (run row27686Orientation.signs 20 0xb162914061a587a34031a621a321a2738273a321a02143a787a3a273a321a27387a175a1a471a321))).map Grid.toRows)
private def box27686_19_gram1305_run0 : Option (Grid 12) := box27686_19_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1305_run0_eq : (box27686_19_gram1304_left.bind (run row27686Orientation.signs 20 0xb162914061a587a34031a621a321a2738273a321a02143a787a3a273a321a27387a175a1a471a321)) = box27686_19_gram1305_run0 := by decide +kernel

private theorem box27686_19_gram1305_run : box27686_19_gram1304_left.bind (run row27686Orientation.signs 20 0xb162914061a587a34031a621a321a2738273a321a02143a787a3a273a321a27387a175a1a471a321) = box27686_19_gram1305_run0 :=
  box27686_19_gram1305_run0_eq

private def box27686_19_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1305_run0 0 0 1 7 (-38531525828377) false).map Grid.toRows)
private def box27686_19_gram1305_left : Option (Grid 12) := box27686_19_gram1305_leftRows.map Grid.ofRows
private theorem box27686_19_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1305_run0 0 0 1 7 (-38531525828377) false = box27686_19_gram1305_left := by decide +kernel

private def box27686_19_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1305_run0 0 0 1 7 (-38531525828377) true).map Grid.toRows)
private def box27686_19_gram1305_right : Option (Grid 12) := box27686_19_gram1305_rightRows.map Grid.ofRows
private theorem box27686_19_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1305_run0 0 0 1 7 (-38531525828377) true = box27686_19_gram1305_right := by decide +kernel

private def box27686_19_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1305_left.bind (run row27686Orientation.signs 32 0x91b881b6b17661a5b194b7838173b46287a1b781b281647182614231a62186217621984084a764a56175b79487a375a382a380a3b193a2738173914375a1a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_19_gram1306_run0 : Option (Grid 12) := box27686_19_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1306_run0_eq : (box27686_19_gram1305_left.bind (run row27686Orientation.signs 32 0x91b881b6b17661a5b194b7838173b46287a1b781b281647182614231a62186217621984084a764a56175b79487a375a382a380a3b193a2738173914375a1a4715471a3715371437197317621)) = box27686_19_gram1306_run0 := by decide +kernel

private def box27686_19_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1306_run0.bind (run row27686Orientation.signs 6 0x91b881b6b17661a5b194b783))).map Grid.toRows)
private def box27686_19_gram1306_run32 : Option (Grid 12) := box27686_19_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1306_run32_eq : (box27686_19_gram1306_run0.bind (run row27686Orientation.signs 6 0x91b881b6b17661a5b194b783)) = box27686_19_gram1306_run32 := by decide +kernel

private theorem box27686_19_gram1306_run : box27686_19_gram1305_left.bind (run row27686Orientation.signs 38 0x91b881b6b17661a5b194b7838173b46287a1b781b281647182614231a62186217621984084a764a56175b79487a375a382a380a3b193a2738173914375a1a4715471a3715371437197317621) = box27686_19_gram1306_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x91b881b6b17661a5b194b7838173b46287a1b781b281647182614231a62186217621984084a764a56175b79487a375a382a380a3b193a2738173914375a1a4715471a3715371437197317621 box27686_19_gram1306_run0_eq (box27686_19_gram1306_run32_eq)

def box27686_19_gram1306 : Tree 12 := .close 38 0x91b881b6b17661a5b194b7838173b46287a1b781b281647182614231a62186217621984084a764a56175b79487a375a382a380a3b193a2738173914375a1a4715471a3715371437197317621
private theorem box27686_19_gram1306_checked : box27686_19_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1305_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1306_run (by decide +kernel)

private def box27686_19_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1305_right.bind (run row27686Orientation.signs 32 0xb064b4936493b083807363724372643270329671b37163714371973142317031403176217321602121303210b1766175b79487a3b193b7832173914387a175a16471a371437197317621))).map Grid.toRows)
private def box27686_19_gram1307_run0 : Option (Grid 12) := box27686_19_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1307_run0_eq : (box27686_19_gram1305_right.bind (run row27686Orientation.signs 32 0xb064b4936493b083807363724372643270329671b37163714371973142317031403176217321602121303210b1766175b79487a3b193b7832173914387a175a16471a371437197317621)) = box27686_19_gram1307_run0 := by decide +kernel

private def box27686_19_gram1307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1307_run0.bind (run row27686Orientation.signs 5 0xb064b4936493b0838073))).map Grid.toRows)
private def box27686_19_gram1307_run32 : Option (Grid 12) := box27686_19_gram1307_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1307_run32_eq : (box27686_19_gram1307_run0.bind (run row27686Orientation.signs 5 0xb064b4936493b0838073)) = box27686_19_gram1307_run32 := by decide +kernel

private theorem box27686_19_gram1307_run : box27686_19_gram1305_right.bind (run row27686Orientation.signs 37 0xb064b4936493b083807363724372643270329671b37163714371973142317031403176217321602121303210b1766175b79487a3b193b7832173914387a175a16471a371437197317621) = box27686_19_gram1307_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb064b4936493b083807363724372643270329671b37163714371973142317031403176217321602121303210b1766175b79487a3b193b7832173914387a175a16471a371437197317621 box27686_19_gram1307_run0_eq (box27686_19_gram1307_run32_eq)

def box27686_19_gram1307 : Tree 12 := .close 37 0xb064b4936493b083807363724372643270329671b37163714371973142317031403176217321602121303210b1766175b79487a3b193b7832173914387a175a16471a371437197317621
private theorem box27686_19_gram1307_checked : box27686_19_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1305_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1307_run (by decide +kernel)

def box27686_19_gram1305 : Tree 12 := .split 20 0xb162914061a587a34031a621a321a2738273a321a02143a787a3a273a321a27387a175a1a471a321 1 7 (-38531525828377) box27686_19_gram1306 box27686_19_gram1307
private theorem box27686_19_gram1305_checked : box27686_19_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1304_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1305_run box27686_19_gram1305_left_eq box27686_19_gram1305_right_eq box27686_19_gram1306_checked box27686_19_gram1307_checked

private def box27686_19_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1304_right.bind (run row27686Orientation.signs 32 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b79475a3857397315031a6216321602164909640914061a5647591437632647153714031a62176216321602143a761a587a3a27387a175a164a154a1a471a371a621))).map Grid.toRows)
private def box27686_19_gram1308_run0 : Option (Grid 12) := box27686_19_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1308_run0_eq : (box27686_19_gram1304_right.bind (run row27686Orientation.signs 32 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b79475a3857397315031a6216321602164909640914061a5647591437632647153714031a62176216321602143a761a587a3a27387a175a164a154a1a471a371a621)) = box27686_19_gram1308_run0 := by decide +kernel

private def box27686_19_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1308_run0.bind (run row27686Orientation.signs 26 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b794))).map Grid.toRows)
private def box27686_19_gram1308_run32 : Option (Grid 12) := box27686_19_gram1308_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1308_run32_eq : (box27686_19_gram1308_run0.bind (run row27686Orientation.signs 26 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b794)) = box27686_19_gram1308_run32 := by decide +kernel

private theorem box27686_19_gram1308_run : box27686_19_gram1304_right.bind (run row27686Orientation.signs 58 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b79475a3857397315031a6216321602164909640914061a5647591437632647153714031a62176216321602143a761a587a3a27387a175a164a154a1a471a371a621) = box27686_19_gram1308_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b79475a3857397315031a6216321602164909640914061a5647591437632647153714031a62176216321602143a761a587a3a27387a175a164a154a1a471a371a621 box27686_19_gram1308_run0_eq (box27686_19_gram1308_run32_eq)

def box27686_19_gram1308 : Tree 12 := .close 58 0x81b6b193b371b176b193b783b781b39898b6b193b1629640b39898b664759853954376328671762164909640954061a56475b79475a3857397315031a6216321602164909640914061a5647591437632647153714031a62176216321602143a761a587a3a27387a175a164a154a1a471a371a621
private theorem box27686_19_gram1308_checked : box27686_19_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1304_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1308_run (by decide +kernel)

def box27686_19_gram1304 : Tree 12 := .split 32 0x61a56471a3714371a6212130321043a761a5a27321737132a371a6212130321021303210a273217321303210213032102173213032102173213032102173a073 1 10 (126988630292871) box27686_19_gram1305 box27686_19_gram1308
private theorem box27686_19_gram1304_checked : box27686_19_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1303_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1304_run box27686_19_gram1304_left_eq box27686_19_gram1304_right_eq box27686_19_gram1305_checked box27686_19_gram1308_checked

private def box27686_19_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1303_right.bind (run row27686Orientation.signs 10 0x321061a52173a6213210a2732130321043a72173))).map Grid.toRows)
private def box27686_19_gram1309_run0 : Option (Grid 12) := box27686_19_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1309_run0_eq : (box27686_19_gram1303_right.bind (run row27686Orientation.signs 10 0x321061a52173a6213210a2732130321043a72173)) = box27686_19_gram1309_run0 := by decide +kernel

private theorem box27686_19_gram1309_run : box27686_19_gram1303_right.bind (run row27686Orientation.signs 10 0x321061a52173a6213210a2732130321043a72173) = box27686_19_gram1309_run0 :=
  box27686_19_gram1309_run0_eq

private def box27686_19_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1309_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1309_left : Option (Grid 12) := box27686_19_gram1309_leftRows.map Grid.ofRows
private theorem box27686_19_gram1309_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1309_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1309_left := by decide +kernel

private def box27686_19_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1309_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1309_right : Option (Grid 12) := box27686_19_gram1309_rightRows.map Grid.ofRows
private theorem box27686_19_gram1309_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1309_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1309_right := by decide +kernel

private def box27686_19_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1309_left.bind (run row27686Orientation.signs 9 0x914097419731403187a39143437170317621))).map Grid.toRows)
private def box27686_19_gram1310_run0 : Option (Grid 12) := box27686_19_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1310_run0_eq : (box27686_19_gram1309_left.bind (run row27686Orientation.signs 9 0x914097419731403187a39143437170317621)) = box27686_19_gram1310_run0 := by decide +kernel

private theorem box27686_19_gram1310_run : box27686_19_gram1309_left.bind (run row27686Orientation.signs 9 0x914097419731403187a39143437170317621) = box27686_19_gram1310_run0 :=
  box27686_19_gram1310_run0_eq

private def box27686_19_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1310_run0 0 0 1 10 (126988630292871) false).map Grid.toRows)
private def box27686_19_gram1310_left : Option (Grid 12) := box27686_19_gram1310_leftRows.map Grid.ofRows
private theorem box27686_19_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1310_run0 0 0 1 10 (126988630292871) false = box27686_19_gram1310_left := by decide +kernel

private def box27686_19_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1310_run0 0 0 1 10 (126988630292871) true).map Grid.toRows)
private def box27686_19_gram1310_right : Option (Grid 12) := box27686_19_gram1310_rightRows.map Grid.ofRows
private theorem box27686_19_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1310_run0 0 0 1 10 (126988630292871) true = box27686_19_gram1310_right := by decide +kernel

private def box27686_19_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1310_left.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b661a581739671a62186217621984084a7617587a382a380a3a2738273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1311_run0 : Option (Grid 12) := box27686_19_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1311_run0_eq : (box27686_19_gram1310_left.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b661a581739671a62186217621984084a7617587a382a380a3a2738273a073807387a175a1a471a371)) = box27686_19_gram1311_run0 := by decide +kernel

private theorem box27686_19_gram1311_run : box27686_19_gram1310_left.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b661a581739671a62186217621984084a7617587a382a380a3a2738273a073807387a175a1a471a371) = box27686_19_gram1311_run0 :=
  box27686_19_gram1311_run0_eq

def box27686_19_gram1311 : Tree 12 := .close 26 0x81628132826186b996b898b661a581739671a62186217621984084a7617587a382a380a3a2738273a073807387a175a1a471a371
private theorem box27686_19_gram1311_checked : box27686_19_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1310_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1311_run (by decide +kernel)

private def box27686_19_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1310_right.bind (run row27686Orientation.signs 8 0x54715371617587a387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1312_run0 : Option (Grid 12) := box27686_19_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1312_run0_eq : (box27686_19_gram1310_right.bind (run row27686Orientation.signs 8 0x54715371617587a387a175a1a471a371)) = box27686_19_gram1312_run0 := by decide +kernel

private theorem box27686_19_gram1312_run : box27686_19_gram1310_right.bind (run row27686Orientation.signs 8 0x54715371617587a387a175a1a471a371) = box27686_19_gram1312_run0 :=
  box27686_19_gram1312_run0_eq

private def box27686_19_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1312_run0 0 0 3 7 (35012628337542) false).map Grid.toRows)
private def box27686_19_gram1312_left : Option (Grid 12) := box27686_19_gram1312_leftRows.map Grid.ofRows
private theorem box27686_19_gram1312_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1312_run0 0 0 3 7 (35012628337542) false = box27686_19_gram1312_left := by decide +kernel

private def box27686_19_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1312_run0 0 0 3 7 (35012628337542) true).map Grid.toRows)
private def box27686_19_gram1312_right : Option (Grid 12) := box27686_19_gram1312_rightRows.map Grid.ofRows
private theorem box27686_19_gram1312_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1312_run0 0 0 3 7 (35012628337542) true = box27686_19_gram1312_right := by decide +kernel

private def box27686_19_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1312_left.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b652739853967197318621762191402130321086b998b661a5857382738173217398539543914382a196718671537197314031a621762195402130321043a7617587a375a38573a273217350739143a37153714371))).map Grid.toRows)
private def box27686_19_gram1313_run0 : Option (Grid 12) := box27686_19_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1313_run0_eq : (box27686_19_gram1312_left.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b652739853967197318621762191402130321086b998b661a5857382738173217398539543914382a196718671537197314031a621762195402130321043a7617587a375a38573a273217350739143a37153714371)) = box27686_19_gram1313_run0 := by decide +kernel

private def box27686_19_gram1313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1313_run0.bind (run row27686Orientation.signs 16 0x5362321063b996b8b39898b652739853967197318621762191402130321086b9))).map Grid.toRows)
private def box27686_19_gram1313_run32 : Option (Grid 12) := box27686_19_gram1313_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1313_run32_eq : (box27686_19_gram1313_run0.bind (run row27686Orientation.signs 16 0x5362321063b996b8b39898b652739853967197318621762191402130321086b9)) = box27686_19_gram1313_run32 := by decide +kernel

private theorem box27686_19_gram1313_run : box27686_19_gram1312_left.bind (run row27686Orientation.signs 48 0x5362321063b996b8b39898b652739853967197318621762191402130321086b998b661a5857382738173217398539543914382a196718671537197314031a621762195402130321043a7617587a375a38573a273217350739143a37153714371) = box27686_19_gram1313_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x5362321063b996b8b39898b652739853967197318621762191402130321086b998b661a5857382738173217398539543914382a196718671537197314031a621762195402130321043a7617587a375a38573a273217350739143a37153714371 box27686_19_gram1313_run0_eq (box27686_19_gram1313_run32_eq)

def box27686_19_gram1313 : Tree 12 := .close 48 0x5362321063b996b8b39898b652739853967197318621762191402130321086b998b661a5857382738173217398539543914382a196718671537197314031a621762195402130321043a7617587a375a38573a273217350739143a37153714371
private theorem box27686_19_gram1313_checked : box27686_19_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1312_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1313_run (by decide +kernel)

private def box27686_19_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1312_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698539671637197318621762186b998b661a582a38573a27382738173217398539543914382a1967186719731a62176212130321043a7957487a38573a27321739143a3714371))).map Grid.toRows)
private def box27686_19_gram1314_run0 : Option (Grid 12) := box27686_19_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1314_run0_eq : (box27686_19_gram1312_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698539671637197318621762186b998b661a582a38573a27382738173217398539543914382a1967186719731a62176212130321043a7957487a38573a27321739143a3714371)) = box27686_19_gram1314_run0 := by decide +kernel

private def box27686_19_gram1314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1314_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6985396716371))).map Grid.toRows)
private def box27686_19_gram1314_run32 : Option (Grid 12) := box27686_19_gram1314_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1314_run32_eq : (box27686_19_gram1314_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6985396716371)) = box27686_19_gram1314_run32 := by decide +kernel

private theorem box27686_19_gram1314_run : box27686_19_gram1312_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b698539671637197318621762186b998b661a582a38573a27382738173217398539543914382a1967186719731a62176212130321043a7957487a38573a27321739143a3714371) = box27686_19_gram1314_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b698539671637197318621762186b998b661a582a38573a27382738173217398539543914382a1967186719731a62176212130321043a7957487a38573a27321739143a3714371 box27686_19_gram1314_run0_eq (box27686_19_gram1314_run32_eq)

def box27686_19_gram1314 : Tree 12 := .close 39 0x63b996b8b39898b698539671637197318621762186b998b661a582a38573a27382738173217398539543914382a1967186719731a62176212130321043a7957487a38573a27321739143a3714371
private theorem box27686_19_gram1314_checked : box27686_19_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1312_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1314_run (by decide +kernel)

def box27686_19_gram1312 : Tree 12 := .split 8 0x54715371617587a387a175a1a471a371 3 7 (35012628337542) box27686_19_gram1313 box27686_19_gram1314
private theorem box27686_19_gram1312_checked : box27686_19_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1310_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1312_run box27686_19_gram1312_left_eq box27686_19_gram1312_right_eq box27686_19_gram1313_checked box27686_19_gram1314_checked

def box27686_19_gram1310 : Tree 12 := .split 9 0x914097419731403187a39143437170317621 1 10 (126988630292871) box27686_19_gram1311 box27686_19_gram1312
private theorem box27686_19_gram1310_checked : box27686_19_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1309_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1310_run box27686_19_gram1310_left_eq box27686_19_gram1310_right_eq box27686_19_gram1311_checked box27686_19_gram1312_checked

private def box27686_19_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1309_right.bind (run row27686Orientation.signs 32 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381b176b1756175b79475a3b162537197317621502191402130321061759143403176212130321043a787a375a3b78382735273217387a175a15471a37153714371))).map Grid.toRows)
private def box27686_19_gram1315_run0 : Option (Grid 12) := box27686_19_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1315_run0_eq : (box27686_19_gram1309_right.bind (run row27686Orientation.signs 32 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381b176b1756175b79475a3b162537197317621502191402130321061759143403176212130321043a787a375a3b78382735273217387a175a15471a37153714371)) = box27686_19_gram1315_run0 := by decide +kernel

private def box27686_19_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1315_run0.bind (run row27686Orientation.signs 32 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381))).map Grid.toRows)
private def box27686_19_gram1315_run32 : Option (Grid 12) := box27686_19_gram1315_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1315_run32_eq : (box27686_19_gram1315_run0.bind (run row27686Orientation.signs 32 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381)) = box27686_19_gram1315_run32 := by decide +kernel

private def box27686_19_gram1315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1315_run32.bind (run row27686Orientation.signs 2 0x21b6b176))).map Grid.toRows)
private def box27686_19_gram1315_run64 : Option (Grid 12) := box27686_19_gram1315_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1315_run64_eq : (box27686_19_gram1315_run32.bind (run row27686Orientation.signs 2 0x21b6b176)) = box27686_19_gram1315_run64 := by decide +kernel

private theorem box27686_19_gram1315_run : box27686_19_gram1309_right.bind (run row27686Orientation.signs 66 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381b176b1756175b79475a3b162537197317621502191402130321061759143403176212130321043a787a375a3b78382735273217387a175a15471a37153714371) = box27686_19_gram1315_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381b176b1756175b79475a3b162537197317621502191402130321061759143403176212130321043a787a375a3b78382735273217387a175a15471a37153714371 box27686_19_gram1315_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381 box27686_19_gram1315_run32_eq (box27686_19_gram1315_run64_eq))

def box27686_19_gram1315 : Tree 12 := .close 66 0x21b6b1766175b26575a3b593b193b783b283827352739543b781b571b37153718261b176617575a3b193b783b781b38186715371762195403210b176b781b193b783b381b176b1756175b79475a3b162537197317621502191402130321061759143403176212130321043a787a375a3b78382735273217387a175a15471a37153714371
private theorem box27686_19_gram1315_checked : box27686_19_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1309_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1315_run (by decide +kernel)

def box27686_19_gram1309 : Tree 12 := .split 10 0x321061a52173a6213210a2732130321043a72173 1 7 (-35337628032461) box27686_19_gram1310 box27686_19_gram1315
private theorem box27686_19_gram1309_checked : box27686_19_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1303_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1309_run box27686_19_gram1309_left_eq box27686_19_gram1309_right_eq box27686_19_gram1310_checked box27686_19_gram1315_checked

def box27686_19_gram1303 : Tree 12 := .split 2 0x54a1a471 3 7 (29065400273049) box27686_19_gram1304 box27686_19_gram1309
theorem box27686_19_gram1303_checked : box27686_19_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1302_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1303_run box27686_19_gram1303_left_eq box27686_19_gram1303_right_eq box27686_19_gram1304_checked box27686_19_gram1309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
