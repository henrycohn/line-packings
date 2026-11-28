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
private def box27686_17_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1227_left.bind (run row27686Orientation.signs 8 0x32105371637275a154a1a47121303210))).map Grid.toRows)
private def box27686_17_gram1228_run0 : Option (Grid 12) := box27686_17_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1228_run0_eq : (box27686_17_gram1227_left.bind (run row27686Orientation.signs 8 0x32105371637275a154a1a47121303210)) = box27686_17_gram1228_run0 := by decide +kernel

private theorem box27686_17_gram1228_run : box27686_17_gram1227_left.bind (run row27686Orientation.signs 8 0x32105371637275a154a1a47121303210) = box27686_17_gram1228_run0 :=
  box27686_17_gram1228_run0_eq

private def box27686_17_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1228_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1228_left : Option (Grid 12) := box27686_17_gram1228_leftRows.map Grid.ofRows
private theorem box27686_17_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1228_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1228_left := by decide +kernel

private def box27686_17_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1228_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1228_right : Option (Grid 12) := box27686_17_gram1228_rightRows.map Grid.ofRows
private theorem box27686_17_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1228_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1228_right := by decide +kernel

private def box27686_17_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1228_left.bind (run row27686Orientation.signs 22 0x61a5213032102173a6212130321061a52173a62121303210a273217361522130321043a7527321737653a371))).map Grid.toRows)
private def box27686_17_gram1229_run0 : Option (Grid 12) := box27686_17_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1229_run0_eq : (box27686_17_gram1228_left.bind (run row27686Orientation.signs 22 0x61a5213032102173a6212130321061a52173a62121303210a273217361522130321043a7527321737653a371)) = box27686_17_gram1229_run0 := by decide +kernel

private theorem box27686_17_gram1229_run : box27686_17_gram1228_left.bind (run row27686Orientation.signs 22 0x61a5213032102173a6212130321061a52173a62121303210a273217361522130321043a7527321737653a371) = box27686_17_gram1229_run0 :=
  box27686_17_gram1229_run0_eq

private def box27686_17_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1229_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1229_left : Option (Grid 12) := box27686_17_gram1229_leftRows.map Grid.ofRows
private theorem box27686_17_gram1229_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1229_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1229_left := by decide +kernel

private def box27686_17_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1229_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1229_right : Option (Grid 12) := box27686_17_gram1229_rightRows.map Grid.ofRows
private theorem box27686_17_gram1229_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1229_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1229_right := by decide +kernel

private def box27686_17_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1229_left.bind (run row27686Orientation.signs 8 0x91409731403187a39143437170317621))).map Grid.toRows)
private def box27686_17_gram1230_run0 : Option (Grid 12) := box27686_17_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1230_run0_eq : (box27686_17_gram1229_left.bind (run row27686Orientation.signs 8 0x91409731403187a39143437170317621)) = box27686_17_gram1230_run0 := by decide +kernel

private theorem box27686_17_gram1230_run : box27686_17_gram1229_left.bind (run row27686Orientation.signs 8 0x91409731403187a39143437170317621) = box27686_17_gram1230_run0 :=
  box27686_17_gram1230_run0_eq

private def box27686_17_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1230_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1230_left : Option (Grid 12) := box27686_17_gram1230_leftRows.map Grid.ofRows
private theorem box27686_17_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1230_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1230_left := by decide +kernel

private def box27686_17_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1230_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1230_right : Option (Grid 12) := box27686_17_gram1230_rightRows.map Grid.ofRows
private theorem box27686_17_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1230_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1230_right := by decide +kernel

private def box27686_17_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1230_left.bind (run row27686Orientation.signs 20 0x826186b996b898b6817396718671984084a7617587a382a380a38273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1231_run0 : Option (Grid 12) := box27686_17_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1231_run0_eq : (box27686_17_gram1230_left.bind (run row27686Orientation.signs 20 0x826186b996b898b6817396718671984084a7617587a382a380a38273a073807387a175a1a471a371)) = box27686_17_gram1231_run0 := by decide +kernel

private theorem box27686_17_gram1231_run : box27686_17_gram1230_left.bind (run row27686Orientation.signs 20 0x826186b996b898b6817396718671984084a7617587a382a380a38273a073807387a175a1a471a371) = box27686_17_gram1231_run0 :=
  box27686_17_gram1231_run0_eq

def box27686_17_gram1231 : Tree 12 := .close 20 0x826186b996b898b6817396718671984084a7617587a382a380a38273a073807387a175a1a471a371
private theorem box27686_17_gram1231_checked : box27686_17_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1230_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1231_run (by decide +kernel)

private def box27686_17_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1230_right.bind (run row27686Orientation.signs 12 0x82618621817387a182738173617587a387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1232_run0 : Option (Grid 12) := box27686_17_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1232_run0_eq : (box27686_17_gram1230_right.bind (run row27686Orientation.signs 12 0x82618621817387a182738173617587a387a175a1a471a371)) = box27686_17_gram1232_run0 := by decide +kernel

private theorem box27686_17_gram1232_run : box27686_17_gram1230_right.bind (run row27686Orientation.signs 12 0x82618621817387a182738173617587a387a175a1a471a371) = box27686_17_gram1232_run0 :=
  box27686_17_gram1232_run0_eq

private def box27686_17_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1232_run0 0 0 3 7 (46149683343501) false).map Grid.toRows)
private def box27686_17_gram1232_left : Option (Grid 12) := box27686_17_gram1232_leftRows.map Grid.ofRows
private theorem box27686_17_gram1232_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1232_run0 0 0 3 7 (46149683343501) false = box27686_17_gram1232_left := by decide +kernel

private def box27686_17_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1232_run0 0 0 3 7 (46149683343501) true).map Grid.toRows)
private def box27686_17_gram1232_right : Option (Grid 12) := box27686_17_gram1232_rightRows.map Grid.ofRows
private theorem box27686_17_gram1232_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1232_run0 0 0 3 7 (46149683343501) true = box27686_17_gram1232_right := by decide +kernel

private def box27686_17_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1232_left.bind (run row27686Orientation.signs 27 0x6431649063b996b8b39898b696716471973186217621602198402130321084a787a382a380a3a27381732173a07380739143a3714371))).map Grid.toRows)
private def box27686_17_gram1233_run0 : Option (Grid 12) := box27686_17_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1233_run0_eq : (box27686_17_gram1232_left.bind (run row27686Orientation.signs 27 0x6431649063b996b8b39898b696716471973186217621602198402130321084a787a382a380a3a27381732173a07380739143a3714371)) = box27686_17_gram1233_run0 := by decide +kernel

private theorem box27686_17_gram1233_run : box27686_17_gram1232_left.bind (run row27686Orientation.signs 27 0x6431649063b996b8b39898b696716471973186217621602198402130321084a787a382a380a3a27381732173a07380739143a3714371) = box27686_17_gram1233_run0 :=
  box27686_17_gram1233_run0_eq

def box27686_17_gram1233 : Tree 12 := .close 27 0x6431649063b996b8b39898b696716471973186217621602198402130321084a787a382a380a3a27381732173a07380739143a3714371
private theorem box27686_17_gram1233_checked : box27686_17_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1232_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1233_run (by decide +kernel)

private def box27686_17_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1232_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b663759671973186217621984084a787a382a380a3a27381732173a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1234_run0 : Option (Grid 12) := box27686_17_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1234_run0_eq : (box27686_17_gram1232_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b663759671973186217621984084a787a382a380a3a27381732173a07380739143a072a371537143717031)) = box27686_17_gram1234_run0 := by decide +kernel

private theorem box27686_17_gram1234_run : box27686_17_gram1232_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b663759671973186217621984084a787a382a380a3a27381732173a07380739143a072a371537143717031) = box27686_17_gram1234_run0 :=
  box27686_17_gram1234_run0_eq

def box27686_17_gram1234 : Tree 12 := .close 25 0x63b996b8b39898b663759671973186217621984084a787a382a380a3a27381732173a07380739143a072a371537143717031
private theorem box27686_17_gram1234_checked : box27686_17_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1232_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1234_run (by decide +kernel)

def box27686_17_gram1232 : Tree 12 := .split 12 0x82618621817387a182738173617587a387a175a1a471a371 3 7 (46149683343501) box27686_17_gram1233 box27686_17_gram1234
private theorem box27686_17_gram1232_checked : box27686_17_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1230_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1232_run box27686_17_gram1232_left_eq box27686_17_gram1232_right_eq box27686_17_gram1233_checked box27686_17_gram1234_checked

def box27686_17_gram1230 : Tree 12 := .split 8 0x91409731403187a39143437170317621 1 10 (126368164543931) box27686_17_gram1231 box27686_17_gram1232
private theorem box27686_17_gram1230_checked : box27686_17_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1229_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1230_run box27686_17_gram1230_left_eq box27686_17_gram1230_right_eq box27686_17_gram1231_checked box27686_17_gram1232_checked

private def box27686_17_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1229_right.bind (run row27686Orientation.signs 26 0x602121303210617575a370326471537176212130321064a54031a62197402130321043a76175a27321735471a371437170317621))).map Grid.toRows)
private def box27686_17_gram1235_run0 : Option (Grid 12) := box27686_17_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1235_run0_eq : (box27686_17_gram1229_right.bind (run row27686Orientation.signs 26 0x602121303210617575a370326471537176212130321064a54031a62197402130321043a76175a27321735471a371437170317621)) = box27686_17_gram1235_run0 := by decide +kernel

private theorem box27686_17_gram1235_run : box27686_17_gram1229_right.bind (run row27686Orientation.signs 26 0x602121303210617575a370326471537176212130321064a54031a62197402130321043a76175a27321735471a371437170317621) = box27686_17_gram1235_run0 :=
  box27686_17_gram1235_run0_eq

private def box27686_17_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1235_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1235_left : Option (Grid 12) := box27686_17_gram1235_leftRows.map Grid.ofRows
private theorem box27686_17_gram1235_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1235_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1235_left := by decide +kernel

private def box27686_17_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1235_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1235_right : Option (Grid 12) := box27686_17_gram1235_rightRows.map Grid.ofRows
private theorem box27686_17_gram1235_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1235_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1235_right := by decide +kernel

private def box27686_17_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1235_left.bind (run row27686Orientation.signs 21 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_17_gram1236_run0 : Option (Grid 12) := box27686_17_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1236_run0_eq : (box27686_17_gram1235_left.bind (run row27686Orientation.signs 21 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a154a1a371)) = box27686_17_gram1236_run0 := by decide +kernel

private theorem box27686_17_gram1236_run : box27686_17_gram1235_left.bind (run row27686Orientation.signs 21 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a154a1a371) = box27686_17_gram1236_run0 :=
  box27686_17_gram1236_run0_eq

def box27686_17_gram1236 : Tree 12 := .close 21 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a154a1a371
private theorem box27686_17_gram1236_checked : box27686_17_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1235_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1236_run (by decide +kernel)

private def box27686_17_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1235_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b781b571b371b193b783b39898b6b176b7949731964091406475957482735273975395439143b16286716471537140317621602143a76175957487a3b78387a175a154a1a371))).map Grid.toRows)
private def box27686_17_gram1237_run0 : Option (Grid 12) := box27686_17_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1237_run0_eq : (box27686_17_gram1235_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b781b571b371b193b783b39898b6b176b7949731964091406475957482735273975395439143b16286716471537140317621602143a76175957487a3b78387a175a154a1a371)) = box27686_17_gram1237_run0 := by decide +kernel

private def box27686_17_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1237_run0.bind (run row27686Orientation.signs 9 0x21b6b176b265b593b193b283b781b571b371))).map Grid.toRows)
private def box27686_17_gram1237_run32 : Option (Grid 12) := box27686_17_gram1237_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1237_run32_eq : (box27686_17_gram1237_run0.bind (run row27686Orientation.signs 9 0x21b6b176b265b593b193b283b781b571b371)) = box27686_17_gram1237_run32 := by decide +kernel

private theorem box27686_17_gram1237_run : box27686_17_gram1235_right.bind (run row27686Orientation.signs 41 0x21b6b176b265b593b193b283b781b571b371b193b783b39898b6b176b7949731964091406475957482735273975395439143b16286716471537140317621602143a76175957487a3b78387a175a154a1a371) = box27686_17_gram1237_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21b6b176b265b593b193b283b781b571b371b193b783b39898b6b176b7949731964091406475957482735273975395439143b16286716471537140317621602143a76175957487a3b78387a175a154a1a371 box27686_17_gram1237_run0_eq (box27686_17_gram1237_run32_eq)

def box27686_17_gram1237 : Tree 12 := .close 41 0x21b6b176b265b593b193b283b781b571b371b193b783b39898b6b176b7949731964091406475957482735273975395439143b16286716471537140317621602143a76175957487a3b78387a175a154a1a371
private theorem box27686_17_gram1237_checked : box27686_17_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1235_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1237_run (by decide +kernel)

def box27686_17_gram1235 : Tree 12 := .split 26 0x602121303210617575a370326471537176212130321064a54031a62197402130321043a76175a27321735471a371437170317621 1 10 (126368164543931) box27686_17_gram1236 box27686_17_gram1237
private theorem box27686_17_gram1235_checked : box27686_17_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1229_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1235_run box27686_17_gram1235_left_eq box27686_17_gram1235_right_eq box27686_17_gram1236_checked box27686_17_gram1237_checked

def box27686_17_gram1229 : Tree 12 := .split 22 0x61a5213032102173a6212130321061a52173a62121303210a273217361522130321043a7527321737653a371 1 7 (-34295154944767) box27686_17_gram1230 box27686_17_gram1235
private theorem box27686_17_gram1229_checked : box27686_17_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1228_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1229_run box27686_17_gram1229_left_eq box27686_17_gram1229_right_eq box27686_17_gram1230_checked box27686_17_gram1235_checked

private def box27686_17_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1228_right.bind (run row27686Orientation.signs 11 0x3210527321303210213032102130321043a72173a371))).map Grid.toRows)
private def box27686_17_gram1238_run0 : Option (Grid 12) := box27686_17_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1238_run0_eq : (box27686_17_gram1228_right.bind (run row27686Orientation.signs 11 0x3210527321303210213032102130321043a72173a371)) = box27686_17_gram1238_run0 := by decide +kernel

private theorem box27686_17_gram1238_run : box27686_17_gram1228_right.bind (run row27686Orientation.signs 11 0x3210527321303210213032102130321043a72173a371) = box27686_17_gram1238_run0 :=
  box27686_17_gram1238_run0_eq

private def box27686_17_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1238_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1238_left : Option (Grid 12) := box27686_17_gram1238_leftRows.map Grid.ofRows
private theorem box27686_17_gram1238_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1238_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1238_left := by decide +kernel

private def box27686_17_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1238_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1238_right : Option (Grid 12) := box27686_17_gram1238_rightRows.map Grid.ofRows
private theorem box27686_17_gram1238_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1238_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1238_right := by decide +kernel

private def box27686_17_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1238_left.bind (run row27686Orientation.signs 32 0x6175217376213210217397319140321061a59574217376536352547153714031a6219740321061a587a3a27352732173a6539143a072635275a1a371537143717031))).map Grid.toRows)
private def box27686_17_gram1239_run0 : Option (Grid 12) := box27686_17_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1239_run0_eq : (box27686_17_gram1238_left.bind (run row27686Orientation.signs 32 0x6175217376213210217397319140321061a59574217376536352547153714031a6219740321061a587a3a27352732173a6539143a072635275a1a371537143717031)) = box27686_17_gram1239_run0 := by decide +kernel

private def box27686_17_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1239_run0.bind (run row27686Orientation.signs 1 0x6175))).map Grid.toRows)
private def box27686_17_gram1239_run32 : Option (Grid 12) := box27686_17_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1239_run32_eq : (box27686_17_gram1239_run0.bind (run row27686Orientation.signs 1 0x6175)) = box27686_17_gram1239_run32 := by decide +kernel

private theorem box27686_17_gram1239_run : box27686_17_gram1238_left.bind (run row27686Orientation.signs 33 0x6175217376213210217397319140321061a59574217376536352547153714031a6219740321061a587a3a27352732173a6539143a072635275a1a371537143717031) = box27686_17_gram1239_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x6175217376213210217397319140321061a59574217376536352547153714031a6219740321061a587a3a27352732173a6539143a072635275a1a371537143717031 box27686_17_gram1239_run0_eq (box27686_17_gram1239_run32_eq)

private def box27686_17_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1239_run32 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1239_left : Option (Grid 12) := box27686_17_gram1239_leftRows.map Grid.ofRows
private theorem box27686_17_gram1239_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1239_run32 0 0 1 10 (126368164543931) false = box27686_17_gram1239_left := by decide +kernel

private def box27686_17_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1239_run32 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1239_right : Option (Grid 12) := box27686_17_gram1239_rightRows.map Grid.ofRows
private theorem box27686_17_gram1239_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1239_run32 0 0 1 10 (126368164543931) true = box27686_17_gram1239_right := by decide +kernel

private def box27686_17_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1239_left.bind (run row27686Orientation.signs 30 0x71a371838173a38281628732826186b996b898b68273817396718671984084a7617587a380a38173a07380739753954387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_17_gram1240_run0 : Option (Grid 12) := box27686_17_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1240_run0_eq : (box27686_17_gram1239_left.bind (run row27686Orientation.signs 30 0x71a371838173a38281628732826186b996b898b68273817396718671984084a7617587a380a38173a07380739753954387a175a154a1a471a3717621)) = box27686_17_gram1240_run0 := by decide +kernel

private theorem box27686_17_gram1240_run : box27686_17_gram1239_left.bind (run row27686Orientation.signs 30 0x71a371838173a38281628732826186b996b898b68273817396718671984084a7617587a380a38173a07380739753954387a175a154a1a471a3717621) = box27686_17_gram1240_run0 :=
  box27686_17_gram1240_run0_eq

def box27686_17_gram1240 : Tree 12 := .close 30 0x71a371838173a38281628732826186b996b898b68273817396718671984084a7617587a380a38173a07380739753954387a175a154a1a471a3717621
private theorem box27686_17_gram1240_checked : box27686_17_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1239_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1240_run (by decide +kernel)

private def box27686_17_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1239_right.bind (run row27686Orientation.signs 32 0x984084a7617582a381732173807387a1826170518621762132a06175a27381732173762132a0a27382732173a07350735371705132a087a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1241_run0 : Option (Grid 12) := box27686_17_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1241_run0_eq : (box27686_17_gram1239_right.bind (run row27686Orientation.signs 32 0x984084a7617582a381732173807387a1826170518621762132a06175a27381732173762132a0a27382732173a07350735371705132a087a3a273a073507387a175a1a471a371)) = box27686_17_gram1241_run0 := by decide +kernel

private def box27686_17_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1241_run0.bind (run row27686Orientation.signs 3 0x984084a76175))).map Grid.toRows)
private def box27686_17_gram1241_run32 : Option (Grid 12) := box27686_17_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1241_run32_eq : (box27686_17_gram1241_run0.bind (run row27686Orientation.signs 3 0x984084a76175)) = box27686_17_gram1241_run32 := by decide +kernel

private theorem box27686_17_gram1241_run : box27686_17_gram1239_right.bind (run row27686Orientation.signs 35 0x984084a7617582a381732173807387a1826170518621762132a06175a27381732173762132a0a27382732173a07350735371705132a087a3a273a073507387a175a1a471a371) = box27686_17_gram1241_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x984084a7617582a381732173807387a1826170518621762132a06175a27381732173762132a0a27382732173a07350735371705132a087a3a273a073507387a175a1a471a371 box27686_17_gram1241_run0_eq (box27686_17_gram1241_run32_eq)

private def box27686_17_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1241_run32 0 0 3 7 (58072877636642) false).map Grid.toRows)
private def box27686_17_gram1241_left : Option (Grid 12) := box27686_17_gram1241_leftRows.map Grid.ofRows
private theorem box27686_17_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1241_run32 0 0 3 7 (58072877636642) false = box27686_17_gram1241_left := by decide +kernel

private def box27686_17_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1241_run32 0 0 3 7 (58072877636642) true).map Grid.toRows)
private def box27686_17_gram1241_right : Option (Grid 12) := box27686_17_gram1241_rightRows.map Grid.ofRows
private theorem box27686_17_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1241_run32 0 0 3 7 (58072877636642) true = box27686_17_gram1241_right := by decide +kernel

private def box27686_17_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1241_left.bind (run row27686Orientation.signs 21 0x826186b996b898b682738173217396719731862176219840321084a787a382a3817321739143a3714371))).map Grid.toRows)
private def box27686_17_gram1242_run0 : Option (Grid 12) := box27686_17_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1242_run0_eq : (box27686_17_gram1241_left.bind (run row27686Orientation.signs 21 0x826186b996b898b682738173217396719731862176219840321084a787a382a3817321739143a3714371)) = box27686_17_gram1242_run0 := by decide +kernel

private theorem box27686_17_gram1242_run : box27686_17_gram1241_left.bind (run row27686Orientation.signs 21 0x826186b996b898b682738173217396719731862176219840321084a787a382a3817321739143a3714371) = box27686_17_gram1242_run0 :=
  box27686_17_gram1242_run0_eq

def box27686_17_gram1242 : Tree 12 := .close 21 0x826186b996b898b682738173217396719731862176219840321084a787a382a3817321739143a3714371
private theorem box27686_17_gram1242_checked : box27686_17_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1241_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1242_run (by decide +kernel)

private def box27686_17_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1241_right.bind (run row27686Orientation.signs 26 0x86b996b898b69671973186217621984086b984a798b687a382a3a27381732173807391439671a371437182619731703186217621))).map Grid.toRows)
private def box27686_17_gram1243_run0 : Option (Grid 12) := box27686_17_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1243_run0_eq : (box27686_17_gram1241_right.bind (run row27686Orientation.signs 26 0x86b996b898b69671973186217621984086b984a798b687a382a3a27381732173807391439671a371437182619731703186217621)) = box27686_17_gram1243_run0 := by decide +kernel

private theorem box27686_17_gram1243_run : box27686_17_gram1241_right.bind (run row27686Orientation.signs 26 0x86b996b898b69671973186217621984086b984a798b687a382a3a27381732173807391439671a371437182619731703186217621) = box27686_17_gram1243_run0 :=
  box27686_17_gram1243_run0_eq

def box27686_17_gram1243 : Tree 12 := .close 26 0x86b996b898b69671973186217621984086b984a798b687a382a3a27381732173807391439671a371437182619731703186217621
private theorem box27686_17_gram1243_checked : box27686_17_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1241_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1243_run (by decide +kernel)

def box27686_17_gram1241 : Tree 12 := .split 35 0x984084a7617582a381732173807387a1826170518621762132a06175a27381732173762132a0a27382732173a07350735371705132a087a3a273a073507387a175a1a471a371 3 7 (58072877636642) box27686_17_gram1242 box27686_17_gram1243
private theorem box27686_17_gram1241_checked : box27686_17_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1239_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1241_run box27686_17_gram1241_left_eq box27686_17_gram1241_right_eq box27686_17_gram1242_checked box27686_17_gram1243_checked

def box27686_17_gram1239 : Tree 12 := .split 33 0x6175217376213210217397319140321061a59574217376536352547153714031a6219740321061a587a3a27352732173a6539143a072635275a1a371537143717031 1 10 (126368164543931) box27686_17_gram1240 box27686_17_gram1241
private theorem box27686_17_gram1239_checked : box27686_17_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1238_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1239_run box27686_17_gram1239_left_eq box27686_17_gram1239_right_eq box27686_17_gram1240_checked box27686_17_gram1241_checked

private def box27686_17_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1238_right.bind (run row27686Orientation.signs 29 0x64714231762160212130321061755031762121303210403197402130321043a761a587a32173a6537653a072635275a15471a371537143717031))).map Grid.toRows)
private def box27686_17_gram1244_run0 : Option (Grid 12) := box27686_17_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1244_run0_eq : (box27686_17_gram1238_right.bind (run row27686Orientation.signs 29 0x64714231762160212130321061755031762121303210403197402130321043a761a587a32173a6537653a072635275a15471a371537143717031)) = box27686_17_gram1244_run0 := by decide +kernel

private theorem box27686_17_gram1244_run : box27686_17_gram1238_right.bind (run row27686Orientation.signs 29 0x64714231762160212130321061755031762121303210403197402130321043a761a587a32173a6537653a072635275a15471a371537143717031) = box27686_17_gram1244_run0 :=
  box27686_17_gram1244_run0_eq

private def box27686_17_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1244_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1244_left : Option (Grid 12) := box27686_17_gram1244_leftRows.map Grid.ofRows
private theorem box27686_17_gram1244_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1244_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1244_left := by decide +kernel

private def box27686_17_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1244_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1244_right : Option (Grid 12) := box27686_17_gram1244_rightRows.map Grid.ofRows
private theorem box27686_17_gram1244_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1244_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1244_right := by decide +kernel

private def box27686_17_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1244_left.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b696756475957481738073975384a264a1a67186716471537182618621602198409640954084a742a764a56175957487a382a380a3a27382738173a0738073507387a175a154a1a671a471a371))).map Grid.toRows)
private def box27686_17_gram1245_run0 : Option (Grid 12) := box27686_17_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1245_run0_eq : (box27686_17_gram1244_left.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b696756475957481738073975384a264a1a67186716471537182618621602198409640954084a742a764a56175957487a382a380a3a27382738173a0738073507387a175a154a1a671a471a371)) = box27686_17_gram1245_run0 := by decide +kernel

private def box27686_17_gram1245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1245_run0.bind (run row27686Orientation.signs 22 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b6967564759574817380739753))).map Grid.toRows)
private def box27686_17_gram1245_run32 : Option (Grid 12) := box27686_17_gram1245_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1245_run32_eq : (box27686_17_gram1245_run0.bind (run row27686Orientation.signs 22 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b6967564759574817380739753)) = box27686_17_gram1245_run32 := by decide +kernel

private theorem box27686_17_gram1245_run : box27686_17_gram1244_left.bind (run row27686Orientation.signs 54 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b696756475957481738073975384a264a1a67186716471537182618621602198409640954084a742a764a56175957487a382a380a3a27382738173a0738073507387a175a154a1a671a471a371) = box27686_17_gram1245_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b696756475957481738073975384a264a1a67186716471537182618621602198409640954084a742a764a56175957487a382a380a3a27382738173a0738073507387a175a154a1a671a471a371 box27686_17_gram1245_run0_eq (box27686_17_gram1245_run32_eq)

def box27686_17_gram1245 : Tree 12 := .close 54 0x816281326132826186b963b996b8b39898b6817387a186719840964096b898b696756475957481738073975384a264a1a67186716471537182618621602198409640954084a742a764a56175957487a382a380a3a27382738173a0738073507387a175a154a1a671a471a371
private theorem box27686_17_gram1245_checked : box27686_17_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1244_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1245_run (by decide +kernel)

private def box27686_17_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1244_right.bind (run row27686Orientation.signs 13 0x914364715341403143a76175957487a3a27387a175a154a1a371))).map Grid.toRows)
private def box27686_17_gram1246_run0 : Option (Grid 12) := box27686_17_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1246_run0_eq : (box27686_17_gram1244_right.bind (run row27686Orientation.signs 13 0x914364715341403143a76175957487a3a27387a175a154a1a371)) = box27686_17_gram1246_run0 := by decide +kernel

private theorem box27686_17_gram1246_run : box27686_17_gram1244_right.bind (run row27686Orientation.signs 13 0x914364715341403143a76175957487a3a27387a175a154a1a371) = box27686_17_gram1246_run0 :=
  box27686_17_gram1246_run0_eq

private def box27686_17_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1246_run0 0 0 3 7 (58072877636642) false).map Grid.toRows)
private def box27686_17_gram1246_left : Option (Grid 12) := box27686_17_gram1246_leftRows.map Grid.ofRows
private theorem box27686_17_gram1246_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1246_run0 0 0 3 7 (58072877636642) false = box27686_17_gram1246_left := by decide +kernel

private def box27686_17_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1246_run0 0 0 3 7 (58072877636642) true).map Grid.toRows)
private def box27686_17_gram1246_right : Option (Grid 12) := box27686_17_gram1246_rightRows.map Grid.ofRows
private theorem box27686_17_gram1246_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1246_run0 0 0 3 7 (58072877636642) true = box27686_17_gram1246_right := by decide +kernel

private def box27686_17_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1246_left.bind (run row27686Orientation.signs 32 0xb386b37686a56375b79485a375a3b783a673a382a372763263718261321086b963b996b8b39898b69675617595748573a273827381739753954386717621984096402130321084a743a787a380a381732173a0738073a371537197317031))).map Grid.toRows)
private def box27686_17_gram1247_run0 : Option (Grid 12) := box27686_17_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1247_run0_eq : (box27686_17_gram1246_left.bind (run row27686Orientation.signs 32 0xb386b37686a56375b79485a375a3b783a673a382a372763263718261321086b963b996b8b39898b69675617595748573a273827381739753954386717621984096402130321084a743a787a380a381732173a0738073a371537197317031)) = box27686_17_gram1247_run0 := by decide +kernel

private def box27686_17_gram1247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1247_run0.bind (run row27686Orientation.signs 15 0xb386b37686a56375b79485a375a3b783a673a382a3727632637182613210))).map Grid.toRows)
private def box27686_17_gram1247_run32 : Option (Grid 12) := box27686_17_gram1247_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1247_run32_eq : (box27686_17_gram1247_run0.bind (run row27686Orientation.signs 15 0xb386b37686a56375b79485a375a3b783a673a382a3727632637182613210)) = box27686_17_gram1247_run32 := by decide +kernel

private theorem box27686_17_gram1247_run : box27686_17_gram1246_left.bind (run row27686Orientation.signs 47 0xb386b37686a56375b79485a375a3b783a673a382a372763263718261321086b963b996b8b39898b69675617595748573a273827381739753954386717621984096402130321084a743a787a380a381732173a0738073a371537197317031) = box27686_17_gram1247_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb386b37686a56375b79485a375a3b783a673a382a372763263718261321086b963b996b8b39898b69675617595748573a273827381739753954386717621984096402130321084a743a787a380a381732173a0738073a371537197317031 box27686_17_gram1247_run0_eq (box27686_17_gram1247_run32_eq)

def box27686_17_gram1247 : Tree 12 := .close 47 0xb386b37686a56375b79485a375a3b783a673a382a372763263718261321086b963b996b8b39898b69675617595748573a273827381739753954386717621984096402130321084a743a787a380a381732173a0738073a371537197317031
private theorem box27686_17_gram1247_checked : box27686_17_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1246_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1247_run (by decide +kernel)

private def box27686_17_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1246_right.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b687a38173a3729671867163719731762132a0984084a787a380a3a27381732173a0738073975395439143a372a072a37143717031))).map Grid.toRows)
private def box27686_17_gram1248_run0 : Option (Grid 12) := box27686_17_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1248_run0_eq : (box27686_17_gram1246_right.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b687a38173a3729671867163719731762132a0984084a787a380a3a27381732173a0738073975395439143a372a072a37143717031)) = box27686_17_gram1248_run0 := by decide +kernel

private def box27686_17_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1248_run0.bind (run row27686Orientation.signs 1 0x7632))).map Grid.toRows)
private def box27686_17_gram1248_run32 : Option (Grid 12) := box27686_17_gram1248_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1248_run32_eq : (box27686_17_gram1248_run0.bind (run row27686Orientation.signs 1 0x7632)) = box27686_17_gram1248_run32 := by decide +kernel

private theorem box27686_17_gram1248_run : box27686_17_gram1246_right.bind (run row27686Orientation.signs 33 0x7632768186b963b996b8b39898b687a38173a3729671867163719731762132a0984084a787a380a3a27381732173a0738073975395439143a372a072a37143717031) = box27686_17_gram1248_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7632768186b963b996b8b39898b687a38173a3729671867163719731762132a0984084a787a380a3a27381732173a0738073975395439143a372a072a37143717031 box27686_17_gram1248_run0_eq (box27686_17_gram1248_run32_eq)

def box27686_17_gram1248 : Tree 12 := .close 33 0x7632768186b963b996b8b39898b687a38173a3729671867163719731762132a0984084a787a380a3a27381732173a0738073975395439143a372a072a37143717031
private theorem box27686_17_gram1248_checked : box27686_17_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1246_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1248_run (by decide +kernel)

def box27686_17_gram1246 : Tree 12 := .split 13 0x914364715341403143a76175957487a3a27387a175a154a1a371 3 7 (58072877636642) box27686_17_gram1247 box27686_17_gram1248
private theorem box27686_17_gram1246_checked : box27686_17_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1244_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1246_run box27686_17_gram1246_left_eq box27686_17_gram1246_right_eq box27686_17_gram1247_checked box27686_17_gram1248_checked

def box27686_17_gram1244 : Tree 12 := .split 29 0x64714231762160212130321061755031762121303210403197402130321043a761a587a32173a6537653a072635275a15471a371537143717031 1 10 (126368164543931) box27686_17_gram1245 box27686_17_gram1246
private theorem box27686_17_gram1244_checked : box27686_17_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1238_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1244_run box27686_17_gram1244_left_eq box27686_17_gram1244_right_eq box27686_17_gram1245_checked box27686_17_gram1246_checked

def box27686_17_gram1238 : Tree 12 := .split 11 0x3210527321303210213032102130321043a72173a371 1 7 (-34295154944767) box27686_17_gram1239 box27686_17_gram1244
private theorem box27686_17_gram1238_checked : box27686_17_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1228_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1238_run box27686_17_gram1238_left_eq box27686_17_gram1238_right_eq box27686_17_gram1239_checked box27686_17_gram1244_checked

def box27686_17_gram1228 : Tree 12 := .split 8 0x32105371637275a154a1a47121303210 3 7 (52111280490072) box27686_17_gram1229 box27686_17_gram1238
theorem box27686_17_gram1228_checked : box27686_17_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1228_run box27686_17_gram1228_left_eq box27686_17_gram1228_right_eq box27686_17_gram1229_checked box27686_17_gram1238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
