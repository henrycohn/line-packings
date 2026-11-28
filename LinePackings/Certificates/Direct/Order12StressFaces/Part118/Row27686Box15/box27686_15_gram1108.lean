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
private def box27686_15_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1107_left.bind (run row27686Orientation.signs 8 0x63525273537132102173637275a1a471))).map Grid.toRows)
private def box27686_15_gram1108_run0 : Option (Grid 12) := box27686_15_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1108_run0_eq : (box27686_15_gram1107_left.bind (run row27686Orientation.signs 8 0x63525273537132102173637275a1a471)) = box27686_15_gram1108_run0 := by decide +kernel

private theorem box27686_15_gram1108_run : box27686_15_gram1107_left.bind (run row27686Orientation.signs 8 0x63525273537132102173637275a1a471) = box27686_15_gram1108_run0 :=
  box27686_15_gram1108_run0_eq

private def box27686_15_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1108_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram1108_left : Option (Grid 12) := box27686_15_gram1108_leftRows.map Grid.ofRows
private theorem box27686_15_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1108_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1108_left := by decide +kernel

private def box27686_15_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1108_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram1108_right : Option (Grid 12) := box27686_15_gram1108_rightRows.map Grid.ofRows
private theorem box27686_15_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1108_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1108_right := by decide +kernel

private def box27686_15_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1108_left.bind (run row27686Orientation.signs 20 0x21303210213032106175217376212130321061a5a6212130321043a761a5a2732173a6537653a371))).map Grid.toRows)
private def box27686_15_gram1109_run0 : Option (Grid 12) := box27686_15_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1109_run0_eq : (box27686_15_gram1108_left.bind (run row27686Orientation.signs 20 0x21303210213032106175217376212130321061a5a6212130321043a761a5a2732173a6537653a371)) = box27686_15_gram1109_run0 := by decide +kernel

private theorem box27686_15_gram1109_run : box27686_15_gram1108_left.bind (run row27686Orientation.signs 20 0x21303210213032106175217376212130321061a5a6212130321043a761a5a2732173a6537653a371) = box27686_15_gram1109_run0 :=
  box27686_15_gram1109_run0_eq

private def box27686_15_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1109_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1109_left : Option (Grid 12) := box27686_15_gram1109_leftRows.map Grid.ofRows
private theorem box27686_15_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1109_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1109_left := by decide +kernel

private def box27686_15_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1109_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1109_right : Option (Grid 12) := box27686_15_gram1109_rightRows.map Grid.ofRows
private theorem box27686_15_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1109_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1109_right := by decide +kernel

private def box27686_15_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1109_left.bind (run row27686Orientation.signs 8 0x97319140827340319143437170317621))).map Grid.toRows)
private def box27686_15_gram1110_run0 : Option (Grid 12) := box27686_15_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1110_run0_eq : (box27686_15_gram1109_left.bind (run row27686Orientation.signs 8 0x97319140827340319143437170317621)) = box27686_15_gram1110_run0 := by decide +kernel

private theorem box27686_15_gram1110_run : box27686_15_gram1109_left.bind (run row27686Orientation.signs 8 0x97319140827340319143437170317621) = box27686_15_gram1110_run0 :=
  box27686_15_gram1110_run0_eq

private def box27686_15_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1110_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1110_left : Option (Grid 12) := box27686_15_gram1110_leftRows.map Grid.ofRows
private theorem box27686_15_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1110_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1110_left := by decide +kernel

private def box27686_15_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1110_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1110_right : Option (Grid 12) := box27686_15_gram1110_rightRows.map Grid.ofRows
private theorem box27686_15_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1110_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1110_right := by decide +kernel

private def box27686_15_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1110_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718671984084a76375617587a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1111_run0 : Option (Grid 12) := box27686_15_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1111_run0_eq : (box27686_15_gram1110_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718671984084a76375617587a380a3a07387a175a1a471a371)) = box27686_15_gram1111_run0 := by decide +kernel

private theorem box27686_15_gram1111_run : box27686_15_gram1110_left.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718671984084a76375617587a380a3a07387a175a1a471a371) = box27686_15_gram1111_run0 :=
  box27686_15_gram1111_run0_eq

def box27686_15_gram1111 : Tree 12 := .close 17 0x63b996b8b39898b696718671984084a76375617587a380a3a07387a175a1a471a371
private theorem box27686_15_gram1111_checked : box27686_15_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1111_run (by decide +kernel)

private def box27686_15_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1110_right.bind (run row27686Orientation.signs 32 0x7632763163b996b8b39898b696718621984086b998b682a38273817380739753954396718671547163715371826186217621984084a76175957487a380a3a273a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_15_gram1112_run0 : Option (Grid 12) := box27686_15_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1112_run0_eq : (box27686_15_gram1110_right.bind (run row27686Orientation.signs 32 0x7632763163b996b8b39898b696718621984086b998b682a38273817380739753954396718671547163715371826186217621984084a76175957487a380a3a273a073807387a175a154a182a1a471a371)) = box27686_15_gram1112_run0 := by decide +kernel

private def box27686_15_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1112_run0.bind (run row27686Orientation.signs 8 0x7632763163b996b8b39898b696718621))).map Grid.toRows)
private def box27686_15_gram1112_run32 : Option (Grid 12) := box27686_15_gram1112_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1112_run32_eq : (box27686_15_gram1112_run0.bind (run row27686Orientation.signs 8 0x7632763163b996b8b39898b696718621)) = box27686_15_gram1112_run32 := by decide +kernel

private theorem box27686_15_gram1112_run : box27686_15_gram1110_right.bind (run row27686Orientation.signs 40 0x7632763163b996b8b39898b696718621984086b998b682a38273817380739753954396718671547163715371826186217621984084a76175957487a380a3a273a073807387a175a154a182a1a471a371) = box27686_15_gram1112_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7632763163b996b8b39898b696718621984086b998b682a38273817380739753954396718671547163715371826186217621984084a76175957487a380a3a273a073807387a175a154a182a1a471a371 box27686_15_gram1112_run0_eq (box27686_15_gram1112_run32_eq)

def box27686_15_gram1112 : Tree 12 := .close 40 0x7632763163b996b8b39898b696718621984086b998b682a38273817380739753954396718671547163715371826186217621984084a76175957487a380a3a273a073807387a175a154a182a1a471a371
private theorem box27686_15_gram1112_checked : box27686_15_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1110_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1112_run (by decide +kernel)

def box27686_15_gram1110 : Tree 12 := .split 8 0x97319140827340319143437170317621 1 10 (125747291568416) box27686_15_gram1111 box27686_15_gram1112
private theorem box27686_15_gram1110_checked : box27686_15_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1109_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1110_run box27686_15_gram1110_left_eq box27686_15_gram1110_right_eq box27686_15_gram1111_checked box27686_15_gram1112_checked

private def box27686_15_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1109_right.bind (run row27686Orientation.signs 21 0x7621602121303210617575a321303210403197402130321043a72173a0736471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1113_run0 : Option (Grid 12) := box27686_15_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1113_run0_eq : (box27686_15_gram1109_right.bind (run row27686Orientation.signs 21 0x7621602121303210617575a321303210403197402130321043a72173a0736471a3715371437170317621)) = box27686_15_gram1113_run0 := by decide +kernel

private theorem box27686_15_gram1113_run : box27686_15_gram1109_right.bind (run row27686Orientation.signs 21 0x7621602121303210617575a321303210403197402130321043a72173a0736471a3715371437170317621) = box27686_15_gram1113_run0 :=
  box27686_15_gram1113_run0_eq

private def box27686_15_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1113_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1113_left : Option (Grid 12) := box27686_15_gram1113_leftRows.map Grid.ofRows
private theorem box27686_15_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1113_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1113_left := by decide +kernel

private def box27686_15_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1113_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1113_right : Option (Grid 12) := box27686_15_gram1113_rightRows.map Grid.ofRows
private theorem box27686_15_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1113_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1113_right := by decide +kernel

private def box27686_15_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1113_left.bind (run row27686Orientation.signs 19 0x63b8b39898b6867163719840964084a76475617587a380a387a175a164a154a1a371a621a021))).map Grid.toRows)
private def box27686_15_gram1114_run0 : Option (Grid 12) := box27686_15_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1114_run0_eq : (box27686_15_gram1113_left.bind (run row27686Orientation.signs 19 0x63b8b39898b6867163719840964084a76475617587a380a387a175a164a154a1a371a621a021)) = box27686_15_gram1114_run0 := by decide +kernel

private theorem box27686_15_gram1114_run : box27686_15_gram1113_left.bind (run row27686Orientation.signs 19 0x63b8b39898b6867163719840964084a76475617587a380a387a175a164a154a1a371a621a021) = box27686_15_gram1114_run0 :=
  box27686_15_gram1114_run0_eq

def box27686_15_gram1114 : Tree 12 := .close 19 0x63b8b39898b6867163719840964084a76475617587a380a387a175a164a154a1a371a621a021
private theorem box27686_15_gram1114_checked : box27686_15_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1113_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1114_run (by decide +kernel)

private def box27686_15_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1113_right.bind (run row27686Orientation.signs 25 0x526363b9b39898b698539640647585735273954386716471537140317621602143a76175957487a375a164a154a1a371a621))).map Grid.toRows)
private def box27686_15_gram1115_run0 : Option (Grid 12) := box27686_15_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1115_run0_eq : (box27686_15_gram1113_right.bind (run row27686Orientation.signs 25 0x526363b9b39898b698539640647585735273954386716471537140317621602143a76175957487a375a164a154a1a371a621)) = box27686_15_gram1115_run0 := by decide +kernel

private theorem box27686_15_gram1115_run : box27686_15_gram1113_right.bind (run row27686Orientation.signs 25 0x526363b9b39898b698539640647585735273954386716471537140317621602143a76175957487a375a164a154a1a371a621) = box27686_15_gram1115_run0 :=
  box27686_15_gram1115_run0_eq

def box27686_15_gram1115 : Tree 12 := .close 25 0x526363b9b39898b698539640647585735273954386716471537140317621602143a76175957487a375a164a154a1a371a621
private theorem box27686_15_gram1115_checked : box27686_15_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1113_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1115_run (by decide +kernel)

def box27686_15_gram1113 : Tree 12 := .split 21 0x7621602121303210617575a321303210403197402130321043a72173a0736471a3715371437170317621 1 10 (125747291568416) box27686_15_gram1114 box27686_15_gram1115
private theorem box27686_15_gram1113_checked : box27686_15_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1109_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1113_run box27686_15_gram1113_left_eq box27686_15_gram1113_right_eq box27686_15_gram1114_checked box27686_15_gram1115_checked

def box27686_15_gram1109 : Tree 12 := .split 20 0x21303210213032106175217376212130321061a5a6212130321043a761a5a2732173a6537653a371 1 7 (-33254500174424) box27686_15_gram1110 box27686_15_gram1113
private theorem box27686_15_gram1109_checked : box27686_15_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1108_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1109_run box27686_15_gram1109_left_eq box27686_15_gram1109_right_eq box27686_15_gram1110_checked box27686_15_gram1113_checked

private def box27686_15_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1108_right.bind (run row27686Orientation.signs 20 0x61a5a62161a5a273a62161a5a62121303210a273765363522130321043a761a552732173a653a371))).map Grid.toRows)
private def box27686_15_gram1116_run0 : Option (Grid 12) := box27686_15_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1116_run0_eq : (box27686_15_gram1108_right.bind (run row27686Orientation.signs 20 0x61a5a62161a5a273a62161a5a62121303210a273765363522130321043a761a552732173a653a371)) = box27686_15_gram1116_run0 := by decide +kernel

private theorem box27686_15_gram1116_run : box27686_15_gram1108_right.bind (run row27686Orientation.signs 20 0x61a5a62161a5a273a62161a5a62121303210a273765363522130321043a761a552732173a653a371) = box27686_15_gram1116_run0 :=
  box27686_15_gram1116_run0_eq

private def box27686_15_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1116_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1116_left : Option (Grid 12) := box27686_15_gram1116_leftRows.map Grid.ofRows
private theorem box27686_15_gram1116_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1116_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1116_left := by decide +kernel

private def box27686_15_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1116_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1116_right : Option (Grid 12) := box27686_15_gram1116_rightRows.map Grid.ofRows
private theorem box27686_15_gram1116_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1116_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1116_right := by decide +kernel

private def box27686_15_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1116_left.bind (run row27686Orientation.signs 19 0x7621617582732173973176219140321021734031321087a321739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_15_gram1117_run0 : Option (Grid 12) := box27686_15_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1117_run0_eq : (box27686_15_gram1116_left.bind (run row27686Orientation.signs 19 0x7621617582732173973176219140321021734031321087a321739143a07275a1a37143717031)) = box27686_15_gram1117_run0 := by decide +kernel

private theorem box27686_15_gram1117_run : box27686_15_gram1116_left.bind (run row27686Orientation.signs 19 0x7621617582732173973176219140321021734031321087a321739143a07275a1a37143717031) = box27686_15_gram1117_run0 :=
  box27686_15_gram1117_run0_eq

private def box27686_15_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1117_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1117_left : Option (Grid 12) := box27686_15_gram1117_leftRows.map Grid.ofRows
private theorem box27686_15_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1117_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1117_left := by decide +kernel

private def box27686_15_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1117_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1117_right : Option (Grid 12) := box27686_15_gram1117_rightRows.map Grid.ofRows
private theorem box27686_15_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1117_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1117_right := by decide +kernel

private def box27686_15_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1117_left.bind (run row27686Orientation.signs 17 0x826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1118_run0 : Option (Grid 12) := box27686_15_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1118_run0_eq : (box27686_15_gram1117_left.bind (run row27686Orientation.signs 17 0x826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371)) = box27686_15_gram1118_run0 := by decide +kernel

private theorem box27686_15_gram1118_run : box27686_15_gram1117_left.bind (run row27686Orientation.signs 17 0x826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371) = box27686_15_gram1118_run0 :=
  box27686_15_gram1118_run0_eq

def box27686_15_gram1118 : Tree 12 := .close 17 0x826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371
private theorem box27686_15_gram1118_checked : box27686_15_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1117_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1118_run (by decide +kernel)

private def box27686_15_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1117_right.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b696718621984086b998b681738073975395439671547163715371826170518621984084a76175957487a382a380a3a273a0738073507387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_15_gram1119_run0 : Option (Grid 12) := box27686_15_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1119_run0_eq : (box27686_15_gram1117_right.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b696718621984086b998b681738073975395439671547163715371826170518621984084a76175957487a382a380a3a273a0738073507387a175a154a182a1a471a371)) = box27686_15_gram1119_run0 := by decide +kernel

private def box27686_15_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1119_run0.bind (run row27686Orientation.signs 23 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b69671))).map Grid.toRows)
private def box27686_15_gram1119_run32 : Option (Grid 12) := box27686_15_gram1119_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1119_run32_eq : (box27686_15_gram1119_run0.bind (run row27686Orientation.signs 23 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b69671)) = box27686_15_gram1119_run32 := by decide +kernel

private theorem box27686_15_gram1119_run : box27686_15_gram1117_right.bind (run row27686Orientation.signs 55 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b696718621984086b998b681738073975395439671547163715371826170518621984084a76175957487a382a380a3a273a0738073507387a175a154a182a1a471a371) = box27686_15_gram1119_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b696718621984086b998b681738073975395439671547163715371826170518621984084a76175957487a382a380a3a273a0738073507387a175a154a182a1a471a371 box27686_15_gram1119_run0_eq (box27686_15_gram1119_run32_eq)

def box27686_15_gram1119 : Tree 12 := .close 55 0x218661a5a6858675617587a385a375a382a381a38573a2738173a38287327632826186b963b996b8b39898b696718621984086b998b681738073975395439671547163715371826170518621984084a76175957487a382a380a3a273a0738073507387a175a154a182a1a471a371
private theorem box27686_15_gram1119_checked : box27686_15_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1117_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1119_run (by decide +kernel)

def box27686_15_gram1117 : Tree 12 := .split 19 0x7621617582732173973176219140321021734031321087a321739143a07275a1a37143717031 1 10 (125747291568416) box27686_15_gram1118 box27686_15_gram1119
private theorem box27686_15_gram1117_checked : box27686_15_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1116_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1117_run box27686_15_gram1117_left_eq box27686_15_gram1117_right_eq box27686_15_gram1118_checked box27686_15_gram1119_checked

private def box27686_15_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1116_right.bind (run row27686Orientation.signs 26 0x213032108671647176216021213032106175762121303210617540312130321043a78273217387a175a15471a371437170317621))).map Grid.toRows)
private def box27686_15_gram1120_run0 : Option (Grid 12) := box27686_15_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1120_run0_eq : (box27686_15_gram1116_right.bind (run row27686Orientation.signs 26 0x213032108671647176216021213032106175762121303210617540312130321043a78273217387a175a15471a371437170317621)) = box27686_15_gram1120_run0 := by decide +kernel

private theorem box27686_15_gram1120_run : box27686_15_gram1116_right.bind (run row27686Orientation.signs 26 0x213032108671647176216021213032106175762121303210617540312130321043a78273217387a175a15471a371437170317621) = box27686_15_gram1120_run0 :=
  box27686_15_gram1120_run0_eq

private def box27686_15_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1120_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1120_left : Option (Grid 12) := box27686_15_gram1120_leftRows.map Grid.ofRows
private theorem box27686_15_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1120_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1120_left := by decide +kernel

private def box27686_15_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1120_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1120_right : Option (Grid 12) := box27686_15_gram1120_rightRows.map Grid.ofRows
private theorem box27686_15_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1120_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1120_right := by decide +kernel

private def box27686_15_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1120_left.bind (run row27686Orientation.signs 23 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a164a154a1a371a621))).map Grid.toRows)
private def box27686_15_gram1121_run0 : Option (Grid 12) := box27686_15_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1121_run0_eq : (box27686_15_gram1120_left.bind (run row27686Orientation.signs 23 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a164a154a1a371a621)) = box27686_15_gram1121_run0 := by decide +kernel

private theorem box27686_15_gram1121_run : box27686_15_gram1120_left.bind (run row27686Orientation.signs 23 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a164a154a1a371a621) = box27686_15_gram1121_run0 :=
  box27686_15_gram1121_run0_eq

def box27686_15_gram1121 : Tree 12 := .close 23 0x7632763163b996b8b39898b6867163719840964084a76475617587a380a3a073807387a175a164a154a1a371a621
private theorem box27686_15_gram1121_checked : box27686_15_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1121_run (by decide +kernel)

private def box27686_15_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1120_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b68173807384a287a18261862198409640647582a38273817380736471637153718261423140317621602184a743a742a7617587a3a27387a175a164a154a1a671a471a371))).map Grid.toRows)
private def box27686_15_gram1122_run0 : Option (Grid 12) := box27686_15_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1122_run0_eq : (box27686_15_gram1120_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b68173807384a287a18261862198409640647582a38273817380736471637153718261423140317621602184a743a742a7617587a3a27387a175a164a154a1a671a471a371)) = box27686_15_gram1122_run0 := by decide +kernel

private def box27686_15_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1122_run0.bind (run row27686Orientation.signs 22 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b681738073))).map Grid.toRows)
private def box27686_15_gram1122_run32 : Option (Grid 12) := box27686_15_gram1122_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1122_run32_eq : (box27686_15_gram1122_run0.bind (run row27686Orientation.signs 22 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b681738073)) = box27686_15_gram1122_run32 := by decide +kernel

private theorem box27686_15_gram1122_run : box27686_15_gram1120_right.bind (run row27686Orientation.signs 54 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b68173807384a287a18261862198409640647582a38273817380736471637153718261423140317621602184a743a742a7617587a3a27387a175a164a154a1a671a471a371) = box27686_15_gram1122_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b68173807384a287a18261862198409640647582a38273817380736471637153718261423140317621602184a743a742a7617587a3a27387a175a164a154a1a671a471a371 box27686_15_gram1122_run0_eq (box27686_15_gram1122_run32_eq)

def box27686_15_gram1122 : Tree 12 := .close 54 0xa273a263a653a382a6326371826186b963b996b8b39898b6617576328621984096b863b8b39898b68173807384a287a18261862198409640647582a38273817380736471637153718261423140317621602184a743a742a7617587a3a27387a175a164a154a1a671a471a371
private theorem box27686_15_gram1122_checked : box27686_15_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1120_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1122_run (by decide +kernel)

def box27686_15_gram1120 : Tree 12 := .split 26 0x213032108671647176216021213032106175762121303210617540312130321043a78273217387a175a15471a371437170317621 1 10 (125747291568416) box27686_15_gram1121 box27686_15_gram1122
private theorem box27686_15_gram1120_checked : box27686_15_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1116_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1120_run box27686_15_gram1120_left_eq box27686_15_gram1120_right_eq box27686_15_gram1121_checked box27686_15_gram1122_checked

def box27686_15_gram1116 : Tree 12 := .split 20 0x61a5a62161a5a273a62161a5a62121303210a273765363522130321043a761a552732173a653a371 1 7 (-33254500174424) box27686_15_gram1117 box27686_15_gram1120
private theorem box27686_15_gram1116_checked : box27686_15_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1108_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1116_run box27686_15_gram1116_left_eq box27686_15_gram1116_right_eq box27686_15_gram1117_checked box27686_15_gram1120_checked

def box27686_15_gram1108 : Tree 12 := .split 8 0x63525273537132102173637275a1a471 3 7 (51371721832347) box27686_15_gram1109 box27686_15_gram1116
theorem box27686_15_gram1108_checked : box27686_15_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1107_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1108_run box27686_15_gram1108_left_eq box27686_15_gram1108_right_eq box27686_15_gram1109_checked box27686_15_gram1116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
