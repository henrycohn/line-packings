module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram870_right.bind (run row27686Orientation.signs 30 0x21303210217376327132632121303210217321303210217321303210217361522130321052732173765353712130632032102173607275a170313210))).map Grid.toRows)
private def box27686_26_gram918_run0 : Option (Grid 12) := box27686_26_gram918_run0Rows.map Grid.ofRows
private theorem box27686_26_gram918_run0_eq : (box27686_26_gram870_right.bind (run row27686Orientation.signs 30 0x21303210217376327132632121303210217321303210217321303210217361522130321052732173765353712130632032102173607275a170313210)) = box27686_26_gram918_run0 := by decide +kernel

private theorem box27686_26_gram918_run : box27686_26_gram870_right.bind (run row27686Orientation.signs 30 0x21303210217376327132632121303210217321303210217321303210217361522130321052732173765353712130632032102173607275a170313210) = box27686_26_gram918_run0 :=
  box27686_26_gram918_run0_eq

private def box27686_26_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram918_run0 0 0 1 10 (132627143010342) false).map Grid.toRows)
private def box27686_26_gram918_left : Option (Grid 12) := box27686_26_gram918_leftRows.map Grid.ofRows
private theorem box27686_26_gram918_left_eq : splitChild? row27686Orientation.signs box27686_26_gram918_run0 0 0 1 10 (132627143010342) false = box27686_26_gram918_left := by decide +kernel

private def box27686_26_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram918_run0 0 0 1 10 (132627143010342) true).map Grid.toRows)
private def box27686_26_gram918_right : Option (Grid 12) := box27686_26_gram918_rightRows.map Grid.ofRows
private theorem box27686_26_gram918_right_eq : splitChild? row27686Orientation.signs box27686_26_gram918_run0 0 0 1 10 (132627143010342) true = box27686_26_gram918_right := by decide +kernel

private def box27686_26_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram918_left.bind (run row27686Orientation.signs 9 0x61a5a6216175a27387a175a1a471a3717621))).map Grid.toRows)
private def box27686_26_gram919_run0 : Option (Grid 12) := box27686_26_gram919_run0Rows.map Grid.ofRows
private theorem box27686_26_gram919_run0_eq : (box27686_26_gram918_left.bind (run row27686Orientation.signs 9 0x61a5a6216175a27387a175a1a471a3717621)) = box27686_26_gram919_run0 := by decide +kernel

private theorem box27686_26_gram919_run : box27686_26_gram918_left.bind (run row27686Orientation.signs 9 0x61a5a6216175a27387a175a1a471a3717621) = box27686_26_gram919_run0 :=
  box27686_26_gram919_run0_eq

private def box27686_26_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram919_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram919_left : Option (Grid 12) := box27686_26_gram919_leftRows.map Grid.ofRows
private theorem box27686_26_gram919_left_eq : splitChild? row27686Orientation.signs box27686_26_gram919_run0 0 0 3 7 (8315320747142) false = box27686_26_gram919_left := by decide +kernel

private def box27686_26_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram919_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram919_right : Option (Grid 12) := box27686_26_gram919_rightRows.map Grid.ofRows
private theorem box27686_26_gram919_right_eq : splitChild? row27686Orientation.signs box27686_26_gram919_run0 0 0 3 7 (8315320747142) true = box27686_26_gram919_right := by decide +kernel

private def box27686_26_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram919_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686739853964395436372647154715371437176217321632121309610321061a564756175957487a375a38573217391436072713264a1a47164715471a37153714371a621762173212130321043a787a375a3a27321737132a37153719731))).map Grid.toRows)
private def box27686_26_gram920_run0 : Option (Grid 12) := box27686_26_gram920_run0Rows.map Grid.ofRows
private theorem box27686_26_gram920_run0_eq : (box27686_26_gram919_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686739853964395436372647154715371437176217321632121309610321061a564756175957487a375a38573217391436072713264a1a47164715471a37153714371a621762173212130321043a787a375a3a27321737132a37153719731)) = box27686_26_gram920_run0 := by decide +kernel

private def box27686_26_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram920_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6867398539643954363726471547153714371762173216321213096103210))).map Grid.toRows)
private def box27686_26_gram920_run32 : Option (Grid 12) := box27686_26_gram920_run32Rows.map Grid.ofRows
private theorem box27686_26_gram920_run32_eq : (box27686_26_gram920_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6867398539643954363726471547153714371762173216321213096103210)) = box27686_26_gram920_run32 := by decide +kernel

private theorem box27686_26_gram920_run : box27686_26_gram919_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b686739853964395436372647154715371437176217321632121309610321061a564756175957487a375a38573217391436072713264a1a47164715471a37153714371a621762173212130321043a787a375a3a27321737132a37153719731) = box27686_26_gram920_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b686739853964395436372647154715371437176217321632121309610321061a564756175957487a375a38573217391436072713264a1a47164715471a37153714371a621762173212130321043a787a375a3a27321737132a37153719731 box27686_26_gram920_run0_eq (box27686_26_gram920_run32_eq)

def box27686_26_gram920 : Tree 12 := .close 51 0x63b996b8b39898b686739853964395436372647154715371437176217321632121309610321061a564756175957487a375a38573217391436072713264a1a47164715471a37153714371a621762173212130321043a787a375a3a27321737132a37153719731
private theorem box27686_26_gram920_checked : box27686_26_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram919_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram920_run (by decide +kernel)

private def box27686_26_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram919_right.bind (run row27686Orientation.signs 9 0x91404031a621437121303210713243a72173))).map Grid.toRows)
private def box27686_26_gram921_run0 : Option (Grid 12) := box27686_26_gram921_run0Rows.map Grid.ofRows
private theorem box27686_26_gram921_run0_eq : (box27686_26_gram919_right.bind (run row27686Orientation.signs 9 0x91404031a621437121303210713243a72173)) = box27686_26_gram921_run0 := by decide +kernel

private theorem box27686_26_gram921_run : box27686_26_gram919_right.bind (run row27686Orientation.signs 9 0x91404031a621437121303210713243a72173) = box27686_26_gram921_run0 :=
  box27686_26_gram921_run0_eq

private def box27686_26_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram921_run0 0 0 1 7 (-42349695478235) false).map Grid.toRows)
private def box27686_26_gram921_left : Option (Grid 12) := box27686_26_gram921_leftRows.map Grid.ofRows
private theorem box27686_26_gram921_left_eq : splitChild? row27686Orientation.signs box27686_26_gram921_run0 0 0 1 7 (-42349695478235) false = box27686_26_gram921_left := by decide +kernel

private def box27686_26_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram921_run0 0 0 1 7 (-42349695478235) true).map Grid.toRows)
private def box27686_26_gram921_right : Option (Grid 12) := box27686_26_gram921_rightRows.map Grid.ofRows
private theorem box27686_26_gram921_right_eq : splitChild? row27686Orientation.signs box27686_26_gram921_run0 0 0 1 7 (-42349695478235) true = box27686_26_gram921_right := by decide +kernel

private def box27686_26_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram921_left.bind (run row27686Orientation.signs 27 0xa974607276325371973163216021914061a582734031a621957487a375a3a273a073914375a164a1a47164715471a371437170317621))).map Grid.toRows)
private def box27686_26_gram922_run0 : Option (Grid 12) := box27686_26_gram922_run0Rows.map Grid.ofRows
private theorem box27686_26_gram922_run0_eq : (box27686_26_gram921_left.bind (run row27686Orientation.signs 27 0xa974607276325371973163216021914061a582734031a621957487a375a3a273a073914375a164a1a47164715471a371437170317621)) = box27686_26_gram922_run0 := by decide +kernel

private theorem box27686_26_gram922_run : box27686_26_gram921_left.bind (run row27686Orientation.signs 27 0xa974607276325371973163216021914061a582734031a621957487a375a3a273a073914375a164a1a47164715471a371437170317621) = box27686_26_gram922_run0 :=
  box27686_26_gram922_run0_eq

private def box27686_26_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram922_run0 0 0 1 10 (125427961501279) false).map Grid.toRows)
private def box27686_26_gram922_left : Option (Grid 12) := box27686_26_gram922_leftRows.map Grid.ofRows
private theorem box27686_26_gram922_left_eq : splitChild? row27686Orientation.signs box27686_26_gram922_run0 0 0 1 10 (125427961501279) false = box27686_26_gram922_left := by decide +kernel

private def box27686_26_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram922_run0 0 0 1 10 (125427961501279) true).map Grid.toRows)
private def box27686_26_gram922_right : Option (Grid 12) := box27686_26_gram922_rightRows.map Grid.ofRows
private theorem box27686_26_gram922_right_eq : splitChild? row27686Orientation.signs box27686_26_gram922_run0 0 0 1 10 (125427961501279) true = box27686_26_gram922_right := by decide +kernel

private def box27686_26_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram922_left.bind (run row27686Orientation.signs 30 0x87617641649086b996b898b661a590a38173967186716471a6217621a940984084a761a5647587a390a380a3807387a175a154a1a471a371a621a021))).map Grid.toRows)
private def box27686_26_gram923_run0 : Option (Grid 12) := box27686_26_gram923_run0Rows.map Grid.ofRows
private theorem box27686_26_gram923_run0_eq : (box27686_26_gram922_left.bind (run row27686Orientation.signs 30 0x87617641649086b996b898b661a590a38173967186716471a6217621a940984084a761a5647587a390a380a3807387a175a154a1a471a371a621a021)) = box27686_26_gram923_run0 := by decide +kernel

private theorem box27686_26_gram923_run : box27686_26_gram922_left.bind (run row27686Orientation.signs 30 0x87617641649086b996b898b661a590a38173967186716471a6217621a940984084a761a5647587a390a380a3807387a175a154a1a471a371a621a021) = box27686_26_gram923_run0 :=
  box27686_26_gram923_run0_eq

def box27686_26_gram923 : Tree 12 := .close 30 0x87617641649086b996b898b661a590a38173967186716471a6217621a940984084a761a5647587a390a380a3807387a175a154a1a471a371a621a021
private theorem box27686_26_gram923_checked : box27686_26_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram922_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram923_run (by decide +kernel)

private def box27686_26_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram922_right.bind (run row27686Orientation.signs 32 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a3857382739853954396716471547153719731a62186217621a02160216490a94096409540914061a56475617587a375a390a38573a273507387a175a154a182a1a471a371a621a021))).map Grid.toRows)
private def box27686_26_gram924_run0 : Option (Grid 12) := box27686_26_gram924_run0Rows.map Grid.ofRows
private theorem box27686_26_gram924_run0_eq : (box27686_26_gram922_right.bind (run row27686Orientation.signs 32 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a3857382739853954396716471547153719731a62186217621a02160216490a94096409540914061a56475617587a375a390a38573a273507387a175a154a182a1a471a371a621a021)) = box27686_26_gram924_run0 := by decide +kernel

private def box27686_26_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram924_run0.bind (run row27686Orientation.signs 19 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a38573827398539543))).map Grid.toRows)
private def box27686_26_gram924_run32 : Option (Grid 12) := box27686_26_gram924_run32Rows.map Grid.ofRows
private theorem box27686_26_gram924_run32_eq : (box27686_26_gram924_run0.bind (run row27686Orientation.signs 19 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a38573827398539543)) = box27686_26_gram924_run32 := by decide +kernel

private theorem box27686_26_gram924_run : box27686_26_gram922_right.bind (run row27686Orientation.signs 51 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a3857382739853954396716471547153719731a62186217621a02160216490a94096409540914061a56475617587a375a390a38573a273507387a175a154a182a1a471a371a621a021) = box27686_26_gram924_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a3857382739853954396716471547153719731a62186217621a02160216490a94096409540914061a56475617587a375a390a38573a273507387a175a154a182a1a471a371a621a021 box27686_26_gram924_run0_eq (box27686_26_gram924_run32_eq)

def box27686_26_gram924 : Tree 12 := .close 51 0x5362537163b996b8b39898b6527398538621964086b998b661a575a390a3857382739853954396716471547153719731a62186217621a02160216490a94096409540914061a56475617587a375a390a38573a273507387a175a154a182a1a471a371a621a021
private theorem box27686_26_gram924_checked : box27686_26_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram922_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram924_run (by decide +kernel)

def box27686_26_gram922 : Tree 12 := .split 27 0xa974607276325371973163216021914061a582734031a621957487a375a3a273a073914375a164a1a47164715471a371437170317621 1 10 (125427961501279) box27686_26_gram923 box27686_26_gram924
private theorem box27686_26_gram922_checked : box27686_26_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram921_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram922_run box27686_26_gram922_left_eq box27686_26_gram922_right_eq box27686_26_gram923_checked box27686_26_gram924_checked

private def box27686_26_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram921_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3b193b783217350739143b1627632713270325471a3715371437140317621a32173216321502121303210617575a3a27352732173a37153714371973176217321))).map Grid.toRows)
private def box27686_26_gram925_run0 : Option (Grid 12) := box27686_26_gram925_run0Rows.map Grid.ofRows
private theorem box27686_26_gram925_run0_eq : (box27686_26_gram921_right.bind (run row27686Orientation.signs 32 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3b193b783217350739143b1627632713270325471a3715371437140317621a32173216321502121303210617575a3a27352732173a37153714371973176217321)) = box27686_26_gram925_run0 := by decide +kernel

private def box27686_26_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram925_run0.bind (run row27686Orientation.signs 20 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3))).map Grid.toRows)
private def box27686_26_gram925_run32 : Option (Grid 12) := box27686_26_gram925_run32Rows.map Grid.ofRows
private theorem box27686_26_gram925_run32_eq : (box27686_26_gram925_run0.bind (run row27686Orientation.signs 20 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3)) = box27686_26_gram925_run32 := by decide +kernel

private theorem box27686_26_gram925_run : box27686_26_gram921_right.bind (run row27686Orientation.signs 52 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3b193b783217350739143b1627632713270325471a3715371437140317621a32173216321502121303210617575a3a27352732173a37153714371973176217321) = box27686_26_gram925_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3b193b783217350739143b1627632713270325471a3715371437140317621a32173216321502121303210617575a3a27352732173a37153714371973176217321 box27686_26_gram925_run0_eq (box27686_26_gram925_run32_eq)

def box27686_26_gram925 : Tree 12 := .close 52 0xb265b593b28382735273954387a1b5715471b3715371437195403210b1766175b794957487a375a3b193b783217350739143b1627632713270325471a3715371437140317621a32173216321502121303210617575a3a27352732173a37153714371973176217321
private theorem box27686_26_gram925_checked : box27686_26_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram921_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram925_run (by decide +kernel)

def box27686_26_gram921 : Tree 12 := .split 9 0x91404031a621437121303210713243a72173 1 7 (-42349695478235) box27686_26_gram922 box27686_26_gram925
private theorem box27686_26_gram921_checked : box27686_26_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram919_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram921_run box27686_26_gram921_left_eq box27686_26_gram921_right_eq box27686_26_gram922_checked box27686_26_gram925_checked

def box27686_26_gram919 : Tree 12 := .split 9 0x61a5a6216175a27387a175a1a471a3717621 3 7 (8315320747142) box27686_26_gram920 box27686_26_gram921
private theorem box27686_26_gram919_checked : box27686_26_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram919_run box27686_26_gram919_left_eq box27686_26_gram919_right_eq box27686_26_gram920_checked box27686_26_gram921_checked

private def box27686_26_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram918_right.bind (run row27686Orientation.signs 27 0xb79475a353719731a940914061a5a0314031a62143a76175a97475a3b783a273a073713287a1a471a371537197317031762121303210))).map Grid.toRows)
private def box27686_26_gram926_run0 : Option (Grid 12) := box27686_26_gram926_run0Rows.map Grid.ofRows
private theorem box27686_26_gram926_run0_eq : (box27686_26_gram918_right.bind (run row27686Orientation.signs 27 0xb79475a353719731a940914061a5a0314031a62143a76175a97475a3b783a273a073713287a1a471a371537197317031762121303210)) = box27686_26_gram926_run0 := by decide +kernel

private theorem box27686_26_gram926_run : box27686_26_gram918_right.bind (run row27686Orientation.signs 27 0xb79475a353719731a940914061a5a0314031a62143a76175a97475a3b783a273a073713287a1a471a371537197317031762121303210) = box27686_26_gram926_run0 :=
  box27686_26_gram926_run0_eq

private def box27686_26_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram926_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram926_left : Option (Grid 12) := box27686_26_gram926_leftRows.map Grid.ofRows
private theorem box27686_26_gram926_left_eq : splitChild? row27686Orientation.signs box27686_26_gram926_run0 0 0 3 7 (8315320747142) false = box27686_26_gram926_left := by decide +kernel

private def box27686_26_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram926_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram926_right : Option (Grid 12) := box27686_26_gram926_rightRows.map Grid.ofRows
private theorem box27686_26_gram926_right_eq : splitChild? row27686Orientation.signs box27686_26_gram926_run0 0 0 3 7 (8315320747142) true = box27686_26_gram926_right := by decide +kernel

private def box27686_26_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram926_left.bind (run row27686Orientation.signs 32 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a17321739143b16276327132a371537143719731a621762173216321914021303210b3a8b26587a375a352a390a3b783b573a273a1732173a07371327032a3715371))).map Grid.toRows)
private def box27686_26_gram927_run0 : Option (Grid 12) := box27686_26_gram927_run0Rows.map Grid.ofRows
private theorem box27686_26_gram927_run0_eq : (box27686_26_gram926_left.bind (run row27686Orientation.signs 32 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a17321739143b16276327132a371537143719731a621762173216321914021303210b3a8b26587a375a352a390a3b783b573a273a1732173a07371327032a3715371)) = box27686_26_gram927_run0 := by decide +kernel

private def box27686_26_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram927_run0.bind (run row27686Orientation.signs 20 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a173))).map Grid.toRows)
private def box27686_26_gram927_run32 : Option (Grid 12) := box27686_26_gram927_run32Rows.map Grid.ofRows
private theorem box27686_26_gram927_run32_eq : (box27686_26_gram927_run0.bind (run row27686Orientation.signs 20 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a173)) = box27686_26_gram927_run32 := by decide +kernel

private theorem box27686_26_gram927_run : box27686_26_gram926_left.bind (run row27686Orientation.signs 52 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a17321739143b16276327132a371537143719731a621762173216321914021303210b3a8b26587a375a352a390a3b783b573a273a1732173a07371327032a3715371) = box27686_26_gram927_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a17321739143b16276327132a371537143719731a621762173216321914021303210b3a8b26587a375a352a390a3b783b573a273a1732173a07371327032a3715371 box27686_26_gram927_run0_eq (box27686_26_gram927_run32_eq)

def box27686_26_gram927 : Tree 12 := .close 52 0xb162b132b281b371b26121303210b17661a56175b265b79475a352a3b193b573a27382735273a17321739143b16276327132a371537143719731a621762173216321914021303210b3a8b26587a375a352a390a3b783b573a273a1732173a07371327032a3715371
private theorem box27686_26_gram927_checked : box27686_26_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram927_run (by decide +kernel)

private def box27686_26_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram926_right.bind (run row27686Orientation.signs 21 0xb265b57360525021a940914082735273713282a14231503140312130321043a7637587a375a3b7832173))).map Grid.toRows)
private def box27686_26_gram928_run0 : Option (Grid 12) := box27686_26_gram928_run0Rows.map Grid.ofRows
private theorem box27686_26_gram928_run0_eq : (box27686_26_gram926_right.bind (run row27686Orientation.signs 21 0xb265b57360525021a940914082735273713282a14231503140312130321043a7637587a375a3b7832173)) = box27686_26_gram928_run0 := by decide +kernel

private theorem box27686_26_gram928_run : box27686_26_gram926_right.bind (run row27686Orientation.signs 21 0xb265b57360525021a940914082735273713282a14231503140312130321043a7637587a375a3b7832173) = box27686_26_gram928_run0 :=
  box27686_26_gram928_run0_eq

private def box27686_26_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram928_run0 0 0 1 7 (-42349695478235) false).map Grid.toRows)
private def box27686_26_gram928_left : Option (Grid 12) := box27686_26_gram928_leftRows.map Grid.ofRows
private theorem box27686_26_gram928_left_eq : splitChild? row27686Orientation.signs box27686_26_gram928_run0 0 0 1 7 (-42349695478235) false = box27686_26_gram928_left := by decide +kernel

private def box27686_26_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram928_run0 0 0 1 7 (-42349695478235) true).map Grid.toRows)
private def box27686_26_gram928_right : Option (Grid 12) := box27686_26_gram928_rightRows.map Grid.ofRows
private theorem box27686_26_gram928_right_eq : splitChild? row27686Orientation.signs box27686_26_gram928_run0 0 0 1 7 (-42349695478235) true = box27686_26_gram928_right := by decide +kernel

private def box27686_26_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram928_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a3857382738173985395436471547153714031a6218621762160216490a940961064756175957487a375a390a385738173a073914360726432a47164715471a3715371437170317621))).map Grid.toRows)
private def box27686_26_gram929_run0 : Option (Grid 12) := box27686_26_gram929_run0Rows.map Grid.ofRows
private theorem box27686_26_gram929_run0_eq : (box27686_26_gram928_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a3857382738173985395436471547153714031a6218621762160216490a940961064756175957487a375a390a385738173a073914360726432a47164715471a3715371437170317621)) = box27686_26_gram929_run0 := by decide +kernel

private def box27686_26_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram929_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a38573827381739853))).map Grid.toRows)
private def box27686_26_gram929_run32 : Option (Grid 12) := box27686_26_gram929_run32Rows.map Grid.ofRows
private theorem box27686_26_gram929_run32_eq : (box27686_26_gram929_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a38573827381739853)) = box27686_26_gram929_run32 := by decide +kernel

private theorem box27686_26_gram929_run : box27686_26_gram928_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a3857382738173985395436471547153714031a6218621762160216490a940961064756175957487a375a390a385738173a073914360726432a47164715471a3715371437170317621) = box27686_26_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a3857382738173985395436471547153714031a6218621762160216490a940961064756175957487a375a390a385738173a073914360726432a47164715471a3715371437170317621 box27686_26_gram929_run0_eq (box27686_26_gram929_run32_eq)

def box27686_26_gram929 : Tree 12 := .close 53 0x63b996b8b39898b6637598539543547186217621964086b998b661a5617575a390a3857382738173985395436471547153714031a6218621762160216490a940961064756175957487a375a390a385738173a073914360726432a47164715471a3715371437170317621
private theorem box27686_26_gram929_checked : box27686_26_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram928_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram929_run (by decide +kernel)

private def box27686_26_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram928_right.bind (run row27686Orientation.signs 32 0xb265b593b2835273954382a1b5715471b37195403210b17661a56175b794957475a3b783a1732173a653b1536372b162763287a15471a37163715371437197317621))).map Grid.toRows)
private def box27686_26_gram930_run0 : Option (Grid 12) := box27686_26_gram930_run0Rows.map Grid.ofRows
private theorem box27686_26_gram930_run0_eq : (box27686_26_gram928_right.bind (run row27686Orientation.signs 32 0xb265b593b2835273954382a1b5715471b37195403210b17661a56175b794957475a3b783a1732173a653b1536372b162763287a15471a37163715371437197317621)) = box27686_26_gram930_run0 := by decide +kernel

private def box27686_26_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram930_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_26_gram930_run32 : Option (Grid 12) := box27686_26_gram930_run32Rows.map Grid.ofRows
private theorem box27686_26_gram930_run32_eq : (box27686_26_gram930_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_26_gram930_run32 := by decide +kernel

private theorem box27686_26_gram930_run : box27686_26_gram928_right.bind (run row27686Orientation.signs 33 0xb265b593b2835273954382a1b5715471b37195403210b17661a56175b794957475a3b783a1732173a653b1536372b162763287a15471a37163715371437197317621) = box27686_26_gram930_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b593b2835273954382a1b5715471b37195403210b17661a56175b794957475a3b783a1732173a653b1536372b162763287a15471a37163715371437197317621 box27686_26_gram930_run0_eq (box27686_26_gram930_run32_eq)

def box27686_26_gram930 : Tree 12 := .close 33 0xb265b593b2835273954382a1b5715471b37195403210b17661a56175b794957475a3b783a1732173a653b1536372b162763287a15471a37163715371437197317621
private theorem box27686_26_gram930_checked : box27686_26_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram928_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram930_run (by decide +kernel)

def box27686_26_gram928 : Tree 12 := .split 21 0xb265b57360525021a940914082735273713282a14231503140312130321043a7637587a375a3b7832173 1 7 (-42349695478235) box27686_26_gram929 box27686_26_gram930
private theorem box27686_26_gram928_checked : box27686_26_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram926_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram928_run box27686_26_gram928_left_eq box27686_26_gram928_right_eq box27686_26_gram929_checked box27686_26_gram930_checked

def box27686_26_gram926 : Tree 12 := .split 27 0xb79475a353719731a940914061a5a0314031a62143a76175a97475a3b783a273a073713287a1a471a371537197317031762121303210 3 7 (8315320747142) box27686_26_gram927 box27686_26_gram928
private theorem box27686_26_gram926_checked : box27686_26_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram918_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram926_run box27686_26_gram926_left_eq box27686_26_gram926_right_eq box27686_26_gram927_checked box27686_26_gram928_checked

def box27686_26_gram918 : Tree 12 := .split 30 0x21303210217376327132632121303210217321303210217321303210217361522130321052732173765353712130632032102173607275a170313210 1 10 (132627143010342) box27686_26_gram919 box27686_26_gram926
theorem box27686_26_gram918_checked : box27686_26_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram918_run box27686_26_gram918_left_eq box27686_26_gram918_right_eq box27686_26_gram919_checked box27686_26_gram926_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
