module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram600_right.bind (run row27686Orientation.signs 16 0x217321303210217332102173321075a3217332102173a3713210a93121302173))).map Grid.toRows)
private def box27686_2_gram630_run0 : Option (Grid 12) := box27686_2_gram630_run0Rows.map Grid.ofRows
private theorem box27686_2_gram630_run0_eq : (box27686_2_gram600_right.bind (run row27686Orientation.signs 16 0x217321303210217332102173321075a3217332102173a3713210a93121302173)) = box27686_2_gram630_run0 := by decide +kernel

private theorem box27686_2_gram630_run : box27686_2_gram600_right.bind (run row27686Orientation.signs 16 0x217321303210217332102173321075a3217332102173a3713210a93121302173) = box27686_2_gram630_run0 :=
  box27686_2_gram630_run0_eq

private def box27686_2_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram630_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram630_left : Option (Grid 12) := box27686_2_gram630_leftRows.map Grid.ofRows
private theorem box27686_2_gram630_left_eq : splitChild? row27686Orientation.signs box27686_2_gram630_run0 0 0 3 7 (34518578818362) false = box27686_2_gram630_left := by decide +kernel

private def box27686_2_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram630_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram630_right : Option (Grid 12) := box27686_2_gram630_rightRows.map Grid.ofRows
private theorem box27686_2_gram630_right_eq : splitChild? row27686Orientation.signs box27686_2_gram630_run0 0 0 3 7 (34518578818362) true = box27686_2_gram630_right := by decide +kernel

private def box27686_2_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram630_left.bind (run row27686Orientation.signs 32 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a2735471a371537176212130321061a5a67571a32173a6537653635254a1a47153712130632032105273217321303210a17587a375a321736072a371537121303210))).map Grid.toRows)
private def box27686_2_gram631_run0 : Option (Grid 12) := box27686_2_gram631_run0Rows.map Grid.ofRows
private theorem box27686_2_gram631_run0_eq : (box27686_2_gram630_left.bind (run row27686Orientation.signs 32 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a2735471a371537176212130321061a5a67571a32173a6537653635254a1a47153712130632032105273217321303210a17587a375a321736072a371537121303210)) = box27686_2_gram631_run0 := by decide +kernel

private def box27686_2_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram631_run0.bind (run row27686Orientation.signs 16 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a273))).map Grid.toRows)
private def box27686_2_gram631_run32 : Option (Grid 12) := box27686_2_gram631_run32Rows.map Grid.ofRows
private theorem box27686_2_gram631_run32_eq : (box27686_2_gram631_run0.bind (run row27686Orientation.signs 16 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a273)) = box27686_2_gram631_run32 := by decide +kernel

private theorem box27686_2_gram631_run : box27686_2_gram630_left.bind (run row27686Orientation.signs 48 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a2735471a371537176212130321061a5a67571a32173a6537653635254a1a47153712130632032105273217321303210a17587a375a321736072a371537121303210) = box27686_2_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a2735471a371537176212130321061a5a67571a32173a6537653635254a1a47153712130632032105273217321303210a17587a375a321736072a371537121303210 box27686_2_gram631_run0_eq (box27686_2_gram631_run32_eq)

private def box27686_2_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram631_run32 0 0 1 7 (-44104254281146) false).map Grid.toRows)
private def box27686_2_gram631_left : Option (Grid 12) := box27686_2_gram631_leftRows.map Grid.ofRows
private theorem box27686_2_gram631_left_eq : splitChild? row27686Orientation.signs box27686_2_gram631_run32 0 0 1 7 (-44104254281146) false = box27686_2_gram631_left := by decide +kernel

private def box27686_2_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram631_run32 0 0 1 7 (-44104254281146) true).map Grid.toRows)
private def box27686_2_gram631_right : Option (Grid 12) := box27686_2_gram631_rightRows.map Grid.ofRows
private theorem box27686_2_gram631_right_eq : splitChild? row27686Orientation.signs box27686_2_gram631_run32 0 0 1 7 (-44104254281146) true = box27686_2_gram631_right := by decide +kernel

private def box27686_2_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram631_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471826197419731a031403176216021a9409840914084a76375617587a375a390a380a3827380739143a072a13287a1a37153714371a03170317621a94021303210))).map Grid.toRows)
private def box27686_2_gram632_run0 : Option (Grid 12) := box27686_2_gram632_run0Rows.map Grid.ofRows
private theorem box27686_2_gram632_run0_eq : (box27686_2_gram631_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471826197419731a031403176216021a9409840914084a76375617587a375a390a380a3827380739143a072a13287a1a37153714371a03170317621a94021303210)) = box27686_2_gram632_run0 := by decide +kernel

private def box27686_2_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram632_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471))).map Grid.toRows)
private def box27686_2_gram632_run32 : Option (Grid 12) := box27686_2_gram632_run32Rows.map Grid.ofRows
private theorem box27686_2_gram632_run32_eq : (box27686_2_gram632_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471)) = box27686_2_gram632_run32 := by decide +kernel

private theorem box27686_2_gram632_run : box27686_2_gram631_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471826197419731a031403176216021a9409840914084a76375617587a375a390a380a3827380739143a072a13287a1a37153714371a03170317621a94021303210) = box27686_2_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471826197419731a031403176216021a9409840914084a76375617587a375a390a380a3827380739143a072a13287a1a37153714371a03170317621a94021303210 box27686_2_gram632_run0_eq (box27686_2_gram632_run32_eq)

def box27686_2_gram632 : Tree 12 := .close 49 0x63b996b8b39898b686219840961086b998b66175609490a380a38273967186716471826197419731a031403176216021a9409840914084a76375617587a375a390a380a3827380739143a072a13287a1a37153714371a03170317621a94021303210
private theorem box27686_2_gram632_checked : box27686_2_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram632_run (by decide +kernel)

private def box27686_2_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram631_right.bind (run row27686Orientation.signs 12 0x63b8b3756375b79475a3b78387a18671a371537197317621))).map Grid.toRows)
private def box27686_2_gram633_run0 : Option (Grid 12) := box27686_2_gram633_run0Rows.map Grid.ofRows
private theorem box27686_2_gram633_run0_eq : (box27686_2_gram631_right.bind (run row27686Orientation.signs 12 0x63b8b3756375b79475a3b78387a18671a371537197317621)) = box27686_2_gram633_run0 := by decide +kernel

private theorem box27686_2_gram633_run : box27686_2_gram631_right.bind (run row27686Orientation.signs 12 0x63b8b3756375b79475a3b78387a18671a371537197317621) = box27686_2_gram633_run0 :=
  box27686_2_gram633_run0_eq

def box27686_2_gram633 : Tree 12 := .close 12 0x63b8b3756375b79475a3b78387a18671a371537197317621
private theorem box27686_2_gram633_checked : box27686_2_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram633_run (by decide +kernel)

def box27686_2_gram631 : Tree 12 := .split 48 0x6475a2732173a072a1326451a031703140312130321043a7617575a371a3a2735471a371537176212130321061a5a67571a32173a6537653635254a1a47153712130632032105273217321303210a17587a375a321736072a371537121303210 1 7 (-44104254281146) box27686_2_gram632 box27686_2_gram633
private theorem box27686_2_gram631_checked : box27686_2_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram630_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram631_run box27686_2_gram631_left_eq box27686_2_gram631_right_eq box27686_2_gram632_checked box27686_2_gram633_checked

private def box27686_2_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram630_right.bind (run row27686Orientation.signs 32 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a27353712130321043a721a775a3a273637254a1a471a3715371a0312130321021a771a5a17575a3a27376a22130321021a7a273a37153712130321071a575a32173a37121303210))).map Grid.toRows)
private def box27686_2_gram634_run0 : Option (Grid 12) := box27686_2_gram634_run0Rows.map Grid.ofRows
private theorem box27686_2_gram634_run0_eq : (box27686_2_gram630_right.bind (run row27686Orientation.signs 32 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a27353712130321043a721a775a3a273637254a1a471a3715371a0312130321021a771a5a17575a3a27376a22130321021a7a273a37153712130321071a575a32173a37121303210)) = box27686_2_gram634_run0 := by decide +kernel

private def box27686_2_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram634_run0.bind (run row27686Orientation.signs 18 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a273537121303210))).map Grid.toRows)
private def box27686_2_gram634_run32 : Option (Grid 12) := box27686_2_gram634_run32Rows.map Grid.ofRows
private theorem box27686_2_gram634_run32_eq : (box27686_2_gram634_run0.bind (run row27686Orientation.signs 18 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a273537121303210)) = box27686_2_gram634_run32 := by decide +kernel

private theorem box27686_2_gram634_run : box27686_2_gram630_right.bind (run row27686Orientation.signs 50 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a27353712130321043a721a775a3a273637254a1a471a3715371a0312130321021a771a5a17575a3a27376a22130321021a7a273a37153712130321071a575a32173a37121303210) = box27686_2_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a27353712130321043a721a775a3a273637254a1a471a3715371a0312130321021a771a5a17575a3a27376a22130321021a7a273a37153712130321071a575a32173a37121303210 box27686_2_gram634_run0_eq (box27686_2_gram634_run32_eq)

private def box27686_2_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram634_run32 0 0 1 7 (-41517560187923) false).map Grid.toRows)
private def box27686_2_gram634_left : Option (Grid 12) := box27686_2_gram634_leftRows.map Grid.ofRows
private theorem box27686_2_gram634_left_eq : splitChild? row27686Orientation.signs box27686_2_gram634_run32 0 0 1 7 (-41517560187923) false = box27686_2_gram634_left := by decide +kernel

private def box27686_2_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram634_run32 0 0 1 7 (-41517560187923) true).map Grid.toRows)
private def box27686_2_gram634_right : Option (Grid 12) := box27686_2_gram634_rightRows.map Grid.ofRows
private theorem box27686_2_gram634_right_eq : splitChild? row27686Orientation.signs box27686_2_gram634_run32 0 0 1 7 (-41517560187923) true = box27686_2_gram634_right := by decide +kernel

private def box27686_2_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram634_left.bind (run row27686Orientation.signs 32 0x61a576a2a6212130321021a761a5a273a6212130321021a761a5a273a621a9402130321021a761a5a675a17575a3a273a653635240312130321021a752a3a273a0726072a3715371437170313210))).map Grid.toRows)
private def box27686_2_gram635_run0 : Option (Grid 12) := box27686_2_gram635_run0Rows.map Grid.ofRows
private theorem box27686_2_gram635_run0_eq : (box27686_2_gram634_left.bind (run row27686Orientation.signs 32 0x61a576a2a6212130321021a761a5a273a6212130321021a761a5a273a621a9402130321021a761a5a675a17575a3a273a653635240312130321021a752a3a273a0726072a3715371437170313210)) = box27686_2_gram635_run0 := by decide +kernel

private def box27686_2_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram635_run0.bind (run row27686Orientation.signs 7 0x61a576a2a6212130321021a761a5))).map Grid.toRows)
private def box27686_2_gram635_run32 : Option (Grid 12) := box27686_2_gram635_run32Rows.map Grid.ofRows
private theorem box27686_2_gram635_run32_eq : (box27686_2_gram635_run0.bind (run row27686Orientation.signs 7 0x61a576a2a6212130321021a761a5)) = box27686_2_gram635_run32 := by decide +kernel

private theorem box27686_2_gram635_run : box27686_2_gram634_left.bind (run row27686Orientation.signs 39 0x61a576a2a6212130321021a761a5a273a6212130321021a761a5a273a621a9402130321021a761a5a675a17575a3a273a653635240312130321021a752a3a273a0726072a3715371437170313210) = box27686_2_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a576a2a6212130321021a761a5a273a6212130321021a761a5a273a621a9402130321021a761a5a675a17575a3a273a653635240312130321021a752a3a273a0726072a3715371437170313210 box27686_2_gram635_run0_eq (box27686_2_gram635_run32_eq)

private def box27686_2_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram635_run32 0 0 1 10 (170940923263141) false).map Grid.toRows)
private def box27686_2_gram635_left : Option (Grid 12) := box27686_2_gram635_leftRows.map Grid.ofRows
private theorem box27686_2_gram635_left_eq : splitChild? row27686Orientation.signs box27686_2_gram635_run32 0 0 1 10 (170940923263141) false = box27686_2_gram635_left := by decide +kernel

private def box27686_2_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram635_run32 0 0 1 10 (170940923263141) true).map Grid.toRows)
private def box27686_2_gram635_right : Option (Grid 12) := box27686_2_gram635_rightRows.map Grid.ofRows
private theorem box27686_2_gram635_right_eq : splitChild? row27686Orientation.signs box27686_2_gram635_run32 0 0 1 10 (170940923263141) true = box27686_2_gram635_right := by decide +kernel

private def box27686_2_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram635_left.bind (run row27686Orientation.signs 4 0x87a175a1a0317621))).map Grid.toRows)
private def box27686_2_gram636_run0 : Option (Grid 12) := box27686_2_gram636_run0Rows.map Grid.ofRows
private theorem box27686_2_gram636_run0_eq : (box27686_2_gram635_left.bind (run row27686Orientation.signs 4 0x87a175a1a0317621)) = box27686_2_gram636_run0 := by decide +kernel

private theorem box27686_2_gram636_run : box27686_2_gram635_left.bind (run row27686Orientation.signs 4 0x87a175a1a0317621) = box27686_2_gram636_run0 :=
  box27686_2_gram636_run0_eq

private def box27686_2_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram636_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram636_left : Option (Grid 12) := box27686_2_gram636_leftRows.map Grid.ofRows
private theorem box27686_2_gram636_left_eq : splitChild? row27686Orientation.signs box27686_2_gram636_run0 0 0 3 7 (46648825831258) false = box27686_2_gram636_left := by decide +kernel

private def box27686_2_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram636_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram636_right : Option (Grid 12) := box27686_2_gram636_rightRows.map Grid.ofRows
private theorem box27686_2_gram636_right_eq : splitChild? row27686Orientation.signs box27686_2_gram636_run0 0 0 3 7 (46648825831258) true = box27686_2_gram636_right := by decide +kernel

private def box27686_2_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram636_left.bind (run row27686Orientation.signs 32 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140213021a761a590a380a3a273827391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a390a3a27382738073a072a371537143717031))).map Grid.toRows)
private def box27686_2_gram637_run0 : Option (Grid 12) := box27686_2_gram637_run0Rows.map Grid.ofRows
private theorem box27686_2_gram637_run0_eq : (box27686_2_gram636_left.bind (run row27686Orientation.signs 32 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140213021a761a590a380a3a273827391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a390a3a27382738073a072a371537143717031)) = box27686_2_gram637_run0 := by decide +kernel

private def box27686_2_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram637_run0.bind (run row27686Orientation.signs 23 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140))).map Grid.toRows)
private def box27686_2_gram637_run32 : Option (Grid 12) := box27686_2_gram637_run32Rows.map Grid.ofRows
private theorem box27686_2_gram637_run32_eq : (box27686_2_gram637_run0.bind (run row27686Orientation.signs 23 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140)) = box27686_2_gram637_run32 := by decide +kernel

private theorem box27686_2_gram637_run : box27686_2_gram636_left.bind (run row27686Orientation.signs 55 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140213021a761a590a380a3a273827391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a390a3a27382738073a072a371537143717031) = box27686_2_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140213021a761a590a380a3a273827391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a390a3a27382738073a072a371537143717031 box27686_2_gram637_run0_eq (box27686_2_gram637_run32_eq)

def box27686_2_gram637 : Tree 12 := .close 55 0xa653a382a632826132a086b963b996b8b39898b661a56375a2738273967197419731a6218621762132a098409140213021a761a590a380a3a273827391438261a651a0314031a62132a0a9402130321084a743a721a7617587a375a390a3a27382738073a072a371537143717031
private theorem box27686_2_gram637_checked : box27686_2_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram637_run (by decide +kernel)

private def box27686_2_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram636_right.bind (run row27686Orientation.signs 32 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840914084a721a7617587a375a390a380a3a273827321739143a37282a180a1a0514031762132a0a9402130321043a721a787a3a2735073a372a072a37153717031))).map Grid.toRows)
private def box27686_2_gram638_run0 : Option (Grid 12) := box27686_2_gram638_run0Rows.map Grid.ofRows
private theorem box27686_2_gram638_run0_eq : (box27686_2_gram636_right.bind (run row27686Orientation.signs 32 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840914084a721a7617587a375a390a380a3a273827321739143a37282a180a1a0514031762132a0a9402130321043a721a787a3a2735073a372a072a37153717031)) = box27686_2_gram638_run0 := by decide +kernel

private def box27686_2_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram638_run0.bind (run row27686Orientation.signs 23 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840))).map Grid.toRows)
private def box27686_2_gram638_run32 : Option (Grid 12) := box27686_2_gram638_run32Rows.map Grid.ofRows
private theorem box27686_2_gram638_run32_eq : (box27686_2_gram638_run0.bind (run row27686Orientation.signs 23 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840)) = box27686_2_gram638_run32 := by decide +kernel

private theorem box27686_2_gram638_run : box27686_2_gram636_right.bind (run row27686Orientation.signs 55 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840914084a721a7617587a375a390a380a3a273827321739143a37282a180a1a0514031762132a0a9402130321043a721a787a3a2735073a372a072a37153717031) = box27686_2_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840914084a721a7617587a375a390a380a3a273827321739143a37282a180a1a0514031762132a0a9402130321043a721a787a3a2735073a372a072a37153717031 box27686_2_gram638_run0_eq (box27686_2_gram638_run32_eq)

def box27686_2_gram638 : Tree 12 := .close 55 0xa283a273a382a372826132a086b996b898b661a5a2738273817321739671a6519731a031a6218621762132a09840914084a721a7617587a375a390a380a3a273827321739143a37282a180a1a0514031762132a0a9402130321043a721a787a3a2735073a372a072a37153717031
private theorem box27686_2_gram638_checked : box27686_2_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram638_run (by decide +kernel)

def box27686_2_gram636 : Tree 12 := .split 4 0x87a175a1a0317621 3 7 (46648825831258) box27686_2_gram637 box27686_2_gram638
private theorem box27686_2_gram636_checked : box27686_2_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram636_run box27686_2_gram636_left_eq box27686_2_gram636_right_eq box27686_2_gram637_checked box27686_2_gram638_checked

private def box27686_2_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram635_right.bind (run row27686Orientation.signs 32 0x60a996b898b696a390a36371a65186217621a321602196a0a94098408210321084a721a7617587a375a321a390a380a3a2738273807387a1a471a371a651a0317621a321))).map Grid.toRows)
private def box27686_2_gram639_run0 : Option (Grid 12) := box27686_2_gram639_run0Rows.map Grid.ofRows
private theorem box27686_2_gram639_run0_eq : (box27686_2_gram635_right.bind (run row27686Orientation.signs 32 0x60a996b898b696a390a36371a65186217621a321602196a0a94098408210321084a721a7617587a375a321a390a380a3a2738273807387a1a471a371a651a0317621a321)) = box27686_2_gram639_run0 := by decide +kernel

private def box27686_2_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram639_run0.bind (run row27686Orientation.signs 2 0x60a996b8))).map Grid.toRows)
private def box27686_2_gram639_run32 : Option (Grid 12) := box27686_2_gram639_run32Rows.map Grid.ofRows
private theorem box27686_2_gram639_run32_eq : (box27686_2_gram639_run0.bind (run row27686Orientation.signs 2 0x60a996b8)) = box27686_2_gram639_run32 := by decide +kernel

private theorem box27686_2_gram639_run : box27686_2_gram635_right.bind (run row27686Orientation.signs 34 0x60a996b898b696a390a36371a65186217621a321602196a0a94098408210321084a721a7617587a375a321a390a380a3a2738273807387a1a471a371a651a0317621a321) = box27686_2_gram639_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x60a996b898b696a390a36371a65186217621a321602196a0a94098408210321084a721a7617587a375a321a390a380a3a2738273807387a1a471a371a651a0317621a321 box27686_2_gram639_run0_eq (box27686_2_gram639_run32_eq)

def box27686_2_gram639 : Tree 12 := .close 34 0x60a996b898b696a390a36371a65186217621a321602196a0a94098408210321084a721a7617587a375a321a390a380a3a2738273807387a1a471a371a651a0317621a321
private theorem box27686_2_gram639_checked : box27686_2_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram635_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram639_run (by decide +kernel)

def box27686_2_gram635 : Tree 12 := .split 39 0x61a576a2a6212130321021a761a5a273a6212130321021a761a5a273a621a9402130321021a761a5a675a17575a3a273a653635240312130321021a752a3a273a0726072a3715371437170313210 1 10 (170940923263141) box27686_2_gram636 box27686_2_gram639
private theorem box27686_2_gram635_checked : box27686_2_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram635_run box27686_2_gram635_left_eq box27686_2_gram635_right_eq box27686_2_gram636_checked box27686_2_gram639_checked

private def box27686_2_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram634_right.bind (run row27686Orientation.signs 32 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a186718571547153716451a031503140317621a321a9402130321043a742a721a771a561a5a675a17587a375a352a350a3a2735273a653a072635287a1a471a371537170313210))).map Grid.toRows)
private def box27686_2_gram640_run0 : Option (Grid 12) := box27686_2_gram640_run0Rows.map Grid.ofRows
private theorem box27686_2_gram640_run0_eq : (box27686_2_gram634_right.bind (run row27686Orientation.signs 32 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a186718571547153716451a031503140317621a321a9402130321043a742a721a771a561a5a675a17587a375a352a350a3a2735273a653a072635287a1a471a371537170313210)) = box27686_2_gram640_run0 := by decide +kernel

private def box27686_2_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram640_run0.bind (run row27686Orientation.signs 30 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a1867185715471))).map Grid.toRows)
private def box27686_2_gram640_run32 : Option (Grid 12) := box27686_2_gram640_run32Rows.map Grid.ofRows
private theorem box27686_2_gram640_run32_eq : (box27686_2_gram640_run0.bind (run row27686Orientation.signs 30 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a1867185715471)) = box27686_2_gram640_run32 := by decide +kernel

private theorem box27686_2_gram640_run : box27686_2_gram634_right.bind (run row27686Orientation.signs 62 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a186718571547153716451a031503140317621a321a9402130321043a742a721a771a561a5a675a17587a375a352a350a3a2735273a653a072635287a1a471a371537170313210) = box27686_2_gram640_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a186718571547153716451a031503140317621a321a9402130321043a742a721a771a561a5a675a17587a375a352a350a3a2735273a653a072635287a1a471a371537170313210 box27686_2_gram640_run0_eq (box27686_2_gram640_run32_eq)

def box27686_2_gram640 : Tree 12 := .close 62 0xa693a372a621a3216321a94096402130321063b821a786756475b3756175b79497a387a375a390a3b783a2736472a372605287a154a186718571547153716451a031503140317621a321a9402130321043a742a721a771a561a5a675a17587a375a352a350a3a2735273a653a072635287a1a471a371537170313210
private theorem box27686_2_gram640_checked : box27686_2_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram640_run (by decide +kernel)

def box27686_2_gram634 : Tree 12 := .split 50 0x21a7a27352732130321021a7a2732130321021a7a2732130321021a7a27353712130321043a721a775a3a273637254a1a471a3715371a0312130321021a771a5a17575a3a27376a22130321021a7a273a37153712130321071a575a32173a37121303210 1 7 (-41517560187923) box27686_2_gram635 box27686_2_gram640
private theorem box27686_2_gram634_checked : box27686_2_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram630_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram634_run box27686_2_gram634_left_eq box27686_2_gram634_right_eq box27686_2_gram635_checked box27686_2_gram640_checked

def box27686_2_gram630 : Tree 12 := .split 16 0x217321303210217332102173321075a3217332102173a3713210a93121302173 3 7 (34518578818362) box27686_2_gram631 box27686_2_gram634
theorem box27686_2_gram630_checked : box27686_2_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram630_run box27686_2_gram630_left_eq box27686_2_gram630_right_eq box27686_2_gram631_checked box27686_2_gram634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
