module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1071_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_12_gram1105_run0 : Option (Grid 12) := box27686_12_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1105_run0_eq : (box27686_12_gram1071_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_12_gram1105_run0 := by decide +kernel

private theorem box27686_12_gram1105_run : box27686_12_gram1071_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_12_gram1105_run0 :=
  box27686_12_gram1105_run0_eq

private def box27686_12_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1105_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1105_left : Option (Grid 12) := box27686_12_gram1105_leftRows.map Grid.ofRows
private theorem box27686_12_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1105_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1105_left := by decide +kernel

private def box27686_12_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1105_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1105_right : Option (Grid 12) := box27686_12_gram1105_rightRows.map Grid.ofRows
private theorem box27686_12_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1105_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1105_right := by decide +kernel

private def box27686_12_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1105_left.bind (run row27686Orientation.signs 3 0x75a1a4712130))).map Grid.toRows)
private def box27686_12_gram1106_run0 : Option (Grid 12) := box27686_12_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1106_run0_eq : (box27686_12_gram1105_left.bind (run row27686Orientation.signs 3 0x75a1a4712130)) = box27686_12_gram1106_run0 := by decide +kernel

private theorem box27686_12_gram1106_run : box27686_12_gram1105_left.bind (run row27686Orientation.signs 3 0x75a1a4712130) = box27686_12_gram1106_run0 :=
  box27686_12_gram1106_run0_eq

private def box27686_12_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1106_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1106_left : Option (Grid 12) := box27686_12_gram1106_leftRows.map Grid.ofRows
private theorem box27686_12_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1106_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1106_left := by decide +kernel

private def box27686_12_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1106_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1106_right : Option (Grid 12) := box27686_12_gram1106_rightRows.map Grid.ofRows
private theorem box27686_12_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1106_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1106_right := by decide +kernel

private def box27686_12_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1106_left.bind (run row27686Orientation.signs 11 0x3210213032102130321021732130321043a72173a371))).map Grid.toRows)
private def box27686_12_gram1107_run0 : Option (Grid 12) := box27686_12_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1107_run0_eq : (box27686_12_gram1106_left.bind (run row27686Orientation.signs 11 0x3210213032102130321021732130321043a72173a371)) = box27686_12_gram1107_run0 := by decide +kernel

private theorem box27686_12_gram1107_run : box27686_12_gram1106_left.bind (run row27686Orientation.signs 11 0x3210213032102130321021732130321043a72173a371) = box27686_12_gram1107_run0 :=
  box27686_12_gram1107_run0_eq

private def box27686_12_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1107_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram1107_left : Option (Grid 12) := box27686_12_gram1107_leftRows.map Grid.ofRows
private theorem box27686_12_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1107_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram1107_left := by decide +kernel

private def box27686_12_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1107_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram1107_right : Option (Grid 12) := box27686_12_gram1107_rightRows.map Grid.ofRows
private theorem box27686_12_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1107_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram1107_right := by decide +kernel

private def box27686_12_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1107_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273217376536352a621321061a5a2735273217395415341a621321061a5a2732173a653635254715371403197406320321087a3527321739143a072607275a1a371537143717031))).map Grid.toRows)
private def box27686_12_gram1108_run0 : Option (Grid 12) := box27686_12_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1108_run0_eq : (box27686_12_gram1107_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273217376536352a621321061a5a2735273217395415341a621321061a5a2732173a653635254715371403197406320321087a3527321739143a072607275a1a371537143717031)) = box27686_12_gram1108_run0 := by decide +kernel

private def box27686_12_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1108_run0.bind (run row27686Orientation.signs 9 0x61a5a62161a5a62161a5a273217376536352))).map Grid.toRows)
private def box27686_12_gram1108_run32 : Option (Grid 12) := box27686_12_gram1108_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1108_run32_eq : (box27686_12_gram1108_run0.bind (run row27686Orientation.signs 9 0x61a5a62161a5a62161a5a273217376536352)) = box27686_12_gram1108_run32 := by decide +kernel

private theorem box27686_12_gram1108_run : box27686_12_gram1107_left.bind (run row27686Orientation.signs 41 0x61a5a62161a5a62161a5a273217376536352a621321061a5a2735273217395415341a621321061a5a2732173a653635254715371403197406320321087a3527321739143a072607275a1a371537143717031) = box27686_12_gram1108_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a62161a5a62161a5a273217376536352a621321061a5a2735273217395415341a621321061a5a2732173a653635254715371403197406320321087a3527321739143a072607275a1a371537143717031 box27686_12_gram1108_run0_eq (box27686_12_gram1108_run32_eq)

private def box27686_12_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1108_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1108_left : Option (Grid 12) := box27686_12_gram1108_leftRows.map Grid.ofRows
private theorem box27686_12_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1108_run32 0 0 1 10 (124759481587751) false = box27686_12_gram1108_left := by decide +kernel

private def box27686_12_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1108_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1108_right : Option (Grid 12) := box27686_12_gram1108_rightRows.map Grid.ofRows
private theorem box27686_12_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1108_run32 0 0 1 10 (124759481587751) true = box27686_12_gram1108_right := by decide +kernel

private def box27686_12_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1108_left.bind (run row27686Orientation.signs 17 0x86b996b898b6967186717621984084a7617587a38073975387a175a1a471a3717621))).map Grid.toRows)
private def box27686_12_gram1109_run0 : Option (Grid 12) := box27686_12_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1109_run0_eq : (box27686_12_gram1108_left.bind (run row27686Orientation.signs 17 0x86b996b898b6967186717621984084a7617587a38073975387a175a1a471a3717621)) = box27686_12_gram1109_run0 := by decide +kernel

private theorem box27686_12_gram1109_run : box27686_12_gram1108_left.bind (run row27686Orientation.signs 17 0x86b996b898b6967186717621984084a7617587a38073975387a175a1a471a3717621) = box27686_12_gram1109_run0 :=
  box27686_12_gram1109_run0_eq

def box27686_12_gram1109 : Tree 12 := .close 17 0x86b996b898b6967186717621984084a7617587a38073975387a175a1a471a3717621
private theorem box27686_12_gram1109_checked : box27686_12_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1108_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1109_run (by decide +kernel)

private def box27686_12_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1108_right.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a3a2738273217396718671762132a0984084a7617587a3a2738173a07380739753954387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_12_gram1110_run0 : Option (Grid 12) := box27686_12_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1110_run0_eq : (box27686_12_gram1108_right.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a3a2738273217396718671762132a0984084a7617587a3a2738173a07380739753954387a175a154a1a471a3717621)) = box27686_12_gram1110_run0 := by decide +kernel

private theorem box27686_12_gram1110_run : box27686_12_gram1108_right.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b6617582a3a2738273217396718671762132a0984084a7617587a3a2738173a07380739753954387a175a154a1a471a3717621) = box27686_12_gram1110_run0 :=
  box27686_12_gram1110_run0_eq

def box27686_12_gram1110 : Tree 12 := .close 31 0x81628132826186b996b898b6617582a3a2738273217396718671762132a0984084a7617587a3a2738173a07380739753954387a175a154a1a471a3717621
private theorem box27686_12_gram1110_checked : box27686_12_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1108_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1110_run (by decide +kernel)

def box27686_12_gram1108 : Tree 12 := .split 41 0x61a5a62161a5a62161a5a273217376536352a621321061a5a2735273217395415341a621321061a5a2732173a653635254715371403197406320321087a3527321739143a072607275a1a371537143717031 1 10 (124759481587751) box27686_12_gram1109 box27686_12_gram1110
private theorem box27686_12_gram1108_checked : box27686_12_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1107_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1108_run box27686_12_gram1108_left_eq box27686_12_gram1108_right_eq box27686_12_gram1109_checked box27686_12_gram1110_checked

private def box27686_12_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1107_right.bind (run row27686Orientation.signs 32 0x6021321061756471762121303210617582737621213032107653a0726352615253719541403121306320321043a787a3527321739143607275a15471a371537143717031))).map Grid.toRows)
private def box27686_12_gram1111_run0 : Option (Grid 12) := box27686_12_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1111_run0_eq : (box27686_12_gram1107_right.bind (run row27686Orientation.signs 32 0x6021321061756471762121303210617582737621213032107653a0726352615253719541403121306320321043a787a3527321739143607275a15471a371537143717031)) = box27686_12_gram1111_run0 := by decide +kernel

private def box27686_12_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1111_run0.bind (run row27686Orientation.signs 2 0x60213210))).map Grid.toRows)
private def box27686_12_gram1111_run32 : Option (Grid 12) := box27686_12_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1111_run32_eq : (box27686_12_gram1111_run0.bind (run row27686Orientation.signs 2 0x60213210)) = box27686_12_gram1111_run32 := by decide +kernel

private theorem box27686_12_gram1111_run : box27686_12_gram1107_right.bind (run row27686Orientation.signs 34 0x6021321061756471762121303210617582737621213032107653a0726352615253719541403121306320321043a787a3527321739143607275a15471a371537143717031) = box27686_12_gram1111_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x6021321061756471762121303210617582737621213032107653a0726352615253719541403121306320321043a787a3527321739143607275a15471a371537143717031 box27686_12_gram1111_run0_eq (box27686_12_gram1111_run32_eq)

private def box27686_12_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1111_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1111_left : Option (Grid 12) := box27686_12_gram1111_leftRows.map Grid.ofRows
private theorem box27686_12_gram1111_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1111_run32 0 0 1 10 (124759481587751) false = box27686_12_gram1111_left := by decide +kernel

private def box27686_12_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1111_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1111_right : Option (Grid 12) := box27686_12_gram1111_rightRows.map Grid.ofRows
private theorem box27686_12_gram1111_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1111_run32 0 0 1 10 (124759481587751) true = box27686_12_gram1111_right := by decide +kernel

private def box27686_12_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1111_left.bind (run row27686Orientation.signs 28 0x6431649063b996b8b39843a798b6a38286718261862160219840964084a76475617587a3a27382738173807387a175a164a154a1a671a371))).map Grid.toRows)
private def box27686_12_gram1112_run0 : Option (Grid 12) := box27686_12_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1112_run0_eq : (box27686_12_gram1111_left.bind (run row27686Orientation.signs 28 0x6431649063b996b8b39843a798b6a38286718261862160219840964084a76475617587a3a27382738173807387a175a164a154a1a671a371)) = box27686_12_gram1112_run0 := by decide +kernel

private theorem box27686_12_gram1112_run : box27686_12_gram1111_left.bind (run row27686Orientation.signs 28 0x6431649063b996b8b39843a798b6a38286718261862160219840964084a76475617587a3a27382738173807387a175a164a154a1a671a371) = box27686_12_gram1112_run0 :=
  box27686_12_gram1112_run0_eq

def box27686_12_gram1112 : Tree 12 := .close 28 0x6431649063b996b8b39843a798b6a38286718261862160219840964084a76475617587a3a27382738173807387a175a164a154a1a671a371
private theorem box27686_12_gram1112_checked : box27686_12_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1111_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1112_run (by decide +kernel)

private def box27686_12_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1111_right.bind (run row27686Orientation.signs 32 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b696756175957482a3a273817397539543a37287a18671537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371))).map Grid.toRows)
private def box27686_12_gram1113_run0 : Option (Grid 12) := box27686_12_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1113_run0_eq : (box27686_12_gram1111_right.bind (run row27686Orientation.signs 32 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b696756175957482a3a273817397539543a37287a18671537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371)) = box27686_12_gram1113_run0 := by decide +kernel

private def box27686_12_gram1113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1113_run0.bind (run row27686Orientation.signs 19 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b6967561759574))).map Grid.toRows)
private def box27686_12_gram1113_run32 : Option (Grid 12) := box27686_12_gram1113_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1113_run32_eq : (box27686_12_gram1113_run0.bind (run row27686Orientation.signs 19 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b6967561759574)) = box27686_12_gram1113_run32 := by decide +kernel

private theorem box27686_12_gram1113_run : box27686_12_gram1111_right.bind (run row27686Orientation.signs 51 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b696756175957482a3a273817397539543a37287a18671537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371) = box27686_12_gram1113_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b696756175957482a3a273817397539543a37287a18671537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371 box27686_12_gram1113_run0_eq (box27686_12_gram1113_run32_eq)

def box27686_12_gram1113 : Tree 12 := .close 51 0xa263a653a382a372a6326371826176212130321086b963b996b8b39821a798b696756175957482a3a273817397539543a37287a18671537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371
private theorem box27686_12_gram1113_checked : box27686_12_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1111_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1113_run (by decide +kernel)

def box27686_12_gram1111 : Tree 12 := .split 34 0x6021321061756471762121303210617582737621213032107653a0726352615253719541403121306320321043a787a3527321739143607275a15471a371537143717031 1 10 (124759481587751) box27686_12_gram1112 box27686_12_gram1113
private theorem box27686_12_gram1111_checked : box27686_12_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1107_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1111_run box27686_12_gram1111_left_eq box27686_12_gram1111_right_eq box27686_12_gram1112_checked box27686_12_gram1113_checked

def box27686_12_gram1107 : Tree 12 := .split 11 0x3210213032102130321021732130321043a72173a371 1 7 (-31696927363953) box27686_12_gram1108 box27686_12_gram1111
private theorem box27686_12_gram1107_checked : box27686_12_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1106_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1107_run box27686_12_gram1107_left_eq box27686_12_gram1107_right_eq box27686_12_gram1108_checked box27686_12_gram1111_checked

private def box27686_12_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1106_right.bind (run row27686Orientation.signs 4 0xa273327043a7a371))).map Grid.toRows)
private def box27686_12_gram1114_run0 : Option (Grid 12) := box27686_12_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1114_run0_eq : (box27686_12_gram1106_right.bind (run row27686Orientation.signs 4 0xa273327043a7a371)) = box27686_12_gram1114_run0 := by decide +kernel

private theorem box27686_12_gram1114_run : box27686_12_gram1106_right.bind (run row27686Orientation.signs 4 0xa273327043a7a371) = box27686_12_gram1114_run0 :=
  box27686_12_gram1114_run0_eq

private def box27686_12_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1114_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram1114_left : Option (Grid 12) := box27686_12_gram1114_leftRows.map Grid.ofRows
private theorem box27686_12_gram1114_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1114_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram1114_left := by decide +kernel

private def box27686_12_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1114_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram1114_right : Option (Grid 12) := box27686_12_gram1114_rightRows.map Grid.ofRows
private theorem box27686_12_gram1114_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1114_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram1114_right := by decide +kernel

private def box27686_12_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1114_left.bind (run row27686Orientation.signs 13 0x6320217353714031327087a39143a072607275a1a37143717031))).map Grid.toRows)
private def box27686_12_gram1115_run0 : Option (Grid 12) := box27686_12_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1115_run0_eq : (box27686_12_gram1114_left.bind (run row27686Orientation.signs 13 0x6320217353714031327087a39143a072607275a1a37143717031)) = box27686_12_gram1115_run0 := by decide +kernel

private theorem box27686_12_gram1115_run : box27686_12_gram1114_left.bind (run row27686Orientation.signs 13 0x6320217353714031327087a39143a072607275a1a37143717031) = box27686_12_gram1115_run0 :=
  box27686_12_gram1115_run0_eq

private def box27686_12_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1115_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1115_left : Option (Grid 12) := box27686_12_gram1115_leftRows.map Grid.ofRows
private theorem box27686_12_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1115_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1115_left := by decide +kernel

private def box27686_12_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1115_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1115_right : Option (Grid 12) := box27686_12_gram1115_rightRows.map Grid.ofRows
private theorem box27686_12_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1115_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1115_right := by decide +kernel

private def box27686_12_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1115_left.bind (run row27686Orientation.signs 32 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a58193a051705195415031a621984061a5849350739753a65391436352547153719541403198a084a0a94084a743a7a2735273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram1116_run0 : Option (Grid 12) := box27686_12_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1116_run0_eq : (box27686_12_gram1115_left.bind (run row27686Orientation.signs 32 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a58193a051705195415031a621984061a5849350739753a65391436352547153719541403198a084a0a94084a743a7a2735273a073807387a175a154a1a471a371)) = box27686_12_gram1116_run0 := by decide +kernel

private def box27686_12_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1116_run0.bind (run row27686Orientation.signs 26 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a5))).map Grid.toRows)
private def box27686_12_gram1116_run32 : Option (Grid 12) := box27686_12_gram1116_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1116_run32_eq : (box27686_12_gram1116_run0.bind (run row27686Orientation.signs 26 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a5)) = box27686_12_gram1116_run32 := by decide +kernel

private theorem box27686_12_gram1116_run : box27686_12_gram1115_left.bind (run row27686Orientation.signs 58 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a58193a051705195415031a621984061a5849350739753a65391436352547153719541403198a084a0a94084a743a7a2735273a073807387a175a154a1a471a371) = box27686_12_gram1116_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a58193a051705195415031a621984061a5849350739753a65391436352547153719541403198a084a0a94084a743a7a2735273a073807387a175a154a1a471a371 box27686_12_gram1116_run0_eq (box27686_12_gram1116_run32_eq)

def box27686_12_gram1116 : Tree 12 := .close 58 0xa09898b6967596718671762196b861a59571a6218621984082a761a59783a273827321738073765387a184a1a6213270a94061a58193a051705195415031a621984061a5849350739753a65391436352547153719541403198a084a0a94084a743a7a2735273a073807387a175a154a1a471a371
private theorem box27686_12_gram1116_checked : box27686_12_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1115_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1116_run (by decide +kernel)

private def box27686_12_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1115_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0a940974021a761a582a3a273827381732173a07380739753a653765395436352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram1117_run0 : Option (Grid 12) := box27686_12_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1117_run0_eq : (box27686_12_gram1115_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0a940974021a761a582a3a273827381732173a07380739753a653765395436352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a371)) = box27686_12_gram1117_run0 := by decide +kernel

private def box27686_12_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1117_run0.bind (run row27686Orientation.signs 27 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0))).map Grid.toRows)
private def box27686_12_gram1117_run32 : Option (Grid 12) := box27686_12_gram1117_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1117_run32_eq : (box27686_12_gram1117_run0.bind (run row27686Orientation.signs 27 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0)) = box27686_12_gram1117_run32 := by decide +kernel

private theorem box27686_12_gram1117_run : box27686_12_gram1115_right.bind (run row27686Orientation.signs 59 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0a940974021a761a582a3a273827381732173a07380739753a653765395436352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a371) = box27686_12_gram1117_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0a940974021a761a582a3a273827381732173a07380739753a653765395436352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a371 box27686_12_gram1117_run0_eq (box27686_12_gram1117_run32_eq)

def box27686_12_gram1117 : Tree 12 := .close 59 0x409884a798b687a390a380a3a07380a2a382873296718671826186b996b8967561758193967195717051954150318621762198a032a0a940974021a761a582a3a273827381732173a07380739753a653765395436352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a371
private theorem box27686_12_gram1117_checked : box27686_12_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1115_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1117_run (by decide +kernel)

def box27686_12_gram1115 : Tree 12 := .split 13 0x6320217353714031327087a39143a072607275a1a37143717031 1 10 (124759481587751) box27686_12_gram1116 box27686_12_gram1117
private theorem box27686_12_gram1115_checked : box27686_12_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1114_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1115_run box27686_12_gram1115_left_eq box27686_12_gram1115_right_eq box27686_12_gram1116_checked box27686_12_gram1117_checked

private def box27686_12_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1114_right.bind (run row27686Orientation.signs 32 0x762161752173762132a061a5a27321737653a0726352a62132a061a5a27352732173a653a0726352954132a097406320a273527380739143a0725371403132a043a7a273a073a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_12_gram1118_run0 : Option (Grid 12) := box27686_12_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1118_run0_eq : (box27686_12_gram1114_right.bind (run row27686Orientation.signs 32 0x762161752173762132a061a5a27321737653a0726352a62132a061a5a27352732173a653a0726352954132a097406320a273527380739143a0725371403132a043a7a273a073a072607275a15471a37143717031)) = box27686_12_gram1118_run0 := by decide +kernel

private def box27686_12_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1118_run0.bind (run row27686Orientation.signs 10 0x762161752173762132a061a5a27321737653a072))).map Grid.toRows)
private def box27686_12_gram1118_run32 : Option (Grid 12) := box27686_12_gram1118_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1118_run32_eq : (box27686_12_gram1118_run0.bind (run row27686Orientation.signs 10 0x762161752173762132a061a5a27321737653a072)) = box27686_12_gram1118_run32 := by decide +kernel

private theorem box27686_12_gram1118_run : box27686_12_gram1114_right.bind (run row27686Orientation.signs 42 0x762161752173762132a061a5a27321737653a0726352a62132a061a5a27352732173a653a0726352954132a097406320a273527380739143a0725371403132a043a7a273a073a072607275a15471a37143717031) = box27686_12_gram1118_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x762161752173762132a061a5a27321737653a0726352a62132a061a5a27352732173a653a0726352954132a097406320a273527380739143a0725371403132a043a7a273a073a072607275a15471a37143717031 box27686_12_gram1118_run0_eq (box27686_12_gram1118_run32_eq)

private def box27686_12_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1118_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1118_left : Option (Grid 12) := box27686_12_gram1118_leftRows.map Grid.ofRows
private theorem box27686_12_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1118_run32 0 0 1 10 (124759481587751) false = box27686_12_gram1118_left := by decide +kernel

private def box27686_12_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1118_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1118_right : Option (Grid 12) := box27686_12_gram1118_rightRows.map Grid.ofRows
private theorem box27686_12_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1118_run32 0 0 1 10 (124759481587751) true = box27686_12_gram1118_right := by decide +kernel

private def box27686_12_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1118_left.bind (run row27686Orientation.signs 32 0x10838173807380a270a2a0828162873287a1826186b996b898b69675a27382738173217380739753967186715371954132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371))).map Grid.toRows)
private def box27686_12_gram1119_run0 : Option (Grid 12) := box27686_12_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1119_run0_eq : (box27686_12_gram1118_left.bind (run row27686Orientation.signs 32 0x10838173807380a270a2a0828162873287a1826186b996b898b69675a27382738173217380739753967186715371954132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371)) = box27686_12_gram1119_run0 := by decide +kernel

private def box27686_12_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1119_run0.bind (run row27686Orientation.signs 7 0x10838173807380a270a2a0828162))).map Grid.toRows)
private def box27686_12_gram1119_run32 : Option (Grid 12) := box27686_12_gram1119_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1119_run32_eq : (box27686_12_gram1119_run0.bind (run row27686Orientation.signs 7 0x10838173807380a270a2a0828162)) = box27686_12_gram1119_run32 := by decide +kernel

private theorem box27686_12_gram1119_run : box27686_12_gram1118_left.bind (run row27686Orientation.signs 39 0x10838173807380a270a2a0828162873287a1826186b996b898b69675a27382738173217380739753967186715371954132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371) = box27686_12_gram1119_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x10838173807380a270a2a0828162873287a1826186b996b898b69675a27382738173217380739753967186715371954132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371 box27686_12_gram1119_run0_eq (box27686_12_gram1119_run32_eq)

def box27686_12_gram1119 : Tree 12 := .close 39 0x10838173807380a270a2a0828162873287a1826186b996b898b69675a27382738173217380739753967186715371954132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371
private theorem box27686_12_gram1119_checked : box27686_12_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1118_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1119_run (by decide +kernel)

private def box27686_12_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1118_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b686a59675637585a385739753a372a67195418541762132a098402130321084a732a721a7617587a3a273a07387a175a154a1a371))).map Grid.toRows)
private def box27686_12_gram1120_run0 : Option (Grid 12) := box27686_12_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1120_run0_eq : (box27686_12_gram1118_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b686a59675637585a385739753a372a67195418541762132a098402130321084a732a721a7617587a3a273a07387a175a154a1a371)) = box27686_12_gram1120_run0 := by decide +kernel

private theorem box27686_12_gram1120_run : box27686_12_gram1118_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b686a59675637585a385739753a372a67195418541762132a098402130321084a732a721a7617587a3a273a07387a175a154a1a371) = box27686_12_gram1120_run0 :=
  box27686_12_gram1120_run0_eq

def box27686_12_gram1120 : Tree 12 := .close 30 0x63b996b8b39898b686a59675637585a385739753a372a67195418541762132a098402130321084a732a721a7617587a3a273a07387a175a154a1a371
private theorem box27686_12_gram1120_checked : box27686_12_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1118_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1120_run (by decide +kernel)

def box27686_12_gram1118 : Tree 12 := .split 42 0x762161752173762132a061a5a27321737653a0726352a62132a061a5a27352732173a653a0726352954132a097406320a273527380739143a0725371403132a043a7a273a073a072607275a15471a37143717031 1 10 (124759481587751) box27686_12_gram1119 box27686_12_gram1120
private theorem box27686_12_gram1118_checked : box27686_12_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1114_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1118_run box27686_12_gram1118_left_eq box27686_12_gram1118_right_eq box27686_12_gram1119_checked box27686_12_gram1120_checked

def box27686_12_gram1114 : Tree 12 := .split 4 0xa273327043a7a371 1 7 (-31696927363953) box27686_12_gram1115 box27686_12_gram1118
private theorem box27686_12_gram1114_checked : box27686_12_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1106_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1114_run box27686_12_gram1114_left_eq box27686_12_gram1114_right_eq box27686_12_gram1115_checked box27686_12_gram1118_checked

def box27686_12_gram1106 : Tree 12 := .split 3 0x75a1a4712130 3 7 (74256626509560) box27686_12_gram1107 box27686_12_gram1114
private theorem box27686_12_gram1106_checked : box27686_12_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1105_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1106_run box27686_12_gram1106_left_eq box27686_12_gram1106_right_eq box27686_12_gram1107_checked box27686_12_gram1114_checked

private def box27686_12_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1105_right.bind (run row27686Orientation.signs 12 0x21a7a273321021a7a273321021a7a27375a1a471a3712130))).map Grid.toRows)
private def box27686_12_gram1121_run0 : Option (Grid 12) := box27686_12_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1121_run0_eq : (box27686_12_gram1105_right.bind (run row27686Orientation.signs 12 0x21a7a273321021a7a273321021a7a27375a1a471a3712130)) = box27686_12_gram1121_run0 := by decide +kernel

private theorem box27686_12_gram1121_run : box27686_12_gram1105_right.bind (run row27686Orientation.signs 12 0x21a7a273321021a7a273321021a7a27375a1a471a3712130) = box27686_12_gram1121_run0 :=
  box27686_12_gram1121_run0_eq

private def box27686_12_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1121_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1121_left : Option (Grid 12) := box27686_12_gram1121_leftRows.map Grid.ofRows
private theorem box27686_12_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1121_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1121_left := by decide +kernel

private def box27686_12_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1121_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1121_right : Option (Grid 12) := box27686_12_gram1121_rightRows.map Grid.ofRows
private theorem box27686_12_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1121_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1121_right := by decide +kernel

private def box27686_12_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1121_left.bind (run row27686Orientation.signs 32 0x2130321021a761a5a273a6212130321043a721a7a273a3722130321021a761a5a273a372321021a7a273a6537653a372635221306320321021a7a2735273a37232a021303210a2732173a073a0726072a3715371703121303210))).map Grid.toRows)
private def box27686_12_gram1122_run0 : Option (Grid 12) := box27686_12_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1122_run0_eq : (box27686_12_gram1121_left.bind (run row27686Orientation.signs 32 0x2130321021a761a5a273a6212130321043a721a7a273a3722130321021a761a5a273a372321021a7a273a6537653a372635221306320321021a7a2735273a37232a021303210a2732173a073a0726072a3715371703121303210)) = box27686_12_gram1122_run0 := by decide +kernel

private def box27686_12_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1122_run0.bind (run row27686Orientation.signs 13 0x2130321021a761a5a273a6212130321043a721a7a273a3722130))).map Grid.toRows)
private def box27686_12_gram1122_run32 : Option (Grid 12) := box27686_12_gram1122_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1122_run32_eq : (box27686_12_gram1122_run0.bind (run row27686Orientation.signs 13 0x2130321021a761a5a273a6212130321043a721a7a273a3722130)) = box27686_12_gram1122_run32 := by decide +kernel

private theorem box27686_12_gram1122_run : box27686_12_gram1121_left.bind (run row27686Orientation.signs 45 0x2130321021a761a5a273a6212130321043a721a7a273a3722130321021a761a5a273a372321021a7a273a6537653a372635221306320321021a7a2735273a37232a021303210a2732173a073a0726072a3715371703121303210) = box27686_12_gram1122_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x2130321021a761a5a273a6212130321043a721a7a273a3722130321021a761a5a273a372321021a7a273a6537653a372635221306320321021a7a2735273a37232a021303210a2732173a073a0726072a3715371703121303210 box27686_12_gram1122_run0_eq (box27686_12_gram1122_run32_eq)

private def box27686_12_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1122_run32 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram1122_left : Option (Grid 12) := box27686_12_gram1122_leftRows.map Grid.ofRows
private theorem box27686_12_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1122_run32 0 0 1 7 (-31696927363953) false = box27686_12_gram1122_left := by decide +kernel

private def box27686_12_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1122_run32 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram1122_right : Option (Grid 12) := box27686_12_gram1122_rightRows.map Grid.ofRows
private theorem box27686_12_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1122_run32 0 0 1 7 (-31696927363953) true = box27686_12_gram1122_right := by decide +kernel

private def box27686_12_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1122_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a380a3a27382732173a073a37280a1537197314031762132a021a7617587a3a2732173a0739143a372a07275a1a3714371703176213210))).map Grid.toRows)
private def box27686_12_gram1123_run0 : Option (Grid 12) := box27686_12_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1123_run0_eq : (box27686_12_gram1122_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a380a3a27382732173a073a37280a1537197314031762132a021a7617587a3a2732173a0739143a372a07275a1a3714371703176213210)) = box27686_12_gram1123_run0 := by decide +kernel

private def box27686_12_gram1123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1123_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967186217621632132a0984084a7))).map Grid.toRows)
private def box27686_12_gram1123_run32 : Option (Grid 12) := box27686_12_gram1123_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1123_run32_eq : (box27686_12_gram1123_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967186217621632132a0984084a7)) = box27686_12_gram1123_run32 := by decide +kernel

private theorem box27686_12_gram1123_run : box27686_12_gram1122_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a380a3a27382732173a073a37280a1537197314031762132a021a7617587a3a2732173a0739143a372a07275a1a3714371703176213210) = box27686_12_gram1123_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a380a3a27382732173a073a37280a1537197314031762132a021a7617587a3a2732173a0739143a372a07275a1a3714371703176213210 box27686_12_gram1123_run0_eq (box27686_12_gram1123_run32_eq)

def box27686_12_gram1123 : Tree 12 := .close 43 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a380a3a27382732173a073a37280a1537197314031762132a021a7617587a3a2732173a0739143a372a07275a1a3714371703176213210
private theorem box27686_12_gram1123_checked : box27686_12_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1122_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1123_run (by decide +kernel)

private def box27686_12_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1122_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_12_gram1124_run0 : Option (Grid 12) := box27686_12_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1124_run0_eq : (box27686_12_gram1122_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_12_gram1124_run0 := by decide +kernel

private theorem box27686_12_gram1124_run : box27686_12_gram1122_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_12_gram1124_run0 :=
  box27686_12_gram1124_run0_eq

def box27686_12_gram1124 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_12_gram1124_checked : box27686_12_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1122_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1124_run (by decide +kernel)

def box27686_12_gram1122 : Tree 12 := .split 45 0x2130321021a761a5a273a6212130321043a721a7a273a3722130321021a761a5a273a372321021a7a273a6537653a372635221306320321021a7a2735273a37232a021303210a2732173a073a0726072a3715371703121303210 1 7 (-31696927363953) box27686_12_gram1123 box27686_12_gram1124
private theorem box27686_12_gram1122_checked : box27686_12_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1121_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1122_run box27686_12_gram1122_left_eq box27686_12_gram1122_right_eq box27686_12_gram1123_checked box27686_12_gram1124_checked

private def box27686_12_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1121_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210))).map Grid.toRows)
private def box27686_12_gram1125_run0 : Option (Grid 12) := box27686_12_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1125_run0_eq : (box27686_12_gram1121_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210)) = box27686_12_gram1125_run0 := by decide +kernel

private theorem box27686_12_gram1125_run : box27686_12_gram1121_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210) = box27686_12_gram1125_run0 :=
  box27686_12_gram1125_run0_eq

def box27686_12_gram1125 : Tree 12 := .close 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210
private theorem box27686_12_gram1125_checked : box27686_12_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1121_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1125_run (by decide +kernel)

def box27686_12_gram1121 : Tree 12 := .split 12 0x21a7a273321021a7a273321021a7a27375a1a471a3712130 3 7 (74256626509560) box27686_12_gram1122 box27686_12_gram1125
private theorem box27686_12_gram1121_checked : box27686_12_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1105_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1121_run box27686_12_gram1121_left_eq box27686_12_gram1121_right_eq box27686_12_gram1122_checked box27686_12_gram1125_checked

def box27686_12_gram1105 : Tree 12 := .split 2 0x32707031 1 10 (136392300865726) box27686_12_gram1106 box27686_12_gram1121
theorem box27686_12_gram1105_checked : box27686_12_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1071_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1105_run box27686_12_gram1105_left_eq box27686_12_gram1105_right_eq box27686_12_gram1106_checked box27686_12_gram1121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
