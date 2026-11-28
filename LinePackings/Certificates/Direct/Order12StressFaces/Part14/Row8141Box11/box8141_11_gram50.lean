module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

/-! # Gram checks for row 8141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram32_right.bind (run row8141Orientation.signs 9 0xb062b2a5a28582b6b2767240607140717031))).map Grid.toRows)
private def box8141_11_gram50_run0 : Option (Grid 12) := box8141_11_gram50_run0Rows.map Grid.ofRows
private theorem box8141_11_gram50_run0_eq : (box8141_11_gram32_right.bind (run row8141Orientation.signs 9 0xb062b2a5a28582b6b2767240607140717031)) = box8141_11_gram50_run0 := by decide +kernel

private theorem box8141_11_gram50_run : box8141_11_gram32_right.bind (run row8141Orientation.signs 9 0xb062b2a5a28582b6b2767240607140717031) = box8141_11_gram50_run0 :=
  box8141_11_gram50_run0_eq

private def box8141_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram50_run0 0 0 1 9 (142719556113707) false).map Grid.toRows)
private def box8141_11_gram50_left : Option (Grid 12) := box8141_11_gram50_leftRows.map Grid.ofRows
private theorem box8141_11_gram50_left_eq : splitChild? row8141Orientation.signs box8141_11_gram50_run0 0 0 1 9 (142719556113707) false = box8141_11_gram50_left := by decide +kernel

private def box8141_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram50_run0 0 0 1 9 (142719556113707) true).map Grid.toRows)
private def box8141_11_gram50_right : Option (Grid 12) := box8141_11_gram50_rightRows.map Grid.ofRows
private theorem box8141_11_gram50_right_eq : splitChild? row8141Orientation.signs box8141_11_gram50_run0 0 0 1 9 (142719556113707) true = box8141_11_gram50_right := by decide +kernel

private theorem box8141_11_gram51_run : box8141_11_gram50_left.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram50_left :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram50_left

private def box8141_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram50_left 0 0 1 7 (63056085371544) false).map Grid.toRows)
private def box8141_11_gram51_left : Option (Grid 12) := box8141_11_gram51_leftRows.map Grid.ofRows
private theorem box8141_11_gram51_left_eq : splitChild? row8141Orientation.signs box8141_11_gram50_left 0 0 1 7 (63056085371544) false = box8141_11_gram51_left := by decide +kernel

private def box8141_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram50_left 0 0 1 7 (63056085371544) true).map Grid.toRows)
private def box8141_11_gram51_right : Option (Grid 12) := box8141_11_gram51_rightRows.map Grid.ofRows
private theorem box8141_11_gram51_right_eq : splitChild? row8141Orientation.signs box8141_11_gram50_left 0 0 1 7 (63056085371544) true = box8141_11_gram51_right := by decide +kernel

private def box8141_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram51_left.bind (run row8141Orientation.signs 4 0x7240214040717031))).map Grid.toRows)
private def box8141_11_gram52_run0 : Option (Grid 12) := box8141_11_gram52_run0Rows.map Grid.ofRows
private theorem box8141_11_gram52_run0_eq : (box8141_11_gram51_left.bind (run row8141Orientation.signs 4 0x7240214040717031)) = box8141_11_gram52_run0 := by decide +kernel

private theorem box8141_11_gram52_run : box8141_11_gram51_left.bind (run row8141Orientation.signs 4 0x7240214040717031) = box8141_11_gram52_run0 :=
  box8141_11_gram52_run0_eq

private def box8141_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram52_run0 0 0 1 9 (132404636022293) false).map Grid.toRows)
private def box8141_11_gram52_left : Option (Grid 12) := box8141_11_gram52_leftRows.map Grid.ofRows
private theorem box8141_11_gram52_left_eq : splitChild? row8141Orientation.signs box8141_11_gram52_run0 0 0 1 9 (132404636022293) false = box8141_11_gram52_left := by decide +kernel

private def box8141_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram52_run0 0 0 1 9 (132404636022293) true).map Grid.toRows)
private def box8141_11_gram52_right : Option (Grid 12) := box8141_11_gram52_rightRows.map Grid.ofRows
private theorem box8141_11_gram52_right_eq : splitChild? row8141Orientation.signs box8141_11_gram52_run0 0 0 1 9 (132404636022293) true = box8141_11_gram52_right := by decide +kernel

private def box8141_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram52_left.bind (run row8141Orientation.signs 32 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1217096b782b672b6b276b2a5a285b17376b1b32121707240324051b9b19782b672b6b276b194b473b17343714071b370724076b996b7b097a174749190719041))).map Grid.toRows)
private def box8141_11_gram53_run0 : Option (Grid 12) := box8141_11_gram53_run0Rows.map Grid.ofRows
private theorem box8141_11_gram53_run0_eq : (box8141_11_gram52_left.bind (run row8141Orientation.signs 32 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1217096b782b672b6b276b2a5a285b17376b1b32121707240324051b9b19782b672b6b276b194b473b17343714071b370724076b996b7b097a174749190719041)) = box8141_11_gram53_run0 := by decide +kernel

private def box8141_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram53_run0.bind (run row8141Orientation.signs 32 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1))).map Grid.toRows)
private def box8141_11_gram53_run32 : Option (Grid 12) := box8141_11_gram53_run32Rows.map Grid.ofRows
private theorem box8141_11_gram53_run32_eq : (box8141_11_gram53_run0.bind (run row8141Orientation.signs 32 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1)) = box8141_11_gram53_run32 := by decide +kernel

private def box8141_11_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram53_run32.bind (run row8141Orientation.signs 22 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b7))).map Grid.toRows)
private def box8141_11_gram53_run64 : Option (Grid 12) := box8141_11_gram53_run64Rows.map Grid.ofRows
private theorem box8141_11_gram53_run64_eq : (box8141_11_gram53_run32.bind (run row8141Orientation.signs 22 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b7)) = box8141_11_gram53_run64 := by decide +kernel

private theorem box8141_11_gram53_run : box8141_11_gram52_left.bind (run row8141Orientation.signs 86 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1217096b782b672b6b276b2a5a285b17376b1b32121707240324051b9b19782b672b6b276b194b473b17343714071b370724076b996b7b097a174749190719041) = box8141_11_gram53_run64 :=
  run_from_eq row8141Orientation.signs 32 54 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1217096b782b672b6b276b2a5a285b17376b1b32121707240324051b9b19782b672b6b276b194b473b17343714071b370724076b996b7b097a174749190719041 box8141_11_gram53_run0_eq (run_from_eq row8141Orientation.signs 32 22 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1 box8141_11_gram53_run32_eq (box8141_11_gram53_run64_eq))

def box8141_11_gram53 : Tree 12 := .close 86 0x82a6829692a5a295a68498648264a472a952a671a2719271427192412170724076b9a9b8a1b874a8a49896b772b6a1b5b2a592a598648164a1b276b1967187b9a29792a56194617498649671a2712170a9b8519896b772b68196b276a1b5b2a5a2856194986451b296b176b1217096b782b672b6b276b2a5a285b17376b1b32121707240324051b9b19782b672b6b276b194b473b17343714071b370724076b996b7b097a174749190719041
private theorem box8141_11_gram53_checked : box8141_11_gram53.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram53_run (by decide +kernel)

private def box8141_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram52_right.bind (run row8141Orientation.signs 29 0x82b5b2a58196b276806276b1a285b1946194b471b071607196b782b6b276b19476b1b471b194b471b49696b776b1b194b470b07151b8b198b197))).map Grid.toRows)
private def box8141_11_gram54_run0 : Option (Grid 12) := box8141_11_gram54_run0Rows.map Grid.ofRows
private theorem box8141_11_gram54_run0_eq : (box8141_11_gram52_right.bind (run row8141Orientation.signs 29 0x82b5b2a58196b276806276b1a285b1946194b471b071607196b782b6b276b19476b1b471b194b471b49696b776b1b194b470b07151b8b198b197)) = box8141_11_gram54_run0 := by decide +kernel

private theorem box8141_11_gram54_run : box8141_11_gram52_right.bind (run row8141Orientation.signs 29 0x82b5b2a58196b276806276b1a285b1946194b471b071607196b782b6b276b19476b1b471b194b471b49696b776b1b194b470b07151b8b198b197) = box8141_11_gram54_run0 :=
  box8141_11_gram54_run0_eq

private def box8141_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram54_run0 0 0 1 7 (56796066210469) false).map Grid.toRows)
private def box8141_11_gram54_left : Option (Grid 12) := box8141_11_gram54_leftRows.map Grid.ofRows
private theorem box8141_11_gram54_left_eq : splitChild? row8141Orientation.signs box8141_11_gram54_run0 0 0 1 7 (56796066210469) false = box8141_11_gram54_left := by decide +kernel

private def box8141_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram54_run0 0 0 1 7 (56796066210469) true).map Grid.toRows)
private def box8141_11_gram54_right : Option (Grid 12) := box8141_11_gram54_rightRows.map Grid.ofRows
private theorem box8141_11_gram54_right_eq : splitChild? row8141Orientation.signs box8141_11_gram54_run0 0 0 1 7 (56796066210469) true = box8141_11_gram54_right := by decide +kernel

private def box8141_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram54_left.bind (run row8141Orientation.signs 16 0x219551b29241217072b6b2a5a2b882b5b2a5a28582b6b27676b1724040717031))).map Grid.toRows)
private def box8141_11_gram55_run0 : Option (Grid 12) := box8141_11_gram55_run0Rows.map Grid.ofRows
private theorem box8141_11_gram55_run0_eq : (box8141_11_gram54_left.bind (run row8141Orientation.signs 16 0x219551b29241217072b6b2a5a2b882b5b2a5a28582b6b27676b1724040717031)) = box8141_11_gram55_run0 := by decide +kernel

private theorem box8141_11_gram55_run : box8141_11_gram54_left.bind (run row8141Orientation.signs 16 0x219551b29241217072b6b2a5a2b882b5b2a5a28582b6b27676b1724040717031) = box8141_11_gram55_run0 :=
  box8141_11_gram55_run0_eq

def box8141_11_gram55 : Tree 12 := .close 16 0x219551b29241217072b6b2a5a2b882b5b2a5a28582b6b27676b1724040717031
private theorem box8141_11_gram55_checked : box8141_11_gram55.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram55_run (by decide +kernel)

private def box8141_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram54_right.bind (run row8141Orientation.signs 32 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a551b280625062a2716071217072b6b276a1b5b2a551b276b1a271b26190412170724051b8b19772b6a1b5b2a5a285b194b17380915091b471907140717031b370))).map Grid.toRows)
private def box8141_11_gram56_run0 : Option (Grid 12) := box8141_11_gram56_run0Rows.map Grid.ofRows
private theorem box8141_11_gram56_run0_eq : (box8141_11_gram54_right.bind (run row8141Orientation.signs 32 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a551b280625062a2716071217072b6b276a1b5b2a551b276b1a271b26190412170724051b8b19772b6a1b5b2a5a285b194b17380915091b471907140717031b370)) = box8141_11_gram56_run0 := by decide +kernel

private def box8141_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram56_run0.bind (run row8141Orientation.signs 16 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a5))).map Grid.toRows)
private def box8141_11_gram56_run32 : Option (Grid 12) := box8141_11_gram56_run32Rows.map Grid.ofRows
private theorem box8141_11_gram56_run32_eq : (box8141_11_gram56_run0.bind (run row8141Orientation.signs 16 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a5)) = box8141_11_gram56_run32 := by decide +kernel

private theorem box8141_11_gram56_run : box8141_11_gram54_right.bind (run row8141Orientation.signs 48 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a551b280625062a2716071217072b6b276a1b5b2a551b276b1a271b26190412170724051b8b19772b6a1b5b2a5a285b194b17380915091b471907140717031b370) = box8141_11_gram56_run32 :=
  run_from_eq row8141Orientation.signs 32 16 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a551b280625062a2716071217072b6b276a1b5b2a551b276b1a271b26190412170724051b8b19772b6a1b5b2a5a285b194b17380915091b471907140717031b370 box8141_11_gram56_run0_eq (box8141_11_gram56_run32_eq)

def box8141_11_gram56 : Tree 12 := .close 48 0x2095908550b25092b07290525091b261924151902170509872b621b6b2a592a551b280625062a2716071217072b6b276a1b5b2a551b276b1a271b26190412170724051b8b19772b6a1b5b2a5a285b194b17380915091b471907140717031b370
private theorem box8141_11_gram56_checked : box8141_11_gram56.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram56_run (by decide +kernel)

def box8141_11_gram54 : Tree 12 := .split 29 0x82b5b2a58196b276806276b1a285b1946194b471b071607196b782b6b276b19476b1b471b194b471b49696b776b1b194b470b07151b8b198b197 1 7 (56796066210469) box8141_11_gram55 box8141_11_gram56
private theorem box8141_11_gram54_checked : box8141_11_gram54.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram54_run box8141_11_gram54_left_eq box8141_11_gram54_right_eq box8141_11_gram55_checked box8141_11_gram56_checked

def box8141_11_gram52 : Tree 12 := .split 4 0x7240214040717031 1 9 (132404636022293) box8141_11_gram53 box8141_11_gram54
private theorem box8141_11_gram52_checked : box8141_11_gram52.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram52_run box8141_11_gram52_left_eq box8141_11_gram52_right_eq box8141_11_gram53_checked box8141_11_gram54_checked

private def box8141_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram51_right.bind (run row8141Orientation.signs 32 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b1946194b17376b1b471b370b194b173b471b071b37051b896b7b19476b1b471b071b194b471b194b473b173b370b071b194b470b07172402140b197437140717031))).map Grid.toRows)
private def box8141_11_gram57_run0 : Option (Grid 12) := box8141_11_gram57_run0Rows.map Grid.ofRows
private theorem box8141_11_gram57_run0_eq : (box8141_11_gram51_right.bind (run row8141Orientation.signs 32 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b1946194b17376b1b471b370b194b173b471b071b37051b896b7b19476b1b471b071b194b471b194b473b173b370b071b194b470b07172402140b197437140717031)) = box8141_11_gram57_run0 := by decide +kernel

private def box8141_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram57_run0.bind (run row8141Orientation.signs 14 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b194))).map Grid.toRows)
private def box8141_11_gram57_run32 : Option (Grid 12) := box8141_11_gram57_run32Rows.map Grid.ofRows
private theorem box8141_11_gram57_run32_eq : (box8141_11_gram57_run0.bind (run row8141Orientation.signs 14 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b194)) = box8141_11_gram57_run32 := by decide +kernel

private theorem box8141_11_gram57_run : box8141_11_gram51_right.bind (run row8141Orientation.signs 46 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b1946194b17376b1b471b370b194b173b471b071b37051b896b7b19476b1b471b071b194b471b194b473b173b370b071b194b470b07172402140b197437140717031) = box8141_11_gram57_run32 :=
  run_from_eq row8141Orientation.signs 32 14 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b1946194b17376b1b471b370b194b173b471b071b37051b896b7b19476b1b471b071b194b471b194b473b173b370b071b194b470b07172402140b197437140717031 box8141_11_gram57_run0_eq (box8141_11_gram57_run32_eq)

private def box8141_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram57_run32 0 0 1 9 (132404636022293) false).map Grid.toRows)
private def box8141_11_gram57_left : Option (Grid 12) := box8141_11_gram57_leftRows.map Grid.ofRows
private theorem box8141_11_gram57_left_eq : splitChild? row8141Orientation.signs box8141_11_gram57_run32 0 0 1 9 (132404636022293) false = box8141_11_gram57_left := by decide +kernel

private def box8141_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram57_run32 0 0 1 9 (132404636022293) true).map Grid.toRows)
private def box8141_11_gram57_right : Option (Grid 12) := box8141_11_gram57_rightRows.map Grid.ofRows
private theorem box8141_11_gram57_right_eq : splitChild? row8141Orientation.signs box8141_11_gram57_run32 0 0 1 9 (132404636022293) true = box8141_11_gram57_right := by decide +kernel

private def box8141_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram57_left.bind (run row8141Orientation.signs 7 0x519872b681648196b2a5a2856194))).map Grid.toRows)
private def box8141_11_gram58_run0 : Option (Grid 12) := box8141_11_gram58_run0Rows.map Grid.ofRows
private theorem box8141_11_gram58_run0_eq : (box8141_11_gram57_left.bind (run row8141Orientation.signs 7 0x519872b681648196b2a5a2856194)) = box8141_11_gram58_run0 := by decide +kernel

private theorem box8141_11_gram58_run : box8141_11_gram57_left.bind (run row8141Orientation.signs 7 0x519872b681648196b2a5a2856194) = box8141_11_gram58_run0 :=
  box8141_11_gram58_run0_eq

private def box8141_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram58_run0 0 0 1 7 (69316104532618) false).map Grid.toRows)
private def box8141_11_gram58_left : Option (Grid 12) := box8141_11_gram58_leftRows.map Grid.ofRows
private theorem box8141_11_gram58_left_eq : splitChild? row8141Orientation.signs box8141_11_gram58_run0 0 0 1 7 (69316104532618) false = box8141_11_gram58_left := by decide +kernel

private def box8141_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram58_run0 0 0 1 7 (69316104532618) true).map Grid.toRows)
private def box8141_11_gram58_right : Option (Grid 12) := box8141_11_gram58_rightRows.map Grid.ofRows
private theorem box8141_11_gram58_right_eq : splitChild? row8141Orientation.signs box8141_11_gram58_run0 0 0 1 7 (69316104532618) true = box8141_11_gram58_right := by decide +kernel

private def box8141_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram58_left.bind (run row8141Orientation.signs 18 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a27121707240a1b5b17340717031))).map Grid.toRows)
private def box8141_11_gram59_run0 : Option (Grid 12) := box8141_11_gram59_run0Rows.map Grid.ofRows
private theorem box8141_11_gram59_run0_eq : (box8141_11_gram58_left.bind (run row8141Orientation.signs 18 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a27121707240a1b5b17340717031)) = box8141_11_gram59_run0 := by decide +kernel

private theorem box8141_11_gram59_run : box8141_11_gram58_left.bind (run row8141Orientation.signs 18 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a27121707240a1b5b17340717031) = box8141_11_gram59_run0 :=
  box8141_11_gram59_run0_eq

def box8141_11_gram59 : Tree 12 := .close 18 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a27121707240a1b5b17340717031
private theorem box8141_11_gram59_checked : box8141_11_gram59.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram59_run (by decide +kernel)

private def box8141_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram58_right.bind (run row8141Orientation.signs 13 0x219551b2b2619241217072b6b2a5a27121707240a1b5b1737031))).map Grid.toRows)
private def box8141_11_gram60_run0 : Option (Grid 12) := box8141_11_gram60_run0Rows.map Grid.ofRows
private theorem box8141_11_gram60_run0_eq : (box8141_11_gram58_right.bind (run row8141Orientation.signs 13 0x219551b2b2619241217072b6b2a5a27121707240a1b5b1737031)) = box8141_11_gram60_run0 := by decide +kernel

private theorem box8141_11_gram60_run : box8141_11_gram58_right.bind (run row8141Orientation.signs 13 0x219551b2b2619241217072b6b2a5a27121707240a1b5b1737031) = box8141_11_gram60_run0 :=
  box8141_11_gram60_run0_eq

def box8141_11_gram60 : Tree 12 := .close 13 0x219551b2b2619241217072b6b2a5a27121707240a1b5b1737031
private theorem box8141_11_gram60_checked : box8141_11_gram60.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram60_run (by decide +kernel)

def box8141_11_gram58 : Tree 12 := .split 7 0x519872b681648196b2a5a2856194 1 7 (69316104532618) box8141_11_gram59 box8141_11_gram60
private theorem box8141_11_gram58_checked : box8141_11_gram58.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram58_run box8141_11_gram58_left_eq box8141_11_gram58_right_eq box8141_11_gram59_checked box8141_11_gram60_checked

private def box8141_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram57_right.bind (run row8141Orientation.signs 32 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b07160712170724090b772b6a1b5b2a5a285b19451b2806276b1b491b07160714071b261217081b951b8b19782b672b6b276b2a5a285b194619476b17491b4719071))).map Grid.toRows)
private def box8141_11_gram61_run0 : Option (Grid 12) := box8141_11_gram61_run0Rows.map Grid.ofRows
private theorem box8141_11_gram61_run0_eq : (box8141_11_gram57_right.bind (run row8141Orientation.signs 32 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b07160712170724090b772b6a1b5b2a5a285b19451b2806276b1b491b07160714071b261217081b951b8b19782b672b6b276b2a5a285b194619476b17491b4719071)) = box8141_11_gram61_run0 := by decide +kernel

private def box8141_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram61_run0.bind (run row8141Orientation.signs 18 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b071))).map Grid.toRows)
private def box8141_11_gram61_run32 : Option (Grid 12) := box8141_11_gram61_run32Rows.map Grid.ofRows
private theorem box8141_11_gram61_run32_eq : (box8141_11_gram61_run0.bind (run row8141Orientation.signs 18 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b071)) = box8141_11_gram61_run32 := by decide +kernel

private theorem box8141_11_gram61_run : box8141_11_gram57_right.bind (run row8141Orientation.signs 50 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b07160712170724090b772b6a1b5b2a5a285b19451b2806276b1b491b07160714071b261217081b951b8b19782b672b6b276b2a5a285b194619476b17491b4719071) = box8141_11_gram61_run32 :=
  run_from_eq row8141Orientation.signs 32 18 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b07160712170724090b772b6a1b5b2a5a285b19451b2806276b1b491b07160714071b261217081b951b8b19782b672b6b276b2a5a285b194619476b17491b4719071 box8141_11_gram61_run0_eq (box8141_11_gram61_run32_eq)

def box8141_11_gram61 : Tree 12 := .close 50 0x712072b6b2a5219551b2a271b26192415190217050b890b772b6b2a550628091a271b07160712170724090b772b6a1b5b2a5a285b19451b2806276b1b491b07160714071b261217081b951b8b19782b672b6b276b2a5a285b194619476b17491b4719071
private theorem box8141_11_gram61_checked : box8141_11_gram61.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram61_run (by decide +kernel)

def box8141_11_gram57 : Tree 12 := .split 46 0x96b782b6b276b194619476b1b47196b7b194619476b1b47196b7b1946194b17376b1b471b370b194b173b471b071b37051b896b7b19476b1b471b071b194b471b194b473b173b370b071b194b470b07172402140b197437140717031 1 9 (132404636022293) box8141_11_gram58 box8141_11_gram61
private theorem box8141_11_gram57_checked : box8141_11_gram57.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram57_run box8141_11_gram57_left_eq box8141_11_gram57_right_eq box8141_11_gram58_checked box8141_11_gram61_checked

def box8141_11_gram51 : Tree 12 := .split 0 0x0 1 7 (63056085371544) box8141_11_gram52 box8141_11_gram57
private theorem box8141_11_gram51_checked : box8141_11_gram51.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram51_run box8141_11_gram51_left_eq box8141_11_gram51_right_eq box8141_11_gram52_checked box8141_11_gram57_checked

private def box8141_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram50_right.bind (run row8141Orientation.signs 4 0xb194b470b071b197))).map Grid.toRows)
private def box8141_11_gram62_run0 : Option (Grid 12) := box8141_11_gram62_run0Rows.map Grid.ofRows
private theorem box8141_11_gram62_run0_eq : (box8141_11_gram50_right.bind (run row8141Orientation.signs 4 0xb194b470b071b197)) = box8141_11_gram62_run0 := by decide +kernel

private theorem box8141_11_gram62_run : box8141_11_gram50_right.bind (run row8141Orientation.signs 4 0xb194b470b071b197) = box8141_11_gram62_run0 :=
  box8141_11_gram62_run0_eq

private def box8141_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram62_run0 0 0 1 7 (63056085371544) false).map Grid.toRows)
private def box8141_11_gram62_left : Option (Grid 12) := box8141_11_gram62_leftRows.map Grid.ofRows
private theorem box8141_11_gram62_left_eq : splitChild? row8141Orientation.signs box8141_11_gram62_run0 0 0 1 7 (63056085371544) false = box8141_11_gram62_left := by decide +kernel

private def box8141_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram62_run0 0 0 1 7 (63056085371544) true).map Grid.toRows)
private def box8141_11_gram62_right : Option (Grid 12) := box8141_11_gram62_rightRows.map Grid.ofRows
private theorem box8141_11_gram62_right_eq : splitChild? row8141Orientation.signs box8141_11_gram62_run0 0 0 1 7 (63056085371544) true = box8141_11_gram62_right := by decide +kernel

private def box8141_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram62_left.bind (run row8141Orientation.signs 29 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b19476b1b47072402140b19740717031))).map Grid.toRows)
private def box8141_11_gram63_run0 : Option (Grid 12) := box8141_11_gram63_run0Rows.map Grid.ofRows
private theorem box8141_11_gram63_run0_eq : (box8141_11_gram62_left.bind (run row8141Orientation.signs 29 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b19476b1b47072402140b19740717031)) = box8141_11_gram63_run0 := by decide +kernel

private theorem box8141_11_gram63_run : box8141_11_gram62_left.bind (run row8141Orientation.signs 29 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b19476b1b47072402140b19740717031) = box8141_11_gram63_run0 :=
  box8141_11_gram63_run0_eq

def box8141_11_gram63 : Tree 12 := .close 29 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b19476b1b47072402140b19740717031
private theorem box8141_11_gram63_checked : box8141_11_gram63.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram63_run (by decide +kernel)

private def box8141_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram62_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram64_run0 : Option (Grid 12) := box8141_11_gram64_run0Rows.map Grid.ofRows
private theorem box8141_11_gram64_run0_eq : (box8141_11_gram62_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram64_run0 := by decide +kernel

private theorem box8141_11_gram64_run : box8141_11_gram62_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram64_run0 :=
  box8141_11_gram64_run0_eq

def box8141_11_gram64 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram64_checked : box8141_11_gram64.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram64_run (by decide +kernel)

def box8141_11_gram62 : Tree 12 := .split 4 0xb194b470b071b197 1 7 (63056085371544) box8141_11_gram63 box8141_11_gram64
private theorem box8141_11_gram62_checked : box8141_11_gram62.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram62_run box8141_11_gram62_left_eq box8141_11_gram62_right_eq box8141_11_gram63_checked box8141_11_gram64_checked

def box8141_11_gram50 : Tree 12 := .split 9 0xb062b2a5a28582b6b2767240607140717031 1 9 (142719556113707) box8141_11_gram51 box8141_11_gram62
theorem box8141_11_gram50_checked : box8141_11_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram50_run box8141_11_gram50_left_eq box8141_11_gram50_right_eq box8141_11_gram51_checked box8141_11_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
