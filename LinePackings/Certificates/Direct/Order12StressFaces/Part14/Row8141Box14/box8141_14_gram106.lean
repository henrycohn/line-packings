module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram105_left.bind (run row8141Orientation.signs 6 0xb0626071724076b140717031))).map Grid.toRows)
private def box8141_14_gram106_run0 : Option (Grid 12) := box8141_14_gram106_run0Rows.map Grid.ofRows
private theorem box8141_14_gram106_run0_eq : (box8141_14_gram105_left.bind (run row8141Orientation.signs 6 0xb0626071724076b140717031)) = box8141_14_gram106_run0 := by decide +kernel

private theorem box8141_14_gram106_run : box8141_14_gram105_left.bind (run row8141Orientation.signs 6 0xb0626071724076b140717031) = box8141_14_gram106_run0 :=
  box8141_14_gram106_run0_eq

private def box8141_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram106_run0 0 0 1 9 (133991484587549) false).map Grid.toRows)
private def box8141_14_gram106_left : Option (Grid 12) := box8141_14_gram106_leftRows.map Grid.ofRows
private theorem box8141_14_gram106_left_eq : splitChild? row8141Orientation.signs box8141_14_gram106_run0 0 0 1 9 (133991484587549) false = box8141_14_gram106_left := by decide +kernel

private def box8141_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram106_run0 0 0 1 9 (133991484587549) true).map Grid.toRows)
private def box8141_14_gram106_right : Option (Grid 12) := box8141_14_gram106_rightRows.map Grid.ofRows
private theorem box8141_14_gram106_right_eq : splitChild? row8141Orientation.signs box8141_14_gram106_run0 0 0 1 9 (133991484587549) true = box8141_14_gram106_right := by decide +kernel

private def box8141_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram106_left.bind (run row8141Orientation.signs 1 0xb198))).map Grid.toRows)
private def box8141_14_gram107_run0 : Option (Grid 12) := box8141_14_gram107_run0Rows.map Grid.ofRows
private theorem box8141_14_gram107_run0_eq : (box8141_14_gram106_left.bind (run row8141Orientation.signs 1 0xb198)) = box8141_14_gram107_run0 := by decide +kernel

private theorem box8141_14_gram107_run : box8141_14_gram106_left.bind (run row8141Orientation.signs 1 0xb198) = box8141_14_gram107_run0 :=
  box8141_14_gram107_run0_eq

private def box8141_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram107_run0 0 0 1 7 (57926924722066) false).map Grid.toRows)
private def box8141_14_gram107_left : Option (Grid 12) := box8141_14_gram107_leftRows.map Grid.ofRows
private theorem box8141_14_gram107_left_eq : splitChild? row8141Orientation.signs box8141_14_gram107_run0 0 0 1 7 (57926924722066) false = box8141_14_gram107_left := by decide +kernel

private def box8141_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram107_run0 0 0 1 7 (57926924722066) true).map Grid.toRows)
private def box8141_14_gram107_right : Option (Grid 12) := box8141_14_gram107_rightRows.map Grid.ofRows
private theorem box8141_14_gram107_right_eq : splitChild? row8141Orientation.signs box8141_14_gram107_run0 0 0 1 7 (57926924722066) true = box8141_14_gram107_right := by decide +kernel

private def box8141_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram107_left.bind (run row8141Orientation.signs 32 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b9519896b793b7b2768276819461949864876476b19671b371b3707240324096b76174b17396b176b14371b0714071b3213240214051b9b197b2767491437140717031))).map Grid.toRows)
private def box8141_14_gram108_run0 : Option (Grid 12) := box8141_14_gram108_run0Rows.map Grid.ofRows
private theorem box8141_14_gram108_run0_eq : (box8141_14_gram107_left.bind (run row8141Orientation.signs 32 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b9519896b793b7b2768276819461949864876476b19671b371b3707240324096b76174b17396b176b14371b0714071b3213240214051b9b197b2767491437140717031)) = box8141_14_gram108_run0 := by decide +kernel

private def box8141_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram108_run0.bind (run row8141Orientation.signs 28 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b95198))).map Grid.toRows)
private def box8141_14_gram108_run32 : Option (Grid 12) := box8141_14_gram108_run32Rows.map Grid.ofRows
private theorem box8141_14_gram108_run32_eq : (box8141_14_gram108_run0.bind (run row8141Orientation.signs 28 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b95198)) = box8141_14_gram108_run32 := by decide +kernel

private theorem box8141_14_gram108_run : box8141_14_gram107_left.bind (run row8141Orientation.signs 60 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b9519896b793b7b2768276819461949864876476b19671b371b3707240324096b76174b17396b176b14371b0714071b3213240214051b9b197b2767491437140717031) = box8141_14_gram108_run32 :=
  run_from_eq row8141Orientation.signs 32 28 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b9519896b793b7b2768276819461949864876476b19671b371b3707240324096b76174b17396b176b14371b0714071b3213240214051b9b197b2767491437140717031 box8141_14_gram108_run0_eq (box8141_14_gram108_run32_eq)

def box8141_14_gram108 : Tree 12 := .close 60 0x82a772b6a2b5b2a5a29592636371a271217087b976b9a9b8a1b896b763b7b39772b6a1b5b2a5a28561946174986481649671937176b9519896b793b7b2768276819461949864876476b19671b371b3707240324096b76174b17396b176b14371b0714071b3213240214051b9b197b2767491437140717031
private theorem box8141_14_gram108_checked : box8141_14_gram108.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram108_run (by decide +kernel)

private def box8141_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram107_right.bind (run row8141Orientation.signs 32 0x96b772b6b2a5a285619476b196b782b68196b2766194806276b1b37096b7b17376b1b071b3707240b197b09782b6b276b194b47140719041b470b198b197b09781747491907140717031))).map Grid.toRows)
private def box8141_14_gram109_run0 : Option (Grid 12) := box8141_14_gram109_run0Rows.map Grid.ofRows
private theorem box8141_14_gram109_run0_eq : (box8141_14_gram107_right.bind (run row8141Orientation.signs 32 0x96b772b6b2a5a285619476b196b782b68196b2766194806276b1b37096b7b17376b1b071b3707240b197b09782b6b276b194b47140719041b470b198b197b09781747491907140717031)) = box8141_14_gram109_run0 := by decide +kernel

private def box8141_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram109_run0.bind (run row8141Orientation.signs 5 0x96b772b6b2a5a2856194))).map Grid.toRows)
private def box8141_14_gram109_run32 : Option (Grid 12) := box8141_14_gram109_run32Rows.map Grid.ofRows
private theorem box8141_14_gram109_run32_eq : (box8141_14_gram109_run0.bind (run row8141Orientation.signs 5 0x96b772b6b2a5a2856194)) = box8141_14_gram109_run32 := by decide +kernel

private theorem box8141_14_gram109_run : box8141_14_gram107_right.bind (run row8141Orientation.signs 37 0x96b772b6b2a5a285619476b196b782b68196b2766194806276b1b37096b7b17376b1b071b3707240b197b09782b6b276b194b47140719041b470b198b197b09781747491907140717031) = box8141_14_gram109_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x96b772b6b2a5a285619476b196b782b68196b2766194806276b1b37096b7b17376b1b071b3707240b197b09782b6b276b194b47140719041b470b198b197b09781747491907140717031 box8141_14_gram109_run0_eq (box8141_14_gram109_run32_eq)

private def box8141_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram109_run32 0 0 1 9 (129149301596739) false).map Grid.toRows)
private def box8141_14_gram109_left : Option (Grid 12) := box8141_14_gram109_leftRows.map Grid.ofRows
private theorem box8141_14_gram109_left_eq : splitChild? row8141Orientation.signs box8141_14_gram109_run32 0 0 1 9 (129149301596739) false = box8141_14_gram109_left := by decide +kernel

private def box8141_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram109_run32 0 0 1 9 (129149301596739) true).map Grid.toRows)
private def box8141_14_gram109_right : Option (Grid 12) := box8141_14_gram109_rightRows.map Grid.ofRows
private theorem box8141_14_gram109_right_eq : splitChild? row8141Orientation.signs box8141_14_gram109_run32 0 0 1 9 (129149301596739) true = box8141_14_gram109_right := by decide +kernel

private def box8141_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram109_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959263ba7193716371a27121707240324076b9a9b8a1b874a896b793b763b7a1b5a184617498648764816476b19671b3714371407151b9b1976194967461747491))).map Grid.toRows)
private def box8141_14_gram110_run0 : Option (Grid 12) := box8141_14_gram110_run0Rows.map Grid.ofRows
private theorem box8141_14_gram110_run0_eq : (box8141_14_gram109_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959263ba7193716371a27121707240324076b9a9b8a1b874a896b793b763b7a1b5a184617498648764816476b19671b3714371407151b9b1976194967461747491)) = box8141_14_gram110_run0 := by decide +kernel

private def box8141_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram110_run0.bind (run row8141Orientation.signs 3 0x72b6b2a5a295))).map Grid.toRows)
private def box8141_14_gram110_run32 : Option (Grid 12) := box8141_14_gram110_run32Rows.map Grid.ofRows
private theorem box8141_14_gram110_run32_eq : (box8141_14_gram110_run0.bind (run row8141Orientation.signs 3 0x72b6b2a5a295)) = box8141_14_gram110_run32 := by decide +kernel

private theorem box8141_14_gram110_run : box8141_14_gram109_left.bind (run row8141Orientation.signs 35 0x72b6b2a5a2959263ba7193716371a27121707240324076b9a9b8a1b874a896b793b763b7a1b5a184617498648764816476b19671b3714371407151b9b1976194967461747491) = box8141_14_gram110_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x72b6b2a5a2959263ba7193716371a27121707240324076b9a9b8a1b874a896b793b763b7a1b5a184617498648764816476b19671b3714371407151b9b1976194967461747491 box8141_14_gram110_run0_eq (box8141_14_gram110_run32_eq)

def box8141_14_gram110 : Tree 12 := .close 35 0x72b6b2a5a2959263ba7193716371a27121707240324076b9a9b8a1b874a896b793b763b7a1b5a184617498648764816476b19671b3714371407151b9b1976194967461747491
private theorem box8141_14_gram110_checked : box8141_14_gram110.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram110_run (by decide +kernel)

private def box8141_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram109_right.bind (run row8141Orientation.signs 32 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6a1b5b2a5a285816451b28062506260719041217072405198b2768276a184617498648764816476b14071724051b996b7b19761949674617476b1749180919071))).map Grid.toRows)
private def box8141_14_gram111_run0 : Option (Grid 12) := box8141_14_gram111_run0Rows.map Grid.ofRows
private theorem box8141_14_gram111_run0_eq : (box8141_14_gram109_right.bind (run row8141Orientation.signs 32 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6a1b5b2a5a285816451b28062506260719041217072405198b2768276a184617498648764816476b14071724051b996b7b19761949674617476b1749180919071)) = box8141_14_gram111_run0 := by decide +kernel

private def box8141_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram111_run0.bind (run row8141Orientation.signs 15 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6))).map Grid.toRows)
private def box8141_14_gram111_run32 : Option (Grid 12) := box8141_14_gram111_run32Rows.map Grid.ofRows
private theorem box8141_14_gram111_run32_eq : (box8141_14_gram111_run0.bind (run row8141Orientation.signs 15 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6)) = box8141_14_gram111_run32 := by decide +kernel

private theorem box8141_14_gram111_run : box8141_14_gram109_right.bind (run row8141Orientation.signs 47 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6a1b5b2a5a285816451b28062506260719041217072405198b2768276a184617498648764816476b14071724051b996b7b19761949674617476b1749180919071) = box8141_14_gram111_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6a1b5b2a5a285816451b28062506260719041217072405198b2768276a184617498648764816476b14071724051b996b7b19761949674617476b1749180919071 box8141_14_gram111_run0_eq (box8141_14_gram111_run32_eq)

def box8141_14_gram111 : Tree 12 := .close 47 0xa176a684a18476b1a470a4866194a052a671a2712170a1b8509896b772b6a1b5b2a5a285816451b28062506260719041217072405198b2768276a184617498648764816476b14071724051b996b7b19761949674617476b1749180919071
private theorem box8141_14_gram111_checked : box8141_14_gram111.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram111_run (by decide +kernel)

def box8141_14_gram109 : Tree 12 := .split 37 0x96b772b6b2a5a285619476b196b782b68196b2766194806276b1b37096b7b17376b1b071b3707240b197b09782b6b276b194b47140719041b470b198b197b09781747491907140717031 1 9 (129149301596739) box8141_14_gram110 box8141_14_gram111
private theorem box8141_14_gram109_checked : box8141_14_gram109.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram107_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram109_run box8141_14_gram109_left_eq box8141_14_gram109_right_eq box8141_14_gram110_checked box8141_14_gram111_checked

def box8141_14_gram107 : Tree 12 := .split 1 0xb198 1 7 (57926924722066) box8141_14_gram108 box8141_14_gram109
private theorem box8141_14_gram107_checked : box8141_14_gram107.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram107_run box8141_14_gram107_left_eq box8141_14_gram107_right_eq box8141_14_gram108_checked box8141_14_gram109_checked

private def box8141_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram106_right.bind (run row8141Orientation.signs 9 0xb194b471b194b4716370b194b470b071b197))).map Grid.toRows)
private def box8141_14_gram112_run0 : Option (Grid 12) := box8141_14_gram112_run0Rows.map Grid.ofRows
private theorem box8141_14_gram112_run0_eq : (box8141_14_gram106_right.bind (run row8141Orientation.signs 9 0xb194b471b194b4716370b194b470b071b197)) = box8141_14_gram112_run0 := by decide +kernel

private theorem box8141_14_gram112_run : box8141_14_gram106_right.bind (run row8141Orientation.signs 9 0xb194b471b194b4716370b194b470b071b197) = box8141_14_gram112_run0 :=
  box8141_14_gram112_run0_eq

private def box8141_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram112_run0 0 0 1 7 (57926924722066) false).map Grid.toRows)
private def box8141_14_gram112_left : Option (Grid 12) := box8141_14_gram112_leftRows.map Grid.ofRows
private theorem box8141_14_gram112_left_eq : splitChild? row8141Orientation.signs box8141_14_gram112_run0 0 0 1 7 (57926924722066) false = box8141_14_gram112_left := by decide +kernel

private def box8141_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram112_run0 0 0 1 7 (57926924722066) true).map Grid.toRows)
private def box8141_14_gram112_right : Option (Grid 12) := box8141_14_gram112_rightRows.map Grid.ofRows
private theorem box8141_14_gram112_right_eq : splitChild? row8141Orientation.signs box8141_14_gram112_run0 0 0 1 7 (57926924722066) true = box8141_14_gram112_right := by decide +kernel

private def box8141_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram112_left.bind (run row8141Orientation.signs 14 0x96b7806276b182b68196b2766194b071904196b7b19776b140717031))).map Grid.toRows)
private def box8141_14_gram113_run0 : Option (Grid 12) := box8141_14_gram113_run0Rows.map Grid.ofRows
private theorem box8141_14_gram113_run0_eq : (box8141_14_gram112_left.bind (run row8141Orientation.signs 14 0x96b7806276b182b68196b2766194b071904196b7b19776b140717031)) = box8141_14_gram113_run0 := by decide +kernel

private theorem box8141_14_gram113_run : box8141_14_gram112_left.bind (run row8141Orientation.signs 14 0x96b7806276b182b68196b2766194b071904196b7b19776b140717031) = box8141_14_gram113_run0 :=
  box8141_14_gram113_run0_eq

private def box8141_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram113_run0 0 0 1 9 (138833667578358) false).map Grid.toRows)
private def box8141_14_gram113_left : Option (Grid 12) := box8141_14_gram113_leftRows.map Grid.ofRows
private theorem box8141_14_gram113_left_eq : splitChild? row8141Orientation.signs box8141_14_gram113_run0 0 0 1 9 (138833667578358) false = box8141_14_gram113_left := by decide +kernel

private def box8141_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram113_run0 0 0 1 9 (138833667578358) true).map Grid.toRows)
private def box8141_14_gram113_right : Option (Grid 12) := box8141_14_gram113_rightRows.map Grid.ofRows
private theorem box8141_14_gram113_right_eq : splitChild? row8141Orientation.signs box8141_14_gram113_run0 0 0 1 9 (138833667578358) true = box8141_14_gram113_right := by decide +kernel

private def box8141_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram113_left.bind (run row8141Orientation.signs 32 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a28561949864816490718071519072405198509896b790b78276a18461749864876481648062506276b1b07160714071724051b9b197619496746174749180919071))).map Grid.toRows)
private def box8141_14_gram114_run0 : Option (Grid 12) := box8141_14_gram114_run0Rows.map Grid.ofRows
private theorem box8141_14_gram114_run0_eq : (box8141_14_gram113_left.bind (run row8141Orientation.signs 32 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a28561949864816490718071519072405198509896b790b78276a18461749864876481648062506276b1b07160714071724051b9b197619496746174749180919071)) = box8141_14_gram114_run0 := by decide +kernel

private def box8141_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram114_run0.bind (run row8141Orientation.signs 17 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a285))).map Grid.toRows)
private def box8141_14_gram114_run32 : Option (Grid 12) := box8141_14_gram114_run32Rows.map Grid.ofRows
private theorem box8141_14_gram114_run32_eq : (box8141_14_gram114_run0.bind (run row8141Orientation.signs 17 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a285)) = box8141_14_gram114_run32 := by decide +kernel

private theorem box8141_14_gram114_run : box8141_14_gram113_left.bind (run row8141Orientation.signs 49 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a28561949864816490718071519072405198509896b790b78276a18461749864876481648062506276b1b07160714071724051b9b197619496746174749180919071) = box8141_14_gram114_run32 :=
  run_from_eq row8141Orientation.signs 32 17 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a28561949864816490718071519072405198509896b790b78276a18461749864876481648062506276b1b07160714071724051b9b197619496746174749180919071 box8141_14_gram114_run0_eq (box8141_14_gram114_run32_eq)

def box8141_14_gram114 : Tree 12 := .close 49 0xa684a671a470a170a486a1848164a052a671a2712170a1b8509872b6a1b5b2a5a28561949864816490718071519072405198509896b790b78276a18461749864876481648062506276b1b07160714071724051b9b197619496746174749180919071
private theorem box8141_14_gram114_checked : box8141_14_gram114.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram114_run (by decide +kernel)

private def box8141_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram113_right.bind (run row8141Orientation.signs 18 0x54915190619450626071324053b996b776b1b3714371b37051b8b197b194749193719071))).map Grid.toRows)
private def box8141_14_gram115_run0 : Option (Grid 12) := box8141_14_gram115_run0Rows.map Grid.ofRows
private theorem box8141_14_gram115_run0_eq : (box8141_14_gram113_right.bind (run row8141Orientation.signs 18 0x54915190619450626071324053b996b776b1b3714371b37051b8b197b194749193719071)) = box8141_14_gram115_run0 := by decide +kernel

private theorem box8141_14_gram115_run : box8141_14_gram113_right.bind (run row8141Orientation.signs 18 0x54915190619450626071324053b996b776b1b3714371b37051b8b197b194749193719071) = box8141_14_gram115_run0 :=
  box8141_14_gram115_run0_eq

private def box8141_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram115_run0 0 0 1 7 (55012068475730) false).map Grid.toRows)
private def box8141_14_gram115_left : Option (Grid 12) := box8141_14_gram115_leftRows.map Grid.ofRows
private theorem box8141_14_gram115_left_eq : splitChild? row8141Orientation.signs box8141_14_gram115_run0 0 0 1 7 (55012068475730) false = box8141_14_gram115_left := by decide +kernel

private def box8141_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram115_run0 0 0 1 7 (55012068475730) true).map Grid.toRows)
private def box8141_14_gram115_right : Option (Grid 12) := box8141_14_gram115_rightRows.map Grid.ofRows
private theorem box8141_14_gram115_right_eq : splitChild? row8141Orientation.signs box8141_14_gram115_run0 0 0 1 7 (55012068475730) true = box8141_14_gram115_right := by decide +kernel

private def box8141_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram115_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764816476b175409240724096b76174549392435362506276b163714371607140719041324051b893b7b1979674617476b174918091b37193714371907140717031))).map Grid.toRows)
private def box8141_14_gram116_run0 : Option (Grid 12) := box8141_14_gram116_run0Rows.map Grid.ofRows
private theorem box8141_14_gram116_run0_eq : (box8141_14_gram115_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764816476b175409240724096b76174549392435362506276b163714371607140719041324051b893b7b1979674617476b174918091b37193714371907140717031)) = box8141_14_gram116_run0 := by decide +kernel

private def box8141_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram116_run0.bind (run row8141Orientation.signs 21 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764))).map Grid.toRows)
private def box8141_14_gram116_run32 : Option (Grid 12) := box8141_14_gram116_run32Rows.map Grid.ofRows
private theorem box8141_14_gram116_run32_eq : (box8141_14_gram116_run0.bind (run row8141Orientation.signs 21 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764)) = box8141_14_gram116_run32 := by decide +kernel

private theorem box8141_14_gram116_run : box8141_14_gram115_left.bind (run row8141Orientation.signs 53 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764816476b175409240724096b76174549392435362506276b163714371607140719041324051b893b7b1979674617476b174918091b37193714371907140717031) = box8141_14_gram116_run32 :=
  run_from_eq row8141Orientation.signs 32 21 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764816476b175409240724096b76174549392435362506276b163714371607140719041324051b893b7b1979674617476b174918091b37193714371907140717031 box8141_14_gram116_run0_eq (box8141_14_gram116_run32_eq)

def box8141_14_gram116 : Tree 12 := .close 53 0xa684a671a480a470a17080a78062a0525091a271a1b88276a1b551b2519021705198b276729598648764816476b175409240724096b76174549392435362506276b163714371607140719041324051b893b7b1979674617476b174918091b37193714371907140717031
private theorem box8141_14_gram116_checked : box8141_14_gram116.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram116_run (by decide +kernel)

private def box8141_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram115_right.bind (run row8141Orientation.signs 32 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a57295a28561749864876483645493924376b1b3716371437175405340324053b996b793b7b19796745493536276b174915091b371937163714371907140717031))).map Grid.toRows)
private def box8141_14_gram117_run0 : Option (Grid 12) := box8141_14_gram117_run0Rows.map Grid.ofRows
private theorem box8141_14_gram117_run0_eq : (box8141_14_gram115_right.bind (run row8141Orientation.signs 32 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a57295a28561749864876483645493924376b1b3716371437175405340324053b996b793b7b19796745493536276b174915091b371937163714371907140717031)) = box8141_14_gram117_run0 := by decide +kernel

private def box8141_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram117_run0.bind (run row8141Orientation.signs 18 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a5))).map Grid.toRows)
private def box8141_14_gram117_run32 : Option (Grid 12) := box8141_14_gram117_run32Rows.map Grid.ofRows
private theorem box8141_14_gram117_run32_eq : (box8141_14_gram117_run0.bind (run row8141Orientation.signs 18 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a5)) = box8141_14_gram117_run32 := by decide +kernel

private theorem box8141_14_gram117_run : box8141_14_gram115_right.bind (run row8141Orientation.signs 50 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a57295a28561749864876483645493924376b1b3716371437175405340324053b996b793b7b19796745493536276b174915091b371937163714371907140717031) = box8141_14_gram117_run32 :=
  run_from_eq row8141Orientation.signs 32 18 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a57295a28561749864876483645493924376b1b3716371437175405340324053b996b793b7b19796745493536276b174915091b371937163714371907140717031 box8141_14_gram117_run0_eq (box8141_14_gram117_run32_eq)

def box8141_14_gram117 : Tree 12 := .close 50 0x7210729521959253924351b24371b26151902170754053407240324074a8539893b7b2a57295a28561749864876483645493924376b1b3716371437175405340324053b996b793b7b19796745493536276b174915091b371937163714371907140717031
private theorem box8141_14_gram117_checked : box8141_14_gram117.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram117_run (by decide +kernel)

def box8141_14_gram115 : Tree 12 := .split 18 0x54915190619450626071324053b996b776b1b3714371b37051b8b197b194749193719071 1 7 (55012068475730) box8141_14_gram116 box8141_14_gram117
private theorem box8141_14_gram115_checked : box8141_14_gram115.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram115_run box8141_14_gram115_left_eq box8141_14_gram115_right_eq box8141_14_gram116_checked box8141_14_gram117_checked

def box8141_14_gram113 : Tree 12 := .split 14 0x96b7806276b182b68196b2766194b071904196b7b19776b140717031 1 9 (138833667578358) box8141_14_gram114 box8141_14_gram115
private theorem box8141_14_gram113_checked : box8141_14_gram113.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram113_run box8141_14_gram113_left_eq box8141_14_gram113_right_eq box8141_14_gram114_checked box8141_14_gram115_checked

private def box8141_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram112_right.bind (run row8141Orientation.signs 18 0x93b7819680625062b37160714071b37051b896b790b7b19782b6b27676b14371b0717031))).map Grid.toRows)
private def box8141_14_gram118_run0 : Option (Grid 12) := box8141_14_gram118_run0Rows.map Grid.ofRows
private theorem box8141_14_gram118_run0_eq : (box8141_14_gram112_right.bind (run row8141Orientation.signs 18 0x93b7819680625062b37160714071b37051b896b790b7b19782b6b27676b14371b0717031)) = box8141_14_gram118_run0 := by decide +kernel

private theorem box8141_14_gram118_run : box8141_14_gram112_right.bind (run row8141Orientation.signs 18 0x93b7819680625062b37160714071b37051b896b790b7b19782b6b27676b14371b0717031) = box8141_14_gram118_run0 :=
  box8141_14_gram118_run0_eq

private def box8141_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram118_run0 0 0 1 9 (138833667578358) false).map Grid.toRows)
private def box8141_14_gram118_left : Option (Grid 12) := box8141_14_gram118_leftRows.map Grid.ofRows
private theorem box8141_14_gram118_left_eq : splitChild? row8141Orientation.signs box8141_14_gram118_run0 0 0 1 9 (138833667578358) false = box8141_14_gram118_left := by decide +kernel

private def box8141_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram118_run0 0 0 1 9 (138833667578358) true).map Grid.toRows)
private def box8141_14_gram118_right : Option (Grid 12) := box8141_14_gram118_rightRows.map Grid.ofRows
private theorem box8141_14_gram118_right_eq : splitChild? row8141Orientation.signs box8141_14_gram118_run0 0 0 1 9 (138833667578358) true = box8141_14_gram118_right := by decide +kernel

private def box8141_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram118_left.bind (run row8141Orientation.signs 22 0x76b15491519061949864506260713240652053b950b896b776b14371b1946194967474918091937190719041))).map Grid.toRows)
private def box8141_14_gram119_run0 : Option (Grid 12) := box8141_14_gram119_run0Rows.map Grid.ofRows
private theorem box8141_14_gram119_run0_eq : (box8141_14_gram118_left.bind (run row8141Orientation.signs 22 0x76b15491519061949864506260713240652053b950b896b776b14371b1946194967474918091937190719041)) = box8141_14_gram119_run0 := by decide +kernel

private theorem box8141_14_gram119_run : box8141_14_gram118_left.bind (run row8141Orientation.signs 22 0x76b15491519061949864506260713240652053b950b896b776b14371b1946194967474918091937190719041) = box8141_14_gram119_run0 :=
  box8141_14_gram119_run0_eq

private def box8141_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram119_run0 0 0 1 7 (60841780968401) false).map Grid.toRows)
private def box8141_14_gram119_left : Option (Grid 12) := box8141_14_gram119_leftRows.map Grid.ofRows
private theorem box8141_14_gram119_left_eq : splitChild? row8141Orientation.signs box8141_14_gram119_run0 0 0 1 7 (60841780968401) false = box8141_14_gram119_left := by decide +kernel

private def box8141_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram119_run0 0 0 1 7 (60841780968401) true).map Grid.toRows)
private def box8141_14_gram119_right : Option (Grid 12) := box8141_14_gram119_rightRows.map Grid.ofRows
private theorem box8141_14_gram119_right_eq : splitChild? row8141Orientation.signs box8141_14_gram119_run0 0 0 1 7 (60841780968401) true = box8141_14_gram119_right := by decide +kernel

private def box8141_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram119_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b2766194986454938062506276b143716071407190415340724051b8509896b790b7b19782b6b2769674549353628062506276b174918091937163714371b0719071607140717031))).map Grid.toRows)
private def box8141_14_gram120_run0 : Option (Grid 12) := box8141_14_gram120_run0Rows.map Grid.ofRows
private theorem box8141_14_gram120_run0_eq : (box8141_14_gram119_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b2766194986454938062506276b143716071407190415340724051b8509896b790b7b19782b6b2769674549353628062506276b174918091937163714371b0719071607140717031)) = box8141_14_gram120_run0 := by decide +kernel

private def box8141_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram120_run0.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b276619498645493))).map Grid.toRows)
private def box8141_14_gram120_run32 : Option (Grid 12) := box8141_14_gram120_run32Rows.map Grid.ofRows
private theorem box8141_14_gram120_run32_eq : (box8141_14_gram120_run0.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b276619498645493)) = box8141_14_gram120_run32 := by decide +kernel

private def box8141_14_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram120_run32.bind (run row8141Orientation.signs 17 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276))).map Grid.toRows)
private def box8141_14_gram120_run64 : Option (Grid 12) := box8141_14_gram120_run64Rows.map Grid.ofRows
private theorem box8141_14_gram120_run64_eq : (box8141_14_gram120_run32.bind (run row8141Orientation.signs 17 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276)) = box8141_14_gram120_run64 := by decide +kernel

private theorem box8141_14_gram120_run : box8141_14_gram119_left.bind (run row8141Orientation.signs 81 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b2766194986454938062506276b143716071407190415340724051b8509896b790b7b19782b6b2769674549353628062506276b174918091937163714371b0719071607140717031) = box8141_14_gram120_run64 :=
  run_from_eq row8141Orientation.signs 32 49 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b2766194986454938062506276b143716071407190415340724051b8509896b790b7b19782b6b2769674549353628062506276b174918091937163714371b0719071607140717031 box8141_14_gram120_run0_eq (run_from_eq row8141Orientation.signs 32 17 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b276619498645493 box8141_14_gram120_run32_eq (box8141_14_gram120_run64_eq))

def box8141_14_gram120 : Tree 12 := .close 81 0xa684a671a480a470a17080a7a0525091a271a071a1b8a1b5a07351b221705198b276b2a572a5a18498648764816476b1a27121707540509896b7a1b572a5a285619454938062506276b160715190754053407240509896b782b6b2766194986454938062506276b143716071407190415340724051b8509896b790b7b19782b6b2769674549353628062506276b174918091937163714371b0719071607140717031
private theorem box8141_14_gram120_checked : box8141_14_gram120.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram119_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram120_run (by decide +kernel)

private def box8141_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram119_right.bind (run row8141Orientation.signs 32 0x9052509192102195924351b24371b261519021707240324074a8b2a57295a2858764924376b1437175403240509893b790b7b19754935362806250627491b371937163714371b0719071607140717031))).map Grid.toRows)
private def box8141_14_gram121_run0 : Option (Grid 12) := box8141_14_gram121_run0Rows.map Grid.ofRows
private theorem box8141_14_gram121_run0_eq : (box8141_14_gram119_right.bind (run row8141Orientation.signs 32 0x9052509192102195924351b24371b261519021707240324074a8b2a57295a2858764924376b1437175403240509893b790b7b19754935362806250627491b371937163714371b0719071607140717031)) = box8141_14_gram121_run0 := by decide +kernel

private def box8141_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram121_run0.bind (run row8141Orientation.signs 8 0x9052509192102195924351b24371b261))).map Grid.toRows)
private def box8141_14_gram121_run32 : Option (Grid 12) := box8141_14_gram121_run32Rows.map Grid.ofRows
private theorem box8141_14_gram121_run32_eq : (box8141_14_gram121_run0.bind (run row8141Orientation.signs 8 0x9052509192102195924351b24371b261)) = box8141_14_gram121_run32 := by decide +kernel

private theorem box8141_14_gram121_run : box8141_14_gram119_right.bind (run row8141Orientation.signs 40 0x9052509192102195924351b24371b261519021707240324074a8b2a57295a2858764924376b1437175403240509893b790b7b19754935362806250627491b371937163714371b0719071607140717031) = box8141_14_gram121_run32 :=
  run_from_eq row8141Orientation.signs 32 8 0x9052509192102195924351b24371b261519021707240324074a8b2a57295a2858764924376b1437175403240509893b790b7b19754935362806250627491b371937163714371b0719071607140717031 box8141_14_gram121_run0_eq (box8141_14_gram121_run32_eq)

def box8141_14_gram121 : Tree 12 := .close 40 0x9052509192102195924351b24371b261519021707240324074a8b2a57295a2858764924376b1437175403240509893b790b7b19754935362806250627491b371937163714371b0719071607140717031
private theorem box8141_14_gram121_checked : box8141_14_gram121.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram121_run (by decide +kernel)

def box8141_14_gram119 : Tree 12 := .split 22 0x76b15491519061949864506260713240652053b950b896b776b14371b1946194967474918091937190719041 1 7 (60841780968401) box8141_14_gram120 box8141_14_gram121
private theorem box8141_14_gram119_checked : box8141_14_gram119.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram119_run box8141_14_gram119_left_eq box8141_14_gram119_right_eq box8141_14_gram120_checked box8141_14_gram121_checked

private def box8141_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram118_right.bind (run row8141Orientation.signs 31 0xb2a5a2959243ba71a9714371a271b261217072403240a1b874a8a1b572958764924376b175b1437140715190324081b951b8b19774915091409193719071))).map Grid.toRows)
private def box8141_14_gram122_run0 : Option (Grid 12) := box8141_14_gram122_run0Rows.map Grid.ofRows
private theorem box8141_14_gram122_run0_eq : (box8141_14_gram118_right.bind (run row8141Orientation.signs 31 0xb2a5a2959243ba71a9714371a271b261217072403240a1b874a8a1b572958764924376b175b1437140715190324081b951b8b19774915091409193719071)) = box8141_14_gram122_run0 := by decide +kernel

private theorem box8141_14_gram122_run : box8141_14_gram118_right.bind (run row8141Orientation.signs 31 0xb2a5a2959243ba71a9714371a271b261217072403240a1b874a8a1b572958764924376b175b1437140715190324081b951b8b19774915091409193719071) = box8141_14_gram122_run0 :=
  box8141_14_gram122_run0_eq

def box8141_14_gram122 : Tree 12 := .close 31 0xb2a5a2959243ba71a9714371a271b261217072403240a1b874a8a1b572958764924376b175b1437140715190324081b951b8b19774915091409193719071
private theorem box8141_14_gram122_checked : box8141_14_gram122.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram122_run (by decide +kernel)

def box8141_14_gram118 : Tree 12 := .split 18 0x93b7819680625062b37160714071b37051b896b790b7b19782b6b27676b14371b0717031 1 9 (138833667578358) box8141_14_gram119 box8141_14_gram122
private theorem box8141_14_gram118_checked : box8141_14_gram118.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram118_run box8141_14_gram118_left_eq box8141_14_gram118_right_eq box8141_14_gram119_checked box8141_14_gram122_checked

def box8141_14_gram112 : Tree 12 := .split 9 0xb194b471b194b4716370b194b470b071b197 1 7 (57926924722066) box8141_14_gram113 box8141_14_gram118
private theorem box8141_14_gram112_checked : box8141_14_gram112.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram106_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram112_run box8141_14_gram112_left_eq box8141_14_gram112_right_eq box8141_14_gram113_checked box8141_14_gram118_checked

def box8141_14_gram106 : Tree 12 := .split 6 0xb0626071724076b140717031 1 9 (133991484587549) box8141_14_gram107 box8141_14_gram112
theorem box8141_14_gram106_checked : box8141_14_gram106.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram106_run box8141_14_gram106_left_eq box8141_14_gram106_right_eq box8141_14_gram107_checked box8141_14_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
