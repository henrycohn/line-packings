module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram63_left.bind (run row29424Orientation.signs 12 0x836486728472632187606340617476426042324021408420))).map Grid.toRows)
private def box29424_15_gram64_run0 : Option (Grid 12) := box29424_15_gram64_run0Rows.map Grid.ofRows
private theorem box29424_15_gram64_run0_eq : (box29424_15_gram63_left.bind (run row29424Orientation.signs 12 0x836486728472632187606340617476426042324021408420)) = box29424_15_gram64_run0 := by decide +kernel

private theorem box29424_15_gram64_run : box29424_15_gram63_left.bind (run row29424Orientation.signs 12 0x836486728472632187606340617476426042324021408420) = box29424_15_gram64_run0 :=
  box29424_15_gram64_run0_eq

private def box29424_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram64_run0 0 0 0 8 (200138244197063) false).map Grid.toRows)
private def box29424_15_gram64_left : Option (Grid 12) := box29424_15_gram64_leftRows.map Grid.ofRows
private theorem box29424_15_gram64_left_eq : splitChild? row29424Orientation.signs box29424_15_gram64_run0 0 0 0 8 (200138244197063) false = box29424_15_gram64_left := by decide +kernel

private def box29424_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram64_run0 0 0 0 8 (200138244197063) true).map Grid.toRows)
private def box29424_15_gram64_right : Option (Grid 12) := box29424_15_gram64_rightRows.map Grid.ofRows
private theorem box29424_15_gram64_right_eq : splitChild? row29424Orientation.signs box29424_15_gram64_run0 0 0 0 8 (200138244197063) true = box29424_15_gram64_right := by decide +kernel

private def box29424_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram64_left.bind (run row29424Orientation.signs 6 0xa28770828742834084208320))).map Grid.toRows)
private def box29424_15_gram65_run0 : Option (Grid 12) := box29424_15_gram65_run0Rows.map Grid.ofRows
private theorem box29424_15_gram65_run0_eq : (box29424_15_gram64_left.bind (run row29424Orientation.signs 6 0xa28770828742834084208320)) = box29424_15_gram65_run0 := by decide +kernel

private theorem box29424_15_gram65_run : box29424_15_gram64_left.bind (run row29424Orientation.signs 6 0xa28770828742834084208320) = box29424_15_gram65_run0 :=
  box29424_15_gram65_run0_eq

private def box29424_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram65_run0 0 0 2 4 (-126517529053037) false).map Grid.toRows)
private def box29424_15_gram65_left : Option (Grid 12) := box29424_15_gram65_leftRows.map Grid.ofRows
private theorem box29424_15_gram65_left_eq : splitChild? row29424Orientation.signs box29424_15_gram65_run0 0 0 2 4 (-126517529053037) false = box29424_15_gram65_left := by decide +kernel

private def box29424_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram65_run0 0 0 2 4 (-126517529053037) true).map Grid.toRows)
private def box29424_15_gram65_right : Option (Grid 12) := box29424_15_gram65_rightRows.map Grid.ofRows
private theorem box29424_15_gram65_right_eq : splitChild? row29424Orientation.signs box29424_15_gram65_run0 0 0 2 4 (-126517529053037) true = box29424_15_gram65_right := by decide +kernel

private def box29424_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram65_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_15_gram66_run0 : Option (Grid 12) := box29424_15_gram66_run0Rows.map Grid.ofRows
private theorem box29424_15_gram66_run0_eq : (box29424_15_gram65_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_15_gram66_run0 := by decide +kernel

private theorem box29424_15_gram66_run : box29424_15_gram65_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_15_gram66_run0 :=
  box29424_15_gram66_run0_eq

def box29424_15_gram66 : Tree 12 := .close 1 0x4120
private theorem box29424_15_gram66_checked : box29424_15_gram66.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram66_run (by decide +kernel)

private def box29424_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram65_right.bind (run row29424Orientation.signs 32 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a0866174217483929782908291329281a67071408130a098a086a684217473649083a072706291323280834063407140a2876074a68286728472874276427042604292818130))).map Grid.toRows)
private def box29424_15_gram67_run0 : Option (Grid 12) := box29424_15_gram67_run0Rows.map Grid.ofRows
private theorem box29424_15_gram67_run0_eq : (box29424_15_gram65_right.bind (run row29424Orientation.signs 32 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a0866174217483929782908291329281a67071408130a098a086a684217473649083a072706291323280834063407140a2876074a68286728472874276427042604292818130)) = box29424_15_gram67_run0 := by decide +kernel

private def box29424_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram67_run0.bind (run row29424Orientation.signs 32 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a08661742174))).map Grid.toRows)
private def box29424_15_gram67_run32 : Option (Grid 12) := box29424_15_gram67_run32Rows.map Grid.ofRows
private theorem box29424_15_gram67_run32_eq : (box29424_15_gram67_run0.bind (run row29424Orientation.signs 32 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a08661742174)) = box29424_15_gram67_run32 := by decide +kernel

private def box29424_15_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram67_run32.bind (run row29424Orientation.signs 5 0x90439472973292819421))).map Grid.toRows)
private def box29424_15_gram67_run64 : Option (Grid 12) := box29424_15_gram67_run64Rows.map Grid.ofRows
private theorem box29424_15_gram67_run64_eq : (box29424_15_gram67_run32.bind (run row29424Orientation.signs 5 0x90439472973292819421)) = box29424_15_gram67_run64 := by decide +kernel

private theorem box29424_15_gram67_run : box29424_15_gram65_right.bind (run row29424Orientation.signs 69 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a0866174217483929782908291329281a67071408130a098a086a684217473649083a072706291323280834063407140a2876074a68286728472874276427042604292818130) = box29424_15_gram67_run64 :=
  run_from_eq row29424Orientation.signs 32 37 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a0866174217483929782908291329281a67071408130a098a086a684217473649083a072706291323280834063407140a2876074a68286728472874276427042604292818130 box29424_15_gram67_run0_eq (run_from_eq row29424Orientation.signs 32 5 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a08661742174 box29424_15_gram67_run32_eq (box29424_15_gram67_run64_eq))

private def box29424_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram67_run64 0 0 0 8 (195357937470875) false).map Grid.toRows)
private def box29424_15_gram67_left : Option (Grid 12) := box29424_15_gram67_leftRows.map Grid.ofRows
private theorem box29424_15_gram67_left_eq : splitChild? row29424Orientation.signs box29424_15_gram67_run64 0 0 0 8 (195357937470875) false = box29424_15_gram67_left := by decide +kernel

private def box29424_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram67_run64 0 0 0 8 (195357937470875) true).map Grid.toRows)
private def box29424_15_gram67_right : Option (Grid 12) := box29424_15_gram67_rightRows.map Grid.ofRows
private theorem box29424_15_gram67_right_eq : splitChild? row29424Orientation.signs box29424_15_gram67_run64 0 0 0 8 (195357937470875) true = box29424_15_gram67_right := by decide +kernel

private def box29424_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram67_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba63908296729472913296819281b8619421a970a670a470a370813097a8a398a198a098b496b396b196708296729472874297329132968192813280a9708340813084208320))).map Grid.toRows)
private def box29424_15_gram68_run0 : Option (Grid 12) := box29424_15_gram68_run0Rows.map Grid.ofRows
private theorem box29424_15_gram68_run0_eq : (box29424_15_gram67_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba63908296729472913296819281b8619421a970a670a470a370813097a8a398a198a098b496b396b196708296729472874297329132968192813280a9708340813084208320)) = box29424_15_gram68_run0 := by decide +kernel

private def box29424_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram68_run0.bind (run row29424Orientation.signs 19 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba6390829672))).map Grid.toRows)
private def box29424_15_gram68_run32 : Option (Grid 12) := box29424_15_gram68_run32Rows.map Grid.ofRows
private theorem box29424_15_gram68_run32_eq : (box29424_15_gram68_run0.bind (run row29424Orientation.signs 19 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba6390829672)) = box29424_15_gram68_run32 := by decide +kernel

private theorem box29424_15_gram68_run : box29424_15_gram67_left.bind (run row29424Orientation.signs 51 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba63908296729472913296819281b8619421a970a670a470a370813097a8a398a198a098b496b396b196708296729472874297329132968192813280a9708340813084208320) = box29424_15_gram68_run32 :=
  run_from_eq row29424Orientation.signs 32 19 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba63908296729472913296819281b8619421a970a670a470a370813097a8a398a198a098b496b396b196708296729472874297329132968192813280a9708340813084208320 box29424_15_gram68_run0_eq (box29424_15_gram68_run32_eq)

def box29424_15_gram68 : Tree 12 := .close 51 0x91b6b1a5ba84b891b861b1a5ba84b8919681a470a198a098b496b196b1a5ba84ba63908296729472913296819281b8619421a970a670a470a370813097a8a398a198a098b496b396b196708296729472874297329132968192813280a9708340813084208320
private theorem box29424_15_gram68_checked : box29424_15_gram68.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram68_run (by decide +kernel)

private def box29424_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram67_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba63904383929082967294729732913296819281a970a670a37071409430813097a8a398a098b3969043839290827082967294728742913292813280a970834081308420))).map Grid.toRows)
private def box29424_15_gram69_run0 : Option (Grid 12) := box29424_15_gram69_run0Rows.map Grid.ofRows
private theorem box29424_15_gram69_run0_eq : (box29424_15_gram67_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba63904383929082967294729732913296819281a970a670a37071409430813097a8a398a098b3969043839290827082967294728742913292813280a970834081308420)) = box29424_15_gram69_run0 := by decide +kernel

private def box29424_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram69_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba639043))).map Grid.toRows)
private def box29424_15_gram69_run32 : Option (Grid 12) := box29424_15_gram69_run32Rows.map Grid.ofRows
private theorem box29424_15_gram69_run32_eq : (box29424_15_gram69_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba639043)) = box29424_15_gram69_run32 := by decide +kernel

private def box29424_15_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram69_run32.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b891))).map Grid.toRows)
private def box29424_15_gram69_run64 : Option (Grid 12) := box29424_15_gram69_run64Rows.map Grid.ofRows
private theorem box29424_15_gram69_run64_eq : (box29424_15_gram69_run32.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b891)) = box29424_15_gram69_run64 := by decide +kernel

private def box29424_15_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram69_run64.bind (run row29424Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box29424_15_gram69_run96 : Option (Grid 12) := box29424_15_gram69_run96Rows.map Grid.ofRows
private theorem box29424_15_gram69_run96_eq : (box29424_15_gram69_run64.bind (run row29424Orientation.signs 1 0x91b6)) = box29424_15_gram69_run96 := by decide +kernel

private theorem box29424_15_gram69_run : box29424_15_gram67_right.bind (run row29424Orientation.signs 97 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba63904383929082967294729732913296819281a970a670a37071409430813097a8a398a098b3969043839290827082967294728742913292813280a970834081308420) = box29424_15_gram69_run96 :=
  run_from_eq row29424Orientation.signs 32 65 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba63904383929082967294729732913296819281a970a670a37071409430813097a8a398a098b3969043839290827082967294728742913292813280a970834081308420 box29424_15_gram69_run0_eq (run_from_eq row29424Orientation.signs 32 33 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba639043 box29424_15_gram69_run32_eq (run_from_eq row29424Orientation.signs 32 1 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b891 box29424_15_gram69_run64_eq (box29424_15_gram69_run96_eq)))

def box29424_15_gram69 : Tree 12 := .close 97 0x91b6b1a5ba849132b89196819281b8618130a198b486b1a5ba8483929132b8919281b861a4708130a198a098b496b196b1a5ba84839290829672947297329132b89196819281a47094308130a198a098b496b196b1a5ba84904383929082967294729732913296819281b861a47094308130a198a098b496b19661742174ba63904383929082967294729732913296819281a970a670a37071409430813097a8a398a098b3969043839290827082967294728742913292813280a970834081308420
private theorem box29424_15_gram69_checked : box29424_15_gram69.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram69_run (by decide +kernel)

def box29424_15_gram67 : Tree 12 := .split 69 0x9043947297329281942197a8a970813083929082973291329281813097a8a0988392908291329281a9708130a098a084908383929082973291329281a4708130a098a486a0866174217483929782908291329281a67071408130a098a086a684217473649083a072706291323280834063407140a2876074a68286728472874276427042604292818130 0 8 (195357937470875) box29424_15_gram68 box29424_15_gram69
private theorem box29424_15_gram67_checked : box29424_15_gram67.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram67_run box29424_15_gram67_left_eq box29424_15_gram67_right_eq box29424_15_gram68_checked box29424_15_gram69_checked

def box29424_15_gram65 : Tree 12 := .split 6 0xa28770828742834084208320 2 4 (-126517529053037) box29424_15_gram66 box29424_15_gram67
private theorem box29424_15_gram65_checked : box29424_15_gram65.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram65_run box29424_15_gram65_left_eq box29424_15_gram65_right_eq box29424_15_gram66_checked box29424_15_gram67_checked

private def box29424_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram64_right.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_15_gram70_run0 : Option (Grid 12) := box29424_15_gram70_run0Rows.map Grid.ofRows
private theorem box29424_15_gram70_run0_eq : (box29424_15_gram64_right.bind (run row29424Orientation.signs 1 0x8420)) = box29424_15_gram70_run0 := by decide +kernel

private theorem box29424_15_gram70_run : box29424_15_gram64_right.bind (run row29424Orientation.signs 1 0x8420) = box29424_15_gram70_run0 :=
  box29424_15_gram70_run0_eq

private def box29424_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram70_run0 0 0 2 4 (-126517529053037) false).map Grid.toRows)
private def box29424_15_gram70_left : Option (Grid 12) := box29424_15_gram70_leftRows.map Grid.ofRows
private theorem box29424_15_gram70_left_eq : splitChild? row29424Orientation.signs box29424_15_gram70_run0 0 0 2 4 (-126517529053037) false = box29424_15_gram70_left := by decide +kernel

private def box29424_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram70_run0 0 0 2 4 (-126517529053037) true).map Grid.toRows)
private def box29424_15_gram70_right : Option (Grid 12) := box29424_15_gram70_rightRows.map Grid.ofRows
private theorem box29424_15_gram70_right_eq : splitChild? row29424Orientation.signs box29424_15_gram70_run0 0 0 2 4 (-126517529053037) true = box29424_15_gram70_right := by decide +kernel

private def box29424_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram70_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_15_gram71_run0 : Option (Grid 12) := box29424_15_gram71_run0Rows.map Grid.ofRows
private theorem box29424_15_gram71_run0_eq : (box29424_15_gram70_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_15_gram71_run0 := by decide +kernel

private theorem box29424_15_gram71_run : box29424_15_gram70_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_15_gram71_run0 :=
  box29424_15_gram71_run0_eq

def box29424_15_gram71 : Tree 12 := .close 1 0x4120
private theorem box29424_15_gram71_checked : box29424_15_gram71.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram71_run (by decide +kernel)

private def box29424_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram70_right.bind (run row29424Orientation.signs 18 0x839291329281813083929132928181308392928181308340867284727162874276426042))).map Grid.toRows)
private def box29424_15_gram72_run0 : Option (Grid 12) := box29424_15_gram72_run0Rows.map Grid.ofRows
private theorem box29424_15_gram72_run0_eq : (box29424_15_gram70_right.bind (run row29424Orientation.signs 18 0x839291329281813083929132928181308392928181308340867284727162874276426042)) = box29424_15_gram72_run0 := by decide +kernel

private theorem box29424_15_gram72_run : box29424_15_gram70_right.bind (run row29424Orientation.signs 18 0x839291329281813083929132928181308392928181308340867284727162874276426042) = box29424_15_gram72_run0 :=
  box29424_15_gram72_run0_eq

private def box29424_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram72_run0 0 0 0 8 (204918550923251) false).map Grid.toRows)
private def box29424_15_gram72_left : Option (Grid 12) := box29424_15_gram72_leftRows.map Grid.ofRows
private theorem box29424_15_gram72_left_eq : splitChild? row29424Orientation.signs box29424_15_gram72_run0 0 0 0 8 (204918550923251) false = box29424_15_gram72_left := by decide +kernel

private def box29424_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram72_run0 0 0 0 8 (204918550923251) true).map Grid.toRows)
private def box29424_15_gram72_right : Option (Grid 12) := box29424_15_gram72_rightRows.map Grid.ofRows
private theorem box29424_15_gram72_right_eq : splitChild? row29424Orientation.signs box29424_15_gram72_run0 0 0 0 8 (204918550923251) true = box29424_15_gram72_right := by decide +kernel

private def box29424_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram72_left.bind (run row29424Orientation.signs 32 0xa970a470a370a098a386a084a670a470a486a0869083839297829082a670a098a687973291329281a671a186736490839782a682a072634071408130a2876074908270828742328083408420))).map Grid.toRows)
private def box29424_15_gram73_run0 : Option (Grid 12) := box29424_15_gram73_run0Rows.map Grid.ofRows
private theorem box29424_15_gram73_run0_eq : (box29424_15_gram72_left.bind (run row29424Orientation.signs 32 0xa970a470a370a098a386a084a670a470a486a0869083839297829082a670a098a687973291329281a671a186736490839782a682a072634071408130a2876074908270828742328083408420)) = box29424_15_gram73_run0 := by decide +kernel

private def box29424_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram73_run0.bind (run row29424Orientation.signs 6 0xa970a470a370a098a386a084))).map Grid.toRows)
private def box29424_15_gram73_run32 : Option (Grid 12) := box29424_15_gram73_run32Rows.map Grid.ofRows
private theorem box29424_15_gram73_run32_eq : (box29424_15_gram73_run0.bind (run row29424Orientation.signs 6 0xa970a470a370a098a386a084)) = box29424_15_gram73_run32 := by decide +kernel

private theorem box29424_15_gram73_run : box29424_15_gram72_left.bind (run row29424Orientation.signs 38 0xa970a470a370a098a386a084a670a470a486a0869083839297829082a670a098a687973291329281a671a186736490839782a682a072634071408130a2876074908270828742328083408420) = box29424_15_gram73_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xa970a470a370a098a386a084a670a470a486a0869083839297829082a670a098a687973291329281a671a186736490839782a682a072634071408130a2876074908270828742328083408420 box29424_15_gram73_run0_eq (box29424_15_gram73_run32_eq)

private def box29424_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram73_run32 0 0 2 4 (-122602797847343) false).map Grid.toRows)
private def box29424_15_gram73_left : Option (Grid 12) := box29424_15_gram73_leftRows.map Grid.ofRows
private theorem box29424_15_gram73_left_eq : splitChild? row29424Orientation.signs box29424_15_gram73_run32 0 0 2 4 (-122602797847343) false = box29424_15_gram73_left := by decide +kernel

private def box29424_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram73_run32 0 0 2 4 (-122602797847343) true).map Grid.toRows)
private def box29424_15_gram73_right : Option (Grid 12) := box29424_15_gram73_rightRows.map Grid.ofRows
private theorem box29424_15_gram73_right_eq : splitChild? row29424Orientation.signs box29424_15_gram73_run32 0 0 2 4 (-122602797847343) true = box29424_15_gram73_right := by decide +kernel

private def box29424_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram73_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba63913296819281a670a340634071408130a398a198a098b396a0846174839290829672867284726372607276427042604297329132968192813240814021408420))).map Grid.toRows)
private def box29424_15_gram74_run0 : Option (Grid 12) := box29424_15_gram74_run0Rows.map Grid.ofRows
private theorem box29424_15_gram74_run0_eq : (box29424_15_gram73_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba63913296819281a670a340634071408130a398a198a098b396a0846174839290829672867284726372607276427042604297329132968192813240814021408420)) = box29424_15_gram74_run0 := by decide +kernel

private def box29424_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram74_run0.bind (run row29424Orientation.signs 4 0x91b6b1a56174ba63))).map Grid.toRows)
private def box29424_15_gram74_run32 : Option (Grid 12) := box29424_15_gram74_run32Rows.map Grid.ofRows
private theorem box29424_15_gram74_run32_eq : (box29424_15_gram74_run0.bind (run row29424Orientation.signs 4 0x91b6b1a56174ba63)) = box29424_15_gram74_run32 := by decide +kernel

private theorem box29424_15_gram74_run : box29424_15_gram73_left.bind (run row29424Orientation.signs 36 0x91b6b1a56174ba63913296819281a670a340634071408130a398a198a098b396a0846174839290829672867284726372607276427042604297329132968192813240814021408420) = box29424_15_gram74_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0x91b6b1a56174ba63913296819281a670a340634071408130a398a198a098b396a0846174839290829672867284726372607276427042604297329132968192813240814021408420 box29424_15_gram74_run0_eq (box29424_15_gram74_run32_eq)

def box29424_15_gram74 : Tree 12 := .close 36 0x91b6b1a56174ba63913296819281a670a340634071408130a398a198a098b396a0846174839290829672867284726372607276427042604297329132968192813240814021408420
private theorem box29424_15_gram74_checked : box29424_15_gram74.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram74_run (by decide +kernel)

private def box29424_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram73_right.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba63967291329281a670a370734063407140813097a8a398a198a098b396217460748764904383929672764263427042604291329681948132808340814021408420))).map Grid.toRows)
private def box29424_15_gram75_run0 : Option (Grid 12) := box29424_15_gram75_run0Rows.map Grid.ofRows
private theorem box29424_15_gram75_run0_eq : (box29424_15_gram73_right.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba63967291329281a670a370734063407140813097a8a398a198a098b396217460748764904383929672764263427042604291329681948132808340814021408420)) = box29424_15_gram75_run0 := by decide +kernel

private def box29424_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram75_run0.bind (run row29424Orientation.signs 4 0x91b6b1a56174ba63))).map Grid.toRows)
private def box29424_15_gram75_run32 : Option (Grid 12) := box29424_15_gram75_run32Rows.map Grid.ofRows
private theorem box29424_15_gram75_run32_eq : (box29424_15_gram75_run0.bind (run row29424Orientation.signs 4 0x91b6b1a56174ba63)) = box29424_15_gram75_run32 := by decide +kernel

private theorem box29424_15_gram75_run : box29424_15_gram73_right.bind (run row29424Orientation.signs 36 0x91b6b1a56174ba63967291329281a670a370734063407140813097a8a398a198a098b396217460748764904383929672764263427042604291329681948132808340814021408420) = box29424_15_gram75_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0x91b6b1a56174ba63967291329281a670a370734063407140813097a8a398a198a098b396217460748764904383929672764263427042604291329681948132808340814021408420 box29424_15_gram75_run0_eq (box29424_15_gram75_run32_eq)

def box29424_15_gram75 : Tree 12 := .close 36 0x91b6b1a56174ba63967291329281a670a370734063407140813097a8a398a198a098b396217460748764904383929672764263427042604291329681948132808340814021408420
private theorem box29424_15_gram75_checked : box29424_15_gram75.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram75_run (by decide +kernel)

def box29424_15_gram73 : Tree 12 := .split 38 0xa970a470a370a098a386a084a670a470a486a0869083839297829082a670a098a687973291329281a671a186736490839782a682a072634071408130a2876074908270828742328083408420 2 4 (-122602797847343) box29424_15_gram74 box29424_15_gram75
private theorem box29424_15_gram73_checked : box29424_15_gram73.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram73_run box29424_15_gram73_left_eq box29424_15_gram73_right_eq box29424_15_gram74_checked box29424_15_gram75_checked

private def box29424_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram72_right.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a6706340714084308130a098a287a186617483929782a68290827082a0726072874291329281a670714084308130a098a28790838392908270828742913292813280834084308130))).map Grid.toRows)
private def box29424_15_gram76_run0 : Option (Grid 12) := box29424_15_gram76_run0Rows.map Grid.ofRows
private theorem box29424_15_gram76_run0_eq : (box29424_15_gram72_right.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a6706340714084308130a098a287a186617483929782a68290827082a0726072874291329281a670714084308130a098a28790838392908270828742913292813280834084308130)) = box29424_15_gram76_run0 := by decide +kernel

private def box29424_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram76_run0.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a670634071408430))).map Grid.toRows)
private def box29424_15_gram76_run32 : Option (Grid 12) := box29424_15_gram76_run32Rows.map Grid.ofRows
private theorem box29424_15_gram76_run32_eq : (box29424_15_gram76_run0.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a670634071408430)) = box29424_15_gram76_run32 := by decide +kernel

private def box29424_15_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram76_run32.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086))).map Grid.toRows)
private def box29424_15_gram76_run64 : Option (Grid 12) := box29424_15_gram76_run64Rows.map Grid.ofRows
private theorem box29424_15_gram76_run64_eq : (box29424_15_gram76_run32.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086)) = box29424_15_gram76_run64 := by decide +kernel

private def box29424_15_gram76_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram76_run64.bind (run row29424Orientation.signs 4 0xb1a5ba84b891b1a5))).map Grid.toRows)
private def box29424_15_gram76_run96 : Option (Grid 12) := box29424_15_gram76_run96Rows.map Grid.ofRows
private theorem box29424_15_gram76_run96_eq : (box29424_15_gram76_run64.bind (run row29424Orientation.signs 4 0xb1a5ba84b891b1a5)) = box29424_15_gram76_run96 := by decide +kernel

private theorem box29424_15_gram76_run : box29424_15_gram72_right.bind (run row29424Orientation.signs 100 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a6706340714084308130a098a287a186617483929782a68290827082a0726072874291329281a670714084308130a098a28790838392908270828742913292813280834084308130) = box29424_15_gram76_run96 :=
  run_from_eq row29424Orientation.signs 32 68 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a6706340714084308130a098a287a186617483929782a68290827082a0726072874291329281a670714084308130a098a28790838392908270828742913292813280834084308130 box29424_15_gram76_run0_eq (run_from_eq row29424Orientation.signs 32 36 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a670634071408430 box29424_15_gram76_run32_eq (run_from_eq row29424Orientation.signs 32 4 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086 box29424_15_gram76_run64_eq (box29424_15_gram76_run96_eq)))

private def box29424_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram76_run96 0 0 2 4 (-122602797847343) false).map Grid.toRows)
private def box29424_15_gram76_left : Option (Grid 12) := box29424_15_gram76_leftRows.map Grid.ofRows
private theorem box29424_15_gram76_left_eq : splitChild? row29424Orientation.signs box29424_15_gram76_run96 0 0 2 4 (-122602797847343) false = box29424_15_gram76_left := by decide +kernel

private def box29424_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram76_run96 0 0 2 4 (-122602797847343) true).map Grid.toRows)
private def box29424_15_gram76_right : Option (Grid 12) := box29424_15_gram76_rightRows.map Grid.ofRows
private theorem box29424_15_gram76_right_eq : splitChild? row29424Orientation.signs box29424_15_gram76_run96 0 0 2 4 (-122602797847343) true = box29424_15_gram76_right := by decide +kernel

private def box29424_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram76_left.bind (run row29424Orientation.signs 32 0xb186b1a56174ba73b392b762b891b791b2919281b261ba51a3407140813097a8a398a198a098b196a186b1a5ba84a084617473648392908296728672847287427642704297329132b8919281b7616321324021408420))).map Grid.toRows)
private def box29424_15_gram77_run0 : Option (Grid 12) := box29424_15_gram77_run0Rows.map Grid.ofRows
private theorem box29424_15_gram77_run0_eq : (box29424_15_gram76_left.bind (run row29424Orientation.signs 32 0xb186b1a56174ba73b392b762b891b791b2919281b261ba51a3407140813097a8a398a198a098b196a186b1a5ba84a084617473648392908296728672847287427642704297329132b8919281b7616321324021408420)) = box29424_15_gram77_run0 := by decide +kernel

private def box29424_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram77_run0.bind (run row29424Orientation.signs 11 0xb186b1a56174ba73b392b762b891b791b2919281b261))).map Grid.toRows)
private def box29424_15_gram77_run32 : Option (Grid 12) := box29424_15_gram77_run32Rows.map Grid.ofRows
private theorem box29424_15_gram77_run32_eq : (box29424_15_gram77_run0.bind (run row29424Orientation.signs 11 0xb186b1a56174ba73b392b762b891b791b2919281b261)) = box29424_15_gram77_run32 := by decide +kernel

private theorem box29424_15_gram77_run : box29424_15_gram76_left.bind (run row29424Orientation.signs 43 0xb186b1a56174ba73b392b762b891b791b2919281b261ba51a3407140813097a8a398a198a098b196a186b1a5ba84a084617473648392908296728672847287427642704297329132b8919281b7616321324021408420) = box29424_15_gram77_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0xb186b1a56174ba73b392b762b891b791b2919281b261ba51a3407140813097a8a398a198a098b196a186b1a5ba84a084617473648392908296728672847287427642704297329132b8919281b7616321324021408420 box29424_15_gram77_run0_eq (box29424_15_gram77_run32_eq)

def box29424_15_gram77 : Tree 12 := .close 43 0xb186b1a56174ba73b392b762b891b791b2919281b261ba51a3407140813097a8a398a198a098b196a186b1a5ba84a084617473648392908296728672847287427642704297329132b8919281b7616321324021408420
private theorem box29424_15_gram77_checked : box29424_15_gram77.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram77_run (by decide +kernel)

private def box29424_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram76_right.bind (run row29424Orientation.signs 32 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b891968192813280a970a670a470834071408430813097a8a198a098b496b1a5ba84617460749043839290829672867294728472974287427642704260429132b89192812140))).map Grid.toRows)
private def box29424_15_gram78_run0 : Option (Grid 12) := box29424_15_gram78_run0Rows.map Grid.ofRows
private theorem box29424_15_gram78_run0_eq : (box29424_15_gram76_right.bind (run row29424Orientation.signs 32 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b891968192813280a970a670a470834071408430813097a8a198a098b496b1a5ba84617460749043839290829672867294728472974287427642704260429132b89192812140)) = box29424_15_gram78_run0 := by decide +kernel

private def box29424_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram78_run0.bind (run row29424Orientation.signs 22 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b89196819281))).map Grid.toRows)
private def box29424_15_gram78_run32 : Option (Grid 12) := box29424_15_gram78_run32Rows.map Grid.ofRows
private theorem box29424_15_gram78_run32_eq : (box29424_15_gram78_run0.bind (run row29424Orientation.signs 22 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b89196819281)) = box29424_15_gram78_run32 := by decide +kernel

private theorem box29424_15_gram78_run : box29424_15_gram76_right.bind (run row29424Orientation.signs 54 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b891968192813280a970a670a470834071408430813097a8a198a098b496b1a5ba84617460749043839290829672867294728472974287427642704260429132b89192812140) = box29424_15_gram78_run32 :=
  run_from_eq row29424Orientation.signs 32 22 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b891968192813280a970a670a470834071408430813097a8a198a098b496b1a5ba84617460749043839290829672867294728472974287427642704260429132b89192812140 box29424_15_gram78_run0_eq (box29424_15_gram78_run32_eq)

def box29424_15_gram78 : Tree 12 := .close 54 0x903191b6b1a590439472913296819281ba61a6708130a198a098b196a186b1a5ba8461749132b891968192813280a970a670a470834071408430813097a8a198a098b496b1a5ba84617460749043839290829672867294728472974287427642704260429132b89192812140
private theorem box29424_15_gram78_checked : box29424_15_gram78.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram78_run (by decide +kernel)

def box29424_15_gram76 : Tree 12 := .split 100 0xb1a5ba84b891b1a5ba84b891b1a5ba84b891b1a5ba84b861a470a098b496b1969430ba6390439672947297a8a398a198a970a670a37097a8a098b396a486a386a970a67097a8a086908270828742973291329281a961a061a67084308130a098a687a1866174736490838392908270829672a07260728742913296819281a671a6706340714084308130a098a287a186617483929782a68290827082a0726072874291329281a670714084308130a098a28790838392908270828742913292813280834084308130 2 4 (-122602797847343) box29424_15_gram77 box29424_15_gram78
private theorem box29424_15_gram76_checked : box29424_15_gram76.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram76_run box29424_15_gram76_left_eq box29424_15_gram76_right_eq box29424_15_gram77_checked box29424_15_gram78_checked

def box29424_15_gram72 : Tree 12 := .split 18 0x839291329281813083929132928181308392928181308340867284727162874276426042 0 8 (204918550923251) box29424_15_gram73 box29424_15_gram76
private theorem box29424_15_gram72_checked : box29424_15_gram72.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram72_run box29424_15_gram72_left_eq box29424_15_gram72_right_eq box29424_15_gram73_checked box29424_15_gram76_checked

def box29424_15_gram70 : Tree 12 := .split 1 0x8420 2 4 (-126517529053037) box29424_15_gram71 box29424_15_gram72
private theorem box29424_15_gram70_checked : box29424_15_gram70.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram70_run box29424_15_gram70_left_eq box29424_15_gram70_right_eq box29424_15_gram71_checked box29424_15_gram72_checked

def box29424_15_gram64 : Tree 12 := .split 12 0x836486728472632187606340617476426042324021408420 0 8 (200138244197063) box29424_15_gram65 box29424_15_gram70
theorem box29424_15_gram64_checked : box29424_15_gram64.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram64_run box29424_15_gram64_left_eq box29424_15_gram64_right_eq box29424_15_gram65_checked box29424_15_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
