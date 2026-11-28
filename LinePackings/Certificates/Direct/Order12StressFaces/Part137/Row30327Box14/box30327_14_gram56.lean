module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

/-! # Gram checks for row 30327 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram28_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_14_gram56_run0 : Option (Grid 12) := box30327_14_gram56_run0Rows.map Grid.ofRows
private theorem box30327_14_gram56_run0_eq : (box30327_14_gram28_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_14_gram56_run0 := by decide +kernel

private theorem box30327_14_gram56_run : box30327_14_gram28_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_14_gram56_run0 :=
  box30327_14_gram56_run0_eq

private def box30327_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram56_run0 0 0 0 8 (164191656871557) false).map Grid.toRows)
private def box30327_14_gram56_left : Option (Grid 12) := box30327_14_gram56_leftRows.map Grid.ofRows
private theorem box30327_14_gram56_left_eq : splitChild? row30327Orientation.signs box30327_14_gram56_run0 0 0 0 8 (164191656871557) false = box30327_14_gram56_left := by decide +kernel

private def box30327_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram56_run0 0 0 0 8 (164191656871557) true).map Grid.toRows)
private def box30327_14_gram56_right : Option (Grid 12) := box30327_14_gram56_rightRows.map Grid.ofRows
private theorem box30327_14_gram56_right_eq : splitChild? row30327Orientation.signs box30327_14_gram56_run0 0 0 0 8 (164191656871557) true = box30327_14_gram56_right := by decide +kernel

private theorem box30327_14_gram57_run : box30327_14_gram56_left.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram56_left :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram56_left

private def box30327_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram56_left 0 0 0 5 (186760539307031) false).map Grid.toRows)
private def box30327_14_gram57_left : Option (Grid 12) := box30327_14_gram57_leftRows.map Grid.ofRows
private theorem box30327_14_gram57_left_eq : splitChild? row30327Orientation.signs box30327_14_gram56_left 0 0 0 5 (186760539307031) false = box30327_14_gram57_left := by decide +kernel

private def box30327_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram56_left 0 0 0 5 (186760539307031) true).map Grid.toRows)
private def box30327_14_gram57_right : Option (Grid 12) := box30327_14_gram57_rightRows.map Grid.ofRows
private theorem box30327_14_gram57_right_eq : splitChild? row30327Orientation.signs box30327_14_gram56_left 0 0 0 5 (186760539307031) true = box30327_14_gram57_right := by decide +kernel

private def box30327_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram57_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_14_gram58_run0 : Option (Grid 12) := box30327_14_gram58_run0Rows.map Grid.ofRows
private theorem box30327_14_gram58_run0_eq : (box30327_14_gram57_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_14_gram58_run0 := by decide +kernel

private theorem box30327_14_gram58_run : box30327_14_gram57_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_14_gram58_run0 :=
  box30327_14_gram58_run0_eq

private def box30327_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram58_run0 0 0 0 8 (141622774436082) false).map Grid.toRows)
private def box30327_14_gram58_left : Option (Grid 12) := box30327_14_gram58_leftRows.map Grid.ofRows
private theorem box30327_14_gram58_left_eq : splitChild? row30327Orientation.signs box30327_14_gram58_run0 0 0 0 8 (141622774436082) false = box30327_14_gram58_left := by decide +kernel

private def box30327_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram58_run0 0 0 0 8 (141622774436082) true).map Grid.toRows)
private def box30327_14_gram58_right : Option (Grid 12) := box30327_14_gram58_rightRows.map Grid.ofRows
private theorem box30327_14_gram58_right_eq : splitChild? row30327Orientation.signs box30327_14_gram58_run0 0 0 0 8 (141622774436082) true = box30327_14_gram58_right := by decide +kernel

private def box30327_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram58_left.bind (run row30327Orientation.signs 21 0x42a640a664a260a2405142a6a2b582b5b285619464a2548282104210b2a840a660a281528210a0858150))).map Grid.toRows)
private def box30327_14_gram59_run0 : Option (Grid 12) := box30327_14_gram59_run0Rows.map Grid.ofRows
private theorem box30327_14_gram59_run0_eq : (box30327_14_gram58_left.bind (run row30327Orientation.signs 21 0x42a640a664a260a2405142a6a2b582b5b285619464a2548282104210b2a840a660a281528210a0858150)) = box30327_14_gram59_run0 := by decide +kernel

private theorem box30327_14_gram59_run : box30327_14_gram58_left.bind (run row30327Orientation.signs 21 0x42a640a664a260a2405142a6a2b582b5b285619464a2548282104210b2a840a660a281528210a0858150) = box30327_14_gram59_run0 :=
  box30327_14_gram59_run0_eq

private def box30327_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram59_run0 0 0 0 5 (175476098089294) false).map Grid.toRows)
private def box30327_14_gram59_left : Option (Grid 12) := box30327_14_gram59_leftRows.map Grid.ofRows
private theorem box30327_14_gram59_left_eq : splitChild? row30327Orientation.signs box30327_14_gram59_run0 0 0 0 5 (175476098089294) false = box30327_14_gram59_left := by decide +kernel

private def box30327_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram59_run0 0 0 0 5 (175476098089294) true).map Grid.toRows)
private def box30327_14_gram59_right : Option (Grid 12) := box30327_14_gram59_rightRows.map Grid.ofRows
private theorem box30327_14_gram59_right_eq : splitChild? row30327Orientation.signs box30327_14_gram59_run0 0 0 0 5 (175476098089294) true = box30327_14_gram59_right := by decide +kernel

private def box30327_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram59_left.bind (run row30327Orientation.signs 2 0x52808250))).map Grid.toRows)
private def box30327_14_gram60_run0 : Option (Grid 12) := box30327_14_gram60_run0Rows.map Grid.ofRows
private theorem box30327_14_gram60_run0_eq : (box30327_14_gram59_left.bind (run row30327Orientation.signs 2 0x52808250)) = box30327_14_gram60_run0 := by decide +kernel

private theorem box30327_14_gram60_run : box30327_14_gram59_left.bind (run row30327Orientation.signs 2 0x52808250) = box30327_14_gram60_run0 :=
  box30327_14_gram60_run0_eq

def box30327_14_gram60 : Tree 12 := .close 2 0x52808250
private theorem box30327_14_gram60_checked : box30327_14_gram60.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram60_run (by decide +kernel)

private def box30327_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram59_right.bind (run row30327Orientation.signs 32 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2a482b052a052805281424051b4a082505410421042a640a6a2b5b485b285a185a08591a464a260a2a482a082a152b052a0528052405182508150215054104210))).map Grid.toRows)
private def box30327_14_gram61_run0 : Option (Grid 12) := box30327_14_gram61_run0Rows.map Grid.ofRows
private theorem box30327_14_gram61_run0_eq : (box30327_14_gram59_right.bind (run row30327Orientation.signs 32 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2a482b052a052805281424051b4a082505410421042a640a6a2b5b485b285a185a08591a464a260a2a482a082a152b052a0528052405182508150215054104210)) = box30327_14_gram61_run0 := by decide +kernel

private def box30327_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram61_run0.bind (run row30327Orientation.signs 32 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2))).map Grid.toRows)
private def box30327_14_gram61_run32 : Option (Grid 12) := box30327_14_gram61_run32Rows.map Grid.ofRows
private theorem box30327_14_gram61_run32_eq : (box30327_14_gram61_run0.bind (run row30327Orientation.signs 32 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2)) = box30327_14_gram61_run32 := by decide +kernel

private def box30327_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram61_run32.bind (run row30327Orientation.signs 32 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041))).map Grid.toRows)
private def box30327_14_gram61_run64 : Option (Grid 12) := box30327_14_gram61_run64Rows.map Grid.ofRows
private theorem box30327_14_gram61_run64_eq : (box30327_14_gram61_run32.bind (run row30327Orientation.signs 32 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041)) = box30327_14_gram61_run64 := by decide +kernel

private def box30327_14_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram61_run64.bind (run row30327Orientation.signs 2 0xa065a694))).map Grid.toRows)
private def box30327_14_gram61_run96 : Option (Grid 12) := box30327_14_gram61_run96Rows.map Grid.ofRows
private theorem box30327_14_gram61_run96_eq : (box30327_14_gram61_run64.bind (run row30327Orientation.signs 2 0xa065a694)) = box30327_14_gram61_run96 := by decide +kernel

private theorem box30327_14_gram61_run : box30327_14_gram59_right.bind (run row30327Orientation.signs 98 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2a482b052a052805281424051b4a082505410421042a640a6a2b5b485b285a185a08591a464a260a2a482a082a152b052a0528052405182508150215054104210) = box30327_14_gram61_run96 :=
  run_from_eq row30327Orientation.signs 32 66 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2a482b052a052805281424051b4a082505410421042a640a6a2b5b485b285a185a08591a464a260a2a482a082a152b052a0528052405182508150215054104210 box30327_14_gram61_run0_eq (run_from_eq row30327Orientation.signs 32 34 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2 box30327_14_gram61_run32_eq (run_from_eq row30327Orientation.signs 32 2 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041 box30327_14_gram61_run64_eq (box30327_14_gram61_run96_eq)))

def box30327_14_gram61 : Tree 12 := .close 98 0xa065a694a0646052405250424051a6b064a042a0a690a970652065105410a4b890a742a640a6a0b5b48560a46194a964905470b364a260a29182b0529842814240519041a6b0b7a042a081505410a9b8a4b892b642a640a69586918686b5a2b5a0b5b485b285b085a08595a460a46194b964986470b365b286a265a264a261a260a240a2a482b052a052805281424051b4a082505410421042a640a6a2b5b485b285a185a08591a464a260a2a482a082a152b052a0528052405182508150215054104210
private theorem box30327_14_gram61_checked : box30327_14_gram61.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram61_run (by decide +kernel)

def box30327_14_gram59 : Tree 12 := .split 21 0x42a640a664a260a2405142a6a2b582b5b285619464a2548282104210b2a840a660a281528210a0858150 0 5 (175476098089294) box30327_14_gram60 box30327_14_gram61
private theorem box30327_14_gram59_checked : box30327_14_gram59.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram59_run box30327_14_gram59_left_eq box30327_14_gram59_right_eq box30327_14_gram60_checked box30327_14_gram61_checked

private def box30327_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram58_right.bind (run row30327Orientation.signs 9 0xb2a843858254405154104210408540515480))).map Grid.toRows)
private def box30327_14_gram62_run0 : Option (Grid 12) := box30327_14_gram62_run0Rows.map Grid.ofRows
private theorem box30327_14_gram62_run0_eq : (box30327_14_gram58_right.bind (run row30327Orientation.signs 9 0xb2a843858254405154104210408540515480)) = box30327_14_gram62_run0 := by decide +kernel

private theorem box30327_14_gram62_run : box30327_14_gram58_right.bind (run row30327Orientation.signs 9 0xb2a843858254405154104210408540515480) = box30327_14_gram62_run0 :=
  box30327_14_gram62_run0_eq

private def box30327_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram62_run0 0 0 0 8 (152907215653819) false).map Grid.toRows)
private def box30327_14_gram62_left : Option (Grid 12) := box30327_14_gram62_leftRows.map Grid.ofRows
private theorem box30327_14_gram62_left_eq : splitChild? row30327Orientation.signs box30327_14_gram62_run0 0 0 0 8 (152907215653819) false = box30327_14_gram62_left := by decide +kernel

private def box30327_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram62_run0 0 0 0 8 (152907215653819) true).map Grid.toRows)
private def box30327_14_gram62_right : Option (Grid 12) := box30327_14_gram62_rightRows.map Grid.ofRows
private theorem box30327_14_gram62_right_eq : splitChild? row30327Orientation.signs box30327_14_gram62_run0 0 0 0 8 (152907215653819) true = box30327_14_gram62_right := by decide +kernel

private def box30327_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram62_left.bind (run row30327Orientation.signs 2 0x43808140))).map Grid.toRows)
private def box30327_14_gram63_run0 : Option (Grid 12) := box30327_14_gram63_run0Rows.map Grid.ofRows
private theorem box30327_14_gram63_run0_eq : (box30327_14_gram62_left.bind (run row30327Orientation.signs 2 0x43808140)) = box30327_14_gram63_run0 := by decide +kernel

private theorem box30327_14_gram63_run : box30327_14_gram62_left.bind (run row30327Orientation.signs 2 0x43808140) = box30327_14_gram63_run0 :=
  box30327_14_gram63_run0_eq

private def box30327_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram63_run0 0 0 0 5 (175476098089294) false).map Grid.toRows)
private def box30327_14_gram63_left : Option (Grid 12) := box30327_14_gram63_leftRows.map Grid.ofRows
private theorem box30327_14_gram63_left_eq : splitChild? row30327Orientation.signs box30327_14_gram63_run0 0 0 0 5 (175476098089294) false = box30327_14_gram63_left := by decide +kernel

private def box30327_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram63_run0 0 0 0 5 (175476098089294) true).map Grid.toRows)
private def box30327_14_gram63_right : Option (Grid 12) := box30327_14_gram63_rightRows.map Grid.ofRows
private theorem box30327_14_gram63_right_eq : splitChild? row30327Orientation.signs box30327_14_gram63_run0 0 0 0 5 (175476098089294) true = box30327_14_gram63_right := by decide +kernel

private def box30327_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram63_left.bind (run row30327Orientation.signs 23 0x64977496769476b0b7a074a064a0a4b8b485b085a08570b360a2b052a052b285a285a085b4535380825053405410))).map Grid.toRows)
private def box30327_14_gram64_run0 : Option (Grid 12) := box30327_14_gram64_run0Rows.map Grid.ofRows
private theorem box30327_14_gram64_run0_eq : (box30327_14_gram63_left.bind (run row30327Orientation.signs 23 0x64977496769476b0b7a074a064a0a4b8b485b085a08570b360a2b052a052b285a285a085b4535380825053405410)) = box30327_14_gram64_run0 := by decide +kernel

private theorem box30327_14_gram64_run : box30327_14_gram63_left.bind (run row30327Orientation.signs 23 0x64977496769476b0b7a074a064a0a4b8b485b085a08570b360a2b052a052b285a285a085b4535380825053405410) = box30327_14_gram64_run0 :=
  box30327_14_gram64_run0_eq

def box30327_14_gram64 : Tree 12 := .close 23 0x64977496769476b0b7a074a064a0a4b8b485b085a08570b360a2b052a052b285a285a085b4535380825053405410
private theorem box30327_14_gram64_checked : box30327_14_gram64.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram64_run (by decide +kernel)

private def box30327_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram63_right.bind (run row30327Orientation.signs 32 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b892b642a640a6a2b5b485b28598b4b9648254a05464a260a2b052405154104210a4b842a6a2b5b485b285b085a0854085825442514051b4315480318081502150))).map Grid.toRows)
private def box30327_14_gram65_run0 : Option (Grid 12) := box30327_14_gram65_run0Rows.map Grid.ofRows
private theorem box30327_14_gram65_run0_eq : (box30327_14_gram63_right.bind (run row30327Orientation.signs 32 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b892b642a640a6a2b5b485b28598b4b9648254a05464a260a2b052405154104210a4b842a6a2b5b485b285b085a0854085825442514051b4315480318081502150)) = box30327_14_gram65_run0 := by decide +kernel

private def box30327_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram65_run0.bind (run row30327Orientation.signs 29 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b8))).map Grid.toRows)
private def box30327_14_gram65_run32 : Option (Grid 12) := box30327_14_gram65_run32Rows.map Grid.ofRows
private theorem box30327_14_gram65_run32_eq : (box30327_14_gram65_run0.bind (run row30327Orientation.signs 29 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b8)) = box30327_14_gram65_run32 := by decide +kernel

private theorem box30327_14_gram65_run : box30327_14_gram63_right.bind (run row30327Orientation.signs 61 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b892b642a640a6a2b5b485b28598b4b9648254a05464a260a2b052405154104210a4b842a6a2b5b485b285b085a0854085825442514051b4315480318081502150) = box30327_14_gram65_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b892b642a640a6a2b5b485b28598b4b9648254a05464a260a2b052405154104210a4b842a6a2b5b485b285b085a0854085825442514051b4315480318081502150 box30327_14_gram65_run0_eq (box30327_14_gram65_run32_eq)

def box30327_14_gram65 : Tree 12 := .close 61 0xa0646052405250424051a6b064a0a620652065105410a4b842a640a6b48560a4619464a260a29182b0529842a0424051a6b042a081405410a4b892b642a640a6a2b5b485b28598b4b9648254a05464a260a2b052405154104210a4b842a6a2b5b485b285b085a0854085825442514051b4315480318081502150
private theorem box30327_14_gram65_checked : box30327_14_gram65.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram65_run (by decide +kernel)

def box30327_14_gram63 : Tree 12 := .split 2 0x43808140 0 5 (175476098089294) box30327_14_gram64 box30327_14_gram65
private theorem box30327_14_gram63_checked : box30327_14_gram63.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram63_run box30327_14_gram63_left_eq box30327_14_gram63_right_eq box30327_14_gram64_checked box30327_14_gram65_checked

private def box30327_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram62_right.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a15242a0814087305410a4b853a842a6a2b5b485b285a384a0848254708364a2405142a05410a4b842a6b485a485b085a08540854051b43154804380318081508140))).map Grid.toRows)
private def box30327_14_gram66_run0 : Option (Grid 12) := box30327_14_gram66_run0Rows.map Grid.ofRows
private theorem box30327_14_gram66_run0_eq : (box30327_14_gram62_right.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a15242a0814087305410a4b853a842a6a2b5b485b285a384a0848254708364a2405142a05410a4b842a6b485a485b085a08540854051b43154804380318081508140)) = box30327_14_gram66_run0 := by decide +kernel

private def box30327_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram66_run0.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a152))).map Grid.toRows)
private def box30327_14_gram66_run32 : Option (Grid 12) := box30327_14_gram66_run32Rows.map Grid.ofRows
private theorem box30327_14_gram66_run32_eq : (box30327_14_gram66_run0.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a152)) = box30327_14_gram66_run32 := by decide +kernel

private def box30327_14_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram66_run32.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b6))).map Grid.toRows)
private def box30327_14_gram66_run64 : Option (Grid 12) := box30327_14_gram66_run64Rows.map Grid.ofRows
private theorem box30327_14_gram66_run64_eq : (box30327_14_gram66_run32.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b6)) = box30327_14_gram66_run64 := by decide +kernel

private def box30327_14_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram66_run64.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b0529842))).map Grid.toRows)
private def box30327_14_gram66_run96 : Option (Grid 12) := box30327_14_gram66_run96Rows.map Grid.ofRows
private theorem box30327_14_gram66_run96_eq : (box30327_14_gram66_run64.bind (run row30327Orientation.signs 32 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b0529842)) = box30327_14_gram66_run96 := by decide +kernel

private def box30327_14_gram66_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram66_run96.bind (run row30327Orientation.signs 7 0xb2a6b29692a4a6b0b9a0a690a970))).map Grid.toRows)
private def box30327_14_gram66_run128 : Option (Grid 12) := box30327_14_gram66_run128Rows.map Grid.ofRows
private theorem box30327_14_gram66_run128_eq : (box30327_14_gram66_run96.bind (run row30327Orientation.signs 7 0xb2a6b29692a4a6b0b9a0a690a970)) = box30327_14_gram66_run128 := by decide +kernel

private theorem box30327_14_gram66_run : box30327_14_gram62_right.bind (run row30327Orientation.signs 135 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a15242a0814087305410a4b853a842a6a2b5b485b285a384a0848254708364a2405142a05410a4b842a6b485a485b085a08540854051b43154804380318081508140) = box30327_14_gram66_run128 :=
  run_from_eq row30327Orientation.signs 32 103 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a15242a0814087305410a4b853a842a6a2b5b485b285a384a0848254708364a2405142a05410a4b842a6b485a485b085a08540854051b43154804380318081508140 box30327_14_gram66_run0_eq (run_from_eq row30327Orientation.signs 32 71 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a152 box30327_14_gram66_run32_eq (run_from_eq row30327Orientation.signs 32 39 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b6 box30327_14_gram66_run64_eq (run_from_eq row30327Orientation.signs 32 7 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b0529842 box30327_14_gram66_run96_eq (box30327_14_gram66_run128_eq))))

def box30327_14_gram66 : Tree 12 := .close 135 0xb2a6b29692a4a6b0b9a0a690a970904191b0b96090b760a29041a6b0b96090b7a08491b390b360a2b0529041a6b031b042a0b960a4b893a7b485a385b28590a45384a084825460a29182b052984240519041a6b042a04380a970a96081405410a4b892b642a6a2b5b485b28590a48254708364a260a29182b05298424051904142a0b960814087305410a9b892b642a6a2b5b28590a4a084b9648254708364a260a29182b052a94298424051904142a08730a4b892b642a6a2b5b485b28598b491a4a084b9648254708364a2a15242a0814087305410a4b853a842a6a2b5b485b285a384a0848254708364a2405142a05410a4b842a6b485a485b085a08540854051b43154804380318081508140
private theorem box30327_14_gram66_checked : box30327_14_gram66.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram66_run (by decide +kernel)

def box30327_14_gram62 : Tree 12 := .split 9 0xb2a843858254405154104210408540515480 0 8 (152907215653819) box30327_14_gram63 box30327_14_gram66
private theorem box30327_14_gram62_checked : box30327_14_gram62.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram62_run box30327_14_gram62_left_eq box30327_14_gram62_right_eq box30327_14_gram63_checked box30327_14_gram66_checked

def box30327_14_gram58 : Tree 12 := .split 1 0x2150 0 8 (141622774436082) box30327_14_gram59 box30327_14_gram62
private theorem box30327_14_gram58_checked : box30327_14_gram58.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram58_run box30327_14_gram58_left_eq box30327_14_gram58_right_eq box30327_14_gram59_checked box30327_14_gram62_checked

private def box30327_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram57_right.bind (run row30327Orientation.signs 16 0xa2b5b28582544210b2a821a58254a1545410421021a5a1544051541040852150))).map Grid.toRows)
private def box30327_14_gram67_run0 : Option (Grid 12) := box30327_14_gram67_run0Rows.map Grid.ofRows
private theorem box30327_14_gram67_run0_eq : (box30327_14_gram57_right.bind (run row30327Orientation.signs 16 0xa2b5b28582544210b2a821a58254a1545410421021a5a1544051541040852150)) = box30327_14_gram67_run0 := by decide +kernel

private theorem box30327_14_gram67_run : box30327_14_gram57_right.bind (run row30327Orientation.signs 16 0xa2b5b28582544210b2a821a58254a1545410421021a5a1544051541040852150) = box30327_14_gram67_run0 :=
  box30327_14_gram67_run0_eq

private def box30327_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram67_run0 0 0 0 8 (141622774436082) false).map Grid.toRows)
private def box30327_14_gram67_left : Option (Grid 12) := box30327_14_gram67_leftRows.map Grid.ofRows
private theorem box30327_14_gram67_left_eq : splitChild? row30327Orientation.signs box30327_14_gram67_run0 0 0 0 8 (141622774436082) false = box30327_14_gram67_left := by decide +kernel

private def box30327_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram67_run0 0 0 0 8 (141622774436082) true).map Grid.toRows)
private def box30327_14_gram67_right : Option (Grid 12) := box30327_14_gram67_rightRows.map Grid.ofRows
private theorem box30327_14_gram67_right_eq : splitChild? row30327Orientation.signs box30327_14_gram67_run0 0 0 0 8 (141622774436082) true = box30327_14_gram67_right := by decide +kernel

private def box30327_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram67_left.bind (run row30327Orientation.signs 1 0xa085))).map Grid.toRows)
private def box30327_14_gram68_run0 : Option (Grid 12) := box30327_14_gram68_run0Rows.map Grid.ofRows
private theorem box30327_14_gram68_run0_eq : (box30327_14_gram67_left.bind (run row30327Orientation.signs 1 0xa085)) = box30327_14_gram68_run0 := by decide +kernel

private theorem box30327_14_gram68_run : box30327_14_gram67_left.bind (run row30327Orientation.signs 1 0xa085) = box30327_14_gram68_run0 :=
  box30327_14_gram68_run0_eq

private def box30327_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram68_run0 0 0 0 5 (198044980524768) false).map Grid.toRows)
private def box30327_14_gram68_left : Option (Grid 12) := box30327_14_gram68_leftRows.map Grid.ofRows
private theorem box30327_14_gram68_left_eq : splitChild? row30327Orientation.signs box30327_14_gram68_run0 0 0 0 5 (198044980524768) false = box30327_14_gram68_left := by decide +kernel

private def box30327_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram68_run0 0 0 0 5 (198044980524768) true).map Grid.toRows)
private def box30327_14_gram68_right : Option (Grid 12) := box30327_14_gram68_rightRows.map Grid.ofRows
private theorem box30327_14_gram68_right_eq : splitChild? row30327Orientation.signs box30327_14_gram68_run0 0 0 0 5 (198044980524768) true = box30327_14_gram68_right := by decide +kernel

private def box30327_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram68_left.bind (run row30327Orientation.signs 27 0x5041542042a640a6a48564a260a2a05140515410421042a640a6a2b5a485b285a0858254a15464a260a2a152a0524051425021505410))).map Grid.toRows)
private def box30327_14_gram69_run0 : Option (Grid 12) := box30327_14_gram69_run0Rows.map Grid.ofRows
private theorem box30327_14_gram69_run0_eq : (box30327_14_gram68_left.bind (run row30327Orientation.signs 27 0x5041542042a640a6a48564a260a2a05140515410421042a640a6a2b5a485b285a0858254a15464a260a2a152a0524051425021505410)) = box30327_14_gram69_run0 := by decide +kernel

private theorem box30327_14_gram69_run : box30327_14_gram68_left.bind (run row30327Orientation.signs 27 0x5041542042a640a6a48564a260a2a05140515410421042a640a6a2b5a485b285a0858254a15464a260a2a152a0524051425021505410) = box30327_14_gram69_run0 :=
  box30327_14_gram69_run0_eq

def box30327_14_gram69 : Tree 12 := .close 27 0x5041542042a640a6a48564a260a2a05140515410421042a640a6a2b5a485b285a0858254a15464a260a2a152a0524051425021505410
private theorem box30327_14_gram69_checked : box30327_14_gram69.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram69_run (by decide +kernel)

private def box30327_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram68_right.bind (run row30327Orientation.signs 8 0x5420541042a6a485408564a240515480))).map Grid.toRows)
private def box30327_14_gram70_run0 : Option (Grid 12) := box30327_14_gram70_run0Rows.map Grid.ofRows
private theorem box30327_14_gram70_run0_eq : (box30327_14_gram68_right.bind (run row30327Orientation.signs 8 0x5420541042a6a485408564a240515480)) = box30327_14_gram70_run0 := by decide +kernel

private theorem box30327_14_gram70_run : box30327_14_gram68_right.bind (run row30327Orientation.signs 8 0x5420541042a6a485408564a240515480) = box30327_14_gram70_run0 :=
  box30327_14_gram70_run0_eq

def box30327_14_gram70 : Tree 12 := .close 8 0x5420541042a6a485408564a240515480
private theorem box30327_14_gram70_checked : box30327_14_gram70.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram70_run (by decide +kernel)

def box30327_14_gram68 : Tree 12 := .split 1 0xa085 0 5 (198044980524768) box30327_14_gram69 box30327_14_gram70
private theorem box30327_14_gram68_checked : box30327_14_gram68.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram68_run box30327_14_gram68_left_eq box30327_14_gram68_right_eq box30327_14_gram69_checked box30327_14_gram70_checked

private def box30327_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram67_right.bind (run row30327Orientation.signs 3 0x408540515480))).map Grid.toRows)
private def box30327_14_gram71_run0 : Option (Grid 12) := box30327_14_gram71_run0Rows.map Grid.ofRows
private theorem box30327_14_gram71_run0_eq : (box30327_14_gram67_right.bind (run row30327Orientation.signs 3 0x408540515480)) = box30327_14_gram71_run0 := by decide +kernel

private theorem box30327_14_gram71_run : box30327_14_gram67_right.bind (run row30327Orientation.signs 3 0x408540515480) = box30327_14_gram71_run0 :=
  box30327_14_gram71_run0_eq

def box30327_14_gram71 : Tree 12 := .close 3 0x408540515480
private theorem box30327_14_gram71_checked : box30327_14_gram71.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram71_run (by decide +kernel)

def box30327_14_gram67 : Tree 12 := .split 16 0xa2b5b28582544210b2a821a58254a1545410421021a5a1544051541040852150 0 8 (141622774436082) box30327_14_gram68 box30327_14_gram71
private theorem box30327_14_gram67_checked : box30327_14_gram67.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram67_run box30327_14_gram67_left_eq box30327_14_gram67_right_eq box30327_14_gram68_checked box30327_14_gram71_checked

def box30327_14_gram57 : Tree 12 := .split 0 0x0 0 5 (186760539307031) box30327_14_gram58 box30327_14_gram67
private theorem box30327_14_gram57_checked : box30327_14_gram57.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram57_run box30327_14_gram57_left_eq box30327_14_gram57_right_eq box30327_14_gram58_checked box30327_14_gram67_checked

private def box30327_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram56_right.bind (run row30327Orientation.signs 32 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964a3548254a154a054805470b364a2a94240514250215053405410a4b8b4854385b085a25440515041b4a042a0438054104210b085a0854085a084508440515480))).map Grid.toRows)
private def box30327_14_gram72_run0 : Option (Grid 12) := box30327_14_gram72_run0Rows.map Grid.ofRows
private theorem box30327_14_gram72_run0_eq : (box30327_14_gram56_right.bind (run row30327Orientation.signs 32 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964a3548254a154a054805470b364a2a94240514250215053405410a4b8b4854385b085a25440515041b4a042a0438054104210b085a0854085a084508440515480)) = box30327_14_gram72_run0 := by decide +kernel

private def box30327_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram72_run0.bind (run row30327Orientation.signs 26 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964))).map Grid.toRows)
private def box30327_14_gram72_run32 : Option (Grid 12) := box30327_14_gram72_run32Rows.map Grid.ofRows
private theorem box30327_14_gram72_run32_eq : (box30327_14_gram72_run0.bind (run row30327Orientation.signs 26 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964)) = box30327_14_gram72_run32 := by decide +kernel

private theorem box30327_14_gram72_run : box30327_14_gram56_right.bind (run row30327Orientation.signs 58 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964a3548254a154a054805470b364a2a94240514250215053405410a4b8b4854385b085a25440515041b4a042a0438054104210b085a0854085a084508440515480) = box30327_14_gram72_run32 :=
  run_from_eq row30327Orientation.signs 32 26 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964a3548254a154a054805470b364a2a94240514250215053405410a4b8b4854385b085a25440515041b4a042a0438054104210b085a0854085a084508440515480 box30327_14_gram72_run0_eq (box30327_14_gram72_run32_eq)

def box30327_14_gram72 : Tree 12 := .close 58 0x70949074905470b3954395429041b7a074a0538043804210a4b8b3a893a792b642a6b485b285a08595a491a4b284b084b964a964a3548254a154a054805470b364a2a94240514250215053405410a4b8b4854385b085a25440515041b4a042a0438054104210b085a0854085a084508440515480
private theorem box30327_14_gram72_checked : box30327_14_gram72.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram72_run (by decide +kernel)

def box30327_14_gram56 : Tree 12 := .split 1 0x4051 0 8 (164191656871557) box30327_14_gram57 box30327_14_gram72
theorem box30327_14_gram56_checked : box30327_14_gram56.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram56_run box30327_14_gram56_left_eq box30327_14_gram56_right_eq box30327_14_gram57_checked box30327_14_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
