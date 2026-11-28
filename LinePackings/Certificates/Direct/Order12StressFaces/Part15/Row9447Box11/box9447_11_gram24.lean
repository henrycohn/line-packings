module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.Bounds

/-! # Gram checks for row 9447 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box9447_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram0_right.bind (run row9447Orientation.signs 11 0x71838143324043104031431040314310768340314310))).map Grid.toRows)
private def box9447_11_gram24_run0 : Option (Grid 12) := box9447_11_gram24_run0Rows.map Grid.ofRows
private theorem box9447_11_gram24_run0_eq : (box9447_11_gram0_right.bind (run row9447Orientation.signs 11 0x71838143324043104031431040314310768340314310)) = box9447_11_gram24_run0 := by decide +kernel

private theorem box9447_11_gram24_run : box9447_11_gram0_right.bind (run row9447Orientation.signs 11 0x71838143324043104031431040314310768340314310) = box9447_11_gram24_run0 :=
  box9447_11_gram24_run0_eq

private def box9447_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram24_run0 0 0 6 7 (82123434685479) false).map Grid.toRows)
private def box9447_11_gram24_left : Option (Grid 12) := box9447_11_gram24_leftRows.map Grid.ofRows
private theorem box9447_11_gram24_left_eq : splitChild? row9447Orientation.signs box9447_11_gram24_run0 0 0 6 7 (82123434685479) false = box9447_11_gram24_left := by decide +kernel

private def box9447_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram24_run0 0 0 6 7 (82123434685479) true).map Grid.toRows)
private def box9447_11_gram24_right : Option (Grid 12) := box9447_11_gram24_rightRows.map Grid.ofRows
private theorem box9447_11_gram24_right_eq : splitChild? row9447Orientation.signs box9447_11_gram24_run0 0 0 6 7 (82123434685479) true = box9447_11_gram24_right := by decide +kernel

private theorem box9447_11_gram25_run : box9447_11_gram24_left.bind (run row9447Orientation.signs 0 0x0) = box9447_11_gram24_left :=
  run_from_zero row9447Orientation.signs 0 box9447_11_gram24_left

private def box9447_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram24_left 0 0 7 8 (159047404308879) false).map Grid.toRows)
private def box9447_11_gram25_left : Option (Grid 12) := box9447_11_gram25_leftRows.map Grid.ofRows
private theorem box9447_11_gram25_left_eq : splitChild? row9447Orientation.signs box9447_11_gram24_left 0 0 7 8 (159047404308879) false = box9447_11_gram25_left := by decide +kernel

private def box9447_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram24_left 0 0 7 8 (159047404308879) true).map Grid.toRows)
private def box9447_11_gram25_right : Option (Grid 12) := box9447_11_gram25_rightRows.map Grid.ofRows
private theorem box9447_11_gram25_right_eq : splitChild? row9447Orientation.signs box9447_11_gram24_left 0 0 7 8 (159047404308879) true = box9447_11_gram25_right := by decide +kernel

private theorem box9447_11_gram26_run : box9447_11_gram25_left.bind (run row9447Orientation.signs 0 0x0) = box9447_11_gram25_left :=
  run_from_zero row9447Orientation.signs 0 box9447_11_gram25_left

private def box9447_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram25_left 0 0 6 7 (55999903319540) false).map Grid.toRows)
private def box9447_11_gram26_left : Option (Grid 12) := box9447_11_gram26_leftRows.map Grid.ofRows
private theorem box9447_11_gram26_left_eq : splitChild? row9447Orientation.signs box9447_11_gram25_left 0 0 6 7 (55999903319540) false = box9447_11_gram26_left := by decide +kernel

private def box9447_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram25_left 0 0 6 7 (55999903319540) true).map Grid.toRows)
private def box9447_11_gram26_right : Option (Grid 12) := box9447_11_gram26_rightRows.map Grid.ofRows
private theorem box9447_11_gram26_right_eq : splitChild? row9447Orientation.signs box9447_11_gram25_left 0 0 6 7 (55999903319540) true = box9447_11_gram26_right := by decide +kernel

private def box9447_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram26_left.bind (run row9447Orientation.signs 7 0x7263321021303210213021767263))).map Grid.toRows)
private def box9447_11_gram27_run0 : Option (Grid 12) := box9447_11_gram27_run0Rows.map Grid.ofRows
private theorem box9447_11_gram27_run0_eq : (box9447_11_gram26_left.bind (run row9447Orientation.signs 7 0x7263321021303210213021767263)) = box9447_11_gram27_run0 := by decide +kernel

private theorem box9447_11_gram27_run : box9447_11_gram26_left.bind (run row9447Orientation.signs 7 0x7263321021303210213021767263) = box9447_11_gram27_run0 :=
  box9447_11_gram27_run0_eq

private def box9447_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram27_run0 0 0 7 8 (138165150853548) false).map Grid.toRows)
private def box9447_11_gram27_left : Option (Grid 12) := box9447_11_gram27_leftRows.map Grid.ofRows
private theorem box9447_11_gram27_left_eq : splitChild? row9447Orientation.signs box9447_11_gram27_run0 0 0 7 8 (138165150853548) false = box9447_11_gram27_left := by decide +kernel

private def box9447_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram27_run0 0 0 7 8 (138165150853548) true).map Grid.toRows)
private def box9447_11_gram27_right : Option (Grid 12) := box9447_11_gram27_rightRows.map Grid.ofRows
private theorem box9447_11_gram27_right_eq : splitChild? row9447Orientation.signs box9447_11_gram27_run0 0 0 7 8 (138165150853548) true = box9447_11_gram27_right := by decide +kernel

private def box9447_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram27_left.bind (run row9447Orientation.signs 2 0xa3877483))).map Grid.toRows)
private def box9447_11_gram28_run0 : Option (Grid 12) := box9447_11_gram28_run0Rows.map Grid.ofRows
private theorem box9447_11_gram28_run0_eq : (box9447_11_gram27_left.bind (run row9447Orientation.signs 2 0xa3877483)) = box9447_11_gram28_run0 := by decide +kernel

private theorem box9447_11_gram28_run : box9447_11_gram27_left.bind (run row9447Orientation.signs 2 0xa3877483) = box9447_11_gram28_run0 :=
  box9447_11_gram28_run0_eq

private def box9447_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram28_run0 0 0 6 7 (42938137636571) false).map Grid.toRows)
private def box9447_11_gram28_left : Option (Grid 12) := box9447_11_gram28_leftRows.map Grid.ofRows
private theorem box9447_11_gram28_left_eq : splitChild? row9447Orientation.signs box9447_11_gram28_run0 0 0 6 7 (42938137636571) false = box9447_11_gram28_left := by decide +kernel

private def box9447_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram28_run0 0 0 6 7 (42938137636571) true).map Grid.toRows)
private def box9447_11_gram28_right : Option (Grid 12) := box9447_11_gram28_rightRows.map Grid.ofRows
private theorem box9447_11_gram28_right_eq : splitChild? row9447Orientation.signs box9447_11_gram28_run0 0 0 6 7 (42938137636571) true = box9447_11_gram28_right := by decide +kernel

private def box9447_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram28_left.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b27642768164746321636132432121303210b37643764276726321632130321063a8a68721767183a643934143212130321043764276817621767183726391422130321063877486817621767263))).map Grid.toRows)
private def box9447_11_gram29_run0 : Option (Grid 12) := box9447_11_gram29_run0Rows.map Grid.ofRows
private theorem box9447_11_gram29_run0_eq : (box9447_11_gram28_left.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b27642768164746321636132432121303210b37643764276726321632130321063a8a68721767183a643934143212130321043764276817621767183726391422130321063877486817621767263)) = box9447_11_gram29_run0 := by decide +kernel

private def box9447_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram29_run0.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b276427681647463216361324321))).map Grid.toRows)
private def box9447_11_gram29_run32 : Option (Grid 12) := box9447_11_gram29_run32Rows.map Grid.ofRows
private theorem box9447_11_gram29_run32_eq : (box9447_11_gram29_run0.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b276427681647463216361324321)) = box9447_11_gram29_run32 := by decide +kernel

private def box9447_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram29_run32.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a671726140314321213032104276))).map Grid.toRows)
private def box9447_11_gram29_run64 : Option (Grid 12) := box9447_11_gram29_run64Rows.map Grid.ofRows
private theorem box9447_11_gram29_run64_eq : (box9447_11_gram29_run32.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a671726140314321213032104276)) = box9447_11_gram29_run64 := by decide +kernel

private def box9447_11_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram29_run64.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b376))).map Grid.toRows)
private def box9447_11_gram29_run96 : Option (Grid 12) := box9447_11_gram29_run96Rows.map Grid.ofRows
private theorem box9447_11_gram29_run96_eq : (box9447_11_gram29_run64.bind (run row9447Orientation.signs 32 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b376)) = box9447_11_gram29_run96 := by decide +kernel

private def box9447_11_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram29_run96.bind (run row9447Orientation.signs 14 0x90b863a84376427692a5b0647183746372632163a243a043a0426132))).map Grid.toRows)
private def box9447_11_gram29_run128 : Option (Grid 12) := box9447_11_gram29_run128Rows.map Grid.ofRows
private theorem box9447_11_gram29_run128_eq : (box9447_11_gram29_run96.bind (run row9447Orientation.signs 14 0x90b863a84376427692a5b0647183746372632163a243a043a0426132)) = box9447_11_gram29_run128 := by decide +kernel

private theorem box9447_11_gram29_run : box9447_11_gram28_left.bind (run row9447Orientation.signs 142 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b27642768164746321636132432121303210b37643764276726321632130321063a8a68721767183a643934143212130321043764276817621767183726391422130321063877486817621767263) = box9447_11_gram29_run128 :=
  run_from_eq row9447Orientation.signs 32 110 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b27642768164746321636132432121303210b37643764276726321632130321063a8a68721767183a643934143212130321043764276817621767183726391422130321063877486817621767263 box9447_11_gram29_run0_eq (run_from_eq row9447Orientation.signs 32 78 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b276427681647463216361324321 box9447_11_gram29_run32_eq (run_from_eq row9447Orientation.signs 32 46 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a671726140314321213032104276 box9447_11_gram29_run64_eq (run_from_eq row9447Orientation.signs 32 14 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b376 box9447_11_gram29_run96_eq (box9447_11_gram29_run128_eq))))

private def box9447_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram29_run128 0 0 7 8 (127724024125882) false).map Grid.toRows)
private def box9447_11_gram29_left : Option (Grid 12) := box9447_11_gram29_leftRows.map Grid.ofRows
private theorem box9447_11_gram29_left_eq : splitChild? row9447Orientation.signs box9447_11_gram29_run128 0 0 7 8 (127724024125882) false = box9447_11_gram29_left := by decide +kernel

private def box9447_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram29_run128 0 0 7 8 (127724024125882) true).map Grid.toRows)
private def box9447_11_gram29_right : Option (Grid 12) := box9447_11_gram29_rightRows.map Grid.ofRows
private theorem box9447_11_gram29_right_eq : splitChild? row9447Orientation.signs box9447_11_gram29_run128 0 0 7 8 (127724024125882) true = box9447_11_gram29_right := by decide +kernel

private def box9447_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram29_left.bind (run row9447Orientation.signs 32 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a0429042963261326032603140314321a9402130321063a893b7a687a3874376427692a59764b3649364746372632163a243a043a04290426132726140314321a94021303210))).map Grid.toRows)
private def box9447_11_gram30_run0 : Option (Grid 12) := box9447_11_gram30_run0Rows.map Grid.ofRows
private theorem box9447_11_gram30_run0_eq : (box9447_11_gram29_left.bind (run row9447Orientation.signs 32 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a0429042963261326032603140314321a9402130321063a893b7a687a3874376427692a59764b3649364746372632163a243a043a04290426132726140314321a94021303210)) = box9447_11_gram30_run0 := by decide +kernel

private def box9447_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram30_run0.bind (run row9447Orientation.signs 32 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a04290429632))).map Grid.toRows)
private def box9447_11_gram30_run32 : Option (Grid 12) := box9447_11_gram30_run32Rows.map Grid.ofRows
private theorem box9447_11_gram30_run32_eq : (box9447_11_gram30_run0.bind (run row9447Orientation.signs 32 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a04290429632)) = box9447_11_gram30_run32 := by decide +kernel

private def box9447_11_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram30_run32.bind (run row9447Orientation.signs 20 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063))).map Grid.toRows)
private def box9447_11_gram30_run64 : Option (Grid 12) := box9447_11_gram30_run64Rows.map Grid.ofRows
private theorem box9447_11_gram30_run64_eq : (box9447_11_gram30_run32.bind (run row9447Orientation.signs 20 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063)) = box9447_11_gram30_run64 := by decide +kernel

private theorem box9447_11_gram30_run : box9447_11_gram29_left.bind (run row9447Orientation.signs 84 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a0429042963261326032603140314321a9402130321063a893b7a687a3874376427692a59764b3649364746372632163a243a043a04290426132726140314321a94021303210) = box9447_11_gram30_run64 :=
  run_from_eq row9447Orientation.signs 32 52 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a0429042963261326032603140314321a9402130321063a893b7a687a3874376427692a59764b3649364746372632163a243a043a04290426132726140314321a94021303210 box9447_11_gram30_run0_eq (run_from_eq row9447Orientation.signs 32 20 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a04290429632 box9447_11_gram30_run32_eq (box9447_11_gram30_run64_eq))

def box9447_11_gram30 : Tree 12 := .close 84 0xa29592639643a24393424321a9402130321063a893b7a486907692a59674b3647463426321637063a04290426032a671603140314321a94021303210a187a486b3764376907692a5967497648164a673a2737463726342637163216370639643a043a0429042963261326032603140314321a9402130321063a893b7a687a3874376427692a59764b3649364746372632163a243a043a04290426132726140314321a94021303210
private theorem box9447_11_gram30_checked : box9447_11_gram30.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram30_run (by decide +kernel)

private def box9447_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram29_right.bind (run row9447Orientation.signs 8 0x63212130321021766174718374868176))).map Grid.toRows)
private def box9447_11_gram31_run0 : Option (Grid 12) := box9447_11_gram31_run0Rows.map Grid.ofRows
private theorem box9447_11_gram31_run0_eq : (box9447_11_gram29_right.bind (run row9447Orientation.signs 8 0x63212130321021766174718374868176)) = box9447_11_gram31_run0 := by decide +kernel

private theorem box9447_11_gram31_run : box9447_11_gram29_right.bind (run row9447Orientation.signs 8 0x63212130321021766174718374868176) = box9447_11_gram31_run0 :=
  box9447_11_gram31_run0_eq

def box9447_11_gram31 : Tree 12 := .close 8 0x63212130321021766174718374868176
private theorem box9447_11_gram31_checked : box9447_11_gram31.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram31_run (by decide +kernel)

def box9447_11_gram29 : Tree 12 := .split 142 0x90b863a84376427692a5b0647183746372632163a243a043a04261326032a671726140314321a9402130321090b863a843768164b06471838073b4632163a043a142a0429042613270326032a6717261403143212130321063a8b37643764276608481648073746372632163a243a043a14261327032a6717261403143212130321063a84276b0766084a1426032a67172614031432121303210427671837463216381647063a243a142b4326132726143212130321042766084a183718374632163a24372614031432121303210b27642768164746321636132432121303210b37643764276726321632130321063a8a68721767183a643934143212130321043764276817621767183726391422130321063877486817621767263 7 8 (127724024125882) box9447_11_gram30 box9447_11_gram31
private theorem box9447_11_gram29_checked : box9447_11_gram29.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram29_run box9447_11_gram29_left_eq box9447_11_gram29_right_eq box9447_11_gram30_checked box9447_11_gram31_checked

private def box9447_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram28_right.bind (run row9447Orientation.signs 32 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174718374638143403121304310321074b64376217671838143b432403121304310321074b64376b2767263b43240312130321074b6b476b376b276217674637263))).map Grid.toRows)
private def box9447_11_gram32_run0 : Option (Grid 12) := box9447_11_gram32_run0Rows.map Grid.ofRows
private theorem box9447_11_gram32_run0_eq : (box9447_11_gram28_right.bind (run row9447Orientation.signs 32 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174718374638143403121304310321074b64376217671838143b432403121304310321074b64376b2767263b43240312130321074b6b476b376b276217674637263)) = box9447_11_gram32_run0 := by decide +kernel

private def box9447_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram32_run0.bind (run row9447Orientation.signs 24 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174))).map Grid.toRows)
private def box9447_11_gram32_run32 : Option (Grid 12) := box9447_11_gram32_run32Rows.map Grid.ofRows
private theorem box9447_11_gram32_run32_eq : (box9447_11_gram32_run0.bind (run row9447Orientation.signs 24 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174)) = box9447_11_gram32_run32 := by decide +kernel

private theorem box9447_11_gram32_run : box9447_11_gram28_right.bind (run row9447Orientation.signs 56 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174718374638143403121304310321074b64376217671838143b432403121304310321074b64376b2767263b43240312130321074b6b476b376b276217674637263) = box9447_11_gram32_run32 :=
  run_from_eq row9447Orientation.signs 32 24 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174718374638143403121304310321074b64376217671838143b432403121304310321074b64376b2767263b43240312130321074b6b476b376b276217674637263 box9447_11_gram32_run0_eq (box9447_11_gram32_run32_eq)

def box9447_11_gram32 : Tree 12 := .close 56 0x632121602130321060846174807374637163216370636132603232616031403163212130431032104376217663846174718374638143403121304310321074b64376217671838143b432403121304310321074b64376b2767263b43240312130321074b6b476b376b276217674637263
private theorem box9447_11_gram32_checked : box9447_11_gram32.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram32_run (by decide +kernel)

def box9447_11_gram28 : Tree 12 := .split 2 0xa3877483 6 7 (42938137636571) box9447_11_gram29 box9447_11_gram32
private theorem box9447_11_gram28_checked : box9447_11_gram28.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram28_run box9447_11_gram28_left_eq box9447_11_gram28_right_eq box9447_11_gram29_checked box9447_11_gram32_checked

private def box9447_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram27_right.bind (run row9447Orientation.signs 32 0x63212160213060846174718380737463216381436032326170614031213043103210437681762176617471837463814360324031213043103210437681762176617474837183814340312130321043a8a387748621767183))).map Grid.toRows)
private def box9447_11_gram33_run0 : Option (Grid 12) := box9447_11_gram33_run0Rows.map Grid.ofRows
private theorem box9447_11_gram33_run0_eq : (box9447_11_gram27_right.bind (run row9447Orientation.signs 32 0x63212160213060846174718380737463216381436032326170614031213043103210437681762176617471837463814360324031213043103210437681762176617474837183814340312130321043a8a387748621767183)) = box9447_11_gram33_run0 := by decide +kernel

private def box9447_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram33_run0.bind (run row9447Orientation.signs 12 0x632121602130608461747183807374632163814360323261))).map Grid.toRows)
private def box9447_11_gram33_run32 : Option (Grid 12) := box9447_11_gram33_run32Rows.map Grid.ofRows
private theorem box9447_11_gram33_run32_eq : (box9447_11_gram33_run0.bind (run row9447Orientation.signs 12 0x632121602130608461747183807374632163814360323261)) = box9447_11_gram33_run32 := by decide +kernel

private theorem box9447_11_gram33_run : box9447_11_gram27_right.bind (run row9447Orientation.signs 44 0x63212160213060846174718380737463216381436032326170614031213043103210437681762176617471837463814360324031213043103210437681762176617474837183814340312130321043a8a387748621767183) = box9447_11_gram33_run32 :=
  run_from_eq row9447Orientation.signs 32 12 0x63212160213060846174718380737463216381436032326170614031213043103210437681762176617471837463814360324031213043103210437681762176617474837183814340312130321043a8a387748621767183 box9447_11_gram33_run0_eq (box9447_11_gram33_run32_eq)

def box9447_11_gram33 : Tree 12 := .close 44 0x63212160213060846174718380737463216381436032326170614031213043103210437681762176617471837463814360324031213043103210437681762176617474837183814340312130321043a8a387748621767183
private theorem box9447_11_gram33_checked : box9447_11_gram33.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram33_run (by decide +kernel)

def box9447_11_gram27 : Tree 12 := .split 7 0x7263321021303210213021767263 7 8 (138165150853548) box9447_11_gram28 box9447_11_gram33
private theorem box9447_11_gram27_checked : box9447_11_gram27.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram27_run box9447_11_gram27_left_eq box9447_11_gram27_right_eq box9447_11_gram28_checked box9447_11_gram33_checked

private def box9447_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram26_right.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_11_gram34_run0 : Option (Grid 12) := box9447_11_gram34_run0Rows.map Grid.ofRows
private theorem box9447_11_gram34_run0_eq : (box9447_11_gram26_right.bind (run row9447Orientation.signs 1 0x7486)) = box9447_11_gram34_run0 := by decide +kernel

private theorem box9447_11_gram34_run : box9447_11_gram26_right.bind (run row9447Orientation.signs 1 0x7486) = box9447_11_gram34_run0 :=
  box9447_11_gram34_run0_eq

private def box9447_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram34_run0 0 0 7 8 (138165150853548) false).map Grid.toRows)
private def box9447_11_gram34_left : Option (Grid 12) := box9447_11_gram34_leftRows.map Grid.ofRows
private theorem box9447_11_gram34_left_eq : splitChild? row9447Orientation.signs box9447_11_gram34_run0 0 0 7 8 (138165150853548) false = box9447_11_gram34_left := by decide +kernel

private def box9447_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram34_run0 0 0 7 8 (138165150853548) true).map Grid.toRows)
private def box9447_11_gram34_right : Option (Grid 12) := box9447_11_gram34_rightRows.map Grid.ofRows
private theorem box9447_11_gram34_right_eq : splitChild? row9447Orientation.signs box9447_11_gram34_run0 0 0 7 8 (138165150853548) true = box9447_11_gram34_right := by decide +kernel

private def box9447_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram34_left.bind (run row9447Orientation.signs 11 0x40314310437674834031431043767483403143767483))).map Grid.toRows)
private def box9447_11_gram35_run0 : Option (Grid 12) := box9447_11_gram35_run0Rows.map Grid.ofRows
private theorem box9447_11_gram35_run0_eq : (box9447_11_gram34_left.bind (run row9447Orientation.signs 11 0x40314310437674834031431043767483403143767483)) = box9447_11_gram35_run0 := by decide +kernel

private theorem box9447_11_gram35_run : box9447_11_gram34_left.bind (run row9447Orientation.signs 11 0x40314310437674834031431043767483403143767483) = box9447_11_gram35_run0 :=
  box9447_11_gram35_run0_eq

private def box9447_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram35_run0 0 0 6 7 (69061669002509) false).map Grid.toRows)
private def box9447_11_gram35_left : Option (Grid 12) := box9447_11_gram35_leftRows.map Grid.ofRows
private theorem box9447_11_gram35_left_eq : splitChild? row9447Orientation.signs box9447_11_gram35_run0 0 0 6 7 (69061669002509) false = box9447_11_gram35_left := by decide +kernel

private def box9447_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram35_run0 0 0 6 7 (69061669002509) true).map Grid.toRows)
private def box9447_11_gram35_right : Option (Grid 12) := box9447_11_gram35_rightRows.map Grid.ofRows
private theorem box9447_11_gram35_right_eq : splitChild? row9447Orientation.signs box9447_11_gram35_run0 0 0 6 7 (69061669002509) true = box9447_11_gram35_right := by decide +kernel

private def box9447_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram35_left.bind (run row9447Orientation.signs 32 0x42102176407661746074706474837183814370434372703260327261403121304310321074b643764276217661747183746372638143b43240312130431032107486b3764376b276427621767463726332402140))).map Grid.toRows)
private def box9447_11_gram36_run0 : Option (Grid 12) := box9447_11_gram36_run0Rows.map Grid.ofRows
private theorem box9447_11_gram36_run0_eq : (box9447_11_gram35_left.bind (run row9447Orientation.signs 32 0x42102176407661746074706474837183814370434372703260327261403121304310321074b643764276217661747183746372638143b43240312130431032107486b3764376b276427621767463726332402140)) = box9447_11_gram36_run0 := by decide +kernel

private def box9447_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram36_run0.bind (run row9447Orientation.signs 10 0x4210217640766174607470647483718381437043))).map Grid.toRows)
private def box9447_11_gram36_run32 : Option (Grid 12) := box9447_11_gram36_run32Rows.map Grid.ofRows
private theorem box9447_11_gram36_run32_eq : (box9447_11_gram36_run0.bind (run row9447Orientation.signs 10 0x4210217640766174607470647483718381437043)) = box9447_11_gram36_run32 := by decide +kernel

private theorem box9447_11_gram36_run : box9447_11_gram35_left.bind (run row9447Orientation.signs 42 0x42102176407661746074706474837183814370434372703260327261403121304310321074b643764276217661747183746372638143b43240312130431032107486b3764376b276427621767463726332402140) = box9447_11_gram36_run32 :=
  run_from_eq row9447Orientation.signs 32 10 0x42102176407661746074706474837183814370434372703260327261403121304310321074b643764276217661747183746372638143b43240312130431032107486b3764376b276427621767463726332402140 box9447_11_gram36_run0_eq (box9447_11_gram36_run32_eq)

def box9447_11_gram36 : Tree 12 := .close 42 0x42102176407661746074706474837183814370434372703260327261403121304310321074b643764276217661747183746372638143b43240312130431032107486b3764376b276427621767463726332402140
private theorem box9447_11_gram36_checked : box9447_11_gram36.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram36_run (by decide +kernel)

private def box9447_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram35_right.bind (run row9447Orientation.signs 30 0x764343727432726163212130431032102176617474837183726381434031213043103210748643768176217674837183726381434031324021404310))).map Grid.toRows)
private def box9447_11_gram37_run0 : Option (Grid 12) := box9447_11_gram37_run0Rows.map Grid.ofRows
private theorem box9447_11_gram37_run0_eq : (box9447_11_gram35_right.bind (run row9447Orientation.signs 30 0x764343727432726163212130431032102176617474837183726381434031213043103210748643768176217674837183726381434031324021404310)) = box9447_11_gram37_run0 := by decide +kernel

private theorem box9447_11_gram37_run : box9447_11_gram35_right.bind (run row9447Orientation.signs 30 0x764343727432726163212130431032102176617474837183726381434031213043103210748643768176217674837183726381434031324021404310) = box9447_11_gram37_run0 :=
  box9447_11_gram37_run0_eq

def box9447_11_gram37 : Tree 12 := .close 30 0x764343727432726163212130431032102176617474837183726381434031213043103210748643768176217674837183726381434031324021404310
private theorem box9447_11_gram37_checked : box9447_11_gram37.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram37_run (by decide +kernel)

def box9447_11_gram35 : Tree 12 := .split 11 0x40314310437674834031431043767483403143767483 6 7 (69061669002509) box9447_11_gram36 box9447_11_gram37
private theorem box9447_11_gram35_checked : box9447_11_gram35.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram35_run box9447_11_gram35_left_eq box9447_11_gram35_right_eq box9447_11_gram36_checked box9447_11_gram37_checked

private def box9447_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram34_right.bind (run row9447Orientation.signs 9 0x63a4a37463747483a46343a7a687a3877486))).map Grid.toRows)
private def box9447_11_gram38_run0 : Option (Grid 12) := box9447_11_gram38_run0Rows.map Grid.ofRows
private theorem box9447_11_gram38_run0_eq : (box9447_11_gram34_right.bind (run row9447Orientation.signs 9 0x63a4a37463747483a46343a7a687a3877486)) = box9447_11_gram38_run0 := by decide +kernel

private theorem box9447_11_gram38_run : box9447_11_gram34_right.bind (run row9447Orientation.signs 9 0x63a4a37463747483a46343a7a687a3877486) = box9447_11_gram38_run0 :=
  box9447_11_gram38_run0_eq

def box9447_11_gram38 : Tree 12 := .close 9 0x63a4a37463747483a46343a7a687a3877486
private theorem box9447_11_gram38_checked : box9447_11_gram38.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram38_run (by decide +kernel)

def box9447_11_gram34 : Tree 12 := .split 1 0x7486 7 8 (138165150853548) box9447_11_gram35 box9447_11_gram38
private theorem box9447_11_gram34_checked : box9447_11_gram34.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box9447_11_gram34_run box9447_11_gram34_left_eq box9447_11_gram34_right_eq box9447_11_gram35_checked box9447_11_gram38_checked

def box9447_11_gram26 : Tree 12 := .split 0 0x0 6 7 (55999903319540) box9447_11_gram27 box9447_11_gram34
private theorem box9447_11_gram26_checked : box9447_11_gram26.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram26_run box9447_11_gram26_left_eq box9447_11_gram26_right_eq box9447_11_gram27_checked box9447_11_gram34_checked

private def box9447_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram25_right.bind (run row9447Orientation.signs 32 0x8764746376434372743243107210321076a8748670862176618471837263a64381437043436170314031321076a87486817621766184748371837263a6438143436132402140431076a8a376817661847183a643403143a8a38781767683))).map Grid.toRows)
private def box9447_11_gram39_run0 : Option (Grid 12) := box9447_11_gram39_run0Rows.map Grid.ofRows
private theorem box9447_11_gram39_run0_eq : (box9447_11_gram25_right.bind (run row9447Orientation.signs 32 0x8764746376434372743243107210321076a8748670862176618471837263a64381437043436170314031321076a87486817621766184748371837263a6438143436132402140431076a8a376817661847183a643403143a8a38781767683)) = box9447_11_gram39_run0 := by decide +kernel

private def box9447_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram39_run0.bind (run row9447Orientation.signs 15 0x8764746376434372743243107210321076a8748670862176618471837263))).map Grid.toRows)
private def box9447_11_gram39_run32 : Option (Grid 12) := box9447_11_gram39_run32Rows.map Grid.ofRows
private theorem box9447_11_gram39_run32_eq : (box9447_11_gram39_run0.bind (run row9447Orientation.signs 15 0x8764746376434372743243107210321076a8748670862176618471837263)) = box9447_11_gram39_run32 := by decide +kernel

private theorem box9447_11_gram39_run : box9447_11_gram25_right.bind (run row9447Orientation.signs 47 0x8764746376434372743243107210321076a8748670862176618471837263a64381437043436170314031321076a87486817621766184748371837263a6438143436132402140431076a8a376817661847183a643403143a8a38781767683) = box9447_11_gram39_run32 :=
  run_from_eq row9447Orientation.signs 32 15 0x8764746376434372743243107210321076a8748670862176618471837263a64381437043436170314031321076a87486817621766184748371837263a6438143436132402140431076a8a376817661847183a643403143a8a38781767683 box9447_11_gram39_run0_eq (box9447_11_gram39_run32_eq)

def box9447_11_gram39 : Tree 12 := .close 47 0x8764746376434372743243107210321076a8748670862176618471837263a64381437043436170314031321076a87486817621766184748371837263a6438143436132402140431076a8a376817661847183a643403143a8a38781767683
private theorem box9447_11_gram39_checked : box9447_11_gram39.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram39_run (by decide +kernel)

def box9447_11_gram25 : Tree 12 := .split 0 0x0 7 8 (159047404308879) box9447_11_gram26 box9447_11_gram39
private theorem box9447_11_gram25_checked : box9447_11_gram25.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram25_run box9447_11_gram25_left_eq box9447_11_gram25_right_eq box9447_11_gram26_checked box9447_11_gram39_checked

private def box9447_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram24_right.bind (run row9447Orientation.signs 24 0x704370314031438074304310708660847183807381434031438043107086608480734031438074867086807387637063))).map Grid.toRows)
private def box9447_11_gram40_run0 : Option (Grid 12) := box9447_11_gram40_run0Rows.map Grid.ofRows
private theorem box9447_11_gram40_run0_eq : (box9447_11_gram24_right.bind (run row9447Orientation.signs 24 0x704370314031438074304310708660847183807381434031438043107086608480734031438074867086807387637063)) = box9447_11_gram40_run0 := by decide +kernel

private theorem box9447_11_gram40_run : box9447_11_gram24_right.bind (run row9447Orientation.signs 24 0x704370314031438074304310708660847183807381434031438043107086608480734031438074867086807387637063) = box9447_11_gram40_run0 :=
  box9447_11_gram40_run0_eq

def box9447_11_gram40 : Tree 12 := .close 24 0x704370314031438074304310708660847183807381434031438043107086608480734031438074867086807387637063
private theorem box9447_11_gram40_checked : box9447_11_gram40.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram40_run (by decide +kernel)

def box9447_11_gram24 : Tree 12 := .split 11 0x71838143324043104031431040314310768340314310 6 7 (82123434685479) box9447_11_gram25 box9447_11_gram40
theorem box9447_11_gram24_checked : box9447_11_gram24.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box9447_11_gram24_run box9447_11_gram24_left_eq box9447_11_gram24_right_eq box9447_11_gram25_checked box9447_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
