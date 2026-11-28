module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1193_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1194_run0 : Option (Grid 11) := box36647_15_gram1194_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1194_run0_eq : (box36647_15_gram1193_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1194_run0 := by decide +kernel

private theorem box36647_15_gram1194_run : box36647_15_gram1193_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1194_run0 :=
  box36647_15_gram1194_run0_eq

private def box36647_15_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1194_run0 0 0 4 5 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram1194_left : Option (Grid 11) := box36647_15_gram1194_leftRows.map Grid.ofRows
private theorem box36647_15_gram1194_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1194_run0 0 0 4 5 (139702372770378) false = box36647_15_gram1194_left := by decide +kernel

private def box36647_15_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1194_run0 0 0 4 5 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram1194_right : Option (Grid 11) := box36647_15_gram1194_rightRows.map Grid.ofRows
private theorem box36647_15_gram1194_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1194_run0 0 0 4 5 (139702372770378) true = box36647_15_gram1194_right := by decide +kernel

private def box36647_15_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1194_left.bind (run row36647Orientation.signs 8 0x81a99154615221a992a69564865491548154))).map Grid.toRows)
private def box36647_15_gram1195_run0 : Option (Grid 11) := box36647_15_gram1195_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1195_run0_eq : (box36647_15_gram1194_left.bind (run row36647Orientation.signs 8 0x81a99154615221a992a69564865491548154)) = box36647_15_gram1195_run0 := by decide +kernel

private def box36647_15_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1195_run0.bind (run row36647Orientation.signs 1 0x81a9))).map Grid.toRows)
private def box36647_15_gram1195_run8 : Option (Grid 11) := box36647_15_gram1195_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1195_run8_eq : (box36647_15_gram1195_run0.bind (run row36647Orientation.signs 1 0x81a9)) = box36647_15_gram1195_run8 := by decide +kernel

private theorem box36647_15_gram1195_run : box36647_15_gram1194_left.bind (run row36647Orientation.signs 9 0x81a99154615221a992a69564865491548154) = box36647_15_gram1195_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x81a99154615221a992a69564865491548154 box36647_15_gram1195_run0_eq (box36647_15_gram1195_run8_eq)

private def box36647_15_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1195_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1195_left : Option (Grid 11) := box36647_15_gram1195_leftRows.map Grid.ofRows
private theorem box36647_15_gram1195_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1195_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram1195_left := by decide +kernel

private def box36647_15_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1195_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1195_right : Option (Grid 11) := box36647_15_gram1195_rightRows.map Grid.ofRows
private theorem box36647_15_gram1195_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1195_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram1195_right := by decide +kernel

private def box36647_15_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1195_left.bind (run row36647Orientation.signs 8 0x425181a995a66184a9642154a052425181a942a621a6a4966184a9648654))).map Grid.toRows)
private def box36647_15_gram1196_run0 : Option (Grid 11) := box36647_15_gram1196_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1196_run0_eq : (box36647_15_gram1195_left.bind (run row36647Orientation.signs 8 0x425181a995a66184a9642154a052425181a942a621a6a4966184a9648654)) = box36647_15_gram1196_run0 := by decide +kernel

private def box36647_15_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1196_run0.bind (run row36647Orientation.signs 7 0x425181a995a66184a9642154a052))).map Grid.toRows)
private def box36647_15_gram1196_run8 : Option (Grid 11) := box36647_15_gram1196_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1196_run8_eq : (box36647_15_gram1196_run0.bind (run row36647Orientation.signs 7 0x425181a995a66184a9642154a052)) = box36647_15_gram1196_run8 := by decide +kernel

private theorem box36647_15_gram1196_run : box36647_15_gram1195_left.bind (run row36647Orientation.signs 15 0x425181a995a66184a9642154a052425181a942a621a6a4966184a9648654) = box36647_15_gram1196_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x425181a995a66184a9642154a052425181a942a621a6a4966184a9648654 box36647_15_gram1196_run0_eq (box36647_15_gram1196_run8_eq)

private def box36647_15_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1196_run8 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1196_left : Option (Grid 11) := box36647_15_gram1196_leftRows.map Grid.ofRows
private theorem box36647_15_gram1196_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1196_run8 0 0 5 6 (66030530111298) false = box36647_15_gram1196_left := by decide +kernel

private def box36647_15_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1196_run8 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1196_right : Option (Grid 11) := box36647_15_gram1196_rightRows.map Grid.ofRows
private theorem box36647_15_gram1196_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1196_run8 0 0 5 6 (66030530111298) true = box36647_15_gram1196_right := by decide +kernel

private def box36647_15_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1196_left.bind (run row36647Orientation.signs 8 0xa7917496769171547496769192a681a47694a96491547154a4657465a265956461546152))).map Grid.toRows)
private def box36647_15_gram1197_run0 : Option (Grid 11) := box36647_15_gram1197_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1197_run0_eq : (box36647_15_gram1196_left.bind (run row36647Orientation.signs 8 0xa7917496769171547496769192a681a47694a96491547154a4657465a265956461546152)) = box36647_15_gram1197_run0 := by decide +kernel

private def box36647_15_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1197_run0.bind (run row36647Orientation.signs 8 0xa7917496769171547496769192a681a47694a964))).map Grid.toRows)
private def box36647_15_gram1197_run8 : Option (Grid 11) := box36647_15_gram1197_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1197_run8_eq : (box36647_15_gram1197_run0.bind (run row36647Orientation.signs 8 0xa7917496769171547496769192a681a47694a964)) = box36647_15_gram1197_run8 := by decide +kernel

private def box36647_15_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1197_run8.bind (run row36647Orientation.signs 2 0xa7917496))).map Grid.toRows)
private def box36647_15_gram1197_run16 : Option (Grid 11) := box36647_15_gram1197_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1197_run16_eq : (box36647_15_gram1197_run8.bind (run row36647Orientation.signs 2 0xa7917496)) = box36647_15_gram1197_run16 := by decide +kernel

private theorem box36647_15_gram1197_run : box36647_15_gram1196_left.bind (run row36647Orientation.signs 18 0xa7917496769171547496769192a681a47694a96491547154a4657465a265956461546152) = box36647_15_gram1197_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa7917496769171547496769192a681a47694a96491547154a4657465a265956461546152 box36647_15_gram1197_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa7917496769171547496769192a681a47694a964 box36647_15_gram1197_run8_eq (box36647_15_gram1197_run16_eq))

private def box36647_15_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1197_run16 0 0 4 5 (133563052548788) false).map Grid.toRows)
private def box36647_15_gram1197_left : Option (Grid 11) := box36647_15_gram1197_leftRows.map Grid.ofRows
private theorem box36647_15_gram1197_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1197_run16 0 0 4 5 (133563052548788) false = box36647_15_gram1197_left := by decide +kernel

private def box36647_15_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1197_run16 0 0 4 5 (133563052548788) true).map Grid.toRows)
private def box36647_15_gram1197_right : Option (Grid 11) := box36647_15_gram1197_rightRows.map Grid.ofRows
private theorem box36647_15_gram1197_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1197_run16 0 0 4 5 (133563052548788) true = box36647_15_gram1197_right := by decide +kernel

private def box36647_15_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1197_left.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a491545042769142652165956491547154615474924251))).map Grid.toRows)
private def box36647_15_gram1198_run0 : Option (Grid 11) := box36647_15_gram1198_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run0_eq : (box36647_15_gram1197_left.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a491545042769142652165956491547154615474924251)) = box36647_15_gram1198_run0 := by decide +kernel

private def box36647_15_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1198_run0.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a4915450427691))).map Grid.toRows)
private def box36647_15_gram1198_run8 : Option (Grid 11) := box36647_15_gram1198_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run8_eq : (box36647_15_gram1198_run0.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a4915450427691)) = box36647_15_gram1198_run8 := by decide +kernel

private def box36647_15_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1198_run8.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a76571657042))).map Grid.toRows)
private def box36647_15_gram1198_run16 : Option (Grid 11) := box36647_15_gram1198_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run16_eq : (box36647_15_gram1198_run8.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a76571657042)) = box36647_15_gram1198_run16 := by decide +kernel

private def box36647_15_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1198_run16.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a76587657165986463727691))).map Grid.toRows)
private def box36647_15_gram1198_run24 : Option (Grid 11) := box36647_15_gram1198_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run24_eq : (box36647_15_gram1198_run16.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a76587657165986463727691)) = box36647_15_gram1198_run24 := by decide +kernel

private def box36647_15_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1198_run24.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210))).map Grid.toRows)
private def box36647_15_gram1198_run32 : Option (Grid 11) := box36647_15_gram1198_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run32_eq : (box36647_15_gram1198_run24.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210)) = box36647_15_gram1198_run32 := by decide +kernel

private def box36647_15_gram1198_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1198_run32.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a9))).map Grid.toRows)
private def box36647_15_gram1198_run40 : Option (Grid 11) := box36647_15_gram1198_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run40_eq : (box36647_15_gram1198_run32.bind (run row36647Orientation.signs 8 0x428782a674967685867587323210317663857165637285413120321086a982a9)) = box36647_15_gram1198_run40 := by decide +kernel

private def box36647_15_gram1198_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1198_run40.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176))).map Grid.toRows)
private def box36647_15_gram1198_run48 : Option (Grid 11) := box36647_15_gram1198_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1198_run48_eq : (box36647_15_gram1198_run40.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176)) = box36647_15_gram1198_run48 := by decide +kernel

private theorem box36647_15_gram1198_run : box36647_15_gram1197_left.bind (run row36647Orientation.signs 56 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a491545042769142652165956491547154615474924251) = box36647_15_gram1198_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a491545042769142652165956491547154615474924251 box36647_15_gram1198_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a4915450427691 box36647_15_gram1198_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a76571657042 box36647_15_gram1198_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a76587657165986463727691 box36647_15_gram1198_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210 box36647_15_gram1198_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x428782a674967685867587323210317663857165637285413120321086a982a9 box36647_15_gram1198_run40_eq (box36647_15_gram1198_run48_eq))))))

def box36647_15_gram1198 : Tree 11 := .close 56 0x428782a674967685867587323210317663857165637285413120321086a982a981a95376317663725342769131203210317672a5a7658765716598646372769185413270312092a672a5a765716570427691a9614051716592a491545042769142652165956491547154615474924251
private theorem box36647_15_gram1198_checked : box36647_15_gram1198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1197_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1198_run (by decide +kernel)

private def box36647_15_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1197_right.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a465746521659564865491547154615474924251))).map Grid.toRows)
private def box36647_15_gram1199_run0 : Option (Grid 11) := box36647_15_gram1199_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1199_run0_eq : (box36647_15_gram1197_right.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a465746521659564865491547154615474924251)) = box36647_15_gram1199_run0 := by decide +kernel

private def box36647_15_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1199_run0.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a4657465))).map Grid.toRows)
private def box36647_15_gram1199_run8 : Option (Grid 11) := box36647_15_gram1199_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1199_run8_eq : (box36647_15_gram1199_run0.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a4657465)) = box36647_15_gram1199_run8 := by decide +kernel

private def box36647_15_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1199_run8.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a9649154))).map Grid.toRows)
private def box36647_15_gram1199_run16 : Option (Grid 11) := box36647_15_gram1199_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1199_run16_eq : (box36647_15_gram1199_run8.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a9649154)) = box36647_15_gram1199_run16 := by decide +kernel

private def box36647_15_gram1199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1199_run16.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a6))).map Grid.toRows)
private def box36647_15_gram1199_run24 : Option (Grid 11) := box36647_15_gram1199_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1199_run24_eq : (box36647_15_gram1199_run16.bind (run row36647Orientation.signs 8 0x428774967685873232103176638571547492637276918541321092a6)) = box36647_15_gram1199_run24 := by decide +kernel

private def box36647_15_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1199_run24.bind (run row36647Orientation.signs 6 0x428774967685873232103176))).map Grid.toRows)
private def box36647_15_gram1199_run32 : Option (Grid 11) := box36647_15_gram1199_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1199_run32_eq : (box36647_15_gram1199_run24.bind (run row36647Orientation.signs 6 0x428774967685873232103176)) = box36647_15_gram1199_run32 := by decide +kernel

private theorem box36647_15_gram1199_run : box36647_15_gram1197_right.bind (run row36647Orientation.signs 38 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a465746521659564865491547154615474924251) = box36647_15_gram1199_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a465746521659564865491547154615474924251 box36647_15_gram1199_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a4657465 box36647_15_gram1199_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a9649154 box36647_15_gram1199_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x428774967685873232103176638571547492637276918541321092a6 box36647_15_gram1199_run24_eq (box36647_15_gram1199_run32_eq))))

def box36647_15_gram1199 : Tree 11 := .close 38 0x428774967685873232103176638571547492637276918541321092a682a653763176638586a481a4a96491547154534276918541312042a6a465746521659564865491547154615474924251
private theorem box36647_15_gram1199_checked : box36647_15_gram1199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1197_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1199_run (by decide +kernel)

def box36647_15_gram1197 : Tree 11 := .split 18 0xa7917496769171547496769192a681a47694a96491547154a4657465a265956461546152 4 5 (133563052548788) box36647_15_gram1198 box36647_15_gram1199
private theorem box36647_15_gram1197_checked : box36647_15_gram1197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1196_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1197_run box36647_15_gram1197_left_eq box36647_15_gram1197_right_eq box36647_15_gram1198_checked box36647_15_gram1199_checked

private def box36647_15_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1196_right.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694a96442a6a4657465a265716595646152))).map Grid.toRows)
private def box36647_15_gram1200_run0 : Option (Grid 11) := box36647_15_gram1200_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1200_run0_eq : (box36647_15_gram1196_right.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694a96442a6a4657465a265716595646152)) = box36647_15_gram1200_run0 := by decide +kernel

private def box36647_15_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_run0.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694))).map Grid.toRows)
private def box36647_15_gram1200_run8 : Option (Grid 11) := box36647_15_gram1200_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1200_run8_eq : (box36647_15_gram1200_run0.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694)) = box36647_15_gram1200_run8 := by decide +kernel

private def box36647_15_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_run8.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a7917691749676946184))).map Grid.toRows)
private def box36647_15_gram1200_run16 : Option (Grid 11) := box36647_15_gram1200_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1200_run16_eq : (box36647_15_gram1200_run8.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a7917691749676946184)) = box36647_15_gram1200_run16 := by decide +kernel

private def box36647_15_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_run16.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a765715474927691))).map Grid.toRows)
private def box36647_15_gram1200_run24 : Option (Grid 11) := box36647_15_gram1200_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1200_run24_eq : (box36647_15_gram1200_run16.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a765715474927691)) = box36647_15_gram1200_run24 := by decide +kernel

private def box36647_15_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_run24.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a67496))).map Grid.toRows)
private def box36647_15_gram1200_run32 : Option (Grid 11) := box36647_15_gram1200_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1200_run32_eq : (box36647_15_gram1200_run24.bind (run row36647Orientation.signs 8 0x74967042769171547496769171547496769191547154405195a67496)) = box36647_15_gram1200_run32 := by decide +kernel

private def box36647_15_gram1200_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_run32.bind (run row36647Orientation.signs 6 0x749670427691715474967691))).map Grid.toRows)
private def box36647_15_gram1200_run40 : Option (Grid 11) := box36647_15_gram1200_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1200_run40_eq : (box36647_15_gram1200_run32.bind (run row36647Orientation.signs 6 0x749670427691715474967691)) = box36647_15_gram1200_run40 := by decide +kernel

private theorem box36647_15_gram1200_run : box36647_15_gram1196_right.bind (run row36647Orientation.signs 46 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694a96442a6a4657465a265716595646152) = box36647_15_gram1200_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694a96442a6a4657465a265716595646152 box36647_15_gram1200_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694 box36647_15_gram1200_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a7917691749676946184 box36647_15_gram1200_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a765715474927691 box36647_15_gram1200_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x74967042769171547496769171547496769191547154405195a67496 box36647_15_gram1200_run32_eq (box36647_15_gram1200_run40_eq)))))

private def box36647_15_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1200_run40 0 0 4 5 (133563052548788) false).map Grid.toRows)
private def box36647_15_gram1200_left : Option (Grid 11) := box36647_15_gram1200_leftRows.map Grid.ofRows
private theorem box36647_15_gram1200_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1200_run40 0 0 4 5 (133563052548788) false = box36647_15_gram1200_left := by decide +kernel

private def box36647_15_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1200_run40 0 0 4 5 (133563052548788) true).map Grid.toRows)
private def box36647_15_gram1200_right : Option (Grid 11) := box36647_15_gram1200_rightRows.map Grid.ofRows
private theorem box36647_15_gram1200_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1200_run40 0 0 4 5 (133563052548788) true = box36647_15_gram1200_right := by decide +kernel

private def box36647_15_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_left.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a47521656184865482549154815471544372504242513270))).map Grid.toRows)
private def box36647_15_gram1201_run0 : Option (Grid 11) := box36647_15_gram1201_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run0_eq : (box36647_15_gram1200_left.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a47521656184865482549154815471544372504242513270)) = box36647_15_gram1201_run0 := by decide +kernel

private def box36647_15_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1201_run0.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a475216561848654))).map Grid.toRows)
private def box36647_15_gram1201_run8 : Option (Grid 11) := box36647_15_gram1201_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run8_eq : (box36647_15_gram1201_run0.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a475216561848654)) = box36647_15_gram1201_run8 := by decide +kernel

private def box36647_15_gram1201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1201_run8.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a44382769140518541))).map Grid.toRows)
private def box36647_15_gram1201_run16 : Option (Grid 11) := box36647_15_gram1201_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run16_eq : (box36647_15_gram1201_run8.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a44382769140518541)) = box36647_15_gram1201_run16 := by decide +kernel

private def box36647_15_gram1201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1201_run16.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732))).map Grid.toRows)
private def box36647_15_gram1201_run24 : Option (Grid 11) := box36647_15_gram1201_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run24_eq : (box36647_15_gram1201_run16.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732)) = box36647_15_gram1201_run24 := by decide +kernel

private def box36647_15_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1201_run24.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184))).map Grid.toRows)
private def box36647_15_gram1201_run32 : Option (Grid 11) := box36647_15_gram1201_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run32_eq : (box36647_15_gram1201_run24.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184)) = box36647_15_gram1201_run32 := by decide +kernel

private def box36647_15_gram1201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1201_run32.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a653763176))).map Grid.toRows)
private def box36647_15_gram1201_run40 : Option (Grid 11) := box36647_15_gram1201_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run40_eq : (box36647_15_gram1201_run32.bind (run row36647Orientation.signs 8 0x643263714351425121303120321063a8328782a653763176)) = box36647_15_gram1201_run40 := by decide +kernel

private def box36647_15_gram1201_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1201_run40.bind (run row36647Orientation.signs 4 0x6432637143514251))).map Grid.toRows)
private def box36647_15_gram1201_run48 : Option (Grid 11) := box36647_15_gram1201_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1201_run48_eq : (box36647_15_gram1201_run40.bind (run row36647Orientation.signs 4 0x6432637143514251)) = box36647_15_gram1201_run48 := by decide +kernel

private theorem box36647_15_gram1201_run : box36647_15_gram1200_left.bind (run row36647Orientation.signs 52 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a47521656184865482549154815471544372504242513270) = box36647_15_gram1201_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a47521656184865482549154815471544372504242513270 box36647_15_gram1201_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a475216561848654 box36647_15_gram1201_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a44382769140518541 box36647_15_gram1201_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732 box36647_15_gram1201_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184 box36647_15_gram1201_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x643263714351425121303120321063a8328782a653763176 box36647_15_gram1201_run40_eq (box36647_15_gram1201_run48_eq))))))

def box36647_15_gram1201 : Tree 11 := .close 52 0x643263714351425121303120321063a8328782a65376317672a58675a765216563a47694a3846184715474824382637243728742a3428732324082a6749686a443827691405185413240312082a642a6a47521656184865482549154815471544372504242513270
private theorem box36647_15_gram1201_checked : box36647_15_gram1201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1200_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1201_run (by decide +kernel)

private def box36647_15_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1200_right.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a475746561848654825491548154715443725042425140513270))).map Grid.toRows)
private def box36647_15_gram1202_run0 : Option (Grid 11) := box36647_15_gram1202_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1202_run0_eq : (box36647_15_gram1200_right.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a475746561848654825491548154715443725042425140513270)) = box36647_15_gram1202_run0 := by decide +kernel

private def box36647_15_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1202_run0.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a4757465618486548254))).map Grid.toRows)
private def box36647_15_gram1202_run8 : Option (Grid 11) := box36647_15_gram1202_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1202_run8_eq : (box36647_15_gram1202_run0.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a4757465618486548254)) = box36647_15_gram1202_run8 := by decide +kernel

private def box36647_15_gram1202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1202_run8.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051))).map Grid.toRows)
private def box36647_15_gram1202_run16 : Option (Grid 11) := box36647_15_gram1202_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1202_run16_eq : (box36647_15_gram1202_run8.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051)) = box36647_15_gram1202_run16 := by decide +kernel

private def box36647_15_gram1202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1202_run16.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4))).map Grid.toRows)
private def box36647_15_gram1202_run24 : Option (Grid 11) := box36647_15_gram1202_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1202_run24_eq : (box36647_15_gram1202_run16.bind (run row36647Orientation.signs 8 0x724343824372324040a882a6749686a4)) = box36647_15_gram1202_run24 := by decide +kernel

private theorem box36647_15_gram1202_run : box36647_15_gram1200_right.bind (run row36647Orientation.signs 32 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a475746561848654825491548154715443725042425140513270) = box36647_15_gram1202_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a475746561848654825491548154715443725042425140513270 box36647_15_gram1202_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a4757465618486548254 box36647_15_gram1202_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x724343824372324040a882a6749686a4807343828742a0428042704276914051 box36647_15_gram1202_run16_eq (box36647_15_gram1202_run24_eq)))

def box36647_15_gram1202 : Tree 11 := .close 32 0x724343824372324040a882a6749686a4807343828742a0428042704276914051324082a642a5a475746561848654825491548154715443725042425140513270
private theorem box36647_15_gram1202_checked : box36647_15_gram1202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1200_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1202_run (by decide +kernel)

def box36647_15_gram1200 : Tree 11 := .split 46 0x74967042769171547496769171547496769191547154405195a6749686a4769142a6a475a76571547492769172a5a7657154a791769174967694618491547154504292a6749686a481a47694a96442a6a4657465a265716595646152 4 5 (133563052548788) box36647_15_gram1201 box36647_15_gram1202
private theorem box36647_15_gram1200_checked : box36647_15_gram1200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1196_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1200_run box36647_15_gram1200_left_eq box36647_15_gram1200_right_eq box36647_15_gram1201_checked box36647_15_gram1202_checked

def box36647_15_gram1196 : Tree 11 := .split 15 0x425181a995a66184a9642154a052425181a942a621a6a4966184a9648654 5 6 (66030530111298) box36647_15_gram1197 box36647_15_gram1200
private theorem box36647_15_gram1196_checked : box36647_15_gram1196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1195_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1196_run box36647_15_gram1196_left_eq box36647_15_gram1196_right_eq box36647_15_gram1197_checked box36647_15_gram1200_checked

private def box36647_15_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1195_right.bind (run row36647Orientation.signs 8 0x82542154425142a621a66184a9649864))).map Grid.toRows)
private def box36647_15_gram1203_run0 : Option (Grid 11) := box36647_15_gram1203_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1203_run0_eq : (box36647_15_gram1195_right.bind (run row36647Orientation.signs 8 0x82542154425142a621a66184a9649864)) = box36647_15_gram1203_run0 := by decide +kernel

private theorem box36647_15_gram1203_run : box36647_15_gram1195_right.bind (run row36647Orientation.signs 8 0x82542154425142a621a66184a9649864) = box36647_15_gram1203_run0 :=
  box36647_15_gram1203_run0_eq

private def box36647_15_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1203_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1203_left : Option (Grid 11) := box36647_15_gram1203_leftRows.map Grid.ofRows
private theorem box36647_15_gram1203_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1203_run0 0 0 5 6 (66030530111298) false = box36647_15_gram1203_left := by decide +kernel

private def box36647_15_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1203_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1203_right : Option (Grid 11) := box36647_15_gram1203_rightRows.map Grid.ofRows
private theorem box36647_15_gram1203_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1203_run0 0 0 5 6 (66030530111298) true = box36647_15_gram1203_right := by decide +kernel

private def box36647_15_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1203_left.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a674957465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram1204_run0 : Option (Grid 11) := box36647_15_gram1204_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run0_eq : (box36647_15_gram1203_left.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a674957465a26542652165956461546152)) = box36647_15_gram1204_run0 := by decide +kernel

private def box36647_15_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run0.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a6))).map Grid.toRows)
private def box36647_15_gram1204_run8 : Option (Grid 11) := box36647_15_gram1204_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run8_eq : (box36647_15_gram1204_run0.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a6)) = box36647_15_gram1204_run8 := by decide +kernel

private def box36647_15_gram1204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run8.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691))).map Grid.toRows)
private def box36647_15_gram1204_run16 : Option (Grid 11) := box36647_15_gram1204_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run16_eq : (box36647_15_gram1204_run8.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691)) = box36647_15_gram1204_run16 := by decide +kernel

private def box36647_15_gram1204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run16.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a76571657083874280427042769140518541))).map Grid.toRows)
private def box36647_15_gram1204_run24 : Option (Grid 11) := box36647_15_gram1204_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run24_eq : (box36647_15_gram1204_run16.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a76571657083874280427042769140518541)) = box36647_15_gram1204_run24 := by decide +kernel

private def box36647_15_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run24.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a765))).map Grid.toRows)
private def box36647_15_gram1204_run32 : Option (Grid 11) := box36647_15_gram1204_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run32_eq : (box36647_15_gram1204_run24.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a765)) = box36647_15_gram1204_run32 := by decide +kernel

private def box36647_15_gram1204_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run32.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5))).map Grid.toRows)
private def box36647_15_gram1204_run40 : Option (Grid 11) := box36647_15_gram1204_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run40_eq : (box36647_15_gram1204_run32.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5)) = box36647_15_gram1204_run40 := by decide +kernel

private def box36647_15_gram1204_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run40.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691))).map Grid.toRows)
private def box36647_15_gram1204_run48 : Option (Grid 11) := box36647_15_gram1204_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run48_eq : (box36647_15_gram1204_run40.bind (run row36647Orientation.signs 8 0x4382437242512130321082a631768675638443826372437287327691)) = box36647_15_gram1204_run48 := by decide +kernel

private def box36647_15_gram1204_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1204_run48.bind (run row36647Orientation.signs 6 0x4382437242512130321082a6))).map Grid.toRows)
private def box36647_15_gram1204_run56 : Option (Grid 11) := box36647_15_gram1204_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1204_run56_eq : (box36647_15_gram1204_run48.bind (run row36647Orientation.signs 6 0x4382437242512130321082a6)) = box36647_15_gram1204_run56 := by decide +kernel

private theorem box36647_15_gram1204_run : box36647_15_gram1203_left.bind (run row36647Orientation.signs 62 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a674957465a26542652165956461546152) = box36647_15_gram1204_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a674957465a26542652165956461546152 box36647_15_gram1204_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a6 box36647_15_gram1204_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691 box36647_15_gram1204_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a76571657083874280427042769140518541 box36647_15_gram1204_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a765 box36647_15_gram1204_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5 box36647_15_gram1204_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x4382437242512130321082a631768675638443826372437287327691 box36647_15_gram1204_run48_eq (box36647_15_gram1204_run56_eq)))))))

def box36647_15_gram1204 : Tree 11 := .close 62 0x4382437242512130321082a631768675638443826372437287327691312032107465317231203210317672a5a7657165637276913270312072a5a7657165708387428042704276914051854182a981a992a6716574925042a7917691a96192a67654915471547492a96192a674957465a26542652165956461546152
private theorem box36647_15_gram1204_checked : box36647_15_gram1204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1203_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1204_run (by decide +kernel)

private def box36647_15_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1203_right.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6a4657465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram1205_run0 : Option (Grid 11) := box36647_15_gram1205_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1205_run0_eq : (box36647_15_gram1203_right.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6a4657465a26542652165956461546152)) = box36647_15_gram1205_run0 := by decide +kernel

private def box36647_15_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1205_run0.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6))).map Grid.toRows)
private def box36647_15_gram1205_run8 : Option (Grid 11) := box36647_15_gram1205_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1205_run8_eq : (box36647_15_gram1205_run0.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6)) = box36647_15_gram1205_run8 := by decide +kernel

private def box36647_15_gram1205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1205_run8.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a9614051))).map Grid.toRows)
private def box36647_15_gram1205_run16 : Option (Grid 11) := box36647_15_gram1205_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1205_run16_eq : (box36647_15_gram1205_run8.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a9614051)) = box36647_15_gram1205_run16 := by decide +kernel

private def box36647_15_gram1205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1205_run16.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791))).map Grid.toRows)
private def box36647_15_gram1205_run24 : Option (Grid 11) := box36647_15_gram1205_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1205_run24_eq : (box36647_15_gram1205_run16.bind (run row36647Orientation.signs 8 0x7165708387427042769171657492769172a5a76571547492a791)) = box36647_15_gram1205_run24 := by decide +kernel

private def box36647_15_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1205_run24.bind (run row36647Orientation.signs 5 0x71657083874270427691))).map Grid.toRows)
private def box36647_15_gram1205_run32 : Option (Grid 11) := box36647_15_gram1205_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1205_run32_eq : (box36647_15_gram1205_run24.bind (run row36647Orientation.signs 5 0x71657083874270427691)) = box36647_15_gram1205_run32 := by decide +kernel

private theorem box36647_15_gram1205_run : box36647_15_gram1203_right.bind (run row36647Orientation.signs 37 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6a4657465a26542652165956461546152) = box36647_15_gram1205_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6a4657465a26542652165956461546152 box36647_15_gram1205_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6 box36647_15_gram1205_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a9614051 box36647_15_gram1205_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7165708387427042769171657492769172a5a76571547492a791 box36647_15_gram1205_run24_eq (box36647_15_gram1205_run32_eq))))

private def box36647_15_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1205_run32 0 0 4 5 (133563052548788) false).map Grid.toRows)
private def box36647_15_gram1205_left : Option (Grid 11) := box36647_15_gram1205_leftRows.map Grid.ofRows
private theorem box36647_15_gram1205_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1205_run32 0 0 4 5 (133563052548788) false = box36647_15_gram1205_left := by decide +kernel

private def box36647_15_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1205_run32 0 0 4 5 (133563052548788) true).map Grid.toRows)
private def box36647_15_gram1205_right : Option (Grid 11) := box36647_15_gram1205_rightRows.map Grid.ofRows
private theorem box36647_15_gram1205_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1205_run32 0 0 4 5 (133563052548788) true = box36647_15_gram1205_right := by decide +kernel

private def box36647_15_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1205_left.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a6426571652165956486548254915461547492437250427691425140513270))).map Grid.toRows)
private def box36647_15_gram1206_run0 : Option (Grid 11) := box36647_15_gram1206_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1206_run0_eq : (box36647_15_gram1205_left.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a6426571652165956486548254915461547492437250427691425140513270)) = box36647_15_gram1206_run0 := by decide +kernel

private def box36647_15_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1206_run0.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a64265716521659564865482549154))).map Grid.toRows)
private def box36647_15_gram1206_run8 : Option (Grid 11) := box36647_15_gram1206_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1206_run8_eq : (box36647_15_gram1206_run0.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a64265716521659564865482549154)) = box36647_15_gram1206_run8 := by decide +kernel

private def box36647_15_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1206_run8.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a9))).map Grid.toRows)
private def box36647_15_gram1206_run16 : Option (Grid 11) := box36647_15_gram1206_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1206_run16_eq : (box36647_15_gram1206_run8.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a9)) = box36647_15_gram1206_run16 := by decide +kernel

private def box36647_15_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1206_run16.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372))).map Grid.toRows)
private def box36647_15_gram1206_run24 : Option (Grid 11) := box36647_15_gram1206_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1206_run24_eq : (box36647_15_gram1206_run16.bind (run row36647Orientation.signs 8 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372)) = box36647_15_gram1206_run24 := by decide +kernel

private def box36647_15_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1206_run24.bind (run row36647Orientation.signs 8 0x31203210328782a631768675716563844382437287428732769185418240))).map Grid.toRows)
private def box36647_15_gram1206_run32 : Option (Grid 11) := box36647_15_gram1206_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1206_run32_eq : (box36647_15_gram1206_run24.bind (run row36647Orientation.signs 8 0x31203210328782a631768675716563844382437287428732769185418240)) = box36647_15_gram1206_run32 := by decide +kernel

private def box36647_15_gram1206_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1206_run32.bind (run row36647Orientation.signs 7 0x31203210328782a6317686757165))).map Grid.toRows)
private def box36647_15_gram1206_run40 : Option (Grid 11) := box36647_15_gram1206_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1206_run40_eq : (box36647_15_gram1206_run32.bind (run row36647Orientation.signs 7 0x31203210328782a6317686757165)) = box36647_15_gram1206_run40 := by decide +kernel

private theorem box36647_15_gram1206_run : box36647_15_gram1205_left.bind (run row36647Orientation.signs 47 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a6426571652165956486548254915461547492437250427691425140513270) = box36647_15_gram1206_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a6426571652165956486548254915461547492437250427691425140513270 box36647_15_gram1206_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a64265716521659564865482549154 box36647_15_gram1206_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a9 box36647_15_gram1206_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372 box36647_15_gram1206_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x31203210328782a631768675716563844382437287428732769185418240 box36647_15_gram1206_run32_eq (box36647_15_gram1206_run40_eq)))))

def box36647_15_gram1206 : Tree 11 := .close 47 0x31203210328782a63176867571656384438243728742873276918541824032407465716591548073438263724372874270427691405150213240312081a982a6426571652165956486548254915461547492437250427691425140513270
private theorem box36647_15_gram1206_checked : box36647_15_gram1206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1205_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1206_run (by decide +kernel)

private def box36647_15_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1205_right.bind (run row36647Orientation.signs 8 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a642657165216586548254915461544372504276917451425140513270))).map Grid.toRows)
private def box36647_15_gram1207_run0 : Option (Grid 11) := box36647_15_gram1207_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1207_run0_eq : (box36647_15_gram1205_right.bind (run row36647Orientation.signs 8 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a642657165216586548254915461544372504276917451425140513270)) = box36647_15_gram1207_run0 := by decide +kernel

private def box36647_15_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1207_run0.bind (run row36647Orientation.signs 8 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a6426571652165865482549154))).map Grid.toRows)
private def box36647_15_gram1207_run8 : Option (Grid 11) := box36647_15_gram1207_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1207_run8_eq : (box36647_15_gram1207_run0.bind (run row36647Orientation.signs 8 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a6426571652165865482549154)) = box36647_15_gram1207_run8 := by decide +kernel

private def box36647_15_gram1207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1207_run8.bind (run row36647Orientation.signs 8 0x31203276317672a5a78576946384748243826372437287323240749643827691405185413240))).map Grid.toRows)
private def box36647_15_gram1207_run16 : Option (Grid 11) := box36647_15_gram1207_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1207_run16_eq : (box36647_15_gram1207_run8.bind (run row36647Orientation.signs 8 0x31203276317672a5a78576946384748243826372437287323240749643827691405185413240)) = box36647_15_gram1207_run16 := by decide +kernel

private def box36647_15_gram1207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1207_run16.bind (run row36647Orientation.signs 8 0x31203276317672a5a785769463847482438263724372))).map Grid.toRows)
private def box36647_15_gram1207_run24 : Option (Grid 11) := box36647_15_gram1207_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1207_run24_eq : (box36647_15_gram1207_run16.bind (run row36647Orientation.signs 8 0x31203276317672a5a785769463847482438263724372)) = box36647_15_gram1207_run24 := by decide +kernel

private def box36647_15_gram1207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1207_run24.bind (run row36647Orientation.signs 3 0x312032763176))).map Grid.toRows)
private def box36647_15_gram1207_run32 : Option (Grid 11) := box36647_15_gram1207_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1207_run32_eq : (box36647_15_gram1207_run24.bind (run row36647Orientation.signs 3 0x312032763176)) = box36647_15_gram1207_run32 := by decide +kernel

private theorem box36647_15_gram1207_run : box36647_15_gram1205_right.bind (run row36647Orientation.signs 35 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a642657165216586548254915461544372504276917451425140513270) = box36647_15_gram1207_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a642657165216586548254915461544372504276917451425140513270 box36647_15_gram1207_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a6426571652165865482549154 box36647_15_gram1207_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x31203276317672a5a78576946384748243826372437287323240749643827691405185413240 box36647_15_gram1207_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x31203276317672a5a785769463847482438263724372 box36647_15_gram1207_run24_eq (box36647_15_gram1207_run32_eq))))

def box36647_15_gram1207 : Tree 11 := .close 35 0x31203276317672a5a7857694638474824382637243728732324074964382769140518541324081a982a642657165216586548254915461544372504276917451425140513270
private theorem box36647_15_gram1207_checked : box36647_15_gram1207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1205_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1207_run (by decide +kernel)

def box36647_15_gram1205 : Tree 11 := .split 37 0x7165708387427042769171657492769172a5a76571547492a791769192a67496716580427691a961405192a476949154715450424051502182a6a4657465a26542652165956461546152 4 5 (133563052548788) box36647_15_gram1206 box36647_15_gram1207
private theorem box36647_15_gram1205_checked : box36647_15_gram1205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1203_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1205_run box36647_15_gram1205_left_eq box36647_15_gram1205_right_eq box36647_15_gram1206_checked box36647_15_gram1207_checked

def box36647_15_gram1203 : Tree 11 := .split 8 0x82542154425142a621a66184a9649864 5 6 (66030530111298) box36647_15_gram1204 box36647_15_gram1205
private theorem box36647_15_gram1203_checked : box36647_15_gram1203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1195_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1203_run box36647_15_gram1203_left_eq box36647_15_gram1203_right_eq box36647_15_gram1204_checked box36647_15_gram1205_checked

def box36647_15_gram1195 : Tree 11 := .split 9 0x81a99154615221a992a69564865491548154 4 6 (-188816934543098) box36647_15_gram1196 box36647_15_gram1203
private theorem box36647_15_gram1195_checked : box36647_15_gram1195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1194_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1195_run box36647_15_gram1195_left_eq box36647_15_gram1195_right_eq box36647_15_gram1196_checked box36647_15_gram1203_checked

private def box36647_15_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1194_right.bind (run row36647Orientation.signs 8 0x615221a661847154615281a921a992a6746591a4a964865491548154a451))).map Grid.toRows)
private def box36647_15_gram1208_run0 : Option (Grid 11) := box36647_15_gram1208_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1208_run0_eq : (box36647_15_gram1194_right.bind (run row36647Orientation.signs 8 0x615221a661847154615281a921a992a6746591a4a964865491548154a451)) = box36647_15_gram1208_run0 := by decide +kernel

private def box36647_15_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1208_run0.bind (run row36647Orientation.signs 7 0x615221a661847154615281a921a9))).map Grid.toRows)
private def box36647_15_gram1208_run8 : Option (Grid 11) := box36647_15_gram1208_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1208_run8_eq : (box36647_15_gram1208_run0.bind (run row36647Orientation.signs 7 0x615221a661847154615281a921a9)) = box36647_15_gram1208_run8 := by decide +kernel

private theorem box36647_15_gram1208_run : box36647_15_gram1194_right.bind (run row36647Orientation.signs 15 0x615221a661847154615281a921a992a6746591a4a964865491548154a451) = box36647_15_gram1208_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x615221a661847154615281a921a992a6746591a4a964865491548154a451 box36647_15_gram1208_run0_eq (box36647_15_gram1208_run8_eq)

private def box36647_15_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1208_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1208_left : Option (Grid 11) := box36647_15_gram1208_leftRows.map Grid.ofRows
private theorem box36647_15_gram1208_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1208_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram1208_left := by decide +kernel

private def box36647_15_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1208_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1208_right : Option (Grid 11) := box36647_15_gram1208_rightRows.map Grid.ofRows
private theorem box36647_15_gram1208_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1208_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram1208_right := by decide +kernel

private def box36647_15_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1208_left.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964915481a9a496a4657465986495648654))).map Grid.toRows)
private def box36647_15_gram1209_run0 : Option (Grid 11) := box36647_15_gram1209_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run0_eq : (box36647_15_gram1208_left.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964915481a9a496a4657465986495648654)) = box36647_15_gram1209_run0 := by decide +kernel

private def box36647_15_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run0.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964))).map Grid.toRows)
private def box36647_15_gram1209_run8 : Option (Grid 11) := box36647_15_gram1209_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run8_eq : (box36647_15_gram1209_run0.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964)) = box36647_15_gram1209_run8 := by decide +kernel

private def box36647_15_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run8.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a254915471545042769142517496))).map Grid.toRows)
private def box36647_15_gram1209_run16 : Option (Grid 11) := box36647_15_gram1209_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run16_eq : (box36647_15_gram1209_run8.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a254915471545042769142517496)) = box36647_15_gram1209_run16 := by decide +kernel

private def box36647_15_gram1209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run16.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a6))).map Grid.toRows)
private def box36647_15_gram1209_run24 : Option (Grid 11) := box36647_15_gram1209_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run24_eq : (box36647_15_gram1209_run16.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a6)) = box36647_15_gram1209_run24 := by decide +kernel

private def box36647_15_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run24.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5))).map Grid.toRows)
private def box36647_15_gram1209_run32 : Option (Grid 11) := box36647_15_gram1209_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run32_eq : (box36647_15_gram1209_run24.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5)) = box36647_15_gram1209_run32 := by decide +kernel

private def box36647_15_gram1209_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run32.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a4))).map Grid.toRows)
private def box36647_15_gram1209_run40 : Option (Grid 11) := box36647_15_gram1209_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run40_eq : (box36647_15_gram1209_run32.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a4)) = box36647_15_gram1209_run40 := by decide +kernel

private def box36647_15_gram1209_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run40.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a7657482))).map Grid.toRows)
private def box36647_15_gram1209_run48 : Option (Grid 11) := box36647_15_gram1209_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run48_eq : (box36647_15_gram1209_run40.bind (run row36647Orientation.signs 8 0x987598a495a4a964873232408597958742a5a475a7657482)) = box36647_15_gram1209_run48 := by decide +kernel

private def box36647_15_gram1209_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1209_run48.bind (run row36647Orientation.signs 4 0x987598a495a4a964))).map Grid.toRows)
private def box36647_15_gram1209_run56 : Option (Grid 11) := box36647_15_gram1209_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1209_run56_eq : (box36647_15_gram1209_run48.bind (run row36647Orientation.signs 4 0x987598a495a4a964)) = box36647_15_gram1209_run56 := by decide +kernel

private theorem box36647_15_gram1209_run : box36647_15_gram1208_left.bind (run row36647Orientation.signs 60 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964915481a9a496a4657465986495648654) = box36647_15_gram1209_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964915481a9a496a4657465986495648654 box36647_15_gram1209_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964 box36647_15_gram1209_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a254915471545042769142517496 box36647_15_gram1209_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a6 box36647_15_gram1209_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5 box36647_15_gram1209_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a4 box36647_15_gram1209_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x987598a495a4a964873232408597958742a5a475a7657482 box36647_15_gram1209_run48_eq (box36647_15_gram1209_run56_eq)))))))

def box36647_15_gram1209 : Tree 11 := .close 60 0x987598a495a4a964873232408597958742a5a475a76574824382873276918541324082a698a486a495a481a4a96471544382324082a642a5a475a76574924372a7917691405192a67496a25491547154504276914251749642a57195216586a495a476946184a964915481a9a496a4657465986495648654
private theorem box36647_15_gram1209_checked : box36647_15_gram1209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1208_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1209_run (by decide +kernel)

private def box36647_15_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1208_right.bind (run row36647Orientation.signs 8 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a995a642a6216576946184a96498649564))).map Grid.toRows)
private def box36647_15_gram1210_run0 : Option (Grid 11) := box36647_15_gram1210_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1210_run0_eq : (box36647_15_gram1208_right.bind (run row36647Orientation.signs 8 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a995a642a6216576946184a96498649564)) = box36647_15_gram1210_run0 := by decide +kernel

private def box36647_15_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1210_run0.bind (run row36647Orientation.signs 8 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a9))).map Grid.toRows)
private def box36647_15_gram1210_run8 : Option (Grid 11) := box36647_15_gram1210_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1210_run8_eq : (box36647_15_gram1210_run0.bind (run row36647Orientation.signs 8 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a9)) = box36647_15_gram1210_run8 := by decide +kernel

private def box36647_15_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1210_run8.bind (run row36647Orientation.signs 8 0x715442a67496a475a765a7917691a96191547154405195a6))).map Grid.toRows)
private def box36647_15_gram1210_run16 : Option (Grid 11) := box36647_15_gram1210_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1210_run16_eq : (box36647_15_gram1210_run8.bind (run row36647Orientation.signs 8 0x715442a67496a475a765a7917691a96191547154405195a6)) = box36647_15_gram1210_run16 := by decide +kernel

private def box36647_15_gram1210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1210_run16.bind (run row36647Orientation.signs 4 0x715442a67496a475))).map Grid.toRows)
private def box36647_15_gram1210_run24 : Option (Grid 11) := box36647_15_gram1210_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1210_run24_eq : (box36647_15_gram1210_run16.bind (run row36647Orientation.signs 4 0x715442a67496a475)) = box36647_15_gram1210_run24 := by decide +kernel

private theorem box36647_15_gram1210_run : box36647_15_gram1208_right.bind (run row36647Orientation.signs 28 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a995a642a6216576946184a96498649564) = box36647_15_gram1210_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a995a642a6216576946184a96498649564 box36647_15_gram1210_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a9 box36647_15_gram1210_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x715442a67496a475a765a7917691a96191547154405195a6 box36647_15_gram1210_run16_eq (box36647_15_gram1210_run24_eq)))

private def box36647_15_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1210_run24 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1210_left : Option (Grid 11) := box36647_15_gram1210_leftRows.map Grid.ofRows
private theorem box36647_15_gram1210_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1210_run24 0 0 5 6 (66030530111298) false = box36647_15_gram1210_left := by decide +kernel

private def box36647_15_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1210_run24 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1210_right : Option (Grid 11) := box36647_15_gram1210_rightRows.map Grid.ofRows
private theorem box36647_15_gram1210_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1210_run24 0 0 5 6 (66030530111298) true = box36647_15_gram1210_right := by decide +kernel

private def box36647_15_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1210_left.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a26542657165216595646154615270427691))).map Grid.toRows)
private def box36647_15_gram1211_run0 : Option (Grid 11) := box36647_15_gram1211_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run0_eq : (box36647_15_gram1210_left.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a26542657165216595646154615270427691)) = box36647_15_gram1211_run0 := by decide +kernel

private def box36647_15_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run0.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a265))).map Grid.toRows)
private def box36647_15_gram1211_run8 : Option (Grid 11) := box36647_15_gram1211_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run8_eq : (box36647_15_gram1211_run0.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a265)) = box36647_15_gram1211_run8 := by decide +kernel

private def box36647_15_gram1211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run8.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a4))).map Grid.toRows)
private def box36647_15_gram1211_run16 : Option (Grid 11) := box36647_15_gram1211_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run16_eq : (box36647_15_gram1211_run8.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a4)) = box36647_15_gram1211_run16 := by decide +kernel

private def box36647_15_gram1211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run16.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a6))).map Grid.toRows)
private def box36647_15_gram1211_run24 : Option (Grid 11) := box36647_15_gram1211_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run24_eq : (box36647_15_gram1211_run16.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a6)) = box36647_15_gram1211_run24 := by decide +kernel

private def box36647_15_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run24.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a6317663858765716582736372769131203210537631766385876571657492))).map Grid.toRows)
private def box36647_15_gram1211_run32 : Option (Grid 11) := box36647_15_gram1211_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run32_eq : (box36647_15_gram1211_run24.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a6317663858765716582736372769131203210537631766385876571657492)) = box36647_15_gram1211_run32 := by decide +kernel

private def box36647_15_gram1211_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run32.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a63176638587657165827363727691))).map Grid.toRows)
private def box36647_15_gram1211_run40 : Option (Grid 11) := box36647_15_gram1211_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run40_eq : (box36647_15_gram1211_run32.bind (run row36647Orientation.signs 8 0x928398739243824393824382937243728732321082a63176638587657165827363727691)) = box36647_15_gram1211_run40 := by decide +kernel

private def box36647_15_gram1211_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run40.bind (run row36647Orientation.signs 8 0x9283987392438243938243829372437287323210))).map Grid.toRows)
private def box36647_15_gram1211_run48 : Option (Grid 11) := box36647_15_gram1211_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run48_eq : (box36647_15_gram1211_run40.bind (run row36647Orientation.signs 8 0x9283987392438243938243829372437287323210)) = box36647_15_gram1211_run48 := by decide +kernel

private def box36647_15_gram1211_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1211_run48.bind (run row36647Orientation.signs 2 0x92839873))).map Grid.toRows)
private def box36647_15_gram1211_run56 : Option (Grid 11) := box36647_15_gram1211_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1211_run56_eq : (box36647_15_gram1211_run48.bind (run row36647Orientation.signs 2 0x92839873)) = box36647_15_gram1211_run56 := by decide +kernel

private theorem box36647_15_gram1211_run : box36647_15_gram1210_left.bind (run row36647Orientation.signs 58 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a26542657165216595646154615270427691) = box36647_15_gram1211_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a26542657165216595646154615270427691 box36647_15_gram1211_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a265 box36647_15_gram1211_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a4 box36647_15_gram1211_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a6 box36647_15_gram1211_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x928398739243824393824382937243728732321082a6317663858765716582736372769131203210537631766385876571657492 box36647_15_gram1211_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x928398739243824393824382937243728732321082a63176638587657165827363727691 box36647_15_gram1211_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x9283987392438243938243829372437287323210 box36647_15_gram1211_run48_eq (box36647_15_gram1211_run56_eq)))))))

def box36647_15_gram1211 : Tree 11 := .close 58 0x928398739243824393824382937243728732321082a631766385876571658273637276913120321053763176638587657165749263725342769185413240431081a992a672a5a76571657691a9614051716592a49154504276914251502132703120a26542657165216595646154615270427691
private theorem box36647_15_gram1211_checked : box36647_15_gram1211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1210_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1211_run (by decide +kernel)

private def box36647_15_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1210_right.bind (run row36647Orientation.signs 8 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a672a5a4657465a2652165956486546152))).map Grid.toRows)
private def box36647_15_gram1212_run0 : Option (Grid 11) := box36647_15_gram1212_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1212_run0_eq : (box36647_15_gram1210_right.bind (run row36647Orientation.signs 8 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a672a5a4657465a2652165956486546152)) = box36647_15_gram1212_run0 := by decide +kernel

private def box36647_15_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1212_run0.bind (run row36647Orientation.signs 8 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a6))).map Grid.toRows)
private def box36647_15_gram1212_run8 : Option (Grid 11) := box36647_15_gram1212_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1212_run8_eq : (box36647_15_gram1212_run0.bind (run row36647Orientation.signs 8 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a6)) = box36647_15_gram1212_run8 := by decide +kernel

private def box36647_15_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1212_run8.bind (run row36647Orientation.signs 8 0x7496768586757694748287328541324081a9749643827691a96140513240))).map Grid.toRows)
private def box36647_15_gram1212_run16 : Option (Grid 11) := box36647_15_gram1212_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1212_run16_eq : (box36647_15_gram1212_run8.bind (run row36647Orientation.signs 8 0x7496768586757694748287328541324081a9749643827691a96140513240)) = box36647_15_gram1212_run16 := by decide +kernel

private def box36647_15_gram1212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1212_run16.bind (run row36647Orientation.signs 7 0x7496768586757694748287328541))).map Grid.toRows)
private def box36647_15_gram1212_run24 : Option (Grid 11) := box36647_15_gram1212_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1212_run24_eq : (box36647_15_gram1212_run16.bind (run row36647Orientation.signs 7 0x7496768586757694748287328541)) = box36647_15_gram1212_run24 := by decide +kernel

private theorem box36647_15_gram1212_run : box36647_15_gram1210_right.bind (run row36647Orientation.signs 31 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a672a5a4657465a2652165956486546152) = box36647_15_gram1212_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a672a5a4657465a2652165956486546152 box36647_15_gram1212_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a6 box36647_15_gram1212_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x7496768586757694748287328541324081a9749643827691a96140513240 box36647_15_gram1212_run16_eq (box36647_15_gram1212_run24_eq)))

def box36647_15_gram1212 : Tree 11 := .close 31 0x7496768586757694748287328541324081a9749643827691a9614051324082549154715443725042425182a642a672a5a4657465a2652165956486546152
private theorem box36647_15_gram1212_checked : box36647_15_gram1212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1210_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1212_run (by decide +kernel)

def box36647_15_gram1210 : Tree 11 := .split 28 0x715442a67496a475a765a7917691a96191547154405195a6749650427691a96161849154425181a995a642a6216576946184a96498649564 5 6 (66030530111298) box36647_15_gram1211 box36647_15_gram1212
private theorem box36647_15_gram1210_checked : box36647_15_gram1210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1208_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1210_run box36647_15_gram1210_left_eq box36647_15_gram1210_right_eq box36647_15_gram1211_checked box36647_15_gram1212_checked

def box36647_15_gram1208 : Tree 11 := .split 15 0x615221a661847154615281a921a992a6746591a4a964865491548154a451 4 6 (-188816934543098) box36647_15_gram1209 box36647_15_gram1210
private theorem box36647_15_gram1208_checked : box36647_15_gram1208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1194_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1208_run box36647_15_gram1208_left_eq box36647_15_gram1208_right_eq box36647_15_gram1209_checked box36647_15_gram1210_checked

def box36647_15_gram1194 : Tree 11 := .split 1 0xa265 4 5 (139702372770378) box36647_15_gram1195 box36647_15_gram1208
theorem box36647_15_gram1194_checked : box36647_15_gram1194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1193_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1194_run box36647_15_gram1194_left_eq box36647_15_gram1194_right_eq box36647_15_gram1195_checked box36647_15_gram1208_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
