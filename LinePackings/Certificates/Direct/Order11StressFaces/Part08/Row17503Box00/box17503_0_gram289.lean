module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram288_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28591a482a5a28584a582a5a985a285))).map Grid.toRows)
private def box17503_0_gram289_run0 : Option (Grid 11) := box17503_0_gram289_run0Rows.map Grid.ofRows
private theorem box17503_0_gram289_run0_eq : (box17503_0_gram288_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28591a482a5a28584a582a5a985a285)) = box17503_0_gram289_run0 := by decide +kernel

private def box17503_0_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram289_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5))).map Grid.toRows)
private def box17503_0_gram289_run8 : Option (Grid 11) := box17503_0_gram289_run8Rows.map Grid.ofRows
private theorem box17503_0_gram289_run8_eq : (box17503_0_gram289_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5)) = box17503_0_gram289_run8 := by decide +kernel

private theorem box17503_0_gram289_run : box17503_0_gram288_left.bind (run row17503Orientation.signs 11 0x82a5a28582a5a28591a482a5a28584a582a5a985a285) = box17503_0_gram289_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a5a28582a5a28591a482a5a28584a582a5a985a285 box17503_0_gram289_run0_eq (box17503_0_gram289_run8_eq)

private def box17503_0_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram289_run8 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram289_left : Option (Grid 11) := box17503_0_gram289_leftRows.map Grid.ofRows
private theorem box17503_0_gram289_left_eq : splitChild? row17503Orientation.signs box17503_0_gram289_run8 0 0 1 8 (43811726480438) false = box17503_0_gram289_left := by decide +kernel

private def box17503_0_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram289_run8 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram289_right : Option (Grid 11) := box17503_0_gram289_rightRows.map Grid.ofRows
private theorem box17503_0_gram289_right_eq : splitChild? row17503Orientation.signs box17503_0_gram289_run8 0 0 1 8 (43811726480438) true = box17503_0_gram289_right := by decide +kernel

private def box17503_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram289_left.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a9804310908140818431431040818431431040818431431090414031612043104381408187312180))).map Grid.toRows)
private def box17503_0_gram290_run0 : Option (Grid 11) := box17503_0_gram290_run0Rows.map Grid.ofRows
private theorem box17503_0_gram290_run0_eq : (box17503_0_gram289_left.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a9804310908140818431431040818431431040818431431090414031612043104381408187312180)) = box17503_0_gram290_run0 := by decide +kernel

private def box17503_0_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram290_run0.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a98043109081408184314310408184314310408184314310))).map Grid.toRows)
private def box17503_0_gram290_run8 : Option (Grid 11) := box17503_0_gram290_run8Rows.map Grid.ofRows
private theorem box17503_0_gram290_run8_eq : (box17503_0_gram290_run0.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a98043109081408184314310408184314310408184314310)) = box17503_0_gram290_run8 := by decide +kernel

private def box17503_0_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram290_run8.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a980431090814081))).map Grid.toRows)
private def box17503_0_gram290_run16 : Option (Grid 11) := box17503_0_gram290_run16Rows.map Grid.ofRows
private theorem box17503_0_gram290_run16_eq : (box17503_0_gram290_run8.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a980431090814081)) = box17503_0_gram290_run16 := by decide +kernel

private def box17503_0_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram290_run16.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431))).map Grid.toRows)
private def box17503_0_gram290_run24 : Option (Grid 11) := box17503_0_gram290_run24Rows.map Grid.ofRows
private theorem box17503_0_gram290_run24_eq : (box17503_0_gram290_run16.bind (run row17503Orientation.signs 8 0x619440818431431091a4408186718431a980431061949781908140818431)) = box17503_0_gram290_run24 := by decide +kernel

private def box17503_0_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram290_run24.bind (run row17503Orientation.signs 7 0x619440818431431091a440818671))).map Grid.toRows)
private def box17503_0_gram290_run32 : Option (Grid 11) := box17503_0_gram290_run32Rows.map Grid.ofRows
private theorem box17503_0_gram290_run32_eq : (box17503_0_gram290_run24.bind (run row17503Orientation.signs 7 0x619440818431431091a440818671)) = box17503_0_gram290_run32 := by decide +kernel

private theorem box17503_0_gram290_run : box17503_0_gram289_left.bind (run row17503Orientation.signs 39 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a9804310908140818431431040818431431040818431431090414031612043104381408187312180) = box17503_0_gram290_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a9804310908140818431431040818431431040818431431090414031612043104381408187312180 box17503_0_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a98043109081408184314310408184314310408184314310 box17503_0_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a980431090814081 box17503_0_gram290_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x619440818431431091a4408186718431a980431061949781908140818431 box17503_0_gram290_run24_eq (box17503_0_gram290_run32_eq))))

private def box17503_0_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram290_run32 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram290_left : Option (Grid 11) := box17503_0_gram290_leftRows.map Grid.ofRows
private theorem box17503_0_gram290_left_eq : splitChild? row17503Orientation.signs box17503_0_gram290_run32 0 0 1 10 (168634836135957) false = box17503_0_gram290_left := by decide +kernel

private def box17503_0_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram290_run32 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram290_right : Option (Grid 11) := box17503_0_gram290_rightRows.map Grid.ofRows
private theorem box17503_0_gram290_right_eq : splitChild? row17503Orientation.signs box17503_0_gram290_run32 0 0 1 10 (168634836135957) true = box17503_0_gram290_right := by decide +kernel

private def box17503_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram290_left.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a49062408192718431a9804310906292a142a160814210))).map Grid.toRows)
private def box17503_0_gram291_run0 : Option (Grid 11) := box17503_0_gram291_run0Rows.map Grid.ofRows
private theorem box17503_0_gram291_run0_eq : (box17503_0_gram290_left.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a49062408192718431a9804310906292a142a160814210)) = box17503_0_gram291_run0 := by decide +kernel

private def box17503_0_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run0.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a4906240819271))).map Grid.toRows)
private def box17503_0_gram291_run8 : Option (Grid 11) := box17503_0_gram291_run8Rows.map Grid.ofRows
private theorem box17503_0_gram291_run8_eq : (box17503_0_gram291_run0.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a4906240819271)) = box17503_0_gram291_run8 := by decide +kernel

private def box17503_0_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run8.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781))).map Grid.toRows)
private def box17503_0_gram291_run16 : Option (Grid 11) := box17503_0_gram291_run16Rows.map Grid.ofRows
private theorem box17503_0_gram291_run16_eq : (box17503_0_gram291_run8.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781)) = box17503_0_gram291_run16 := by decide +kernel

private def box17503_0_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run16.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a49062608140818671))).map Grid.toRows)
private def box17503_0_gram291_run24 : Option (Grid 11) := box17503_0_gram291_run24Rows.map Grid.ofRows
private theorem box17503_0_gram291_run24_eq : (box17503_0_gram291_run16.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a49062608140818671)) = box17503_0_gram291_run24 := by decide +kernel

private def box17503_0_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run24.bind (run row17503Orientation.signs 8 0x842042964081849064806420906240818671849061946084906240818671927184909180642072966194608490624081927184904280))).map Grid.toRows)
private def box17503_0_gram291_run32 : Option (Grid 11) := box17503_0_gram291_run32Rows.map Grid.ofRows
private theorem box17503_0_gram291_run32_eq : (box17503_0_gram291_run24.bind (run row17503Orientation.signs 8 0x842042964081849064806420906240818671849061946084906240818671927184909180642072966194608490624081927184904280)) = box17503_0_gram291_run32 := by decide +kernel

private def box17503_0_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run32.bind (run row17503Orientation.signs 8 0x8420429640818490648064209062408186718490619460849062408186719271849091806420))).map Grid.toRows)
private def box17503_0_gram291_run40 : Option (Grid 11) := box17503_0_gram291_run40Rows.map Grid.ofRows
private theorem box17503_0_gram291_run40_eq : (box17503_0_gram291_run32.bind (run row17503Orientation.signs 8 0x8420429640818490648064209062408186718490619460849062408186719271849091806420)) = box17503_0_gram291_run40 := by decide +kernel

private def box17503_0_gram291_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run40.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194))).map Grid.toRows)
private def box17503_0_gram291_run48 : Option (Grid 11) := box17503_0_gram291_run48Rows.map Grid.ofRows
private theorem box17503_0_gram291_run48_eq : (box17503_0_gram291_run40.bind (run row17503Orientation.signs 8 0x84204296408184906480642090624081867184906194)) = box17503_0_gram291_run48 := by decide +kernel

private def box17503_0_gram291_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram291_run48.bind (run row17503Orientation.signs 3 0x842042964081))).map Grid.toRows)
private def box17503_0_gram291_run56 : Option (Grid 11) := box17503_0_gram291_run56Rows.map Grid.ofRows
private theorem box17503_0_gram291_run56_eq : (box17503_0_gram291_run48.bind (run row17503Orientation.signs 3 0x842042964081)) = box17503_0_gram291_run56 := by decide +kernel

private theorem box17503_0_gram291_run : box17503_0_gram290_left.bind (run row17503Orientation.signs 59 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a49062408192718431a9804310906292a142a160814210) = box17503_0_gram291_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a49062408192718431a9804310906292a142a160814210 box17503_0_gram291_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a4906240819271 box17503_0_gram291_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781 box17503_0_gram291_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a49062608140818671 box17503_0_gram291_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x842042964081849064806420906240818671849061946084906240818671927184909180642072966194608490624081927184904280 box17503_0_gram291_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x8420429640818490648064209062408186718490619460849062408186719271849091806420 box17503_0_gram291_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x84204296408184906480642090624081867184906194 box17503_0_gram291_run48_eq (box17503_0_gram291_run56_eq)))))))

def box17503_0_gram291 : Tree 11 := .close 59 0x84204296408184906480642090624081867184906194608490624081867192718490918064207296619460849062408192718490428091806420729691a4906260814081867192718490a98042807296619490629781408192718490729691a49062408192718431a9804310906292a142a160814210
private theorem box17503_0_gram291_checked : box17503_0_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram290_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram291_run (by decide +kernel)

private def box17503_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram290_right.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a98072966194906297819281908191a46081))).map Grid.toRows)
private def box17503_0_gram292_run0 : Option (Grid 11) := box17503_0_gram292_run0Rows.map Grid.ofRows
private theorem box17503_0_gram292_run0_eq : (box17503_0_gram290_right.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a98072966194906297819281908191a46081)) = box17503_0_gram292_run0 := by decide +kernel

private def box17503_0_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram292_run0.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a980))).map Grid.toRows)
private def box17503_0_gram292_run8 : Option (Grid 11) := box17503_0_gram292_run8Rows.map Grid.ofRows
private theorem box17503_0_gram292_run8_eq : (box17503_0_gram292_run0.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a980)) = box17503_0_gram292_run8 := by decide +kernel

private def box17503_0_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram292_run8.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a2856084906240819271827184907296))).map Grid.toRows)
private def box17503_0_gram292_run16 : Option (Grid 11) := box17503_0_gram292_run16Rows.map Grid.ofRows
private theorem box17503_0_gram292_run16_eq : (box17503_0_gram292_run8.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a2856084906240819271827184907296)) = box17503_0_gram292_run16 := by decide +kernel

private def box17503_0_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram292_run16.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5))).map Grid.toRows)
private def box17503_0_gram292_run24 : Option (Grid 11) := box17503_0_gram292_run24Rows.map Grid.ofRows
private theorem box17503_0_gram292_run24_eq : (box17503_0_gram292_run16.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5)) = box17503_0_gram292_run24 := by decide +kernel

private def box17503_0_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram292_run24.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281))).map Grid.toRows)
private def box17503_0_gram292_run32 : Option (Grid 11) := box17503_0_gram292_run32Rows.map Grid.ofRows
private theorem box17503_0_gram292_run32_eq : (box17503_0_gram292_run24.bind (run row17503Orientation.signs 8 0x217661947281648091802180642082a5a28590624281)) = box17503_0_gram292_run32 := by decide +kernel

private def box17503_0_gram292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram292_run32.bind (run row17503Orientation.signs 3 0x217661947281))).map Grid.toRows)
private def box17503_0_gram292_run40 : Option (Grid 11) := box17503_0_gram292_run40Rows.map Grid.ofRows
private theorem box17503_0_gram292_run40_eq : (box17503_0_gram292_run32.bind (run row17503Orientation.signs 3 0x217661947281)) = box17503_0_gram292_run40 := by decide +kernel

private theorem box17503_0_gram292_run : box17503_0_gram290_right.bind (run row17503Orientation.signs 43 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a98072966194906297819281908191a46081) = box17503_0_gram292_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a98072966194906297819281908191a46081 box17503_0_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a980 box17503_0_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a2856084906240819271827184907296 box17503_0_gram292_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5 box17503_0_gram292_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x217661947281648091802180642082a5a28590624281 box17503_0_gram292_run32_eq (box17503_0_gram292_run40_eq)))))

def box17503_0_gram292 : Tree 11 := .close 43 0x217661947281648091802180642082a5a28590624281408192718271849021804210729682a5a285608490624081927182718490729691a4906260814081867192718490a98072966194906297819281908191a46081
private theorem box17503_0_gram292_checked : box17503_0_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram290_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram292_run (by decide +kernel)

def box17503_0_gram290 : Tree 11 := .split 39 0x619440818431431091a4408186718431a980431061949781908140818431431091a440818431a9804310908140818431431040818431431040818431431090414031612043104381408187312180 1 10 (168634836135957) box17503_0_gram291 box17503_0_gram292
private theorem box17503_0_gram290_checked : box17503_0_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram289_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram290_run box17503_0_gram290_left_eq box17503_0_gram290_right_eq box17503_0_gram291_checked box17503_0_gram292_checked

private def box17503_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram289_right.bind (run row17503Orientation.signs 8 0x91a4a980321090412180708140818031))).map Grid.toRows)
private def box17503_0_gram293_run0 : Option (Grid 11) := box17503_0_gram293_run0Rows.map Grid.ofRows
private theorem box17503_0_gram293_run0_eq : (box17503_0_gram289_right.bind (run row17503Orientation.signs 8 0x91a4a980321090412180708140818031)) = box17503_0_gram293_run0 := by decide +kernel

private theorem box17503_0_gram293_run : box17503_0_gram289_right.bind (run row17503Orientation.signs 8 0x91a4a980321090412180708140818031) = box17503_0_gram293_run0 :=
  box17503_0_gram293_run0_eq

private def box17503_0_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram293_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram293_left : Option (Grid 11) := box17503_0_gram293_leftRows.map Grid.ofRows
private theorem box17503_0_gram293_left_eq : splitChild? row17503Orientation.signs box17503_0_gram293_run0 0 0 1 10 (168634836135957) false = box17503_0_gram293_left := by decide +kernel

private def box17503_0_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram293_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram293_right : Option (Grid 11) := box17503_0_gram293_rightRows.map Grid.ofRows
private theorem box17503_0_gram293_right_eq : splitChild? row17503Orientation.signs box17503_0_gram293_run0 0 0 1 10 (168634836135957) true = box17503_0_gram293_right := by decide +kernel

private def box17503_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram293_left.bind (run row17503Orientation.signs 4 0x53a8a38553a8a321))).map Grid.toRows)
private def box17503_0_gram294_run0 : Option (Grid 11) := box17503_0_gram294_run0Rows.map Grid.ofRows
private theorem box17503_0_gram294_run0_eq : (box17503_0_gram293_left.bind (run row17503Orientation.signs 4 0x53a8a38553a8a321)) = box17503_0_gram294_run0 := by decide +kernel

private theorem box17503_0_gram294_run : box17503_0_gram293_left.bind (run row17503Orientation.signs 4 0x53a8a38553a8a321) = box17503_0_gram294_run0 :=
  box17503_0_gram294_run0_eq

private def box17503_0_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram294_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram294_left : Option (Grid 11) := box17503_0_gram294_leftRows.map Grid.ofRows
private theorem box17503_0_gram294_left_eq : splitChild? row17503Orientation.signs box17503_0_gram294_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram294_left := by decide +kernel

private def box17503_0_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram294_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram294_right : Option (Grid 11) := box17503_0_gram294_rightRows.map Grid.ofRows
private theorem box17503_0_gram294_right_eq : splitChild? row17503Orientation.signs box17503_0_gram294_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram294_right := by decide +kernel

private def box17503_0_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram294_left.bind (run row17503Orientation.signs 8 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098a385908153a891a8a38591a487a1a981))).map Grid.toRows)
private def box17503_0_gram295_run0 : Option (Grid 11) := box17503_0_gram295_run0Rows.map Grid.ofRows
private theorem box17503_0_gram295_run0_eq : (box17503_0_gram294_left.bind (run row17503Orientation.signs 8 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098a385908153a891a8a38591a487a1a981)) = box17503_0_gram295_run0 := by decide +kernel

private def box17503_0_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram295_run0.bind (run row17503Orientation.signs 8 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098))).map Grid.toRows)
private def box17503_0_gram295_run8 : Option (Grid 11) := box17503_0_gram295_run8Rows.map Grid.ofRows
private theorem box17503_0_gram295_run8_eq : (box17503_0_gram295_run0.bind (run row17503Orientation.signs 8 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098)) = box17503_0_gram295_run8 := by decide +kernel

private def box17503_0_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram295_run8.bind (run row17503Orientation.signs 8 0x8120219882a782a5a28591a49172976272818271726121806120729682a5))).map Grid.toRows)
private def box17503_0_gram295_run16 : Option (Grid 11) := box17503_0_gram295_run16Rows.map Grid.ofRows
private theorem box17503_0_gram295_run16_eq : (box17503_0_gram295_run8.bind (run row17503Orientation.signs 8 0x8120219882a782a5a28591a49172976272818271726121806120729682a5)) = box17503_0_gram295_run16 := by decide +kernel

private def box17503_0_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram295_run16.bind (run row17503Orientation.signs 7 0x8120219882a782a5a28591a49172))).map Grid.toRows)
private def box17503_0_gram295_run24 : Option (Grid 11) := box17503_0_gram295_run24Rows.map Grid.ofRows
private theorem box17503_0_gram295_run24_eq : (box17503_0_gram295_run16.bind (run row17503Orientation.signs 7 0x8120219882a782a5a28591a49172)) = box17503_0_gram295_run24 := by decide +kernel

private theorem box17503_0_gram295_run : box17503_0_gram294_left.bind (run row17503Orientation.signs 31 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098a385908153a891a8a38591a487a1a981) = box17503_0_gram295_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098a385908153a891a8a38591a487a1a981 box17503_0_gram295_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098 box17503_0_gram295_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8120219882a782a5a28591a49172976272818271726121806120729682a5 box17503_0_gram295_run16_eq (box17503_0_gram295_run24_eq)))

def box17503_0_gram295 : Tree 11 := .close 31 0x8120219882a782a5a28591a49172976272818271726121806120729682a5619491a292a164a9a253a98053a8a098a385908153a891a8a38591a487a1a981
private theorem box17503_0_gram295_checked : box17503_0_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram294_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram295_run (by decide +kernel)

private def box17503_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram294_right.bind (run row17503Orientation.signs 5 0x53a882a5a385904153a8))).map Grid.toRows)
private def box17503_0_gram296_run0 : Option (Grid 11) := box17503_0_gram296_run0Rows.map Grid.ofRows
private theorem box17503_0_gram296_run0_eq : (box17503_0_gram294_right.bind (run row17503Orientation.signs 5 0x53a882a5a385904153a8)) = box17503_0_gram296_run0 := by decide +kernel

private theorem box17503_0_gram296_run : box17503_0_gram294_right.bind (run row17503Orientation.signs 5 0x53a882a5a385904153a8) = box17503_0_gram296_run0 :=
  box17503_0_gram296_run0_eq

private def box17503_0_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram296_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram296_left : Option (Grid 11) := box17503_0_gram296_leftRows.map Grid.ofRows
private theorem box17503_0_gram296_left_eq : splitChild? row17503Orientation.signs box17503_0_gram296_run0 0 0 1 8 (68951038566423) false = box17503_0_gram296_left := by decide +kernel

private def box17503_0_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram296_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram296_right : Option (Grid 11) := box17503_0_gram296_rightRows.map Grid.ofRows
private theorem box17503_0_gram296_right_eq : splitChild? row17503Orientation.signs box17503_0_gram296_run0 0 0 1 8 (68951038566423) true = box17503_0_gram296_right := by decide +kernel

private def box17503_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram296_left.bind (run row17503Orientation.signs 8 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4a253a9819281908182318031a3212180))).map Grid.toRows)
private def box17503_0_gram297_run0 : Option (Grid 11) := box17503_0_gram297_run0Rows.map Grid.ofRows
private theorem box17503_0_gram297_run0_eq : (box17503_0_gram296_left.bind (run row17503Orientation.signs 8 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4a253a9819281908182318031a3212180)) = box17503_0_gram297_run0 := by decide +kernel

private def box17503_0_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram297_run0.bind (run row17503Orientation.signs 8 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4))).map Grid.toRows)
private def box17503_0_gram297_run8 : Option (Grid 11) := box17503_0_gram297_run8Rows.map Grid.ofRows
private theorem box17503_0_gram297_run8_eq : (box17503_0_gram297_run0.bind (run row17503Orientation.signs 8 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4)) = box17503_0_gram297_run8 := by decide +kernel

private def box17503_0_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram297_run8.bind (run row17503Orientation.signs 8 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762))).map Grid.toRows)
private def box17503_0_gram297_run16 : Option (Grid 11) := box17503_0_gram297_run16Rows.map Grid.ofRows
private theorem box17503_0_gram297_run16_eq : (box17503_0_gram297_run8.bind (run row17503Orientation.signs 8 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762)) = box17503_0_gram297_run16 := by decide +kernel

private def box17503_0_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram297_run16.bind (run row17503Orientation.signs 8 0x809290628062829192819081608186718271726187212180))).map Grid.toRows)
private def box17503_0_gram297_run24 : Option (Grid 11) := box17503_0_gram297_run24Rows.map Grid.ofRows
private theorem box17503_0_gram297_run24_eq : (box17503_0_gram297_run16.bind (run row17503Orientation.signs 8 0x809290628062829192819081608186718271726187212180)) = box17503_0_gram297_run24 := by decide +kernel

private def box17503_0_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram297_run24.bind (run row17503Orientation.signs 4 0x8092906280628291))).map Grid.toRows)
private def box17503_0_gram297_run32 : Option (Grid 11) := box17503_0_gram297_run32Rows.map Grid.ofRows
private theorem box17503_0_gram297_run32_eq : (box17503_0_gram297_run24.bind (run row17503Orientation.signs 4 0x8092906280628291)) = box17503_0_gram297_run32 := by decide +kernel

private theorem box17503_0_gram297_run : box17503_0_gram296_left.bind (run row17503Orientation.signs 36 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4a253a9819281908182318031a3212180) = box17503_0_gram297_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4a253a9819281908182318031a3212180 box17503_0_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4 box17503_0_gram297_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762 box17503_0_gram297_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809290628062829192819081608186718271726187212180 box17503_0_gram297_run24_eq (box17503_0_gram297_run32_eq))))

def box17503_0_gram297 : Tree 11 := .close 36 0x8092906280628291928190816081867182717261872121806120729682a5a28591a4619491729762928172818271a9802180729682a591a4a253a9819281908182318031a3212180
private theorem box17503_0_gram297_checked : box17503_0_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram296_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram297_run (by decide +kernel)

private def box17503_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram296_right.bind (run row17503Orientation.signs 8 0x829192818231321021a9a28591a491a28231a980218082a5a285a081908182318031))).map Grid.toRows)
private def box17503_0_gram298_run0 : Option (Grid 11) := box17503_0_gram298_run0Rows.map Grid.ofRows
private theorem box17503_0_gram298_run0_eq : (box17503_0_gram296_right.bind (run row17503Orientation.signs 8 0x829192818231321021a9a28591a491a28231a980218082a5a285a081908182318031)) = box17503_0_gram298_run0 := by decide +kernel

private def box17503_0_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram298_run0.bind (run row17503Orientation.signs 8 0x829192818231321021a9a28591a491a28231))).map Grid.toRows)
private def box17503_0_gram298_run8 : Option (Grid 11) := box17503_0_gram298_run8Rows.map Grid.ofRows
private theorem box17503_0_gram298_run8_eq : (box17503_0_gram298_run0.bind (run row17503Orientation.signs 8 0x829192818231321021a9a28591a491a28231)) = box17503_0_gram298_run8 := by decide +kernel

private def box17503_0_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram298_run8.bind (run row17503Orientation.signs 1 0x8291))).map Grid.toRows)
private def box17503_0_gram298_run16 : Option (Grid 11) := box17503_0_gram298_run16Rows.map Grid.ofRows
private theorem box17503_0_gram298_run16_eq : (box17503_0_gram298_run8.bind (run row17503Orientation.signs 1 0x8291)) = box17503_0_gram298_run16 := by decide +kernel

private theorem box17503_0_gram298_run : box17503_0_gram296_right.bind (run row17503Orientation.signs 17 0x829192818231321021a9a28591a491a28231a980218082a5a285a081908182318031) = box17503_0_gram298_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x829192818231321021a9a28591a491a28231a980218082a5a285a081908182318031 box17503_0_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x829192818231321021a9a28591a491a28231 box17503_0_gram298_run8_eq (box17503_0_gram298_run16_eq))

def box17503_0_gram298 : Tree 11 := .close 17 0x829192818231321021a9a28591a491a28231a980218082a5a285a081908182318031
private theorem box17503_0_gram298_checked : box17503_0_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram296_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram298_run (by decide +kernel)

def box17503_0_gram296 : Tree 11 := .split 5 0x53a882a5a385904153a8 1 8 (68951038566423) box17503_0_gram297 box17503_0_gram298
private theorem box17503_0_gram296_checked : box17503_0_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram294_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram296_run box17503_0_gram296_left_eq box17503_0_gram296_right_eq box17503_0_gram297_checked box17503_0_gram298_checked

def box17503_0_gram294 : Tree 11 := .split 4 0x53a8a38553a8a321 8 10 (-168634836135958) box17503_0_gram295 box17503_0_gram296
private theorem box17503_0_gram294_checked : box17503_0_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram293_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram294_run box17503_0_gram294_left_eq box17503_0_gram294_right_eq box17503_0_gram295_checked box17503_0_gram296_checked

private def box17503_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram293_right.bind (run row17503Orientation.signs 8 0x53a8a3859081904191a891a4a981a041a321))).map Grid.toRows)
private def box17503_0_gram299_run0 : Option (Grid 11) := box17503_0_gram299_run0Rows.map Grid.ofRows
private theorem box17503_0_gram299_run0_eq : (box17503_0_gram293_right.bind (run row17503Orientation.signs 8 0x53a8a3859081904191a891a4a981a041a321)) = box17503_0_gram299_run0 := by decide +kernel

private def box17503_0_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram299_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_0_gram299_run8 : Option (Grid 11) := box17503_0_gram299_run8Rows.map Grid.ofRows
private theorem box17503_0_gram299_run8_eq : (box17503_0_gram299_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_0_gram299_run8 := by decide +kernel

private theorem box17503_0_gram299_run : box17503_0_gram293_right.bind (run row17503Orientation.signs 9 0x53a8a3859081904191a891a4a981a041a321) = box17503_0_gram299_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a8a3859081904191a891a4a981a041a321 box17503_0_gram299_run0_eq (box17503_0_gram299_run8_eq)

private def box17503_0_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram299_run8 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram299_left : Option (Grid 11) := box17503_0_gram299_leftRows.map Grid.ofRows
private theorem box17503_0_gram299_left_eq : splitChild? row17503Orientation.signs box17503_0_gram299_run8 0 0 8 10 (-168634836135958) false = box17503_0_gram299_left := by decide +kernel

private def box17503_0_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram299_run8 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram299_right : Option (Grid 11) := box17503_0_gram299_rightRows.map Grid.ofRows
private theorem box17503_0_gram299_right_eq : splitChild? row17503Orientation.signs box17503_0_gram299_run8 0 0 8 10 (-168634836135958) true = box17503_0_gram299_right := by decide +kernel

private def box17503_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram299_left.bind (run row17503Orientation.signs 8 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381a94164a993a853a891a8a38591a4a980))).map Grid.toRows)
private def box17503_0_gram300_run0 : Option (Grid 11) := box17503_0_gram300_run0Rows.map Grid.ofRows
private theorem box17503_0_gram300_run0_eq : (box17503_0_gram299_left.bind (run row17503Orientation.signs 8 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381a94164a993a853a891a8a38591a4a980)) = box17503_0_gram300_run0 := by decide +kernel

private def box17503_0_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram300_run0.bind (run row17503Orientation.signs 8 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381))).map Grid.toRows)
private def box17503_0_gram300_run8 : Option (Grid 11) := box17503_0_gram300_run8Rows.map Grid.ofRows
private theorem box17503_0_gram300_run8_eq : (box17503_0_gram300_run0.bind (run row17503Orientation.signs 8 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381)) = box17503_0_gram300_run8 := by decide +kernel

private def box17503_0_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram300_run8.bind (run row17503Orientation.signs 8 0x729172817261973193212180823061203210))).map Grid.toRows)
private def box17503_0_gram300_run16 : Option (Grid 11) := box17503_0_gram300_run16Rows.map Grid.ofRows
private theorem box17503_0_gram300_run16_eq : (box17503_0_gram300_run8.bind (run row17503Orientation.signs 8 0x729172817261973193212180823061203210)) = box17503_0_gram300_run16 := by decide +kernel

private def box17503_0_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram300_run16.bind (run row17503Orientation.signs 1 0x7291))).map Grid.toRows)
private def box17503_0_gram300_run24 : Option (Grid 11) := box17503_0_gram300_run24Rows.map Grid.ofRows
private theorem box17503_0_gram300_run24_eq : (box17503_0_gram300_run16.bind (run row17503Orientation.signs 1 0x7291)) = box17503_0_gram300_run24 := by decide +kernel

private theorem box17503_0_gram300_run : box17503_0_gram299_left.bind (run row17503Orientation.signs 25 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381a94164a993a853a891a8a38591a4a980) = box17503_0_gram300_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381a94164a993a853a891a8a38591a4a980 box17503_0_gram300_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381 box17503_0_gram300_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x729172817261973193212180823061203210 box17503_0_gram300_run16_eq (box17503_0_gram300_run24_eq)))

def box17503_0_gram300 : Tree 11 := .close 25 0x72917281726197319321218082306120321032a921a982a591a4619492a3a2539381a94164a993a853a891a8a38591a4a980
private theorem box17503_0_gram300_checked : box17503_0_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram299_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram300_run (by decide +kernel)

private def box17503_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram299_right.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081a321218053a891a882a5a28591a4a980))).map Grid.toRows)
private def box17503_0_gram301_run0 : Option (Grid 11) := box17503_0_gram301_run0Rows.map Grid.ofRows
private theorem box17503_0_gram301_run0_eq : (box17503_0_gram299_right.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081a321218053a891a882a5a28591a4a980)) = box17503_0_gram301_run0 := by decide +kernel

private def box17503_0_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run0.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081))).map Grid.toRows)
private def box17503_0_gram301_run8 : Option (Grid 11) := box17503_0_gram301_run8Rows.map Grid.ofRows
private theorem box17503_0_gram301_run8_eq : (box17503_0_gram301_run0.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081)) = box17503_0_gram301_run8 := by decide +kernel

private def box17503_0_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run8.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a98021803210))).map Grid.toRows)
private def box17503_0_gram301_run16 : Option (Grid 11) := box17503_0_gram301_run16Rows.map Grid.ofRows
private theorem box17503_0_gram301_run16_eq : (box17503_0_gram301_run8.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a98021803210)) = box17503_0_gram301_run16 := by decide +kernel

private def box17503_0_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run16.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a3))).map Grid.toRows)
private def box17503_0_gram301_run24 : Option (Grid 11) := box17503_0_gram301_run24Rows.map Grid.ofRows
private theorem box17503_0_gram301_run24_eq : (box17503_0_gram301_run16.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a3)) = box17503_0_gram301_run24 := by decide +kernel

private def box17503_0_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run24.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a980))).map Grid.toRows)
private def box17503_0_gram301_run32 : Option (Grid 11) := box17503_0_gram301_run32Rows.map Grid.ofRows
private theorem box17503_0_gram301_run32_eq : (box17503_0_gram301_run24.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a980)) = box17503_0_gram301_run32 := by decide +kernel

private def box17503_0_gram301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run32.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a3))).map Grid.toRows)
private def box17503_0_gram301_run40 : Option (Grid 11) := box17503_0_gram301_run40Rows.map Grid.ofRows
private theorem box17503_0_gram301_run40_eq : (box17503_0_gram301_run32.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a3)) = box17503_0_gram301_run40 := by decide +kernel

private def box17503_0_gram301_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run40.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321))).map Grid.toRows)
private def box17503_0_gram301_run48 : Option (Grid 11) := box17503_0_gram301_run48Rows.map Grid.ofRows
private theorem box17503_0_gram301_run48_eq : (box17503_0_gram301_run40.bind (run row17503Orientation.signs 8 0x729682a591a4a253a980905292a19081a031a321)) = box17503_0_gram301_run48 := by decide +kernel

private def box17503_0_gram301_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_run48.bind (run row17503Orientation.signs 2 0x729682a5))).map Grid.toRows)
private def box17503_0_gram301_run56 : Option (Grid 11) := box17503_0_gram301_run56Rows.map Grid.ofRows
private theorem box17503_0_gram301_run56_eq : (box17503_0_gram301_run48.bind (run row17503Orientation.signs 2 0x729682a5)) = box17503_0_gram301_run56 := by decide +kernel

private theorem box17503_0_gram301_run : box17503_0_gram299_right.bind (run row17503Orientation.signs 58 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081a321218053a891a882a5a28591a4a980) = box17503_0_gram301_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081a321218053a891a882a5a28591a4a980 box17503_0_gram301_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081 box17503_0_gram301_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a98021803210 box17503_0_gram301_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a3 box17503_0_gram301_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a980 box17503_0_gram301_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a3 box17503_0_gram301_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x729682a591a4a253a980905292a19081a031a321 box17503_0_gram301_run48_eq (box17503_0_gram301_run56_eq)))))))

private def box17503_0_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram301_run56 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram301_left : Option (Grid 11) := box17503_0_gram301_leftRows.map Grid.ofRows
private theorem box17503_0_gram301_left_eq : splitChild? row17503Orientation.signs box17503_0_gram301_run56 0 0 1 8 (68951038566423) false = box17503_0_gram301_left := by decide +kernel

private def box17503_0_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram301_run56 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram301_right : Option (Grid 11) := box17503_0_gram301_rightRows.map Grid.ofRows
private theorem box17503_0_gram301_right_eq : splitChild? row17503Orientation.signs box17503_0_gram301_run56 0 0 1 8 (68951038566423) true = box17503_0_gram301_right := by decide +kernel

private def box17503_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_left.bind (run row17503Orientation.signs 8 0x9082905282919281908182717261218061207296619482a391a29172976292817281823180312180))).map Grid.toRows)
private def box17503_0_gram302_run0 : Option (Grid 11) := box17503_0_gram302_run0Rows.map Grid.ofRows
private theorem box17503_0_gram302_run0_eq : (box17503_0_gram301_left.bind (run row17503Orientation.signs 8 0x9082905282919281908182717261218061207296619482a391a29172976292817281823180312180)) = box17503_0_gram302_run0 := by decide +kernel

private def box17503_0_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram302_run0.bind (run row17503Orientation.signs 8 0x9082905282919281908182717261218061207296619482a3))).map Grid.toRows)
private def box17503_0_gram302_run8 : Option (Grid 11) := box17503_0_gram302_run8Rows.map Grid.ofRows
private theorem box17503_0_gram302_run8_eq : (box17503_0_gram302_run0.bind (run row17503Orientation.signs 8 0x9082905282919281908182717261218061207296619482a3)) = box17503_0_gram302_run8 := by decide +kernel

private def box17503_0_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram302_run8.bind (run row17503Orientation.signs 4 0x9082905282919281))).map Grid.toRows)
private def box17503_0_gram302_run16 : Option (Grid 11) := box17503_0_gram302_run16Rows.map Grid.ofRows
private theorem box17503_0_gram302_run16_eq : (box17503_0_gram302_run8.bind (run row17503Orientation.signs 4 0x9082905282919281)) = box17503_0_gram302_run16 := by decide +kernel

private theorem box17503_0_gram302_run : box17503_0_gram301_left.bind (run row17503Orientation.signs 20 0x9082905282919281908182717261218061207296619482a391a29172976292817281823180312180) = box17503_0_gram302_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9082905282919281908182717261218061207296619482a391a29172976292817281823180312180 box17503_0_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9082905282919281908182717261218061207296619482a3 box17503_0_gram302_run8_eq (box17503_0_gram302_run16_eq))

def box17503_0_gram302 : Tree 11 := .close 20 0x9082905282919281908182717261218061207296619482a391a29172976292817281823180312180
private theorem box17503_0_gram302_checked : box17503_0_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram302_run (by decide +kernel)

private def box17503_0_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram301_right.bind (run row17503Orientation.signs 8 0xa9719731a921972193212130321032a921a97296a28591a4718391a2976287a1a9819381928172818231))).map Grid.toRows)
private def box17503_0_gram303_run0 : Option (Grid 11) := box17503_0_gram303_run0Rows.map Grid.ofRows
private theorem box17503_0_gram303_run0_eq : (box17503_0_gram301_right.bind (run row17503Orientation.signs 8 0xa9719731a921972193212130321032a921a97296a28591a4718391a2976287a1a9819381928172818231)) = box17503_0_gram303_run0 := by decide +kernel

private def box17503_0_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram303_run0.bind (run row17503Orientation.signs 8 0xa9719731a921972193212130321032a921a97296a28591a47183))).map Grid.toRows)
private def box17503_0_gram303_run8 : Option (Grid 11) := box17503_0_gram303_run8Rows.map Grid.ofRows
private theorem box17503_0_gram303_run8_eq : (box17503_0_gram303_run0.bind (run row17503Orientation.signs 8 0xa9719731a921972193212130321032a921a97296a28591a47183)) = box17503_0_gram303_run8 := by decide +kernel

private def box17503_0_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram303_run8.bind (run row17503Orientation.signs 5 0xa9719731a92197219321))).map Grid.toRows)
private def box17503_0_gram303_run16 : Option (Grid 11) := box17503_0_gram303_run16Rows.map Grid.ofRows
private theorem box17503_0_gram303_run16_eq : (box17503_0_gram303_run8.bind (run row17503Orientation.signs 5 0xa9719731a92197219321)) = box17503_0_gram303_run16 := by decide +kernel

private theorem box17503_0_gram303_run : box17503_0_gram301_right.bind (run row17503Orientation.signs 21 0xa9719731a921972193212130321032a921a97296a28591a4718391a2976287a1a9819381928172818231) = box17503_0_gram303_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa9719731a921972193212130321032a921a97296a28591a4718391a2976287a1a9819381928172818231 box17503_0_gram303_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa9719731a921972193212130321032a921a97296a28591a47183 box17503_0_gram303_run8_eq (box17503_0_gram303_run16_eq))

def box17503_0_gram303 : Tree 11 := .close 21 0xa9719731a921972193212130321032a921a97296a28591a4718391a2976287a1a9819381928172818231
private theorem box17503_0_gram303_checked : box17503_0_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram301_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram303_run (by decide +kernel)

def box17503_0_gram301 : Tree 11 := .split 58 0x729682a591a4a253a980905292a19081a031a321a9802180321053a882a5a38591a495a35073a253905292a193819081a321a9802180321075a853a882a5a38591a487a395a35073a253a031a321a9802180321075a853a882a5a38587a3a25393819081a321218053a891a882a5a28591a4a980 1 8 (68951038566423) box17503_0_gram302 box17503_0_gram303
private theorem box17503_0_gram301_checked : box17503_0_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram301_run box17503_0_gram301_left_eq box17503_0_gram301_right_eq box17503_0_gram302_checked box17503_0_gram303_checked

def box17503_0_gram299 : Tree 11 := .split 9 0x53a8a3859081904191a891a4a981a041a321 8 10 (-168634836135958) box17503_0_gram300 box17503_0_gram301
private theorem box17503_0_gram299_checked : box17503_0_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram293_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram299_run box17503_0_gram299_left_eq box17503_0_gram299_right_eq box17503_0_gram300_checked box17503_0_gram301_checked

def box17503_0_gram293 : Tree 11 := .split 8 0x91a4a980321090412180708140818031 1 10 (168634836135957) box17503_0_gram294 box17503_0_gram299
private theorem box17503_0_gram293_checked : box17503_0_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram293_run box17503_0_gram293_left_eq box17503_0_gram293_right_eq box17503_0_gram294_checked box17503_0_gram299_checked

def box17503_0_gram289 : Tree 11 := .split 11 0x82a5a28582a5a28591a482a5a28584a582a5a985a285 1 8 (43811726480438) box17503_0_gram290 box17503_0_gram293
theorem box17503_0_gram289_checked : box17503_0_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram288_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram289_run box17503_0_gram289_left_eq box17503_0_gram289_right_eq box17503_0_gram290_checked box17503_0_gram293_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
