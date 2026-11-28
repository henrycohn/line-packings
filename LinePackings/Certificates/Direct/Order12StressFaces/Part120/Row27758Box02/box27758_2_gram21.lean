module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02.Bounds

/-! # Gram checks for row 27758 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_2_gram21_run : box27758_2_gram20_left.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram20_left :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram20_left

private def box27758_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram20_left 0 0 4 6 (-66588335732533) false).map Grid.toRows)
private def box27758_2_gram21_left : Option (Grid 12) := box27758_2_gram21_leftRows.map Grid.ofRows
private theorem box27758_2_gram21_left_eq : splitChild? row27758Orientation.signs box27758_2_gram20_left 0 0 4 6 (-66588335732533) false = box27758_2_gram21_left := by decide +kernel

private def box27758_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram20_left 0 0 4 6 (-66588335732533) true).map Grid.toRows)
private def box27758_2_gram21_right : Option (Grid 12) := box27758_2_gram21_rightRows.map Grid.ofRows
private theorem box27758_2_gram21_right_eq : splitChild? row27758Orientation.signs box27758_2_gram20_left 0 0 4 6 (-66588335732533) true = box27758_2_gram21_right := by decide +kernel

private theorem box27758_2_gram22_run : box27758_2_gram21_left.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram21_left :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram21_left

private def box27758_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram21_left 0 0 1 9 (85892912510358) false).map Grid.toRows)
private def box27758_2_gram22_left : Option (Grid 12) := box27758_2_gram22_leftRows.map Grid.ofRows
private theorem box27758_2_gram22_left_eq : splitChild? row27758Orientation.signs box27758_2_gram21_left 0 0 1 9 (85892912510358) false = box27758_2_gram22_left := by decide +kernel

private def box27758_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram21_left 0 0 1 9 (85892912510358) true).map Grid.toRows)
private def box27758_2_gram22_right : Option (Grid 12) := box27758_2_gram22_rightRows.map Grid.ofRows
private theorem box27758_2_gram22_right_eq : splitChild? row27758Orientation.signs box27758_2_gram21_left 0 0 1 9 (85892912510358) true = box27758_2_gram22_right := by decide +kernel

private def box27758_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram22_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741))).map Grid.toRows)
private def box27758_2_gram23_run0 : Option (Grid 12) := box27758_2_gram23_run0Rows.map Grid.ofRows
private theorem box27758_2_gram23_run0_eq : (box27758_2_gram22_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741)) = box27758_2_gram23_run0 := by decide +kernel

private theorem box27758_2_gram23_run : box27758_2_gram22_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741) = box27758_2_gram23_run0 :=
  box27758_2_gram23_run0_eq

def box27758_2_gram23 : Tree 12 := .close 8 0x70627694609470549053759150919741
private theorem box27758_2_gram23_checked : box27758_2_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram23_run (by decide +kernel)

private def box27758_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram22_right.bind (run row27758Orientation.signs 11 0x90539540905395409053534140314391509197419541))).map Grid.toRows)
private def box27758_2_gram24_run0 : Option (Grid 12) := box27758_2_gram24_run0Rows.map Grid.ofRows
private theorem box27758_2_gram24_run0_eq : (box27758_2_gram22_right.bind (run row27758Orientation.signs 11 0x90539540905395409053534140314391509197419541)) = box27758_2_gram24_run0 := by decide +kernel

private theorem box27758_2_gram24_run : box27758_2_gram22_right.bind (run row27758Orientation.signs 11 0x90539540905395409053534140314391509197419541) = box27758_2_gram24_run0 :=
  box27758_2_gram24_run0_eq

private def box27758_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram24_run0 0 0 4 6 (-89639644920330) false).map Grid.toRows)
private def box27758_2_gram24_left : Option (Grid 12) := box27758_2_gram24_leftRows.map Grid.ofRows
private theorem box27758_2_gram24_left_eq : splitChild? row27758Orientation.signs box27758_2_gram24_run0 0 0 4 6 (-89639644920330) false = box27758_2_gram24_left := by decide +kernel

private def box27758_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram24_run0 0 0 4 6 (-89639644920330) true).map Grid.toRows)
private def box27758_2_gram24_right : Option (Grid 12) := box27758_2_gram24_rightRows.map Grid.ofRows
private theorem box27758_2_gram24_right_eq : splitChild? row27758Orientation.signs box27758_2_gram24_run0 0 0 4 6 (-89639644920330) true = box27758_2_gram24_right := by decide +kernel

private def box27758_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram24_left.bind (run row27758Orientation.signs 32 0x7694719497649741762071949764706276206072706276949741719497647620607270627694705475919741719497647620705475919764762070547062759160949764))).map Grid.toRows)
private def box27758_2_gram25_run0 : Option (Grid 12) := box27758_2_gram25_run0Rows.map Grid.ofRows
private theorem box27758_2_gram25_run0_eq : (box27758_2_gram24_left.bind (run row27758Orientation.signs 32 0x7694719497649741762071949764706276206072706276949741719497647620607270627694705475919741719497647620705475919764762070547062759160949764)) = box27758_2_gram25_run0 := by decide +kernel

private def box27758_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram25_run0.bind (run row27758Orientation.signs 2 0x76947194))).map Grid.toRows)
private def box27758_2_gram25_run32 : Option (Grid 12) := box27758_2_gram25_run32Rows.map Grid.ofRows
private theorem box27758_2_gram25_run32_eq : (box27758_2_gram25_run0.bind (run row27758Orientation.signs 2 0x76947194)) = box27758_2_gram25_run32 := by decide +kernel

private theorem box27758_2_gram25_run : box27758_2_gram24_left.bind (run row27758Orientation.signs 34 0x7694719497649741762071949764706276206072706276949741719497647620607270627694705475919741719497647620705475919764762070547062759160949764) = box27758_2_gram25_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x7694719497649741762071949764706276206072706276949741719497647620607270627694705475919741719497647620705475919764762070547062759160949764 box27758_2_gram25_run0_eq (box27758_2_gram25_run32_eq)

private def box27758_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram25_run32 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27758_2_gram25_left : Option (Grid 12) := box27758_2_gram25_leftRows.map Grid.ofRows
private theorem box27758_2_gram25_left_eq : splitChild? row27758Orientation.signs box27758_2_gram25_run32 0 0 1 9 (105726792235183) false = box27758_2_gram25_left := by decide +kernel

private def box27758_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram25_run32 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27758_2_gram25_right : Option (Grid 12) := box27758_2_gram25_rightRows.map Grid.ofRows
private theorem box27758_2_gram25_right_eq : splitChild? row27758Orientation.signs box27758_2_gram25_run32 0 0 1 9 (105726792235183) true = box27758_2_gram25_right := by decide +kernel

private def box27758_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram25_left.bind (run row27758Orientation.signs 5 0x40969053607270915091))).map Grid.toRows)
private def box27758_2_gram26_run0 : Option (Grid 12) := box27758_2_gram26_run0Rows.map Grid.ofRows
private theorem box27758_2_gram26_run0_eq : (box27758_2_gram25_left.bind (run row27758Orientation.signs 5 0x40969053607270915091)) = box27758_2_gram26_run0 := by decide +kernel

private theorem box27758_2_gram26_run : box27758_2_gram25_left.bind (run row27758Orientation.signs 5 0x40969053607270915091) = box27758_2_gram26_run0 :=
  box27758_2_gram26_run0_eq

def box27758_2_gram26 : Tree 12 := .close 5 0x40969053607270915091
private theorem box27758_2_gram26_checked : box27758_2_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram26_run (by decide +kernel)

private def box27758_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram25_right.bind (run row27758Orientation.signs 20 0x10636172607270919741719021609740614076204096769461946094607270627091409197419031))).map Grid.toRows)
private def box27758_2_gram27_run0 : Option (Grid 12) := box27758_2_gram27_run0Rows.map Grid.ofRows
private theorem box27758_2_gram27_run0_eq : (box27758_2_gram25_right.bind (run row27758Orientation.signs 20 0x10636172607270919741719021609740614076204096769461946094607270627091409197419031)) = box27758_2_gram27_run0 := by decide +kernel

private theorem box27758_2_gram27_run : box27758_2_gram25_right.bind (run row27758Orientation.signs 20 0x10636172607270919741719021609740614076204096769461946094607270627091409197419031) = box27758_2_gram27_run0 :=
  box27758_2_gram27_run0_eq

def box27758_2_gram27 : Tree 12 := .close 20 0x10636172607270919741719021609740614076204096769461946094607270627091409197419031
private theorem box27758_2_gram27_checked : box27758_2_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram27_run (by decide +kernel)

def box27758_2_gram25 : Tree 12 := .split 34 0x7694719497649741762071949764706276206072706276949741719497647620607270627694705475919741719497647620705475919764762070547062759160949764 1 9 (105726792235183) box27758_2_gram26 box27758_2_gram27
private theorem box27758_2_gram25_checked : box27758_2_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram25_run box27758_2_gram25_left_eq box27758_2_gram25_right_eq box27758_2_gram26_checked box27758_2_gram27_checked

private theorem box27758_2_gram28_run : box27758_2_gram24_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram24_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram24_right

private def box27758_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram24_right 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27758_2_gram28_left : Option (Grid 12) := box27758_2_gram28_leftRows.map Grid.ofRows
private theorem box27758_2_gram28_left_eq : splitChild? row27758Orientation.signs box27758_2_gram24_right 0 0 1 9 (105726792235183) false = box27758_2_gram28_left := by decide +kernel

private def box27758_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram24_right 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27758_2_gram28_right : Option (Grid 12) := box27758_2_gram28_rightRows.map Grid.ofRows
private theorem box27758_2_gram28_right_eq : splitChild? row27758Orientation.signs box27758_2_gram24_right 0 0 1 9 (105726792235183) true = box27758_2_gram28_right := by decide +kernel

private def box27758_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram28_left.bind (run row27758Orientation.signs 32 0xa2818271a26187418490216061972197829692768695a1657694719461946574617497648593974176207594719460949764705490536072706275919540654076206094976470549053607270627591809197815341403176207694609470548193905375914391509197419541))).map Grid.toRows)
private def box27758_2_gram29_run0 : Option (Grid 12) := box27758_2_gram29_run0Rows.map Grid.ofRows
private theorem box27758_2_gram29_run0_eq : (box27758_2_gram28_left.bind (run row27758Orientation.signs 32 0xa2818271a26187418490216061972197829692768695a1657694719461946574617497648593974176207594719460949764705490536072706275919540654076206094976470549053607270627591809197815341403176207694609470548193905375914391509197419541)) = box27758_2_gram29_run0 := by decide +kernel

private def box27758_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram29_run0.bind (run row27758Orientation.signs 23 0xa2818271a26187418490216061972197829692768695a16576947194619465746174976485939741762075947194))).map Grid.toRows)
private def box27758_2_gram29_run32 : Option (Grid 12) := box27758_2_gram29_run32Rows.map Grid.ofRows
private theorem box27758_2_gram29_run32_eq : (box27758_2_gram29_run0.bind (run row27758Orientation.signs 23 0xa2818271a26187418490216061972197829692768695a16576947194619465746174976485939741762075947194)) = box27758_2_gram29_run32 := by decide +kernel

private theorem box27758_2_gram29_run : box27758_2_gram28_left.bind (run row27758Orientation.signs 55 0xa2818271a26187418490216061972197829692768695a1657694719461946574617497648593974176207594719460949764705490536072706275919540654076206094976470549053607270627591809197815341403176207694609470548193905375914391509197419541) = box27758_2_gram29_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0xa2818271a26187418490216061972197829692768695a1657694719461946574617497648593974176207594719460949764705490536072706275919540654076206094976470549053607270627591809197815341403176207694609470548193905375914391509197419541 box27758_2_gram29_run0_eq (box27758_2_gram29_run32_eq)

def box27758_2_gram29 : Tree 12 := .close 55 0xa2818271a26187418490216061972197829692768695a1657694719461946574617497648593974176207594719460949764705490536072706275919540654076206094976470549053607270627591809197815341403176207694609470548193905375914391509197419541
private theorem box27758_2_gram29_checked : box27758_2_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram29_run (by decide +kernel)

private def box27758_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram28_right.bind (run row27758Orientation.signs 28 0x526175917194657497647620705475919764706276206094b584705485939053759197815341403161947094849381934391509195419031))).map Grid.toRows)
private def box27758_2_gram30_run0 : Option (Grid 12) := box27758_2_gram30_run0Rows.map Grid.ofRows
private theorem box27758_2_gram30_run0_eq : (box27758_2_gram28_right.bind (run row27758Orientation.signs 28 0x526175917194657497647620705475919764706276206094b584705485939053759197815341403161947094849381934391509195419031)) = box27758_2_gram30_run0 := by decide +kernel

private theorem box27758_2_gram30_run : box27758_2_gram28_right.bind (run row27758Orientation.signs 28 0x526175917194657497647620705475919764706276206094b584705485939053759197815341403161947094849381934391509195419031) = box27758_2_gram30_run0 :=
  box27758_2_gram30_run0_eq

private def box27758_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram30_run0 0 0 4 6 (-78113990326432) false).map Grid.toRows)
private def box27758_2_gram30_left : Option (Grid 12) := box27758_2_gram30_leftRows.map Grid.ofRows
private theorem box27758_2_gram30_left_eq : splitChild? row27758Orientation.signs box27758_2_gram30_run0 0 0 4 6 (-78113990326432) false = box27758_2_gram30_left := by decide +kernel

private def box27758_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram30_run0 0 0 4 6 (-78113990326432) true).map Grid.toRows)
private def box27758_2_gram30_right : Option (Grid 12) := box27758_2_gram30_rightRows.map Grid.ofRows
private theorem box27758_2_gram30_right_eq : splitChild? row27758Orientation.signs box27758_2_gram30_run0 0 0 4 6 (-78113990326432) true = box27758_2_gram30_right := by decide +kernel

private def box27758_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram30_left.bind (run row27758Orientation.signs 19 0x918491549581845185baa861a841a4508695a1656574a062a461a0617620a165619460946574))).map Grid.toRows)
private def box27758_2_gram31_run0 : Option (Grid 12) := box27758_2_gram31_run0Rows.map Grid.ofRows
private theorem box27758_2_gram31_run0_eq : (box27758_2_gram30_left.bind (run row27758Orientation.signs 19 0x918491549581845185baa861a841a4508695a1656574a062a461a0617620a165619460946574)) = box27758_2_gram31_run0 := by decide +kernel

private theorem box27758_2_gram31_run : box27758_2_gram30_left.bind (run row27758Orientation.signs 19 0x918491549581845185baa861a841a4508695a1656574a062a461a0617620a165619460946574) = box27758_2_gram31_run0 :=
  box27758_2_gram31_run0_eq

def box27758_2_gram31 : Tree 12 := .close 19 0x918491549581845185baa861a841a4508695a1656574a062a461a0617620a165619460946574
private theorem box27758_2_gram31_checked : box27758_2_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram31_run (by decide +kernel)

private def box27758_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram30_right.bind (run row27758Orientation.signs 28 0x65a3a341a398a198a98686a5869565747632a841a950a4503250a165657473645273a062a461a0613250762052a6a1656194609465747364))).map Grid.toRows)
private def box27758_2_gram32_run0 : Option (Grid 12) := box27758_2_gram32_run0Rows.map Grid.ofRows
private theorem box27758_2_gram32_run0_eq : (box27758_2_gram30_right.bind (run row27758Orientation.signs 28 0x65a3a341a398a198a98686a5869565747632a841a950a4503250a165657473645273a062a461a0613250762052a6a1656194609465747364)) = box27758_2_gram32_run0 := by decide +kernel

private theorem box27758_2_gram32_run : box27758_2_gram30_right.bind (run row27758Orientation.signs 28 0x65a3a341a398a198a98686a5869565747632a841a950a4503250a165657473645273a062a461a0613250762052a6a1656194609465747364) = box27758_2_gram32_run0 :=
  box27758_2_gram32_run0_eq

def box27758_2_gram32 : Tree 12 := .close 28 0x65a3a341a398a198a98686a5869565747632a841a950a4503250a165657473645273a062a461a0613250762052a6a1656194609465747364
private theorem box27758_2_gram32_checked : box27758_2_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram32_run (by decide +kernel)

def box27758_2_gram30 : Tree 12 := .split 28 0x526175917194657497647620705475919764706276206094b584705485939053759197815341403161947094849381934391509195419031 4 6 (-78113990326432) box27758_2_gram31 box27758_2_gram32
private theorem box27758_2_gram30_checked : box27758_2_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram30_run box27758_2_gram30_left_eq box27758_2_gram30_right_eq box27758_2_gram31_checked box27758_2_gram32_checked

def box27758_2_gram28 : Tree 12 := .split 0 0x0 1 9 (105726792235183) box27758_2_gram29 box27758_2_gram30
private theorem box27758_2_gram28_checked : box27758_2_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram28_run box27758_2_gram28_left_eq box27758_2_gram28_right_eq box27758_2_gram29_checked box27758_2_gram30_checked

def box27758_2_gram24 : Tree 12 := .split 11 0x90539540905395409053534140314391509197419541 4 6 (-89639644920330) box27758_2_gram25 box27758_2_gram28
private theorem box27758_2_gram24_checked : box27758_2_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram24_run box27758_2_gram24_left_eq box27758_2_gram24_right_eq box27758_2_gram25_checked box27758_2_gram28_checked

def box27758_2_gram22 : Tree 12 := .split 0 0x0 1 9 (85892912510358) box27758_2_gram23 box27758_2_gram24
private theorem box27758_2_gram22_checked : box27758_2_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram22_run box27758_2_gram22_left_eq box27758_2_gram22_right_eq box27758_2_gram23_checked box27758_2_gram24_checked

private theorem box27758_2_gram33_run : box27758_2_gram21_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram21_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram21_right

private def box27758_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram21_right 0 0 1 9 (85892912510358) false).map Grid.toRows)
private def box27758_2_gram33_left : Option (Grid 12) := box27758_2_gram33_leftRows.map Grid.ofRows
private theorem box27758_2_gram33_left_eq : splitChild? row27758Orientation.signs box27758_2_gram21_right 0 0 1 9 (85892912510358) false = box27758_2_gram33_left := by decide +kernel

private def box27758_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram21_right 0 0 1 9 (85892912510358) true).map Grid.toRows)
private def box27758_2_gram33_right : Option (Grid 12) := box27758_2_gram33_rightRows.map Grid.ofRows
private theorem box27758_2_gram33_right_eq : splitChild? row27758Orientation.signs box27758_2_gram21_right 0 0 1 9 (85892912510358) true = box27758_2_gram33_right := by decide +kernel

private def box27758_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram33_left.bind (run row27758Orientation.signs 32 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a6659470548593659381938093609391539053a062a051a154a49553414031a9509540213060939053a062759143915091a051534140313270736470546093915390537591539143915091))).map Grid.toRows)
private def box27758_2_gram34_run0 : Option (Grid 12) := box27758_2_gram34_run0Rows.map Grid.ofRows
private theorem box27758_2_gram34_run0_eq : (box27758_2_gram33_left.bind (run row27758Orientation.signs 32 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a6659470548593659381938093609391539053a062a051a154a49553414031a9509540213060939053a062759143915091a051534140313270736470546093915390537591539143915091)) = box27758_2_gram34_run0 := by decide +kernel

private def box27758_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram34_run0.bind (run row27758Orientation.signs 32 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a665947054859365938193))).map Grid.toRows)
private def box27758_2_gram34_run32 : Option (Grid 12) := box27758_2_gram34_run32Rows.map Grid.ofRows
private theorem box27758_2_gram34_run32_eq : (box27758_2_gram34_run0.bind (run row27758Orientation.signs 32 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a665947054859365938193)) = box27758_2_gram34_run32 := by decide +kernel

private def box27758_2_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram34_run32.bind (run row27758Orientation.signs 3 0xa05132502130))).map Grid.toRows)
private def box27758_2_gram34_run64 : Option (Grid 12) := box27758_2_gram34_run64Rows.map Grid.ofRows
private theorem box27758_2_gram34_run64_eq : (box27758_2_gram34_run32.bind (run row27758Orientation.signs 3 0xa05132502130)) = box27758_2_gram34_run64 := by decide +kernel

private theorem box27758_2_gram34_run : box27758_2_gram33_left.bind (run row27758Orientation.signs 67 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a6659470548593659381938093609391539053a062a051a154a49553414031a9509540213060939053a062759143915091a051534140313270736470546093915390537591539143915091) = box27758_2_gram34_run64 :=
  run_from_eq row27758Orientation.signs 32 35 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a6659470548593659381938093609391539053a062a051a154a49553414031a9509540213060939053a062759143915091a051534140313270736470546093915390537591539143915091 box27758_2_gram34_run0_eq (run_from_eq row27758Orientation.signs 32 3 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a665947054859365938193 box27758_2_gram34_run32_eq (box27758_2_gram34_run64_eq))

private def box27758_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram34_run64 0 0 4 6 (-43537026544737) false).map Grid.toRows)
private def box27758_2_gram34_left : Option (Grid 12) := box27758_2_gram34_leftRows.map Grid.ofRows
private theorem box27758_2_gram34_left_eq : splitChild? row27758Orientation.signs box27758_2_gram34_run64 0 0 4 6 (-43537026544737) false = box27758_2_gram34_left := by decide +kernel

private def box27758_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram34_run64 0 0 4 6 (-43537026544737) true).map Grid.toRows)
private def box27758_2_gram34_right : Option (Grid 12) := box27758_2_gram34_rightRows.map Grid.ofRows
private theorem box27758_2_gram34_right_eq : splitChild? row27758Orientation.signs box27758_2_gram34_run64 0 0 4 6 (-43537026544737) true = box27758_2_gram34_right := by decide +kernel

private def box27758_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram34_left.bind (run row27758Orientation.signs 32 0xa89686a5a9656574765465a3a841a341a4507620a398a8967094a184a0849764a064a15470547591a950a450762070949764a062a051762086946094a154a450))).map Grid.toRows)
private def box27758_2_gram35_run0 : Option (Grid 12) := box27758_2_gram35_run0Rows.map Grid.ofRows
private theorem box27758_2_gram35_run0_eq : (box27758_2_gram34_left.bind (run row27758Orientation.signs 32 0xa89686a5a9656574765465a3a841a341a4507620a398a8967094a184a0849764a064a15470547591a950a450762070949764a062a051762086946094a154a450)) = box27758_2_gram35_run0 := by decide +kernel

private theorem box27758_2_gram35_run : box27758_2_gram34_left.bind (run row27758Orientation.signs 32 0xa89686a5a9656574765465a3a841a341a4507620a398a8967094a184a0849764a064a15470547591a950a450762070949764a062a051762086946094a154a450) = box27758_2_gram35_run0 :=
  box27758_2_gram35_run0_eq

def box27758_2_gram35 : Tree 12 := .close 32 0xa89686a5a9656574765465a3a841a341a4507620a398a8967094a184a0849764a064a15470547591a950a450762070949764a062a051762086946094a154a450
private theorem box27758_2_gram35_checked : box27758_2_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram35_run (by decide +kernel)

private def box27758_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram34_right.bind (run row27758Orientation.signs 17 0x65a3a352a34132505210a398a19852a6a896a296a98686946594a950925021305210))).map Grid.toRows)
private def box27758_2_gram36_run0 : Option (Grid 12) := box27758_2_gram36_run0Rows.map Grid.ofRows
private theorem box27758_2_gram36_run0_eq : (box27758_2_gram34_right.bind (run row27758Orientation.signs 17 0x65a3a352a34132505210a398a19852a6a896a296a98686946594a950925021305210)) = box27758_2_gram36_run0 := by decide +kernel

private theorem box27758_2_gram36_run : box27758_2_gram34_right.bind (run row27758Orientation.signs 17 0x65a3a352a34132505210a398a19852a6a896a296a98686946594a950925021305210) = box27758_2_gram36_run0 :=
  box27758_2_gram36_run0_eq

def box27758_2_gram36 : Tree 12 := .close 17 0x65a3a352a34132505210a398a19852a6a896a296a98686946594a950925021305210
private theorem box27758_2_gram36_checked : box27758_2_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram36_run (by decide +kernel)

def box27758_2_gram34 : Tree 12 := .split 67 0xa051325021305210a896a1548490a950a450325021305210a051534140313250213052a686946594a154a062439180915091a45032509540521052a6659470548593659381938093609391539053a062a051a154a49553414031a9509540213060939053a062759143915091a051534140313270736470546093915390537591539143915091 4 6 (-43537026544737) box27758_2_gram35 box27758_2_gram36
private theorem box27758_2_gram34_checked : box27758_2_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram34_run box27758_2_gram34_left_eq box27758_2_gram34_right_eq box27758_2_gram35_checked box27758_2_gram36_checked

private def box27758_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram33_right.bind (run row27758Orientation.signs 9 0x605360946593534140315210619443915091))).map Grid.toRows)
private def box27758_2_gram37_run0 : Option (Grid 12) := box27758_2_gram37_run0Rows.map Grid.ofRows
private theorem box27758_2_gram37_run0_eq : (box27758_2_gram33_right.bind (run row27758Orientation.signs 9 0x605360946593534140315210619443915091)) = box27758_2_gram37_run0 := by decide +kernel

private theorem box27758_2_gram37_run : box27758_2_gram33_right.bind (run row27758Orientation.signs 9 0x605360946593534140315210619443915091) = box27758_2_gram37_run0 :=
  box27758_2_gram37_run0_eq

private def box27758_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram37_run0 0 0 4 6 (-43537026544737) false).map Grid.toRows)
private def box27758_2_gram37_left : Option (Grid 12) := box27758_2_gram37_leftRows.map Grid.ofRows
private theorem box27758_2_gram37_left_eq : splitChild? row27758Orientation.signs box27758_2_gram37_run0 0 0 4 6 (-43537026544737) false = box27758_2_gram37_left := by decide +kernel

private def box27758_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram37_run0 0 0 4 6 (-43537026544737) true).map Grid.toRows)
private def box27758_2_gram37_right : Option (Grid 12) := box27758_2_gram37_rightRows.map Grid.ofRows
private theorem box27758_2_gram37_right_eq : splitChild? row27758Orientation.signs box27758_2_gram37_run0 0 0 4 6 (-43537026544737) true = box27758_2_gram37_right := by decide +kernel

private def box27758_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram37_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_2_gram38_run0 : Option (Grid 12) := box27758_2_gram38_run0Rows.map Grid.ofRows
private theorem box27758_2_gram38_run0_eq : (box27758_2_gram37_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_2_gram38_run0 := by decide +kernel

private theorem box27758_2_gram38_run : box27758_2_gram37_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_2_gram38_run0 :=
  box27758_2_gram38_run0_eq

private def box27758_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram38_run0 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27758_2_gram38_left : Option (Grid 12) := box27758_2_gram38_leftRows.map Grid.ofRows
private theorem box27758_2_gram38_left_eq : splitChild? row27758Orientation.signs box27758_2_gram38_run0 0 0 1 9 (105726792235183) false = box27758_2_gram38_left := by decide +kernel

private def box27758_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram38_run0 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27758_2_gram38_right : Option (Grid 12) := box27758_2_gram38_rightRows.map Grid.ofRows
private theorem box27758_2_gram38_right_eq : splitChild? row27758Orientation.signs box27758_2_gram38_run0 0 0 1 9 (105726792235183) true = box27758_2_gram38_right := by decide +kernel

private def box27758_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram38_left.bind (run row27758Orientation.signs 32 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062763280913250619852a6a49586946094736490539540654076207094609470546593905375918491978153414031954052106194819390534391509197419541))).map Grid.toRows)
private def box27758_2_gram39_run0 : Option (Grid 12) := box27758_2_gram39_run0Rows.map Grid.ofRows
private theorem box27758_2_gram39_run0_eq : (box27758_2_gram38_left.bind (run row27758Orientation.signs 32 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062763280913250619852a6a49586946094736490539540654076207094609470546593905375918491978153414031954052106194819390534391509197419541)) = box27758_2_gram39_run0 := by decide +kernel

private def box27758_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram39_run0.bind (run row27758Orientation.signs 32 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062))).map Grid.toRows)
private def box27758_2_gram39_run32 : Option (Grid 12) := box27758_2_gram39_run32Rows.map Grid.ofRows
private theorem box27758_2_gram39_run32_eq : (box27758_2_gram39_run0.bind (run row27758Orientation.signs 32 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062)) = box27758_2_gram39_run32 := by decide +kernel

private def box27758_2_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram39_run32.bind (run row27758Orientation.signs 8 0x50a6a096a98686a560a5a085a0846574))).map Grid.toRows)
private def box27758_2_gram39_run64 : Option (Grid 12) := box27758_2_gram39_run64Rows.map Grid.ofRows
private theorem box27758_2_gram39_run64_eq : (box27758_2_gram39_run32.bind (run row27758Orientation.signs 8 0x50a6a096a98686a560a5a085a0846574)) = box27758_2_gram39_run64 := by decide +kernel

private theorem box27758_2_gram39_run : box27758_2_gram38_left.bind (run row27758Orientation.signs 72 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062763280913250619852a6a49586946094736490539540654076207094609470546593905375918491978153414031954052106194819390534391509197419541) = box27758_2_gram39_run64 :=
  run_from_eq row27758Orientation.signs 32 40 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062763280913250619852a6a49586946094736490539540654076207094609470546593905375918491978153414031954052106194819390534391509197419541 box27758_2_gram39_run0_eq (run_from_eq row27758Orientation.signs 32 8 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062 box27758_2_gram39_run32_eq (box27758_2_gram39_run64_eq))

def box27758_2_gram39 : Tree 12 := .close 72 0x50a6a096a98686a560a5a085a0846574a0647632a051a841a450325052a6a1656574736452637632a0513250619852a68695a1656574736452637632759185418490325097647364859352735263a062763280913250619852a6a49586946094736490539540654076207094609470546593905375918491978153414031954052106194819390534391509197419541
private theorem box27758_2_gram39_checked : box27758_2_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram39_run (by decide +kernel)

private def box27758_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram38_right.bind (run row27758Orientation.signs 32 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a1657364a062763232506540762052a673647054605352616540762070946094b5847584618485936593905353415041403186947394619484938193439150919541))).map Grid.toRows)
private def box27758_2_gram40_run0 : Option (Grid 12) := box27758_2_gram40_run0Rows.map Grid.ofRows
private theorem box27758_2_gram40_run0_eq : (box27758_2_gram38_right.bind (run row27758Orientation.signs 32 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a1657364a062763232506540762052a673647054605352616540762070946094b5847584618485936593905353415041403186947394619484938193439150919541)) = box27758_2_gram40_run0 := by decide +kernel

private def box27758_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram40_run0.bind (run row27758Orientation.signs 32 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a165))).map Grid.toRows)
private def box27758_2_gram40_run32 : Option (Grid 12) := box27758_2_gram40_run32Rows.map Grid.ofRows
private theorem box27758_2_gram40_run32_eq : (box27758_2_gram40_run0.bind (run row27758Orientation.signs 32 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a165)) = box27758_2_gram40_run32 := by decide +kernel

private def box27758_2_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram40_run32.bind (run row27758Orientation.signs 4 0xa2965273a0618296))).map Grid.toRows)
private def box27758_2_gram40_run64 : Option (Grid 12) := box27758_2_gram40_run64Rows.map Grid.ofRows
private theorem box27758_2_gram40_run64_eq : (box27758_2_gram40_run32.bind (run row27758Orientation.signs 4 0xa2965273a0618296)) = box27758_2_gram40_run64 := by decide +kernel

private theorem box27758_2_gram40_run : box27758_2_gram38_right.bind (run row27758Orientation.signs 68 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a1657364a062763232506540762052a673647054605352616540762070946094b5847584618485936593905353415041403186947394619484938193439150919541) = box27758_2_gram40_run64 :=
  run_from_eq row27758Orientation.signs 32 36 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a1657364a062763232506540762052a673647054605352616540762070946094b5847584618485936593905353415041403186947394619484938193439150919541 box27758_2_gram40_run0_eq (run_from_eq row27758Orientation.signs 32 4 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a165 box27758_2_gram40_run32_eq (box27758_2_gram40_run64_eq))

private def box27758_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram40_run64 0 0 4 6 (-55062681138635) false).map Grid.toRows)
private def box27758_2_gram40_left : Option (Grid 12) := box27758_2_gram40_leftRows.map Grid.ofRows
private theorem box27758_2_gram40_left_eq : splitChild? row27758Orientation.signs box27758_2_gram40_run64 0 0 4 6 (-55062681138635) false = box27758_2_gram40_left := by decide +kernel

private def box27758_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram40_run64 0 0 4 6 (-55062681138635) true).map Grid.toRows)
private def box27758_2_gram40_right : Option (Grid 12) := box27758_2_gram40_rightRows.map Grid.ofRows
private theorem box27758_2_gram40_right_eq : splitChild? row27758Orientation.signs box27758_2_gram40_run64 0 0 4 6 (-55062681138635) true = box27758_2_gram40_right := by decide +kernel

private def box27758_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram40_left.bind (run row27758Orientation.signs 17 0x85a686a565747632a861a841a450325085ba52a6a896a495a165619465747364a950))).map Grid.toRows)
private def box27758_2_gram41_run0 : Option (Grid 12) := box27758_2_gram41_run0Rows.map Grid.ofRows
private theorem box27758_2_gram41_run0_eq : (box27758_2_gram40_left.bind (run row27758Orientation.signs 17 0x85a686a565747632a861a841a450325085ba52a6a896a495a165619465747364a950)) = box27758_2_gram41_run0 := by decide +kernel

private theorem box27758_2_gram41_run : box27758_2_gram40_left.bind (run row27758Orientation.signs 17 0x85a686a565747632a861a841a450325085ba52a6a896a495a165619465747364a950) = box27758_2_gram41_run0 :=
  box27758_2_gram41_run0_eq

def box27758_2_gram41 : Tree 12 := .close 17 0x85a686a565747632a861a841a450325085ba52a6a896a495a165619465747364a950
private theorem box27758_2_gram41_checked : box27758_2_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram41_run (by decide +kernel)

private def box27758_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram40_right.bind (run row27758Orientation.signs 28 0x605465a3a352a381a8615341504140313250a39852a6a8964396a296a986a16586946394619460946184657492537632a821a95032502130))).map Grid.toRows)
private def box27758_2_gram42_run0 : Option (Grid 12) := box27758_2_gram42_run0Rows.map Grid.ofRows
private theorem box27758_2_gram42_run0_eq : (box27758_2_gram40_right.bind (run row27758Orientation.signs 28 0x605465a3a352a381a8615341504140313250a39852a6a8964396a296a986a16586946394619460946184657492537632a821a95032502130)) = box27758_2_gram42_run0 := by decide +kernel

private theorem box27758_2_gram42_run : box27758_2_gram40_right.bind (run row27758Orientation.signs 28 0x605465a3a352a381a8615341504140313250a39852a6a8964396a296a986a16586946394619460946184657492537632a821a95032502130) = box27758_2_gram42_run0 :=
  box27758_2_gram42_run0_eq

def box27758_2_gram42 : Tree 12 := .close 28 0x605465a3a352a381a8615341504140313250a39852a6a8964396a296a986a16586946394619460946184657492537632a821a95032502130
private theorem box27758_2_gram42_checked : box27758_2_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram42_run (by decide +kernel)

def box27758_2_gram40 : Tree 12 := .split 68 0xa2965273a0618296a165657492537632759132507364527352637632325073645273763232509764736452737632325073645273763273647632a95073647632a061325052a6a1657364a062763232506540762052a673647054605352616540762070946094b5847584618485936593905353415041403186947394619484938193439150919541 4 6 (-55062681138635) box27758_2_gram41 box27758_2_gram42
private theorem box27758_2_gram40_checked : box27758_2_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram40_run box27758_2_gram40_left_eq box27758_2_gram40_right_eq box27758_2_gram41_checked box27758_2_gram42_checked

def box27758_2_gram38 : Tree 12 := .split 1 0x9764 1 9 (105726792235183) box27758_2_gram39 box27758_2_gram40
private theorem box27758_2_gram38_checked : box27758_2_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram38_run box27758_2_gram38_left_eq box27758_2_gram38_right_eq box27758_2_gram39_checked box27758_2_gram40_checked

private def box27758_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram37_right.bind (run row27758Orientation.signs 23 0x736432505263325052a65210654021307620732070946094659390536053534150414031325052a6439697646540))).map Grid.toRows)
private def box27758_2_gram43_run0 : Option (Grid 12) := box27758_2_gram43_run0Rows.map Grid.ofRows
private theorem box27758_2_gram43_run0_eq : (box27758_2_gram37_right.bind (run row27758Orientation.signs 23 0x736432505263325052a65210654021307620732070946094659390536053534150414031325052a6439697646540)) = box27758_2_gram43_run0 := by decide +kernel

private theorem box27758_2_gram43_run : box27758_2_gram37_right.bind (run row27758Orientation.signs 23 0x736432505263325052a65210654021307620732070946094659390536053534150414031325052a6439697646540) = box27758_2_gram43_run0 :=
  box27758_2_gram43_run0_eq

private def box27758_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram43_run0 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27758_2_gram43_left : Option (Grid 12) := box27758_2_gram43_leftRows.map Grid.ofRows
private theorem box27758_2_gram43_left_eq : splitChild? row27758Orientation.signs box27758_2_gram43_run0 0 0 1 9 (105726792235183) false = box27758_2_gram43_left := by decide +kernel

private def box27758_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram43_run0 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27758_2_gram43_right : Option (Grid 12) := box27758_2_gram43_rightRows.map Grid.ofRows
private theorem box27758_2_gram43_right_eq : splitChild? row27758Orientation.signs box27758_2_gram43_run0 0 0 1 9 (105726792235183) true = box27758_2_gram43_right := by decide +kernel

private def box27758_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram43_left.bind (run row27758Orientation.signs 32 0x539885a686946574859375637632a821849032509540213052a6a2968296a16586947364659352639253905376328491809153414031925032509540654061988694639473648193609390537632439150919541))).map Grid.toRows)
private def box27758_2_gram44_run0 : Option (Grid 12) := box27758_2_gram44_run0Rows.map Grid.ofRows
private theorem box27758_2_gram44_run0_eq : (box27758_2_gram43_left.bind (run row27758Orientation.signs 32 0x539885a686946574859375637632a821849032509540213052a6a2968296a16586947364659352639253905376328491809153414031925032509540654061988694639473648193609390537632439150919541)) = box27758_2_gram44_run0 := by decide +kernel

private def box27758_2_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram44_run0.bind (run row27758Orientation.signs 10 0x539885a686946574859375637632a82184903250))).map Grid.toRows)
private def box27758_2_gram44_run32 : Option (Grid 12) := box27758_2_gram44_run32Rows.map Grid.ofRows
private theorem box27758_2_gram44_run32_eq : (box27758_2_gram44_run0.bind (run row27758Orientation.signs 10 0x539885a686946574859375637632a82184903250)) = box27758_2_gram44_run32 := by decide +kernel

private theorem box27758_2_gram44_run : box27758_2_gram43_left.bind (run row27758Orientation.signs 42 0x539885a686946574859375637632a821849032509540213052a6a2968296a16586947364659352639253905376328491809153414031925032509540654061988694639473648193609390537632439150919541) = box27758_2_gram44_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x539885a686946574859375637632a821849032509540213052a6a2968296a16586947364659352639253905376328491809153414031925032509540654061988694639473648193609390537632439150919541 box27758_2_gram44_run0_eq (box27758_2_gram44_run32_eq)

def box27758_2_gram44 : Tree 12 := .close 42 0x539885a686946574859375637632a821849032509540213052a6a2968296a16586947364659352639253905376328491809153414031925032509540654061988694639473648193609390537632439150919541
private theorem box27758_2_gram44_checked : box27758_2_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram44_run (by decide +kernel)

private def box27758_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram43_right.bind (run row27758Orientation.signs 10 0x539885a6a8968694859365938493539143919541))).map Grid.toRows)
private def box27758_2_gram45_run0 : Option (Grid 12) := box27758_2_gram45_run0Rows.map Grid.ofRows
private theorem box27758_2_gram45_run0_eq : (box27758_2_gram43_right.bind (run row27758Orientation.signs 10 0x539885a6a8968694859365938493539143919541)) = box27758_2_gram45_run0 := by decide +kernel

private theorem box27758_2_gram45_run : box27758_2_gram43_right.bind (run row27758Orientation.signs 10 0x539885a6a8968694859365938493539143919541) = box27758_2_gram45_run0 :=
  box27758_2_gram45_run0_eq

def box27758_2_gram45 : Tree 12 := .close 10 0x539885a6a8968694859365938493539143919541
private theorem box27758_2_gram45_checked : box27758_2_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram45_run (by decide +kernel)

def box27758_2_gram43 : Tree 12 := .split 23 0x736432505263325052a65210654021307620732070946094659390536053534150414031325052a6439697646540 1 9 (105726792235183) box27758_2_gram44 box27758_2_gram45
private theorem box27758_2_gram43_checked : box27758_2_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram43_run box27758_2_gram43_left_eq box27758_2_gram43_right_eq box27758_2_gram44_checked box27758_2_gram45_checked

def box27758_2_gram37 : Tree 12 := .split 9 0x605360946593534140315210619443915091 4 6 (-43537026544737) box27758_2_gram38 box27758_2_gram43
private theorem box27758_2_gram37_checked : box27758_2_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram37_run box27758_2_gram37_left_eq box27758_2_gram37_right_eq box27758_2_gram38_checked box27758_2_gram43_checked

def box27758_2_gram33 : Tree 12 := .split 0 0x0 1 9 (85892912510358) box27758_2_gram34 box27758_2_gram37
private theorem box27758_2_gram33_checked : box27758_2_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram33_run box27758_2_gram33_left_eq box27758_2_gram33_right_eq box27758_2_gram34_checked box27758_2_gram37_checked

def box27758_2_gram21 : Tree 12 := .split 0 0x0 4 6 (-66588335732533) box27758_2_gram22 box27758_2_gram33
theorem box27758_2_gram21_checked : box27758_2_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram21_run box27758_2_gram21_left_eq box27758_2_gram21_right_eq box27758_2_gram22_checked box27758_2_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
