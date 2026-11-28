module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_10_gram16_run : box27679_10_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram15_left

private def box27679_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram15_left 0 0 3 4 (91510121394203) false).map Grid.toRows)
private def box27679_10_gram16_left : Option (Grid 12) := box27679_10_gram16_leftRows.map Grid.ofRows
private theorem box27679_10_gram16_left_eq : splitChild? row27679Orientation.signs box27679_10_gram15_left 0 0 3 4 (91510121394203) false = box27679_10_gram16_left := by decide +kernel

private def box27679_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram15_left 0 0 3 4 (91510121394203) true).map Grid.toRows)
private def box27679_10_gram16_right : Option (Grid 12) := box27679_10_gram16_rightRows.map Grid.ofRows
private theorem box27679_10_gram16_right_eq : splitChild? row27679Orientation.signs box27679_10_gram15_left 0 0 3 4 (91510121394203) true = box27679_10_gram16_right := by decide +kernel

private def box27679_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram16_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_10_gram17_run0 : Option (Grid 12) := box27679_10_gram17_run0Rows.map Grid.ofRows
private theorem box27679_10_gram17_run0_eq : (box27679_10_gram16_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_10_gram17_run0 := by decide +kernel

private theorem box27679_10_gram17_run : box27679_10_gram16_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_10_gram17_run0 :=
  box27679_10_gram17_run0_eq

def box27679_10_gram17 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_10_gram17_checked : box27679_10_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram17_run (by decide +kernel)

private theorem box27679_10_gram18_run : box27679_10_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram16_right

private def box27679_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram16_right 0 0 1 7 (-80078080064924) false).map Grid.toRows)
private def box27679_10_gram18_left : Option (Grid 12) := box27679_10_gram18_leftRows.map Grid.ofRows
private theorem box27679_10_gram18_left_eq : splitChild? row27679Orientation.signs box27679_10_gram16_right 0 0 1 7 (-80078080064924) false = box27679_10_gram18_left := by decide +kernel

private def box27679_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram16_right 0 0 1 7 (-80078080064924) true).map Grid.toRows)
private def box27679_10_gram18_right : Option (Grid 12) := box27679_10_gram18_rightRows.map Grid.ofRows
private theorem box27679_10_gram18_right_eq : splitChild? row27679Orientation.signs box27679_10_gram16_right 0 0 1 7 (-80078080064924) true = box27679_10_gram18_right := by decide +kernel

private def box27679_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram18_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_10_gram19_run0 : Option (Grid 12) := box27679_10_gram19_run0Rows.map Grid.ofRows
private theorem box27679_10_gram19_run0_eq : (box27679_10_gram18_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_10_gram19_run0 := by decide +kernel

private theorem box27679_10_gram19_run : box27679_10_gram18_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_10_gram19_run0 :=
  box27679_10_gram19_run0_eq

private def box27679_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram19_run0 0 0 3 4 (109212038486390) false).map Grid.toRows)
private def box27679_10_gram19_left : Option (Grid 12) := box27679_10_gram19_leftRows.map Grid.ofRows
private theorem box27679_10_gram19_left_eq : splitChild? row27679Orientation.signs box27679_10_gram19_run0 0 0 3 4 (109212038486390) false = box27679_10_gram19_left := by decide +kernel

private def box27679_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram19_run0 0 0 3 4 (109212038486390) true).map Grid.toRows)
private def box27679_10_gram19_right : Option (Grid 12) := box27679_10_gram19_rightRows.map Grid.ofRows
private theorem box27679_10_gram19_right_eq : splitChild? row27679Orientation.signs box27679_10_gram19_run0 0 0 3 4 (109212038486390) true = box27679_10_gram19_right := by decide +kernel

private def box27679_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram19_left.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a451a187a175a865819375639843864385438471547186b963b985a7a897a695b3646493819375639843b64397419541984086406094b384865391438043854175417341643154314031))).map Grid.toRows)
private def box27679_10_gram20_run0 : Option (Grid 12) := box27679_10_gram20_run0Rows.map Grid.ofRows
private theorem box27679_10_gram20_run0_eq : (box27679_10_gram19_left.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a451a187a175a865819375639843864385438471547186b963b985a7a897a695b3646493819375639843b64397419541984086406094b384865391438043854175417341643154314031)) = box27679_10_gram20_run0 := by decide +kernel

private def box27679_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram20_run0.bind (run row27679Orientation.signs 9 0xa175a17475a1a471a451a187a175a8658193))).map Grid.toRows)
private def box27679_10_gram20_run32 : Option (Grid 12) := box27679_10_gram20_run32Rows.map Grid.ofRows
private theorem box27679_10_gram20_run32_eq : (box27679_10_gram20_run0.bind (run row27679Orientation.signs 9 0xa175a17475a1a471a451a187a175a8658193)) = box27679_10_gram20_run32 := by decide +kernel

private theorem box27679_10_gram20_run : box27679_10_gram19_left.bind (run row27679Orientation.signs 41 0xa175a17475a1a471a451a187a175a865819375639843864385438471547186b963b985a7a897a695b3646493819375639843b64397419541984086406094b384865391438043854175417341643154314031) = box27679_10_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa175a17475a1a471a451a187a175a865819375639843864385438471547186b963b985a7a897a695b3646493819375639843b64397419541984086406094b384865391438043854175417341643154314031 box27679_10_gram20_run0_eq (box27679_10_gram20_run32_eq)

def box27679_10_gram20 : Tree 12 := .close 41 0xa175a17475a1a471a451a187a175a865819375639843864385438471547186b963b985a7a897a695b3646493819375639843b64397419541984086406094b384865391438043854175417341643154314031
private theorem box27679_10_gram20_checked : box27679_10_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram20_run (by decide +kernel)

private def box27679_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram19_right.bind (run row27679Orientation.signs 5 0xb193b384914390434031))).map Grid.toRows)
private def box27679_10_gram21_run0 : Option (Grid 12) := box27679_10_gram21_run0Rows.map Grid.ofRows
private theorem box27679_10_gram21_run0_eq : (box27679_10_gram19_right.bind (run row27679Orientation.signs 5 0xb193b384914390434031)) = box27679_10_gram21_run0 := by decide +kernel

private theorem box27679_10_gram21_run : box27679_10_gram19_right.bind (run row27679Orientation.signs 5 0xb193b384914390434031) = box27679_10_gram21_run0 :=
  box27679_10_gram21_run0_eq

private def box27679_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram21_run0 0 0 1 7 (-89356806931703) false).map Grid.toRows)
private def box27679_10_gram21_left : Option (Grid 12) := box27679_10_gram21_leftRows.map Grid.ofRows
private theorem box27679_10_gram21_left_eq : splitChild? row27679Orientation.signs box27679_10_gram21_run0 0 0 1 7 (-89356806931703) false = box27679_10_gram21_left := by decide +kernel

private def box27679_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram21_run0 0 0 1 7 (-89356806931703) true).map Grid.toRows)
private def box27679_10_gram21_right : Option (Grid 12) := box27679_10_gram21_rightRows.map Grid.ofRows
private theorem box27679_10_gram21_right_eq : splitChild? row27679Orientation.signs box27679_10_gram21_run0 0 0 1 7 (-89356806931703) true = box27679_10_gram21_right := by decide +kernel

private def box27679_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram21_left.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a451a187a1758193984375818471a8b785a7a8978193756398438543b7818471b184819398438471854153418193984384715471819398408471819398408073756380439741754173417041))).map Grid.toRows)
private def box27679_10_gram22_run0 : Option (Grid 12) := box27679_10_gram22_run0Rows.map Grid.ofRows
private theorem box27679_10_gram22_run0_eq : (box27679_10_gram21_left.bind (run row27679Orientation.signs 32 0xa175a17475a1a471a451a187a1758193984375818471a8b785a7a8978193756398438543b7818471b184819398438471854153418193984384715471819398408471819398408073756380439741754173417041)) = box27679_10_gram22_run0 := by decide +kernel

private def box27679_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram22_run0.bind (run row27679Orientation.signs 10 0xa175a17475a1a471a451a187a175819398437581))).map Grid.toRows)
private def box27679_10_gram22_run32 : Option (Grid 12) := box27679_10_gram22_run32Rows.map Grid.ofRows
private theorem box27679_10_gram22_run32_eq : (box27679_10_gram22_run0.bind (run row27679Orientation.signs 10 0xa175a17475a1a471a451a187a175819398437581)) = box27679_10_gram22_run32 := by decide +kernel

private theorem box27679_10_gram22_run : box27679_10_gram21_left.bind (run row27679Orientation.signs 42 0xa175a17475a1a471a451a187a1758193984375818471a8b785a7a8978193756398438543b7818471b184819398438471854153418193984384715471819398408471819398408073756380439741754173417041) = box27679_10_gram22_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0xa175a17475a1a471a451a187a1758193984375818471a8b785a7a8978193756398438543b7818471b184819398438471854153418193984384715471819398408471819398408073756380439741754173417041 box27679_10_gram22_run0_eq (box27679_10_gram22_run32_eq)

def box27679_10_gram22 : Tree 12 := .close 42 0xa175a17475a1a471a451a187a1758193984375818471a8b785a7a8978193756398438543b7818471b184819398438471854153418193984384715471819398408471819398408073756380439741754173417041
private theorem box27679_10_gram22_checked : box27679_10_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram22_run (by decide +kernel)

private def box27679_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram21_right.bind (run row27679Orientation.signs 11 0x3210a897984021303210807380433271974173417041))).map Grid.toRows)
private def box27679_10_gram23_run0 : Option (Grid 12) := box27679_10_gram23_run0Rows.map Grid.ofRows
private theorem box27679_10_gram23_run0_eq : (box27679_10_gram21_right.bind (run row27679Orientation.signs 11 0x3210a897984021303210807380433271974173417041)) = box27679_10_gram23_run0 := by decide +kernel

private theorem box27679_10_gram23_run : box27679_10_gram21_right.bind (run row27679Orientation.signs 11 0x3210a897984021303210807380433271974173417041) = box27679_10_gram23_run0 :=
  box27679_10_gram23_run0_eq

private def box27679_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram23_run0 0 0 3 4 (118062997032484) false).map Grid.toRows)
private def box27679_10_gram23_left : Option (Grid 12) := box27679_10_gram23_leftRows.map Grid.ofRows
private theorem box27679_10_gram23_left_eq : splitChild? row27679Orientation.signs box27679_10_gram23_run0 0 0 3 4 (118062997032484) false = box27679_10_gram23_left := by decide +kernel

private def box27679_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram23_run0 0 0 3 4 (118062997032484) true).map Grid.toRows)
private def box27679_10_gram23_right : Option (Grid 12) := box27679_10_gram23_rightRows.map Grid.ofRows
private theorem box27679_10_gram23_right_eq : splitChild? row27679Orientation.signs box27679_10_gram23_run0 0 0 3 4 (118062997032484) true = box27679_10_gram23_right := by decide +kernel

private def box27679_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram23_left.bind (run row27679Orientation.signs 29 0x75a1a187a895a17575a38193a973984375819571857184718531a821213085a7a897a397a387a175819382737563984391433271754173415431))).map Grid.toRows)
private def box27679_10_gram24_run0 : Option (Grid 12) := box27679_10_gram24_run0Rows.map Grid.ofRows
private theorem box27679_10_gram24_run0_eq : (box27679_10_gram23_left.bind (run row27679Orientation.signs 29 0x75a1a187a895a17575a38193a973984375819571857184718531a821213085a7a897a397a387a175819382737563984391433271754173415431)) = box27679_10_gram24_run0 := by decide +kernel

private theorem box27679_10_gram24_run : box27679_10_gram23_left.bind (run row27679Orientation.signs 29 0x75a1a187a895a17575a38193a973984375819571857184718531a821213085a7a897a397a387a175819382737563984391433271754173415431) = box27679_10_gram24_run0 :=
  box27679_10_gram24_run0_eq

def box27679_10_gram24 : Tree 12 := .close 29 0x75a1a187a895a17575a38193a973984375819571857184718531a821213085a7a897a397a387a175819382737563984391433271754173415431
private theorem box27679_10_gram24_checked : box27679_10_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram24_run (by decide +kernel)

private def box27679_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram23_right.bind (run row27679Orientation.signs 25 0x71a5a1757581854185baa18781939843b5718471a8b7b184819375639843b7818471b1938193987398439871974191437341))).map Grid.toRows)
private def box27679_10_gram25_run0 : Option (Grid 12) := box27679_10_gram25_run0Rows.map Grid.ofRows
private theorem box27679_10_gram25_run0_eq : (box27679_10_gram23_right.bind (run row27679Orientation.signs 25 0x71a5a1757581854185baa18781939843b5718471a8b7b184819375639843b7818471b1938193987398439871974191437341)) = box27679_10_gram25_run0 := by decide +kernel

private theorem box27679_10_gram25_run : box27679_10_gram23_right.bind (run row27679Orientation.signs 25 0x71a5a1757581854185baa18781939843b5718471a8b7b184819375639843b7818471b1938193987398439871974191437341) = box27679_10_gram25_run0 :=
  box27679_10_gram25_run0_eq

def box27679_10_gram25 : Tree 12 := .close 25 0x71a5a1757581854185baa18781939843b5718471a8b7b184819375639843b7818471b1938193987398439871974191437341
private theorem box27679_10_gram25_checked : box27679_10_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram25_run (by decide +kernel)

def box27679_10_gram23 : Tree 12 := .split 11 0x3210a897984021303210807380433271974173417041 3 4 (118062997032484) box27679_10_gram24 box27679_10_gram25
private theorem box27679_10_gram23_checked : box27679_10_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram23_run box27679_10_gram23_left_eq box27679_10_gram23_right_eq box27679_10_gram24_checked box27679_10_gram25_checked

def box27679_10_gram21 : Tree 12 := .split 5 0xb193b384914390434031 1 7 (-89356806931703) box27679_10_gram22 box27679_10_gram23
private theorem box27679_10_gram21_checked : box27679_10_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram21_run box27679_10_gram21_left_eq box27679_10_gram21_right_eq box27679_10_gram22_checked box27679_10_gram23_checked

def box27679_10_gram19 : Tree 12 := .split 1 0x7541 3 4 (109212038486390) box27679_10_gram20 box27679_10_gram21
private theorem box27679_10_gram19_checked : box27679_10_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram19_run box27679_10_gram19_left_eq box27679_10_gram19_right_eq box27679_10_gram20_checked box27679_10_gram21_checked

private theorem box27679_10_gram26_run : box27679_10_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram18_right

private def box27679_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram18_right 0 0 3 4 (109212038486390) false).map Grid.toRows)
private def box27679_10_gram26_left : Option (Grid 12) := box27679_10_gram26_leftRows.map Grid.ofRows
private theorem box27679_10_gram26_left_eq : splitChild? row27679Orientation.signs box27679_10_gram18_right 0 0 3 4 (109212038486390) false = box27679_10_gram26_left := by decide +kernel

private def box27679_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram18_right 0 0 3 4 (109212038486390) true).map Grid.toRows)
private def box27679_10_gram26_right : Option (Grid 12) := box27679_10_gram26_rightRows.map Grid.ofRows
private theorem box27679_10_gram26_right_eq : splitChild? row27679Orientation.signs box27679_10_gram18_right 0 0 3 4 (109212038486390) true = box27679_10_gram26_right := by decide +kernel

private def box27679_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram26_left.bind (run row27679Orientation.signs 32 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b761946094b364b59364938543b78163b9b36464935493b19381939843b643957197419840851063b9b384b3646493b64391438043504375417341643154314031))).map Grid.toRows)
private def box27679_10_gram27_run0 : Option (Grid 12) := box27679_10_gram27_run0Rows.map Grid.ofRows
private theorem box27679_10_gram27_run0_eq : (box27679_10_gram26_left.bind (run row27679Orientation.signs 32 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b761946094b364b59364938543b78163b9b36464935493b19381939843b643957197419840851063b9b384b3646493b64391438043504375417341643154314031)) = box27679_10_gram27_run0 := by decide +kernel

private def box27679_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram27_run0.bind (run row27679Orientation.signs 29 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b7))).map Grid.toRows)
private def box27679_10_gram27_run32 : Option (Grid 12) := box27679_10_gram27_run32Rows.map Grid.ofRows
private theorem box27679_10_gram27_run32_eq : (box27679_10_gram27_run0.bind (run row27679Orientation.signs 29 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b7)) = box27679_10_gram27_run32 := by decide +kernel

private theorem box27679_10_gram27_run : box27679_10_gram26_left.bind (run row27679Orientation.signs 61 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b761946094b364b59364938543b78163b9b36464935493b19381939843b643957197419840851063b9b384b3646493b64391438043504375417341643154314031) = box27679_10_gram27_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b761946094b364b59364938543b78163b9b36464935493b19381939843b643957197419840851063b9b384b3646493b64391438043504375417341643154314031 box27679_10_gram27_run0_eq (box27679_10_gram27_run32_eq)

def box27679_10_gram27 : Tree 12 := .close 61 0x87616170761086b9819398537653607270627681608195717051534186b96194649381937583985385437581548195717561534185ba63b9a8b761946094b364b59364938543b78163b9b36464935493b19381939843b643957197419840851063b9b384b3646493b64391438043504375417341643154314031
private theorem box27679_10_gram27_checked : box27679_10_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram27_run (by decide +kernel)

private def box27679_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram26_right.bind (run row27679Orientation.signs 3 0xb36491434031))).map Grid.toRows)
private def box27679_10_gram28_run0 : Option (Grid 12) := box27679_10_gram28_run0Rows.map Grid.ofRows
private theorem box27679_10_gram28_run0_eq : (box27679_10_gram26_right.bind (run row27679Orientation.signs 3 0xb36491434031)) = box27679_10_gram28_run0 := by decide +kernel

private theorem box27679_10_gram28_run : box27679_10_gram26_right.bind (run row27679Orientation.signs 3 0xb36491434031) = box27679_10_gram28_run0 :=
  box27679_10_gram28_run0_eq

private def box27679_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram28_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27679_10_gram28_left : Option (Grid 12) := box27679_10_gram28_leftRows.map Grid.ofRows
private theorem box27679_10_gram28_left_eq : splitChild? row27679Orientation.signs box27679_10_gram28_run0 0 0 1 7 (-70799353198145) false = box27679_10_gram28_left := by decide +kernel

private def box27679_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram28_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27679_10_gram28_right : Option (Grid 12) := box27679_10_gram28_rightRows.map Grid.ofRows
private theorem box27679_10_gram28_right_eq : splitChild? row27679Orientation.signs box27679_10_gram28_run0 0 0 1 7 (-70799353198145) true = box27679_10_gram28_right := by decide +kernel

private def box27679_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram28_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_10_gram29_run0 : Option (Grid 12) := box27679_10_gram29_run0Rows.map Grid.ofRows
private theorem box27679_10_gram29_run0_eq : (box27679_10_gram28_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_10_gram29_run0 := by decide +kernel

private theorem box27679_10_gram29_run : box27679_10_gram28_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_10_gram29_run0 :=
  box27679_10_gram29_run0_eq

private def box27679_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram29_run0 0 0 3 4 (118062997032484) false).map Grid.toRows)
private def box27679_10_gram29_left : Option (Grid 12) := box27679_10_gram29_leftRows.map Grid.ofRows
private theorem box27679_10_gram29_left_eq : splitChild? row27679Orientation.signs box27679_10_gram29_run0 0 0 3 4 (118062997032484) false = box27679_10_gram29_left := by decide +kernel

private def box27679_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram29_run0 0 0 3 4 (118062997032484) true).map Grid.toRows)
private def box27679_10_gram29_right : Option (Grid 12) := box27679_10_gram29_rightRows.map Grid.ofRows
private theorem box27679_10_gram29_right_eq : splitChild? row27679Orientation.signs box27679_10_gram29_run0 0 0 3 4 (118062997032484) true = box27679_10_gram29_right := by decide +kernel

private def box27679_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram29_left.bind (run row27679Orientation.signs 32 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9a897a3976197a387a6958695a8b4b5938593b1938193a4739843987195718471974190317031a387a8b4b364649381737563b643914375417341643154314031))).map Grid.toRows)
private def box27679_10_gram30_run0 : Option (Grid 12) := box27679_10_gram30_run0Rows.map Grid.ofRows
private theorem box27679_10_gram30_run0_eq : (box27679_10_gram29_left.bind (run row27679Orientation.signs 32 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9a897a3976197a387a6958695a8b4b5938593b1938193a4739843987195718471974190317031a387a8b4b364649381737563b643914375417341643154314031)) = box27679_10_gram30_run0 := by decide +kernel

private def box27679_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram30_run0.bind (run row27679Orientation.signs 32 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9))).map Grid.toRows)
private def box27679_10_gram30_run32 : Option (Grid 12) := box27679_10_gram30_run32Rows.map Grid.ofRows
private theorem box27679_10_gram30_run32_eq : (box27679_10_gram30_run0.bind (run row27679Orientation.signs 32 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9)) = box27679_10_gram30_run32 := by decide +kernel

private def box27679_10_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram30_run32.bind (run row27679Orientation.signs 8 0xa074a05470627681548160818471a451))).map Grid.toRows)
private def box27679_10_gram30_run64 : Option (Grid 12) := box27679_10_gram30_run64Rows.map Grid.ofRows
private theorem box27679_10_gram30_run64_eq : (box27679_10_gram30_run32.bind (run row27679Orientation.signs 8 0xa074a05470627681548160818471a451)) = box27679_10_gram30_run64 := by decide +kernel

private theorem box27679_10_gram30_run : box27679_10_gram29_left.bind (run row27679Orientation.signs 72 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9a897a3976197a387a6958695a8b4b5938593b1938193a4739843987195718471974190317031a387a8b4b364649381737563b643914375417341643154314031) = box27679_10_gram30_run64 :=
  run_from_eq row27679Orientation.signs 32 40 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9a897a3976197a387a6958695a8b4b5938593b1938193a4739843987195718471974190317031a387a8b4b364649381737563b643914375417341643154314031 box27679_10_gram30_run0_eq (run_from_eq row27679Orientation.signs 32 8 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9 box27679_10_gram30_run32_eq (box27679_10_gram30_run64_eq))

def box27679_10_gram30 : Tree 12 := .close 72 0xa074a05470627681548160818471a451a49085ba86b9a8b7b5976197a187a087a095a175a865a0656094608475a38193a973a67375637653984386438543804350438691b78176815481847185ba86b9a897a3976197a387a6958695a8b4b5938593b1938193a4739843987195718471974190317031a387a8b4b364649381737563b643914375417341643154314031
private theorem box27679_10_gram30_checked : box27679_10_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram30_run (by decide +kernel)

private def box27679_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram29_right.bind (run row27679Orientation.signs 32 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a653984380435043b781a971a871b57184715471a8b7a387a18781939843b7818471a897a397a097b193819398719571974190317031b783817375639143734170414031))).map Grid.toRows)
private def box27679_10_gram31_run0 : Option (Grid 12) := box27679_10_gram31_run0Rows.map Grid.ofRows
private theorem box27679_10_gram31_run0_eq : (box27679_10_gram29_right.bind (run row27679Orientation.signs 32 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a653984380435043b781a971a871b57184715471a8b7a387a18781939843b7818471a897a397a097b193819398719571974190317031b783817375639143734170414031)) = box27679_10_gram31_run0 := by decide +kernel

private def box27679_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram31_run0.bind (run row27679Orientation.signs 32 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a6539843))).map Grid.toRows)
private def box27679_10_gram31_run32 : Option (Grid 12) := box27679_10_gram31_run32Rows.map Grid.ofRows
private theorem box27679_10_gram31_run32_eq : (box27679_10_gram31_run0.bind (run row27679Orientation.signs 32 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a6539843)) = box27679_10_gram31_run32 := by decide +kernel

private def box27679_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram31_run32.bind (run row27679Orientation.signs 27 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341))).map Grid.toRows)
private def box27679_10_gram31_run64 : Option (Grid 12) := box27679_10_gram31_run64Rows.map Grid.ofRows
private theorem box27679_10_gram31_run64_eq : (box27679_10_gram31_run32.bind (run row27679Orientation.signs 27 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341)) = box27679_10_gram31_run64 := by decide +kernel

private theorem box27679_10_gram31_run : box27679_10_gram29_right.bind (run row27679Orientation.signs 91 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a653984380435043b781a971a871b57184715471a8b7a387a18781939843b7818471a897a397a097b193819398719571974190317031b783817375639143734170414031) = box27679_10_gram31_run64 :=
  run_from_eq row27679Orientation.signs 32 59 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a653984380435043b781a971a871b57184715471a8b7a387a18781939843b7818471a897a397a097b193819398719571974190317031b783817375639143734170414031 box27679_10_gram31_run0_eq (run_from_eq row27679Orientation.signs 32 27 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a6539843 box27679_10_gram31_run32_eq (box27679_10_gram31_run64_eq))

def box27679_10_gram31 : Tree 12 := .close 91 0x706276816081618086b98193985398438043607276818051705185ba86b9b5a984a761a5a695a17575a38193a95398539843b6435341a49085ba84a7a187a0878695a395a0958193984380435081a971a871b571857184715471a451a49085baa387a187a087a095a175b384b18475a38193a653984380435043b781a971a871b57184715471a8b7a387a18781939843b7818471a897a397a097b193819398719571974190317031b783817375639143734170414031
private theorem box27679_10_gram31_checked : box27679_10_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram31_run (by decide +kernel)

def box27679_10_gram29 : Tree 12 := .split 1 0x7541 3 4 (118062997032484) box27679_10_gram30 box27679_10_gram31
private theorem box27679_10_gram29_checked : box27679_10_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram29_run box27679_10_gram29_left_eq box27679_10_gram29_right_eq box27679_10_gram30_checked box27679_10_gram31_checked

private def box27679_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram28_right.bind (run row27679Orientation.signs 8 0xa387a897984080438073974173417041))).map Grid.toRows)
private def box27679_10_gram32_run0 : Option (Grid 12) := box27679_10_gram32_run0Rows.map Grid.ofRows
private theorem box27679_10_gram32_run0_eq : (box27679_10_gram28_right.bind (run row27679Orientation.signs 8 0xa387a897984080438073974173417041)) = box27679_10_gram32_run0 := by decide +kernel

private theorem box27679_10_gram32_run : box27679_10_gram28_right.bind (run row27679Orientation.signs 8 0xa387a897984080438073974173417041) = box27679_10_gram32_run0 :=
  box27679_10_gram32_run0_eq

private def box27679_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram32_run0 0 0 3 4 (118062997032484) false).map Grid.toRows)
private def box27679_10_gram32_left : Option (Grid 12) := box27679_10_gram32_leftRows.map Grid.ofRows
private theorem box27679_10_gram32_left_eq : splitChild? row27679Orientation.signs box27679_10_gram32_run0 0 0 3 4 (118062997032484) false = box27679_10_gram32_left := by decide +kernel

private def box27679_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram32_run0 0 0 3 4 (118062997032484) true).map Grid.toRows)
private def box27679_10_gram32_right : Option (Grid 12) := box27679_10_gram32_rightRows.map Grid.ofRows
private theorem box27679_10_gram32_right_eq : splitChild? row27679Orientation.signs box27679_10_gram32_run0 0 0 3 4 (118062997032484) true = box27679_10_gram32_right := by decide +kernel

private def box27679_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram32_left.bind (run row27679Orientation.signs 32 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397a1976197a1878695a8b4a1938193a973a473984354915091b7819571974170319840a397a387a8b46094b3646493b193b783a47381737653b643914380437341))).map Grid.toRows)
private def box27679_10_gram33_run0 : Option (Grid 12) := box27679_10_gram33_run0Rows.map Grid.ofRows
private theorem box27679_10_gram33_run0_eq : (box27679_10_gram32_left.bind (run row27679Orientation.signs 32 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397a1976197a1878695a8b4a1938193a973a473984354915091b7819571974170319840a397a387a8b46094b3646493b193b783a47381737653b643914380437341)) = box27679_10_gram33_run0 := by decide +kernel

private def box27679_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram33_run0.bind (run row27679Orientation.signs 32 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397))).map Grid.toRows)
private def box27679_10_gram33_run32 : Option (Grid 12) := box27679_10_gram33_run32Rows.map Grid.ofRows
private theorem box27679_10_gram33_run32_eq : (box27679_10_gram33_run0.bind (run row27679Orientation.signs 32 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397)) = box27679_10_gram33_run32 := by decide +kernel

private def box27679_10_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram33_run32.bind (run row27679Orientation.signs 6 0x8751751085bab5a950a9a953))).map Grid.toRows)
private def box27679_10_gram33_run64 : Option (Grid 12) := box27679_10_gram33_run64Rows.map Grid.ofRows
private theorem box27679_10_gram33_run64_eq : (box27679_10_gram33_run32.bind (run row27679Orientation.signs 6 0x8751751085bab5a950a9a953)) = box27679_10_gram33_run64 := by decide +kernel

private theorem box27679_10_gram33_run : box27679_10_gram32_left.bind (run row27679Orientation.signs 70 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397a1976197a1878695a8b4a1938193a973a473984354915091b7819571974170319840a397a387a8b46094b3646493b193b783a47381737653b643914380437341) = box27679_10_gram33_run64 :=
  run_from_eq row27679Orientation.signs 32 38 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397a1976197a1878695a8b4a1938193a973a473984354915091b7819571974170319840a397a387a8b46094b3646493b193b783a47381737653b643914380437341 box27679_10_gram33_run0_eq (run_from_eq row27679Orientation.signs 32 6 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397 box27679_10_gram33_run32_eq (box27679_10_gram33_run64_eq))

def box27679_10_gram33 : Tree 12 := .close 70 0x8751751085bab5a950a9a953b5437062a0917681758154815381608185ba86b96197a387a1878695a395a095b384b593819375639843854380437681a971a8718471a051854186b9a8b7a397a1976197a1878695a8b4a1938193a973a473984354915091b7819571974170319840a397a387a8b46094b3646493b193b783a47381737653b643914380437341
private theorem box27679_10_gram33_checked : box27679_10_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram33_run (by decide +kernel)

private def box27679_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram32_right.bind (run row27679Orientation.signs 32 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a38193a973b7819871a8b7a397a097a387a8b4b1938193a473b78198719571974190317031a387b3846493b193b783817380737563914380435043734170414031))).map Grid.toRows)
private def box27679_10_gram34_run0 : Option (Grid 12) := box27679_10_gram34_run0Rows.map Grid.ofRows
private theorem box27679_10_gram34_run0_eq : (box27679_10_gram32_right.bind (run row27679Orientation.signs 32 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a38193a973b7819871a8b7a397a097a387a8b4b1938193a473b78198719571974190317031a387b3846493b193b783817380737563914380435043734170414031)) = box27679_10_gram34_run0 := by decide +kernel

private def box27679_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram34_run0.bind (run row27679Orientation.signs 32 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a3))).map Grid.toRows)
private def box27679_10_gram34_run32 : Option (Grid 12) := box27679_10_gram34_run32Rows.map Grid.ofRows
private theorem box27679_10_gram34_run32_eq : (box27679_10_gram34_run0.bind (run row27679Orientation.signs 32 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a3)) = box27679_10_gram34_run32 := by decide +kernel

private def box27679_10_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram34_run32.bind (run row27679Orientation.signs 28 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953))).map Grid.toRows)
private def box27679_10_gram34_run64 : Option (Grid 12) := box27679_10_gram34_run64Rows.map Grid.ofRows
private theorem box27679_10_gram34_run64_eq : (box27679_10_gram34_run32.bind (run row27679Orientation.signs 28 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953)) = box27679_10_gram34_run64 := by decide +kernel

private theorem box27679_10_gram34_run : box27679_10_gram32_right.bind (run row27679Orientation.signs 92 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a38193a973b7819871a8b7a397a097a387a8b4b1938193a473b78198719571974190317031a387b3846493b193b783817380737563914380435043734170414031) = box27679_10_gram34_run64 :=
  run_from_eq row27679Orientation.signs 32 60 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a38193a973b7819871a8b7a397a097a387a8b4b1938193a473b78198719571974190317031a387b3846493b193b783817380737563914380435043734170414031 box27679_10_gram34_run0_eq (run_from_eq row27679Orientation.signs 32 28 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a3 box27679_10_gram34_run32_eq (box27679_10_gram34_run64_eq))

def box27679_10_gram34 : Tree 12 := .close 92 0xa087a09680436072706276816081705186b984a761a5a6958695a175819398539843b643804375815081a49085bab5a984a7a1878193a953a6539843a043a971a871b5718571a471a49084a7a387a187a395a095a17575a381939843a043b781a971a8719871a471a490a8b7a387a187a087a095a17575a38193a973b7819871a8b7a397a097a387a8b4b1938193a473b78198719571974190317031a387b3846493b193b783817380737563914380435043734170414031
private theorem box27679_10_gram34_checked : box27679_10_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram34_run (by decide +kernel)

def box27679_10_gram32 : Tree 12 := .split 8 0xa387a897984080438073974173417041 3 4 (118062997032484) box27679_10_gram33 box27679_10_gram34
private theorem box27679_10_gram32_checked : box27679_10_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram32_run box27679_10_gram32_left_eq box27679_10_gram32_right_eq box27679_10_gram33_checked box27679_10_gram34_checked

def box27679_10_gram28 : Tree 12 := .split 3 0xb36491434031 1 7 (-70799353198145) box27679_10_gram29 box27679_10_gram32
private theorem box27679_10_gram28_checked : box27679_10_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram28_run box27679_10_gram28_left_eq box27679_10_gram28_right_eq box27679_10_gram29_checked box27679_10_gram32_checked

def box27679_10_gram26 : Tree 12 := .split 0 0x0 3 4 (109212038486390) box27679_10_gram27 box27679_10_gram28
private theorem box27679_10_gram26_checked : box27679_10_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram26_run box27679_10_gram26_left_eq box27679_10_gram26_right_eq box27679_10_gram27_checked box27679_10_gram28_checked

def box27679_10_gram18 : Tree 12 := .split 0 0x0 1 7 (-80078080064924) box27679_10_gram19 box27679_10_gram26
private theorem box27679_10_gram18_checked : box27679_10_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram18_run box27679_10_gram18_left_eq box27679_10_gram18_right_eq box27679_10_gram19_checked box27679_10_gram26_checked

def box27679_10_gram16 : Tree 12 := .split 0 0x0 3 4 (91510121394203) box27679_10_gram17 box27679_10_gram18
theorem box27679_10_gram16_checked : box27679_10_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram16_run box27679_10_gram16_left_eq box27679_10_gram16_right_eq box27679_10_gram17_checked box27679_10_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
