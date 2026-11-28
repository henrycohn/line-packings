module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_9_gram16_run : box27679_9_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram15_left

private def box27679_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram15_left 0 0 3 4 (90010410399583) false).map Grid.toRows)
private def box27679_9_gram16_left : Option (Grid 12) := box27679_9_gram16_leftRows.map Grid.ofRows
private theorem box27679_9_gram16_left_eq : splitChild? row27679Orientation.signs box27679_9_gram15_left 0 0 3 4 (90010410399583) false = box27679_9_gram16_left := by decide +kernel

private def box27679_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram15_left 0 0 3 4 (90010410399583) true).map Grid.toRows)
private def box27679_9_gram16_right : Option (Grid 12) := box27679_9_gram16_rightRows.map Grid.ofRows
private theorem box27679_9_gram16_right_eq : splitChild? row27679Orientation.signs box27679_9_gram15_left 0 0 3 4 (90010410399583) true = box27679_9_gram16_right := by decide +kernel

private def box27679_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram16_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431))).map Grid.toRows)
private def box27679_9_gram17_run0 : Option (Grid 12) := box27679_9_gram17_run0Rows.map Grid.ofRows
private theorem box27679_9_gram17_run0_eq : (box27679_9_gram16_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431)) = box27679_9_gram17_run0 := by decide +kernel

private theorem box27679_9_gram17_run : box27679_9_gram16_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431) = box27679_9_gram17_run0 :=
  box27679_9_gram17_run0_eq

def box27679_9_gram17 : Tree 12 := .close 9 0x319663b46194b384b3646493b64391436431
private theorem box27679_9_gram17_checked : box27679_9_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram17_run (by decide +kernel)

private theorem box27679_9_gram18_run : box27679_9_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram16_right

private def box27679_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram16_right 0 0 1 7 (-80158180435889) false).map Grid.toRows)
private def box27679_9_gram18_left : Option (Grid 12) := box27679_9_gram18_leftRows.map Grid.ofRows
private theorem box27679_9_gram18_left_eq : splitChild? row27679Orientation.signs box27679_9_gram16_right 0 0 1 7 (-80158180435889) false = box27679_9_gram18_left := by decide +kernel

private def box27679_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram16_right 0 0 1 7 (-80158180435889) true).map Grid.toRows)
private def box27679_9_gram18_right : Option (Grid 12) := box27679_9_gram18_rightRows.map Grid.ofRows
private theorem box27679_9_gram18_right_eq : splitChild? row27679Orientation.signs box27679_9_gram16_right 0 0 1 7 (-80158180435889) true = box27679_9_gram18_right := by decide +kernel

private def box27679_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram18_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_9_gram19_run0 : Option (Grid 12) := box27679_9_gram19_run0Rows.map Grid.ofRows
private theorem box27679_9_gram19_run0_eq : (box27679_9_gram18_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_9_gram19_run0 := by decide +kernel

private theorem box27679_9_gram19_run : box27679_9_gram18_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_9_gram19_run0 :=
  box27679_9_gram19_run0_eq

private def box27679_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram19_run0 0 0 3 4 (108496484275127) false).map Grid.toRows)
private def box27679_9_gram19_left : Option (Grid 12) := box27679_9_gram19_leftRows.map Grid.ofRows
private theorem box27679_9_gram19_left_eq : splitChild? row27679Orientation.signs box27679_9_gram19_run0 0 0 3 4 (108496484275127) false = box27679_9_gram19_left := by decide +kernel

private def box27679_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram19_run0 0 0 3 4 (108496484275127) true).map Grid.toRows)
private def box27679_9_gram19_right : Option (Grid 12) := box27679_9_gram19_rightRows.map Grid.ofRows
private theorem box27679_9_gram19_right_eq : splitChild? row27679Orientation.signs box27679_9_gram19_run0 0 0 3 4 (108496484275127) true = box27679_9_gram19_right := by decide +kernel

private def box27679_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram19_left.bind (run row27679Orientation.signs 32 0xa5747583548375a15481a4718471a45185a7a187a175a8658193756398539843864385438471534186b963b985a7a897a695819375639843b6435471974195415341984086406094b384b364649354937563865391438043854175417341643154314031))).map Grid.toRows)
private def box27679_9_gram20_run0 : Option (Grid 12) := box27679_9_gram20_run0Rows.map Grid.ofRows
private theorem box27679_9_gram20_run0_eq : (box27679_9_gram19_left.bind (run row27679Orientation.signs 32 0xa5747583548375a15481a4718471a45185a7a187a175a8658193756398539843864385438471534186b963b985a7a897a695819375639843b6435471974195415341984086406094b384b364649354937563865391438043854175417341643154314031)) = box27679_9_gram20_run0 := by decide +kernel

private def box27679_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram20_run0.bind (run row27679Orientation.signs 18 0xa5747583548375a15481a4718471a45185a7a187a175a865819375639853984386438543))).map Grid.toRows)
private def box27679_9_gram20_run32 : Option (Grid 12) := box27679_9_gram20_run32Rows.map Grid.ofRows
private theorem box27679_9_gram20_run32_eq : (box27679_9_gram20_run0.bind (run row27679Orientation.signs 18 0xa5747583548375a15481a4718471a45185a7a187a175a865819375639853984386438543)) = box27679_9_gram20_run32 := by decide +kernel

private theorem box27679_9_gram20_run : box27679_9_gram19_left.bind (run row27679Orientation.signs 50 0xa5747583548375a15481a4718471a45185a7a187a175a8658193756398539843864385438471534186b963b985a7a897a695819375639843b6435471974195415341984086406094b384b364649354937563865391438043854175417341643154314031) = box27679_9_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0xa5747583548375a15481a4718471a45185a7a187a175a8658193756398539843864385438471534186b963b985a7a897a695819375639843b6435471974195415341984086406094b384b364649354937563865391438043854175417341643154314031 box27679_9_gram20_run0_eq (box27679_9_gram20_run32_eq)

def box27679_9_gram20 : Tree 12 := .close 50 0xa5747583548375a15481a4718471a45185a7a187a175a8658193756398539843864385438471534186b963b985a7a897a695819375639843b6435471974195415341984086406094b384b364649354937563865391438043854175417341643154314031
private theorem box27679_9_gram20_checked : box27679_9_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram20_run (by decide +kernel)

private def box27679_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram19_right.bind (run row27679Orientation.signs 4 0xb384914390434031))).map Grid.toRows)
private def box27679_9_gram21_run0 : Option (Grid 12) := box27679_9_gram21_run0Rows.map Grid.ofRows
private theorem box27679_9_gram21_run0_eq : (box27679_9_gram19_right.bind (run row27679Orientation.signs 4 0xb384914390434031)) = box27679_9_gram21_run0 := by decide +kernel

private theorem box27679_9_gram21_run : box27679_9_gram19_right.bind (run row27679Orientation.signs 4 0xb384914390434031) = box27679_9_gram21_run0 :=
  box27679_9_gram21_run0_eq

private def box27679_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram21_run0 0 0 1 7 (-89631642698218) false).map Grid.toRows)
private def box27679_9_gram21_left : Option (Grid 12) := box27679_9_gram21_leftRows.map Grid.ofRows
private theorem box27679_9_gram21_left_eq : splitChild? row27679Orientation.signs box27679_9_gram21_run0 0 0 1 7 (-89631642698218) false = box27679_9_gram21_left := by decide +kernel

private def box27679_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram21_run0 0 0 1 7 (-89631642698218) true).map Grid.toRows)
private def box27679_9_gram21_right : Option (Grid 12) := box27679_9_gram21_rightRows.map Grid.ofRows
private theorem box27679_9_gram21_right_eq : splitChild? row27679Orientation.signs box27679_9_gram21_run0 0 0 1 7 (-89631642698218) true = box27679_9_gram21_right := by decide +kernel

private def box27679_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram21_left.bind (run row27679Orientation.signs 32 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843a132847121303210a387a17581937563984353419840213032108471547121303210a897819398402130a3978073756380438471827132719741754173417041))).map Grid.toRows)
private def box27679_9_gram22_run0 : Option (Grid 12) := box27679_9_gram22_run0Rows.map Grid.ofRows
private theorem box27679_9_gram22_run0_eq : (box27679_9_gram21_left.bind (run row27679Orientation.signs 32 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843a132847121303210a387a17581937563984353419840213032108471547121303210a897819398402130a3978073756380438471827132719741754173417041)) = box27679_9_gram22_run0 := by decide +kernel

private def box27679_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram22_run0.bind (run row27679Orientation.signs 29 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843))).map Grid.toRows)
private def box27679_9_gram22_run32 : Option (Grid 12) := box27679_9_gram22_run32Rows.map Grid.ofRows
private theorem box27679_9_gram22_run32_eq : (box27679_9_gram22_run0.bind (run row27679Orientation.signs 29 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843)) = box27679_9_gram22_run32 := by decide +kernel

private theorem box27679_9_gram22_run : box27679_9_gram21_left.bind (run row27679Orientation.signs 61 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843a132847121303210a387a17581937563984353419840213032108471547121303210a897819398402130a3978073756380438471827132719741754173417041) = box27679_9_gram22_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843a132847121303210a387a17581937563984353419840213032108471547121303210a897819398402130a3978073756380438471827132719741754173417041 box27679_9_gram22_run0_eq (box27679_9_gram22_run32_eq)

def box27679_9_gram22 : Tree 12 := .close 61 0xa75454a375a1a471a4517541a387a18771a5a17575a38193984375818471a851854185a7a387a187819398438471a82121303210819382739843a132847121303210a387a17581937563984353419840213032108471547121303210a897819398402130a3978073756380438471827132719741754173417041
private theorem box27679_9_gram22_checked : box27679_9_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram22_run (by decide +kernel)

private def box27679_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram21_right.bind (run row27679Orientation.signs 31 0xa897819354719840756380438471534181939840804384715471819398407563847181935341984084715471819398408073756380438471974173417041))).map Grid.toRows)
private def box27679_9_gram23_run0 : Option (Grid 12) := box27679_9_gram23_run0Rows.map Grid.ofRows
private theorem box27679_9_gram23_run0_eq : (box27679_9_gram21_right.bind (run row27679Orientation.signs 31 0xa897819354719840756380438471534181939840804384715471819398407563847181935341984084715471819398408073756380438471974173417041)) = box27679_9_gram23_run0 := by decide +kernel

private theorem box27679_9_gram23_run : box27679_9_gram21_right.bind (run row27679Orientation.signs 31 0xa897819354719840756380438471534181939840804384715471819398407563847181935341984084715471819398408073756380438471974173417041) = box27679_9_gram23_run0 :=
  box27679_9_gram23_run0_eq

private def box27679_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram23_run0 0 0 3 4 (117739521212899) false).map Grid.toRows)
private def box27679_9_gram23_left : Option (Grid 12) := box27679_9_gram23_leftRows.map Grid.ofRows
private theorem box27679_9_gram23_left_eq : splitChild? row27679Orientation.signs box27679_9_gram23_run0 0 0 3 4 (117739521212899) false = box27679_9_gram23_left := by decide +kernel

private def box27679_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram23_run0 0 0 3 4 (117739521212899) true).map Grid.toRows)
private def box27679_9_gram23_right : Option (Grid 12) := box27679_9_gram23_rightRows.map Grid.ofRows
private theorem box27679_9_gram23_right_eq : splitChild? row27679Orientation.signs box27679_9_gram23_run0 0 0 3 4 (117739521212899) true = box27679_9_gram23_right := by decide +kernel

private def box27679_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram23_left.bind (run row27679Orientation.signs 26 0x81a7a187a895a175a8548193a97398437581548195718571847185a7a897a3878193756398439143847185417541734153415431))).map Grid.toRows)
private def box27679_9_gram24_run0 : Option (Grid 12) := box27679_9_gram24_run0Rows.map Grid.ofRows
private theorem box27679_9_gram24_run0_eq : (box27679_9_gram23_left.bind (run row27679Orientation.signs 26 0x81a7a187a895a175a8548193a97398437581548195718571847185a7a897a3878193756398439143847185417541734153415431)) = box27679_9_gram24_run0 := by decide +kernel

private theorem box27679_9_gram24_run : box27679_9_gram23_left.bind (run row27679Orientation.signs 26 0x81a7a187a895a175a8548193a97398437581548195718571847185a7a897a3878193756398439143847185417541734153415431) = box27679_9_gram24_run0 :=
  box27679_9_gram24_run0_eq

def box27679_9_gram24 : Tree 12 := .close 26 0x81a7a187a895a175a8548193a97398437581548195718571847185a7a897a3878193756398439143847185417541734153415431
private theorem box27679_9_gram24_checked : box27679_9_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram24_run (by decide +kernel)

private def box27679_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram23_right.bind (run row27679Orientation.signs 22 0x71a5a1757581854185baa187a871b571a1b8a8b7b18481939843b7818471a175b184b1938193b78398439143))).map Grid.toRows)
private def box27679_9_gram25_run0 : Option (Grid 12) := box27679_9_gram25_run0Rows.map Grid.ofRows
private theorem box27679_9_gram25_run0_eq : (box27679_9_gram23_right.bind (run row27679Orientation.signs 22 0x71a5a1757581854185baa187a871b571a1b8a8b7b18481939843b7818471a175b184b1938193b78398439143)) = box27679_9_gram25_run0 := by decide +kernel

private theorem box27679_9_gram25_run : box27679_9_gram23_right.bind (run row27679Orientation.signs 22 0x71a5a1757581854185baa187a871b571a1b8a8b7b18481939843b7818471a175b184b1938193b78398439143) = box27679_9_gram25_run0 :=
  box27679_9_gram25_run0_eq

def box27679_9_gram25 : Tree 12 := .close 22 0x71a5a1757581854185baa187a871b571a1b8a8b7b18481939843b7818471a175b184b1938193b78398439143
private theorem box27679_9_gram25_checked : box27679_9_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram25_run (by decide +kernel)

def box27679_9_gram23 : Tree 12 := .split 31 0xa897819354719840756380438471534181939840804384715471819398407563847181935341984084715471819398408073756380438471974173417041 3 4 (117739521212899) box27679_9_gram24 box27679_9_gram25
private theorem box27679_9_gram23_checked : box27679_9_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram23_run box27679_9_gram23_left_eq box27679_9_gram23_right_eq box27679_9_gram24_checked box27679_9_gram25_checked

def box27679_9_gram21 : Tree 12 := .split 4 0xb384914390434031 1 7 (-89631642698218) box27679_9_gram22 box27679_9_gram23
private theorem box27679_9_gram21_checked : box27679_9_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram21_run box27679_9_gram21_left_eq box27679_9_gram21_right_eq box27679_9_gram22_checked box27679_9_gram23_checked

def box27679_9_gram19 : Tree 12 := .split 1 0x7541 3 4 (108496484275127) box27679_9_gram20 box27679_9_gram21
private theorem box27679_9_gram19_checked : box27679_9_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram19_run box27679_9_gram19_left_eq box27679_9_gram19_right_eq box27679_9_gram20_checked box27679_9_gram21_checked

private theorem box27679_9_gram26_run : box27679_9_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram18_right

private def box27679_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram18_right 0 0 3 4 (108496484275127) false).map Grid.toRows)
private def box27679_9_gram26_left : Option (Grid 12) := box27679_9_gram26_leftRows.map Grid.ofRows
private theorem box27679_9_gram26_left_eq : splitChild? row27679Orientation.signs box27679_9_gram18_right 0 0 3 4 (108496484275127) false = box27679_9_gram26_left := by decide +kernel

private def box27679_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram18_right 0 0 3 4 (108496484275127) true).map Grid.toRows)
private def box27679_9_gram26_right : Option (Grid 12) := box27679_9_gram26_rightRows.map Grid.ofRows
private theorem box27679_9_gram26_right_eq : splitChild? row27679Orientation.signs box27679_9_gram18_right 0 0 3 4 (108496484275127) true = box27679_9_gram26_right := by decide +kernel

private def box27679_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram26_left.bind (run row27679Orientation.signs 32 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9a9b8a1b8a8b76194b364b593649354938543b781534163b95493b19381939843b643954198408510b384b3646493914390438043504375417341643154314031))).map Grid.toRows)
private def box27679_9_gram27_run0 : Option (Grid 12) := box27679_9_gram27_run0Rows.map Grid.ofRows
private theorem box27679_9_gram27_run0_eq : (box27679_9_gram26_left.bind (run row27679Orientation.signs 32 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9a9b8a1b8a8b76194b364b593649354938543b781534163b95493b19381939843b643954198408510b384b3646493914390438043504375417341643154314031)) = box27679_9_gram27_run0 := by decide +kernel

private def box27679_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram27_run0.bind (run row27679Orientation.signs 25 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9))).map Grid.toRows)
private def box27679_9_gram27_run32 : Option (Grid 12) := box27679_9_gram27_run32Rows.map Grid.ofRows
private theorem box27679_9_gram27_run32_eq : (box27679_9_gram27_run0.bind (run row27679Orientation.signs 25 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9)) = box27679_9_gram27_run32 := by decide +kernel

private theorem box27679_9_gram27_run : box27679_9_gram26_left.bind (run row27679Orientation.signs 57 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9a9b8a1b8a8b76194b364b593649354938543b781534163b95493b19381939843b643954198408510b384b3646493914390438043504375417341643154314031) = box27679_9_gram27_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9a9b8a1b8a8b76194b364b593649354938543b781534163b95493b19381939843b643954198408510b384b3646493914390438043504375417341643154314031 box27679_9_gram27_run0_eq (box27679_9_gram27_run32_eq)

def box27679_9_gram27 : Tree 12 := .close 57 0xa074706276816081a451a051a49086b9a098a187a095a175619460946493819375839853758150817561a051534185ba63b9a9b8a1b8a8b76194b364b593649354938543b781534163b95493b19381939843b643954198408510b384b3646493914390438043504375417341643154314031
private theorem box27679_9_gram27_checked : box27679_9_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram27_run (by decide +kernel)

private def box27679_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram26_right.bind (run row27679Orientation.signs 3 0xb38491434031))).map Grid.toRows)
private def box27679_9_gram28_run0 : Option (Grid 12) := box27679_9_gram28_run0Rows.map Grid.ofRows
private theorem box27679_9_gram28_run0_eq : (box27679_9_gram26_right.bind (run row27679Orientation.signs 3 0xb38491434031)) = box27679_9_gram28_run0 := by decide +kernel

private theorem box27679_9_gram28_run : box27679_9_gram26_right.bind (run row27679Orientation.signs 3 0xb38491434031) = box27679_9_gram28_run0 :=
  box27679_9_gram28_run0_eq

private def box27679_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram28_run0 0 0 1 7 (-70684718173560) false).map Grid.toRows)
private def box27679_9_gram28_left : Option (Grid 12) := box27679_9_gram28_leftRows.map Grid.ofRows
private theorem box27679_9_gram28_left_eq : splitChild? row27679Orientation.signs box27679_9_gram28_run0 0 0 1 7 (-70684718173560) false = box27679_9_gram28_left := by decide +kernel

private def box27679_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram28_run0 0 0 1 7 (-70684718173560) true).map Grid.toRows)
private def box27679_9_gram28_right : Option (Grid 12) := box27679_9_gram28_rightRows.map Grid.ofRows
private theorem box27679_9_gram28_right_eq : splitChild? row27679Orientation.signs box27679_9_gram28_run0 0 0 1 7 (-70684718173560) true = box27679_9_gram28_right := by decide +kernel

private def box27679_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram28_left.bind (run row27679Orientation.signs 7 0x9840804380739741754173417041))).map Grid.toRows)
private def box27679_9_gram29_run0 : Option (Grid 12) := box27679_9_gram29_run0Rows.map Grid.ofRows
private theorem box27679_9_gram29_run0_eq : (box27679_9_gram28_left.bind (run row27679Orientation.signs 7 0x9840804380739741754173417041)) = box27679_9_gram29_run0 := by decide +kernel

private theorem box27679_9_gram29_run : box27679_9_gram28_left.bind (run row27679Orientation.signs 7 0x9840804380739741754173417041) = box27679_9_gram29_run0 :=
  box27679_9_gram29_run0_eq

private def box27679_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram29_run0 0 0 3 4 (117739521212899) false).map Grid.toRows)
private def box27679_9_gram29_left : Option (Grid 12) := box27679_9_gram29_leftRows.map Grid.ofRows
private theorem box27679_9_gram29_left_eq : splitChild? row27679Orientation.signs box27679_9_gram29_run0 0 0 3 4 (117739521212899) false = box27679_9_gram29_left := by decide +kernel

private def box27679_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram29_run0 0 0 3 4 (117739521212899) true).map Grid.toRows)
private def box27679_9_gram29_right : Option (Grid 12) := box27679_9_gram29_rightRows.map Grid.ofRows
private theorem box27679_9_gram29_right_eq : splitChild? row27679Orientation.signs box27679_9_gram29_run0 0 0 3 4 (117739521212899) true = box27679_9_gram29_right := by decide +kernel

private def box27679_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram29_left.bind (run row27679Orientation.signs 32 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087a1756094b59385938193756398438043b781768186719571847197419031703186b9a897b3646493b1938193619376539843b643914375417341643154314031))).map Grid.toRows)
private def box27679_9_gram30_run0 : Option (Grid 12) := box27679_9_gram30_run0Rows.map Grid.ofRows
private theorem box27679_9_gram30_run0_eq : (box27679_9_gram29_left.bind (run row27679Orientation.signs 32 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087a1756094b59385938193756398438043b781768186719571847197419031703186b9a897b3646493b1938193619376539843b643914375417341643154314031)) = box27679_9_gram30_run0 := by decide +kernel

private def box27679_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram30_run0.bind (run row27679Orientation.signs 19 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087))).map Grid.toRows)
private def box27679_9_gram30_run32 : Option (Grid 12) := box27679_9_gram30_run32Rows.map Grid.ofRows
private theorem box27679_9_gram30_run32_eq : (box27679_9_gram30_run0.bind (run row27679Orientation.signs 19 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087)) = box27679_9_gram30_run32 := by decide +kernel

private theorem box27679_9_gram30_run : box27679_9_gram29_left.bind (run row27679Orientation.signs 51 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087a1756094b59385938193756398438043b781768186719571847197419031703186b9a897b3646493b1938193619376539843b643914375417341643154314031) = box27679_9_gram30_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087a1756094b59385938193756398438043b781768186719571847197419031703186b9a897b3646493b1938193619376539843b643914375417341643154314031 box27679_9_gram30_run0_eq (box27679_9_gram30_run32_eq)

def box27679_9_gram30 : Tree 12 := .close 51 0x10a5a175a0745074706276817581548160818471a451a49085ba86b9a8b76197a097a187a087a1756094b59385938193756398438043b781768186719571847197419031703186b9a897b3646493b1938193619376539843b643914375417341643154314031
private theorem box27679_9_gram30_checked : box27679_9_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram30_run (by decide +kernel)

private def box27679_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram29_right.bind (run row27679Orientation.signs 32 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051854185baa8b7a387a18781939843b7818471a8b7a397b59381939843b643b5435043b7819871957184715471974190317031b193b78381739143734170414031))).map Grid.toRows)
private def box27679_9_gram31_run0 : Option (Grid 12) := box27679_9_gram31_run0Rows.map Grid.ofRows
private theorem box27679_9_gram31_run0_eq : (box27679_9_gram29_right.bind (run row27679Orientation.signs 32 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051854185baa8b7a387a18781939843b7818471a8b7a397b59381939843b643b5435043b7819871957184715471974190317031b193b78381739143734170414031)) = box27679_9_gram31_run0 := by decide +kernel

private def box27679_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram31_run0.bind (run row27679Orientation.signs 32 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051))).map Grid.toRows)
private def box27679_9_gram31_run32 : Option (Grid 12) := box27679_9_gram31_run32Rows.map Grid.ofRows
private theorem box27679_9_gram31_run32_eq : (box27679_9_gram31_run0.bind (run row27679Orientation.signs 32 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051)) = box27679_9_gram31_run32 := by decide +kernel

private def box27679_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram31_run32.bind (run row27679Orientation.signs 32 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187))).map Grid.toRows)
private def box27679_9_gram31_run64 : Option (Grid 12) := box27679_9_gram31_run64Rows.map Grid.ofRows
private theorem box27679_9_gram31_run64_eq : (box27679_9_gram31_run32.bind (run row27679Orientation.signs 32 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187)) = box27679_9_gram31_run64 := by decide +kernel

private def box27679_9_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram31_run64.bind (run row27679Orientation.signs 2 0xa096a074))).map Grid.toRows)
private def box27679_9_gram31_run96 : Option (Grid 12) := box27679_9_gram31_run96Rows.map Grid.ofRows
private theorem box27679_9_gram31_run96_eq : (box27679_9_gram31_run64.bind (run row27679Orientation.signs 2 0xa096a074)) = box27679_9_gram31_run96 := by decide +kernel

private theorem box27679_9_gram31_run : box27679_9_gram29_right.bind (run row27679Orientation.signs 98 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051854185baa8b7a387a18781939843b7818471a8b7a397b59381939843b643b5435043b7819871957184715471974190317031b193b78381739143734170414031) = box27679_9_gram31_run96 :=
  run_from_eq row27679Orientation.signs 32 66 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051854185baa8b7a387a18781939843b7818471a8b7a397b59381939843b643b5435043b7819871957184715471974190317031b193b78381739143734170414031 box27679_9_gram31_run0_eq (run_from_eq row27679Orientation.signs 32 34 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051 box27679_9_gram31_run32_eq (run_from_eq row27679Orientation.signs 32 2 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187 box27679_9_gram31_run64_eq (box27679_9_gram31_run96_eq)))

def box27679_9_gram31 : Tree 12 := .close 98 0xa096a074a6536072706276816081a451705186b963b9b3a561a5a695a395a095a175b3848193a95398539843b6438043607276817581508195715341a94085ba84a7a187b384819398437581a871b57184715471a451a49085ba86b96197a387a187a0878695a095a175b584b18475a38193a6539843854380435481a971a8718471a051854185baa8b7a387a18781939843b7818471a8b7a397b59381939843b643b5435043b7819871957184715471974190317031b193b78381739143734170414031
private theorem box27679_9_gram31_checked : box27679_9_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram31_run (by decide +kernel)

def box27679_9_gram29 : Tree 12 := .split 7 0x9840804380739741754173417041 3 4 (117739521212899) box27679_9_gram30 box27679_9_gram31
private theorem box27679_9_gram29_checked : box27679_9_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram29_run box27679_9_gram29_left_eq box27679_9_gram29_right_eq box27679_9_gram30_checked box27679_9_gram31_checked

private def box27679_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram28_right.bind (run row27679Orientation.signs 5 0x98408043807373417041))).map Grid.toRows)
private def box27679_9_gram32_run0 : Option (Grid 12) := box27679_9_gram32_run0Rows.map Grid.ofRows
private theorem box27679_9_gram32_run0_eq : (box27679_9_gram28_right.bind (run row27679Orientation.signs 5 0x98408043807373417041)) = box27679_9_gram32_run0 := by decide +kernel

private theorem box27679_9_gram32_run : box27679_9_gram28_right.bind (run row27679Orientation.signs 5 0x98408043807373417041) = box27679_9_gram32_run0 :=
  box27679_9_gram32_run0_eq

private def box27679_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram32_run0 0 0 3 4 (117739521212899) false).map Grid.toRows)
private def box27679_9_gram32_left : Option (Grid 12) := box27679_9_gram32_leftRows.map Grid.ofRows
private theorem box27679_9_gram32_left_eq : splitChild? row27679Orientation.signs box27679_9_gram32_run0 0 0 3 4 (117739521212899) false = box27679_9_gram32_left := by decide +kernel

private def box27679_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram32_run0 0 0 3 4 (117739521212899) true).map Grid.toRows)
private def box27679_9_gram32_right : Option (Grid 12) := box27679_9_gram32_rightRows.map Grid.ofRows
private theorem box27679_9_gram32_right_eq : splitChild? row27679Orientation.signs box27679_9_gram32_run0 0 0 3 4 (117739521212899) true = box27679_9_gram32_right := by decide +kernel

private def box27679_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram32_left.bind (run row27679Orientation.signs 32 0x76106197607270627681608176212180762086b961978193984380436043607276818471827197418631703186b9649381936193827376539843b64391437341704164314031))).map Grid.toRows)
private def box27679_9_gram33_run0 : Option (Grid 12) := box27679_9_gram33_run0Rows.map Grid.ofRows
private theorem box27679_9_gram33_run0_eq : (box27679_9_gram32_left.bind (run row27679Orientation.signs 32 0x76106197607270627681608176212180762086b961978193984380436043607276818471827197418631703186b9649381936193827376539843b64391437341704164314031)) = box27679_9_gram33_run0 := by decide +kernel

private def box27679_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram33_run0.bind (run row27679Orientation.signs 3 0x761061976072))).map Grid.toRows)
private def box27679_9_gram33_run32 : Option (Grid 12) := box27679_9_gram33_run32Rows.map Grid.ofRows
private theorem box27679_9_gram33_run32_eq : (box27679_9_gram33_run0.bind (run row27679Orientation.signs 3 0x761061976072)) = box27679_9_gram33_run32 := by decide +kernel

private theorem box27679_9_gram33_run : box27679_9_gram32_left.bind (run row27679Orientation.signs 35 0x76106197607270627681608176212180762086b961978193984380436043607276818471827197418631703186b9649381936193827376539843b64391437341704164314031) = box27679_9_gram33_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x76106197607270627681608176212180762086b961978193984380436043607276818471827197418631703186b9649381936193827376539843b64391437341704164314031 box27679_9_gram33_run0_eq (box27679_9_gram33_run32_eq)

def box27679_9_gram33 : Tree 12 := .close 35 0x76106197607270627681608176212180762086b961978193984380436043607276818471827197418631703186b9649381936193827376539843b64391437341704164314031
private theorem box27679_9_gram33_checked : box27679_9_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram33_run (by decide +kernel)

private def box27679_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram32_right.bind (run row27679Orientation.signs 32 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971a4718471a490a8b7a387a187a087819398438043b7818471a8b7a397a097819398435091b781987195719741903170316493b193b78381739143734170414031))).map Grid.toRows)
private def box27679_9_gram34_run0 : Option (Grid 12) := box27679_9_gram34_run0Rows.map Grid.ofRows
private theorem box27679_9_gram34_run0_eq : (box27679_9_gram32_right.bind (run row27679Orientation.signs 32 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971a4718471a490a8b7a387a187a087819398438043b7818471a8b7a397a097819398435091b781987195719741903170316493b193b78381739143734170414031)) = box27679_9_gram34_run0 := by decide +kernel

private def box27679_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram34_run0.bind (run row27679Orientation.signs 32 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971))).map Grid.toRows)
private def box27679_9_gram34_run32 : Option (Grid 12) := box27679_9_gram34_run32Rows.map Grid.ofRows
private theorem box27679_9_gram34_run32_eq : (box27679_9_gram34_run0.bind (run row27679Orientation.signs 32 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971)) = box27679_9_gram34_run32 := by decide +kernel

private def box27679_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram34_run32.bind (run row27679Orientation.signs 17 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a1758193))).map Grid.toRows)
private def box27679_9_gram34_run64 : Option (Grid 12) := box27679_9_gram34_run64Rows.map Grid.ofRows
private theorem box27679_9_gram34_run64_eq : (box27679_9_gram34_run32.bind (run row27679Orientation.signs 17 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a1758193)) = box27679_9_gram34_run64 := by decide +kernel

private theorem box27679_9_gram34_run : box27679_9_gram32_right.bind (run row27679Orientation.signs 81 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971a4718471a490a8b7a387a187a087819398438043b7818471a8b7a397a097819398435091b781987195719741903170316493b193b78381739143734170414031) = box27679_9_gram34_run64 :=
  run_from_eq row27679Orientation.signs 32 49 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971a4718471a490a8b7a387a187a087819398438043b7818471a8b7a397a097819398435091b781987195719741903170316493b193b78381739143734170414031 box27679_9_gram34_run0_eq (run_from_eq row27679Orientation.signs 32 17 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971 box27679_9_gram34_run32_eq (box27679_9_gram34_run64_eq))

def box27679_9_gram34 : Tree 12 := .close 81 0xa096a0746072706276816081a4717051a49086b9a187a08761a5a6958695a175819398539843b6438043758185ba84a7a187b3a58193a65398435043a971a871b57185715471a49084a7a387a187a087a395a095a17575a3819398438043b781a971a4718471a490a8b7a387a187a087819398438043b7818471a8b7a397a097819398435091b781987195719741903170316493b193b78381739143734170414031
private theorem box27679_9_gram34_checked : box27679_9_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram34_run (by decide +kernel)

def box27679_9_gram32 : Tree 12 := .split 5 0x98408043807373417041 3 4 (117739521212899) box27679_9_gram33 box27679_9_gram34
private theorem box27679_9_gram32_checked : box27679_9_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram32_run box27679_9_gram32_left_eq box27679_9_gram32_right_eq box27679_9_gram33_checked box27679_9_gram34_checked

def box27679_9_gram28 : Tree 12 := .split 3 0xb38491434031 1 7 (-70684718173560) box27679_9_gram29 box27679_9_gram32
private theorem box27679_9_gram28_checked : box27679_9_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram28_run box27679_9_gram28_left_eq box27679_9_gram28_right_eq box27679_9_gram29_checked box27679_9_gram32_checked

def box27679_9_gram26 : Tree 12 := .split 0 0x0 3 4 (108496484275127) box27679_9_gram27 box27679_9_gram28
private theorem box27679_9_gram26_checked : box27679_9_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram26_run box27679_9_gram26_left_eq box27679_9_gram26_right_eq box27679_9_gram27_checked box27679_9_gram28_checked

def box27679_9_gram18 : Tree 12 := .split 0 0x0 1 7 (-80158180435889) box27679_9_gram19 box27679_9_gram26
private theorem box27679_9_gram18_checked : box27679_9_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram18_run box27679_9_gram18_left_eq box27679_9_gram18_right_eq box27679_9_gram19_checked box27679_9_gram26_checked

def box27679_9_gram16 : Tree 12 := .split 0 0x0 3 4 (90010410399583) box27679_9_gram17 box27679_9_gram18
theorem box27679_9_gram16_checked : box27679_9_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram16_run box27679_9_gram16_left_eq box27679_9_gram16_right_eq box27679_9_gram17_checked box27679_9_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
