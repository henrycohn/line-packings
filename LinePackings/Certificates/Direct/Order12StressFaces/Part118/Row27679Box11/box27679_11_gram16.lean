module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_11_gram16_run : box27679_11_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram15_left

private def box27679_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram15_left 0 0 3 4 (93047422955997) false).map Grid.toRows)
private def box27679_11_gram16_left : Option (Grid 12) := box27679_11_gram16_leftRows.map Grid.ofRows
private theorem box27679_11_gram16_left_eq : splitChild? row27679Orientation.signs box27679_11_gram15_left 0 0 3 4 (93047422955997) false = box27679_11_gram16_left := by decide +kernel

private def box27679_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram15_left 0 0 3 4 (93047422955997) true).map Grid.toRows)
private def box27679_11_gram16_right : Option (Grid 12) := box27679_11_gram16_rightRows.map Grid.ofRows
private theorem box27679_11_gram16_right_eq : splitChild? row27679Orientation.signs box27679_11_gram15_left 0 0 3 4 (93047422955997) true = box27679_11_gram16_right := by decide +kernel

private def box27679_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram16_left.bind (run row27679Orientation.signs 3 0x419591435431))).map Grid.toRows)
private def box27679_11_gram17_run0 : Option (Grid 12) := box27679_11_gram17_run0Rows.map Grid.ofRows
private theorem box27679_11_gram17_run0_eq : (box27679_11_gram16_left.bind (run row27679Orientation.signs 3 0x419591435431)) = box27679_11_gram17_run0 := by decide +kernel

private theorem box27679_11_gram17_run : box27679_11_gram16_left.bind (run row27679Orientation.signs 3 0x419591435431) = box27679_11_gram17_run0 :=
  box27679_11_gram17_run0_eq

def box27679_11_gram17 : Tree 12 := .close 3 0x419591435431
private theorem box27679_11_gram17_checked : box27679_11_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram17_run (by decide +kernel)

private theorem box27679_11_gram18_run : box27679_11_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram16_right

private def box27679_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram16_right 0 0 1 7 (-79974951329477) false).map Grid.toRows)
private def box27679_11_gram18_left : Option (Grid 12) := box27679_11_gram18_leftRows.map Grid.ofRows
private theorem box27679_11_gram18_left_eq : splitChild? row27679Orientation.signs box27679_11_gram16_right 0 0 1 7 (-79974951329477) false = box27679_11_gram18_left := by decide +kernel

private def box27679_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram16_right 0 0 1 7 (-79974951329477) true).map Grid.toRows)
private def box27679_11_gram18_right : Option (Grid 12) := box27679_11_gram18_rightRows.map Grid.ofRows
private theorem box27679_11_gram18_right_eq : splitChild? row27679Orientation.signs box27679_11_gram16_right 0 0 1 7 (-79974951329477) true = box27679_11_gram18_right := by decide +kernel

private def box27679_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram18_left.bind (run row27679Orientation.signs 2 0x54717541))).map Grid.toRows)
private def box27679_11_gram19_run0 : Option (Grid 12) := box27679_11_gram19_run0Rows.map Grid.ofRows
private theorem box27679_11_gram19_run0_eq : (box27679_11_gram18_left.bind (run row27679Orientation.signs 2 0x54717541)) = box27679_11_gram19_run0 := by decide +kernel

private theorem box27679_11_gram19_run : box27679_11_gram18_left.bind (run row27679Orientation.signs 2 0x54717541) = box27679_11_gram19_run0 :=
  box27679_11_gram19_run0_eq

private def box27679_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram19_run0 0 0 3 4 (109943829159339) false).map Grid.toRows)
private def box27679_11_gram19_left : Option (Grid 12) := box27679_11_gram19_leftRows.map Grid.ofRows
private theorem box27679_11_gram19_left_eq : splitChild? row27679Orientation.signs box27679_11_gram19_run0 0 0 3 4 (109943829159339) false = box27679_11_gram19_left := by decide +kernel

private def box27679_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram19_run0 0 0 3 4 (109943829159339) true).map Grid.toRows)
private def box27679_11_gram19_right : Option (Grid 12) := box27679_11_gram19_rightRows.map Grid.ofRows
private theorem box27679_11_gram19_right_eq : splitChild? row27679Orientation.signs box27679_11_gram19_run0 0 0 3 4 (109943829159339) true = box27679_11_gram19_right := by decide +kernel

private def box27679_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram19_left.bind (run row27679Orientation.signs 32 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b963b985a7a897a695b3646493549381937563984397419541534198408640854063b96094b384b364649354938653b64391438043754173415341643154314031))).map Grid.toRows)
private def box27679_11_gram20_run0 : Option (Grid 12) := box27679_11_gram20_run0Rows.map Grid.ofRows
private theorem box27679_11_gram20_run0_eq : (box27679_11_gram19_left.bind (run row27679Orientation.signs 32 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b963b985a7a897a695b3646493549381937563984397419541534198408640854063b96094b384b364649354938653b64391438043754173415341643154314031)) = box27679_11_gram20_run0 := by decide +kernel

private def box27679_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram20_run0.bind (run row27679Orientation.signs 27 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b9))).map Grid.toRows)
private def box27679_11_gram20_run32 : Option (Grid 12) := box27679_11_gram20_run32Rows.map Grid.ofRows
private theorem box27679_11_gram20_run32_eq : (box27679_11_gram20_run0.bind (run row27679Orientation.signs 27 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b9)) = box27679_11_gram20_run32 := by decide +kernel

private theorem box27679_11_gram20_run : box27679_11_gram19_left.bind (run row27679Orientation.signs 59 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b963b985a7a897a695b3646493549381937563984397419541534198408640854063b96094b384b364649354938653b64391438043754173415341643154314031) = box27679_11_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b963b985a7a897a695b3646493549381937563984397419541534198408640854063b96094b384b364649354938653b64391438043754173415341643154314031 box27679_11_gram20_run0_eq (box27679_11_gram20_run32_eq)

def box27679_11_gram20 : Tree 12 := .close 59 0xa175a1747583854375a15481a47184717361a451534185a7a187a175a8656194649354938193756398539843864385438471534186b963b985a7a897a695b3646493549381937563984397419541534198408640854063b96094b384b364649354938653b64391438043754173415341643154314031
private theorem box27679_11_gram20_checked : box27679_11_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram20_run (by decide +kernel)

private def box27679_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram19_right.bind (run row27679Orientation.signs 5 0xb193b384914390434031))).map Grid.toRows)
private def box27679_11_gram21_run0 : Option (Grid 12) := box27679_11_gram21_run0Rows.map Grid.ofRows
private theorem box27679_11_gram21_run0_eq : (box27679_11_gram19_right.bind (run row27679Orientation.signs 5 0xb193b384914390434031)) = box27679_11_gram21_run0 := by decide +kernel

private theorem box27679_11_gram21_run : box27679_11_gram19_right.bind (run row27679Orientation.signs 5 0xb193b384914390434031) = box27679_11_gram21_run0 :=
  box27679_11_gram21_run0_eq

private def box27679_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram21_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27679_11_gram21_left : Option (Grid 12) := box27679_11_gram21_leftRows.map Grid.ofRows
private theorem box27679_11_gram21_left_eq : splitChild? row27679Orientation.signs box27679_11_gram21_run0 0 0 1 7 (-89054781483540) false = box27679_11_gram21_left := by decide +kernel

private def box27679_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram21_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27679_11_gram21_right : Option (Grid 12) := box27679_11_gram21_rightRows.map Grid.ofRows
private theorem box27679_11_gram21_right_eq : splitChild? row27679Orientation.signs box27679_11_gram21_run0 0 0 1 7 (-89054781483540) true = box27679_11_gram21_right := by decide +kernel

private def box27679_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram21_left.bind (run row27679Orientation.signs 32 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a82132108193827398438471a175819398402130321084715341213032108193984084715471819398402130847181939840a397b7838073756380438471827132719741754173417041))).map Grid.toRows)
private def box27679_11_gram22_run0 : Option (Grid 12) := box27679_11_gram22_run0Rows.map Grid.ofRows
private theorem box27679_11_gram22_run0_eq : (box27679_11_gram21_left.bind (run row27679Orientation.signs 32 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a82132108193827398438471a175819398402130321084715341213032108193984084715471819398402130847181939840a397b7838073756380438471827132719741754173417041)) = box27679_11_gram22_run0 := by decide +kernel

private def box27679_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram22_run0.bind (run row27679Orientation.signs 27 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a8213210819382739843))).map Grid.toRows)
private def box27679_11_gram22_run32 : Option (Grid 12) := box27679_11_gram22_run32Rows.map Grid.ofRows
private theorem box27679_11_gram22_run32_eq : (box27679_11_gram22_run0.bind (run row27679Orientation.signs 27 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a8213210819382739843)) = box27679_11_gram22_run32 := by decide +kernel

private theorem box27679_11_gram22_run : box27679_11_gram21_left.bind (run row27679Orientation.signs 59 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a82132108193827398438471a175819398402130321084715341213032108193984084715471819398402130847181939840a397b7838073756380438471827132719741754173417041) = box27679_11_gram22_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a82132108193827398438471a175819398402130321084715341213032108193984084715471819398402130847181939840a397b7838073756380438471827132719741754173417041 box27679_11_gram22_run0_eq (box27679_11_gram22_run32_eq)

private def box27679_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram22_run32 0 0 3 4 (118392032261010) false).map Grid.toRows)
private def box27679_11_gram22_left : Option (Grid 12) := box27679_11_gram22_leftRows.map Grid.ofRows
private theorem box27679_11_gram22_left_eq : splitChild? row27679Orientation.signs box27679_11_gram22_run32 0 0 3 4 (118392032261010) false = box27679_11_gram22_left := by decide +kernel

private def box27679_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram22_run32 0 0 3 4 (118392032261010) true).map Grid.toRows)
private def box27679_11_gram22_right : Option (Grid 12) := box27679_11_gram22_rightRows.map Grid.ofRows
private theorem box27679_11_gram22_right_eq : splitChild? row27679Orientation.signs box27679_11_gram22_run32 0 0 3 4 (118392032261010) true = box27679_11_gram22_right := by decide +kernel

private def box27679_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram22_left.bind (run row27679Orientation.signs 9 0xa7545483854375a1a4718471a45175415431))).map Grid.toRows)
private def box27679_11_gram23_run0 : Option (Grid 12) := box27679_11_gram23_run0Rows.map Grid.ofRows
private theorem box27679_11_gram23_run0_eq : (box27679_11_gram22_left.bind (run row27679Orientation.signs 9 0xa7545483854375a1a4718471a45175415431)) = box27679_11_gram23_run0 := by decide +kernel

private theorem box27679_11_gram23_run : box27679_11_gram22_left.bind (run row27679Orientation.signs 9 0xa7545483854375a1a4718471a45175415431) = box27679_11_gram23_run0 :=
  box27679_11_gram23_run0_eq

def box27679_11_gram23 : Tree 12 := .close 9 0xa7545483854375a1a4718471a45175415431
private theorem box27679_11_gram23_checked : box27679_11_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram23_run (by decide +kernel)

private def box27679_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram22_right.bind (run row27679Orientation.signs 2 0xa17575a1))).map Grid.toRows)
private def box27679_11_gram24_run0 : Option (Grid 12) := box27679_11_gram24_run0Rows.map Grid.ofRows
private theorem box27679_11_gram24_run0_eq : (box27679_11_gram22_right.bind (run row27679Orientation.signs 2 0xa17575a1)) = box27679_11_gram24_run0 := by decide +kernel

private theorem box27679_11_gram24_run : box27679_11_gram22_right.bind (run row27679Orientation.signs 2 0xa17575a1) = box27679_11_gram24_run0 :=
  box27679_11_gram24_run0_eq

def box27679_11_gram24 : Tree 12 := .close 2 0xa17575a1
private theorem box27679_11_gram24_checked : box27679_11_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram24_run (by decide +kernel)

def box27679_11_gram22 : Tree 12 := .split 59 0x85a7a187a17575a381939843a8718471a8b7a387a18781939843a132b7818471a897a3878193756398438471a82132108193827398438471a175819398402130321084715341213032108193984084715471819398402130847181939840a397b7838073756380438471827132719741754173417041 3 4 (118392032261010) box27679_11_gram23 box27679_11_gram24
private theorem box27679_11_gram22_checked : box27679_11_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram22_run box27679_11_gram22_left_eq box27679_11_gram22_right_eq box27679_11_gram23_checked box27679_11_gram24_checked

private def box27679_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram21_right.bind (run row27679Orientation.signs 6 0xa3877563a897987197417341))).map Grid.toRows)
private def box27679_11_gram25_run0 : Option (Grid 12) := box27679_11_gram25_run0Rows.map Grid.ofRows
private theorem box27679_11_gram25_run0_eq : (box27679_11_gram21_right.bind (run row27679Orientation.signs 6 0xa3877563a897987197417341)) = box27679_11_gram25_run0 := by decide +kernel

private theorem box27679_11_gram25_run : box27679_11_gram21_right.bind (run row27679Orientation.signs 6 0xa3877563a897987197417341) = box27679_11_gram25_run0 :=
  box27679_11_gram25_run0_eq

private def box27679_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram25_run0 0 0 3 4 (118392032261010) false).map Grid.toRows)
private def box27679_11_gram25_left : Option (Grid 12) := box27679_11_gram25_leftRows.map Grid.ofRows
private theorem box27679_11_gram25_left_eq : splitChild? row27679Orientation.signs box27679_11_gram25_run0 0 0 3 4 (118392032261010) false = box27679_11_gram25_left := by decide +kernel

private def box27679_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram25_run0 0 0 3 4 (118392032261010) true).map Grid.toRows)
private def box27679_11_gram25_right : Option (Grid 12) := box27679_11_gram25_rightRows.map Grid.ofRows
private theorem box27679_11_gram25_right_eq : splitChild? row27679Orientation.signs box27679_11_gram25_run0 0 0 3 4 (118392032261010) true = box27679_11_gram25_right := by decide +kernel

private def box27679_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram25_left.bind (run row27679Orientation.signs 32 0x73a5a3755384a354758154818571a471847185a7a897a387a175a8b4a17475a381937563a45398438471547197415341a397a387a8b4a4738173756391435471754173415431))).map Grid.toRows)
private def box27679_11_gram26_run0 : Option (Grid 12) := box27679_11_gram26_run0Rows.map Grid.ofRows
private theorem box27679_11_gram26_run0_eq : (box27679_11_gram25_left.bind (run row27679Orientation.signs 32 0x73a5a3755384a354758154818571a471847185a7a897a387a175a8b4a17475a381937563a45398438471547197415341a397a387a8b4a4738173756391435471754173415431)) = box27679_11_gram26_run0 := by decide +kernel

private def box27679_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram26_run0.bind (run row27679Orientation.signs 3 0x73a5a3755384))).map Grid.toRows)
private def box27679_11_gram26_run32 : Option (Grid 12) := box27679_11_gram26_run32Rows.map Grid.ofRows
private theorem box27679_11_gram26_run32_eq : (box27679_11_gram26_run0.bind (run row27679Orientation.signs 3 0x73a5a3755384)) = box27679_11_gram26_run32 := by decide +kernel

private theorem box27679_11_gram26_run : box27679_11_gram25_left.bind (run row27679Orientation.signs 35 0x73a5a3755384a354758154818571a471847185a7a897a387a175a8b4a17475a381937563a45398438471547197415341a397a387a8b4a4738173756391435471754173415431) = box27679_11_gram26_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x73a5a3755384a354758154818571a471847185a7a897a387a175a8b4a17475a381937563a45398438471547197415341a397a387a8b4a4738173756391435471754173415431 box27679_11_gram26_run0_eq (box27679_11_gram26_run32_eq)

def box27679_11_gram26 : Tree 12 := .close 35 0x73a5a3755384a354758154818571a471847185a7a897a387a175a8b4a17475a381937563a45398438471547197415341a397a387a8b4a4738173756391435471754173415431
private theorem box27679_11_gram26_checked : box27679_11_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram26_run (by decide +kernel)

private def box27679_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram25_right.bind (run row27679Orientation.signs 32 0x71a5a174a471a4517541a18771a5a17575a3819398438471a387a187a8958193984395718571847185a7a897a39775a38193a97398737563974153419840a397a38780739143904380435471734170414031))).map Grid.toRows)
private def box27679_11_gram27_run0 : Option (Grid 12) := box27679_11_gram27_run0Rows.map Grid.ofRows
private theorem box27679_11_gram27_run0_eq : (box27679_11_gram25_right.bind (run row27679Orientation.signs 32 0x71a5a174a471a4517541a18771a5a17575a3819398438471a387a187a8958193984395718571847185a7a897a39775a38193a97398737563974153419840a397a38780739143904380435471734170414031)) = box27679_11_gram27_run0 := by decide +kernel

private def box27679_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram27_run0.bind (run row27679Orientation.signs 9 0x71a5a174a471a4517541a18771a5a17575a3))).map Grid.toRows)
private def box27679_11_gram27_run32 : Option (Grid 12) := box27679_11_gram27_run32Rows.map Grid.ofRows
private theorem box27679_11_gram27_run32_eq : (box27679_11_gram27_run0.bind (run row27679Orientation.signs 9 0x71a5a174a471a4517541a18771a5a17575a3)) = box27679_11_gram27_run32 := by decide +kernel

private theorem box27679_11_gram27_run : box27679_11_gram25_right.bind (run row27679Orientation.signs 41 0x71a5a174a471a4517541a18771a5a17575a3819398438471a387a187a8958193984395718571847185a7a897a39775a38193a97398737563974153419840a397a38780739143904380435471734170414031) = box27679_11_gram27_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x71a5a174a471a4517541a18771a5a17575a3819398438471a387a187a8958193984395718571847185a7a897a39775a38193a97398737563974153419840a397a38780739143904380435471734170414031 box27679_11_gram27_run0_eq (box27679_11_gram27_run32_eq)

def box27679_11_gram27 : Tree 12 := .close 41 0x71a5a174a471a4517541a18771a5a17575a3819398438471a387a187a8958193984395718571847185a7a897a39775a38193a97398737563974153419840a397a38780739143904380435471734170414031
private theorem box27679_11_gram27_checked : box27679_11_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram27_run (by decide +kernel)

def box27679_11_gram25 : Tree 12 := .split 6 0xa3877563a897987197417341 3 4 (118392032261010) box27679_11_gram26 box27679_11_gram27
private theorem box27679_11_gram25_checked : box27679_11_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram25_run box27679_11_gram25_left_eq box27679_11_gram25_right_eq box27679_11_gram26_checked box27679_11_gram27_checked

def box27679_11_gram21 : Tree 12 := .split 5 0xb193b384914390434031 1 7 (-89054781483540) box27679_11_gram22 box27679_11_gram25
private theorem box27679_11_gram21_checked : box27679_11_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram21_run box27679_11_gram21_left_eq box27679_11_gram21_right_eq box27679_11_gram22_checked box27679_11_gram25_checked

def box27679_11_gram19 : Tree 12 := .split 2 0x54717541 3 4 (109943829159339) box27679_11_gram20 box27679_11_gram21
private theorem box27679_11_gram19_checked : box27679_11_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram19_run box27679_11_gram19_left_eq box27679_11_gram19_right_eq box27679_11_gram20_checked box27679_11_gram21_checked

private theorem box27679_11_gram28_run : box27679_11_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram18_right

private def box27679_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram18_right 0 0 3 4 (109943829159339) false).map Grid.toRows)
private def box27679_11_gram28_left : Option (Grid 12) := box27679_11_gram28_leftRows.map Grid.ofRows
private theorem box27679_11_gram28_left_eq : splitChild? row27679Orientation.signs box27679_11_gram18_right 0 0 3 4 (109943829159339) false = box27679_11_gram28_left := by decide +kernel

private def box27679_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram18_right 0 0 3 4 (109943829159339) true).map Grid.toRows)
private def box27679_11_gram28_right : Option (Grid 12) := box27679_11_gram28_rightRows.map Grid.ofRows
private theorem box27679_11_gram28_right_eq : splitChild? row27679Orientation.signs box27679_11_gram18_right 0 0 3 4 (109943829159339) true = box27679_11_gram28_right := by decide +kernel

private def box27679_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram28_left.bind (run row27679Orientation.signs 32 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194b59364935493b193819398438643854395719741534198408640851063b96094b384b3646493549375638653b643914390438043504375417341643154314031))).map Grid.toRows)
private def box27679_11_gram29_run0 : Option (Grid 12) := box27679_11_gram29_run0Rows.map Grid.ofRows
private theorem box27679_11_gram29_run0_eq : (box27679_11_gram28_left.bind (run row27679Orientation.signs 32 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194b59364935493b193819398438643854395719741534198408640851063b96094b384b3646493549375638653b643914390438043504375417341643154314031)) = box27679_11_gram29_run0 := by decide +kernel

private def box27679_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram29_run0.bind (run row27679Orientation.signs 32 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194))).map Grid.toRows)
private def box27679_11_gram29_run32 : Option (Grid 12) := box27679_11_gram29_run32Rows.map Grid.ofRows
private theorem box27679_11_gram29_run32_eq : (box27679_11_gram29_run0.bind (run row27679Orientation.signs 32 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194)) = box27679_11_gram29_run32 := by decide +kernel

private def box27679_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram29_run32.bind (run row27679Orientation.signs 2 0x548385ba))).map Grid.toRows)
private def box27679_11_gram29_run64 : Option (Grid 12) := box27679_11_gram29_run64Rows.map Grid.ofRows
private theorem box27679_11_gram29_run64_eq : (box27679_11_gram29_run32.bind (run row27679Orientation.signs 2 0x548385ba)) = box27679_11_gram29_run64 := by decide +kernel

private theorem box27679_11_gram29_run : box27679_11_gram28_left.bind (run row27679Orientation.signs 66 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194b59364935493b193819398438643854395719741534198408640851063b96094b384b3646493549375638653b643914390438043504375417341643154314031) = box27679_11_gram29_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194b59364935493b193819398438643854395719741534198408640851063b96094b384b3646493549375638653b643914390438043504375417341643154314031 box27679_11_gram29_run0_eq (run_from_eq row27679Orientation.signs 32 2 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194 box27679_11_gram29_run32_eq (box27679_11_gram29_run64_eq))

def box27679_11_gram29 : Tree 12 := .close 66 0x548385ba84a7b596a895b59398539571a490a940a09875839853854375815481a451a05185baa9b8a8b7a187b596a175a865b78195717561534185ba86b9a897a6956194b59364935493b193819398438643854395719741534198408640851063b96094b384b3646493549375638653b643914390438043504375417341643154314031
private theorem box27679_11_gram29_checked : box27679_11_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram29_run (by decide +kernel)

private def box27679_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram28_right.bind (run row27679Orientation.signs 2 0xb3649143))).map Grid.toRows)
private def box27679_11_gram30_run0 : Option (Grid 12) := box27679_11_gram30_run0Rows.map Grid.ofRows
private theorem box27679_11_gram30_run0_eq : (box27679_11_gram28_right.bind (run row27679Orientation.signs 2 0xb3649143)) = box27679_11_gram30_run0 := by decide +kernel

private theorem box27679_11_gram30_run : box27679_11_gram28_right.bind (run row27679Orientation.signs 2 0xb3649143) = box27679_11_gram30_run0 :=
  box27679_11_gram30_run0_eq

private def box27679_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram30_run0 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27679_11_gram30_left : Option (Grid 12) := box27679_11_gram30_leftRows.map Grid.ofRows
private theorem box27679_11_gram30_left_eq : splitChild? row27679Orientation.signs box27679_11_gram30_run0 0 0 1 7 (-70895121175414) false = box27679_11_gram30_left := by decide +kernel

private def box27679_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram30_run0 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27679_11_gram30_right : Option (Grid 12) := box27679_11_gram30_rightRows.map Grid.ofRows
private theorem box27679_11_gram30_right_eq : splitChild? row27679Orientation.signs box27679_11_gram30_run0 0 0 1 7 (-70895121175414) true = box27679_11_gram30_right := by decide +kernel

private def box27679_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram30_left.bind (run row27679Orientation.signs 8 0xa3875471a89775639871974175417341))).map Grid.toRows)
private def box27679_11_gram31_run0 : Option (Grid 12) := box27679_11_gram31_run0Rows.map Grid.ofRows
private theorem box27679_11_gram31_run0_eq : (box27679_11_gram30_left.bind (run row27679Orientation.signs 8 0xa3875471a89775639871974175417341)) = box27679_11_gram31_run0 := by decide +kernel

private theorem box27679_11_gram31_run : box27679_11_gram30_left.bind (run row27679Orientation.signs 8 0xa3875471a89775639871974175417341) = box27679_11_gram31_run0 :=
  box27679_11_gram31_run0_eq

private def box27679_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram31_run0 0 0 3 4 (118392032261010) false).map Grid.toRows)
private def box27679_11_gram31_left : Option (Grid 12) := box27679_11_gram31_leftRows.map Grid.ofRows
private theorem box27679_11_gram31_left_eq : splitChild? row27679Orientation.signs box27679_11_gram31_run0 0 0 3 4 (118392032261010) false = box27679_11_gram31_left := by decide +kernel

private def box27679_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram31_run0 0 0 3 4 (118392032261010) true).map Grid.toRows)
private def box27679_11_gram31_right : Option (Grid 12) := box27679_11_gram31_rightRows.map Grid.ofRows
private theorem box27679_11_gram31_right_eq : splitChild? row27679Orientation.signs box27679_11_gram31_run0 0 0 3 4 (118392032261010) true = box27679_11_gram31_right := by decide +kernel

private def box27679_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram31_left.bind (run row27679Orientation.signs 32 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a3976197a097a387a695a8b48193a4739843b643549198719571847197417031a387a8b460946493a473817375637653914390437541734153417041643154314031))).map Grid.toRows)
private def box27679_11_gram32_run0 : Option (Grid 12) := box27679_11_gram32_run0Rows.map Grid.ofRows
private theorem box27679_11_gram32_run0_eq : (box27679_11_gram31_left.bind (run row27679Orientation.signs 32 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a3976197a097a387a695a8b48193a4739843b643549198719571847197417031a387a8b460946493a473817375637653914390437541734153417041643154314031)) = box27679_11_gram32_run0 := by decide +kernel

private def box27679_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram32_run0.bind (run row27679Orientation.signs 32 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a397))).map Grid.toRows)
private def box27679_11_gram32_run32 : Option (Grid 12) := box27679_11_gram32_run32Rows.map Grid.ofRows
private theorem box27679_11_gram32_run32_eq : (box27679_11_gram32_run0.bind (run row27679Orientation.signs 32 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a397)) = box27679_11_gram32_run32 := by decide +kernel

private def box27679_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram32_run32.bind (run row27679Orientation.signs 5 0xa095a074a95370627681))).map Grid.toRows)
private def box27679_11_gram32_run64 : Option (Grid 12) := box27679_11_gram32_run64Rows.map Grid.ofRows
private theorem box27679_11_gram32_run64_eq : (box27679_11_gram32_run32.bind (run row27679Orientation.signs 5 0xa095a074a95370627681)) = box27679_11_gram32_run64 := by decide +kernel

private theorem box27679_11_gram32_run : box27679_11_gram31_left.bind (run row27679Orientation.signs 69 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a3976197a097a387a695a8b48193a4739843b643549198719571847197417031a387a8b460946493a473817375637653914390437541734153417041643154314031) = box27679_11_gram32_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a3976197a097a387a695a8b48193a4739843b643549198719571847197417031a387a8b460946493a473817375637653914390437541734153417041643154314031 box27679_11_gram32_run0_eq (run_from_eq row27679Orientation.signs 32 5 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a397 box27679_11_gram32_run32_eq (box27679_11_gram32_run64_eq))

def box27679_11_gram32 : Tree 12 := .close 69 0xa095a074a953706276816081a9719571a451a49086b96197a387a187a087a895a095a175a86575a38193a9737653984386438543804350438691768184715341853186b985a7a897a3976197a097a387a695a8b48193a4739843b643549198719571847197417031a387a8b460946493a473817375637653914390437541734153417041643154314031
private theorem box27679_11_gram32_checked : box27679_11_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram32_run (by decide +kernel)

private def box27679_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram31_right.bind (run row27679Orientation.signs 32 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471854185baa8b7a397a097a387a695a8b4b59381939873a4735043b781987195715471974190317031a387a8b4b384b193b783a473817375639143734170414031))).map Grid.toRows)
private def box27679_11_gram33_run0 : Option (Grid 12) := box27679_11_gram33_run0Rows.map Grid.ofRows
private theorem box27679_11_gram33_run0_eq : (box27679_11_gram31_right.bind (run row27679Orientation.signs 32 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471854185baa8b7a397a097a387a695a8b4b59381939873a4735043b781987195715471974190317031a387a8b4b384b193b783a473817375639143734170414031)) = box27679_11_gram33_run0 := by decide +kernel

private def box27679_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram33_run0.bind (run row27679Orientation.signs 32 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471))).map Grid.toRows)
private def box27679_11_gram33_run32 : Option (Grid 12) := box27679_11_gram33_run32Rows.map Grid.ofRows
private theorem box27679_11_gram33_run32_eq : (box27679_11_gram33_run0.bind (run row27679Orientation.signs 32 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471)) = box27679_11_gram33_run32 := by decide +kernel

private def box27679_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram33_run32.bind (run row27679Orientation.signs 32 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187))).map Grid.toRows)
private def box27679_11_gram33_run64 : Option (Grid 12) := box27679_11_gram33_run64Rows.map Grid.ofRows
private theorem box27679_11_gram33_run64_eq : (box27679_11_gram33_run32.bind (run row27679Orientation.signs 32 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187)) = box27679_11_gram33_run64 := by decide +kernel

private def box27679_11_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram33_run64.bind (run row27679Orientation.signs 11 0x70627681608170516180804360727681758180517051))).map Grid.toRows)
private def box27679_11_gram33_run96 : Option (Grid 12) := box27679_11_gram33_run96Rows.map Grid.ofRows
private theorem box27679_11_gram33_run96_eq : (box27679_11_gram33_run64.bind (run row27679Orientation.signs 11 0x70627681608170516180804360727681758180517051)) = box27679_11_gram33_run96 := by decide +kernel

private theorem box27679_11_gram33_run : box27679_11_gram31_right.bind (run row27679Orientation.signs 107 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471854185baa8b7a397a097a387a695a8b4b59381939873a4735043b781987195715471974190317031a387a8b4b384b193b783a473817375639143734170414031) = box27679_11_gram33_run96 :=
  run_from_eq row27679Orientation.signs 32 75 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471854185baa8b7a397a097a387a695a8b4b59381939873a4735043b781987195715471974190317031a387a8b4b384b193b783a473817375639143734170414031 box27679_11_gram33_run0_eq (run_from_eq row27679Orientation.signs 32 43 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471 box27679_11_gram33_run32_eq (run_from_eq row27679Orientation.signs 32 11 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187 box27679_11_gram33_run64_eq (box27679_11_gram33_run96_eq)))

def box27679_11_gram33 : Tree 12 := .close 107 0x7062768160817051618080436072768175818051705185ba86b984a761a5a193819398539843b6437581a871a49085bab5a984a7a187a087a395a095a17575a38193a95398438043a871b571a451a49084a7a387a187a0878695a395a095a175b18475a38193a653984380435043b781a971a87184715471a451a490a387a187a087a895a095a17575a38193a9739843804385718471854185baa8b7a397a097a387a695a8b4b59381939873a4735043b781987195715471974190317031a387a8b4b384b193b783a473817375639143734170414031
private theorem box27679_11_gram33_checked : box27679_11_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram33_run (by decide +kernel)

def box27679_11_gram31 : Tree 12 := .split 8 0xa3875471a89775639871974175417341 3 4 (118392032261010) box27679_11_gram32 box27679_11_gram33
private theorem box27679_11_gram31_checked : box27679_11_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram31_run box27679_11_gram31_left_eq box27679_11_gram31_right_eq box27679_11_gram32_checked box27679_11_gram33_checked

private def box27679_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram30_right.bind (run row27679Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27679_11_gram34_run0 : Option (Grid 12) := box27679_11_gram34_run0Rows.map Grid.ofRows
private theorem box27679_11_gram34_run0_eq : (box27679_11_gram30_right.bind (run row27679Orientation.signs 2 0xa4719741)) = box27679_11_gram34_run0 := by decide +kernel

private theorem box27679_11_gram34_run : box27679_11_gram30_right.bind (run row27679Orientation.signs 2 0xa4719741) = box27679_11_gram34_run0 :=
  box27679_11_gram34_run0_eq

private def box27679_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram34_run0 0 0 3 4 (118392032261010) false).map Grid.toRows)
private def box27679_11_gram34_left : Option (Grid 12) := box27679_11_gram34_leftRows.map Grid.ofRows
private theorem box27679_11_gram34_left_eq : splitChild? row27679Orientation.signs box27679_11_gram34_run0 0 0 3 4 (118392032261010) false = box27679_11_gram34_left := by decide +kernel

private def box27679_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram34_run0 0 0 3 4 (118392032261010) true).map Grid.toRows)
private def box27679_11_gram34_right : Option (Grid 12) := box27679_11_gram34_rightRows.map Grid.ofRows
private theorem box27679_11_gram34_right_eq : splitChild? row27679Orientation.signs box27679_11_gram34_run0 0 0 3 4 (118392032261010) true = box27679_11_gram34_right := by decide +kernel

private def box27679_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram34_left.bind (run row27679Orientation.signs 32 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395a971a871a8b7a197a187a8b4b5938593a1938193a973a47398435091b781957197419840a397a387a8b46094b3646493b193b783817375639143804373414031))).map Grid.toRows)
private def box27679_11_gram35_run0 : Option (Grid 12) := box27679_11_gram35_run0Rows.map Grid.ofRows
private theorem box27679_11_gram35_run0_eq : (box27679_11_gram34_left.bind (run row27679Orientation.signs 32 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395a971a871a8b7a197a187a8b4b5938593a1938193a973a47398435091b781957197419840a397a387a8b46094b3646493b193b783817375639143804373414031)) = box27679_11_gram35_run0 := by decide +kernel

private def box27679_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram35_run0.bind (run row27679Orientation.signs 21 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395))).map Grid.toRows)
private def box27679_11_gram35_run32 : Option (Grid 12) := box27679_11_gram35_run32Rows.map Grid.ofRows
private theorem box27679_11_gram35_run32_eq : (box27679_11_gram35_run0.bind (run row27679Orientation.signs 21 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395)) = box27679_11_gram35_run32 := by decide +kernel

private theorem box27679_11_gram35_run : box27679_11_gram34_left.bind (run row27679Orientation.signs 53 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395a971a871a8b7a197a187a8b4b5938593a1938193a973a47398435091b781957197419840a397a387a8b46094b3646493b193b783817375639143804373414031) = box27679_11_gram35_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395a971a871a8b7a197a187a8b4b5938593a1938193a973a47398435091b781957197419840a397a387a8b46094b3646493b193b783817375639143804373414031 box27679_11_gram35_run0_eq (box27679_11_gram35_run32_eq)

def box27679_11_gram35 : Tree 12 := .close 53 0x706276816081705186b961a5a695a19381939853a6539843b643804375818571847185baa1878695a395a971a871a8b7a197a187a8b4b5938593a1938193a973a47398435091b781957197419840a397a387a8b46094b3646493b193b783817375639143804373414031
private theorem box27679_11_gram35_checked : box27679_11_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram35_run (by decide +kernel)

private def box27679_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram34_right.bind (run row27679Orientation.signs 32 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193a9739871a8b7a397a197a097a387a695a8b4b1938193a473b78198719571b741974190317031a387a8b4b3846493b19381738073914380435043734170414031))).map Grid.toRows)
private def box27679_11_gram36_run0 : Option (Grid 12) := box27679_11_gram36_run0Rows.map Grid.ofRows
private theorem box27679_11_gram36_run0_eq : (box27679_11_gram34_right.bind (run row27679Orientation.signs 32 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193a9739871a8b7a397a197a097a387a695a8b4b1938193a473b78198719571b741974190317031a387a8b4b3846493b19381738073914380435043734170414031)) = box27679_11_gram36_run0 := by decide +kernel

private def box27679_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram36_run0.bind (run row27679Orientation.signs 32 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193))).map Grid.toRows)
private def box27679_11_gram36_run32 : Option (Grid 12) := box27679_11_gram36_run32Rows.map Grid.ofRows
private theorem box27679_11_gram36_run32_eq : (box27679_11_gram36_run0.bind (run row27679Orientation.signs 32 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193)) = box27679_11_gram36_run32 := by decide +kernel

private def box27679_11_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram36_run32.bind (run row27679Orientation.signs 32 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095))).map Grid.toRows)
private def box27679_11_gram36_run64 : Option (Grid 12) := box27679_11_gram36_run64Rows.map Grid.ofRows
private theorem box27679_11_gram36_run64_eq : (box27679_11_gram36_run32.bind (run row27679Orientation.signs 32 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095)) = box27679_11_gram36_run64 := by decide +kernel

private def box27679_11_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram36_run64.bind (run row27679Orientation.signs 8 0xa0b880a7b096a096b064a653b6438043))).map Grid.toRows)
private def box27679_11_gram36_run96 : Option (Grid 12) := box27679_11_gram36_run96Rows.map Grid.ofRows
private theorem box27679_11_gram36_run96_eq : (box27679_11_gram36_run64.bind (run row27679Orientation.signs 8 0xa0b880a7b096a096b064a653b6438043)) = box27679_11_gram36_run96 := by decide +kernel

private theorem box27679_11_gram36_run : box27679_11_gram34_right.bind (run row27679Orientation.signs 104 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193a9739871a8b7a397a197a097a387a695a8b4b1938193a473b78198719571b741974190317031a387a8b4b3846493b19381738073914380435043734170414031) = box27679_11_gram36_run96 :=
  run_from_eq row27679Orientation.signs 32 72 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193a9739871a8b7a397a197a097a387a695a8b4b1938193a473b78198719571b741974190317031a387a8b4b3846493b19381738073914380435043734170414031 box27679_11_gram36_run0_eq (run_from_eq row27679Orientation.signs 32 40 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193 box27679_11_gram36_run32_eq (run_from_eq row27679Orientation.signs 32 8 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095 box27679_11_gram36_run64_eq (box27679_11_gram36_run96_eq)))

def box27679_11_gram36 : Tree 12 := .close 104 0xa0b880a7b096a096b064a653b643804360727062768164816081705186b963b984a7b3a561a5a395b584b384b084a174819398539843b643804375815481854153415041a49085bab5a984a7a187a095b3848193b083a873a953a6539843a043b571a4715471a49084a7a387a187a395a095a17575a38193a043b781a971a8719871a471a490a387a187a087a0958193a9739871a8b7a397a197a097a387a695a8b4b1938193a473b78198719571b741974190317031a387a8b4b3846493b19381738073914380435043734170414031
private theorem box27679_11_gram36_checked : box27679_11_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram36_run (by decide +kernel)

def box27679_11_gram34 : Tree 12 := .split 2 0xa4719741 3 4 (118392032261010) box27679_11_gram35 box27679_11_gram36
private theorem box27679_11_gram34_checked : box27679_11_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram34_run box27679_11_gram34_left_eq box27679_11_gram34_right_eq box27679_11_gram35_checked box27679_11_gram36_checked

def box27679_11_gram30 : Tree 12 := .split 2 0xb3649143 1 7 (-70895121175414) box27679_11_gram31 box27679_11_gram34
private theorem box27679_11_gram30_checked : box27679_11_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram30_run box27679_11_gram30_left_eq box27679_11_gram30_right_eq box27679_11_gram31_checked box27679_11_gram34_checked

def box27679_11_gram28 : Tree 12 := .split 0 0x0 3 4 (109943829159339) box27679_11_gram29 box27679_11_gram30
private theorem box27679_11_gram28_checked : box27679_11_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram28_run box27679_11_gram28_left_eq box27679_11_gram28_right_eq box27679_11_gram29_checked box27679_11_gram30_checked

def box27679_11_gram18 : Tree 12 := .split 0 0x0 1 7 (-79974951329477) box27679_11_gram19 box27679_11_gram28
private theorem box27679_11_gram18_checked : box27679_11_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram18_run box27679_11_gram18_left_eq box27679_11_gram18_right_eq box27679_11_gram19_checked box27679_11_gram28_checked

def box27679_11_gram16 : Tree 12 := .split 0 0x0 3 4 (93047422955997) box27679_11_gram17 box27679_11_gram18
theorem box27679_11_gram16_checked : box27679_11_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram16_run box27679_11_gram16_left_eq box27679_11_gram16_right_eq box27679_11_gram17_checked box27679_11_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
