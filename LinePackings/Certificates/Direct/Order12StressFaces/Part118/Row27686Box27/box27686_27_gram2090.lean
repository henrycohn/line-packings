module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2089_left.bind (run row27686Orientation.signs 5 0x61a5a62161a5a273a371))).map Grid.toRows)
private def box27686_27_gram2090_run0 : Option (Grid 12) := box27686_27_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2090_run0_eq : (box27686_27_gram2089_left.bind (run row27686Orientation.signs 5 0x61a5a62161a5a273a371)) = box27686_27_gram2090_run0 := by decide +kernel

private theorem box27686_27_gram2090_run : box27686_27_gram2089_left.bind (run row27686Orientation.signs 5 0x61a5a62161a5a273a371) = box27686_27_gram2090_run0 :=
  box27686_27_gram2090_run0_eq

private def box27686_27_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2090_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2090_left : Option (Grid 12) := box27686_27_gram2090_leftRows.map Grid.ofRows
private theorem box27686_27_gram2090_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2090_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2090_left := by decide +kernel

private def box27686_27_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2090_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2090_right : Option (Grid 12) := box27686_27_gram2090_rightRows.map Grid.ofRows
private theorem box27686_27_gram2090_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2090_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2090_right := by decide +kernel

private def box27686_27_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2090_left.bind (run row27686Orientation.signs 10 0x87a1817387a143a7617587a375a1a471a3717621))).map Grid.toRows)
private def box27686_27_gram2091_run0 : Option (Grid 12) := box27686_27_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2091_run0_eq : (box27686_27_gram2090_left.bind (run row27686Orientation.signs 10 0x87a1817387a143a7617587a375a1a471a3717621)) = box27686_27_gram2091_run0 := by decide +kernel

private theorem box27686_27_gram2091_run : box27686_27_gram2090_left.bind (run row27686Orientation.signs 10 0x87a1817387a143a7617587a375a1a471a3717621) = box27686_27_gram2091_run0 :=
  box27686_27_gram2091_run0_eq

private def box27686_27_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2091_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2091_left : Option (Grid 12) := box27686_27_gram2091_leftRows.map Grid.ofRows
private theorem box27686_27_gram2091_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2091_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2091_left := by decide +kernel

private def box27686_27_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2091_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2091_right : Option (Grid 12) := box27686_27_gram2091_rightRows.map Grid.ofRows
private theorem box27686_27_gram2091_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2091_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2091_right := by decide +kernel

private def box27686_27_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2091_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a62186217621984091402130321084a761a582a3a273827352738173217380739143904387a182a150314031a6212130321043a787a3a27381732173a371537143717031))).map Grid.toRows)
private def box27686_27_gram2092_run0 : Option (Grid 12) := box27686_27_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2092_run0_eq : (box27686_27_gram2091_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a62186217621984091402130321084a761a582a3a273827352738173217380739143904387a182a150314031a6212130321043a787a3a27381732173a371537143717031)) = box27686_27_gram2092_run0 := by decide +kernel

private def box27686_27_gram2092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2092_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a6218621))).map Grid.toRows)
private def box27686_27_gram2092_run32 : Option (Grid 12) := box27686_27_gram2092_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2092_run32_eq : (box27686_27_gram2092_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a6218621)) = box27686_27_gram2092_run32 := by decide +kernel

private def box27686_27_gram2092_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2092_run32.bind (run row27686Orientation.signs 11 0x6431649063b996b8b39898b661a596716471a6218621))).map Grid.toRows)
private def box27686_27_gram2092_run64 : Option (Grid 12) := box27686_27_gram2092_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2092_run64_eq : (box27686_27_gram2092_run32.bind (run row27686Orientation.signs 11 0x6431649063b996b8b39898b661a596716471a6218621)) = box27686_27_gram2092_run64 := by decide +kernel

private theorem box27686_27_gram2092_run : box27686_27_gram2091_left.bind (run row27686Orientation.signs 75 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a62186217621984091402130321084a761a582a3a273827352738173217380739143904387a182a150314031a6212130321043a787a3a27381732173a371537143717031) = box27686_27_gram2092_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a62186217621984091402130321084a761a582a3a273827352738173217380739143904387a182a150314031a6212130321043a787a3a27381732173a371537143717031 box27686_27_gram2092_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a6218621 box27686_27_gram2092_run32_eq (box27686_27_gram2092_run64_eq))

def box27686_27_gram2092 : Tree 12 := .close 75 0x6431649063b996b8b39898b661a596716471a6218621984086b996b884a798b661a582a3a273827387a19671a621862176219840321086b996b884a798b661a582a3a27381732173605287a182a196719731a62186217621984091402130321084a761a582a3a273827352738173217380739143904387a182a150314031a6212130321043a787a3a27381732173a371537143717031
private theorem box27686_27_gram2092_checked : box27686_27_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2091_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2092_run (by decide +kernel)

private def box27686_27_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2091_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173807387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031))).map Grid.toRows)
private def box27686_27_gram2093_run0 : Option (Grid 12) := box27686_27_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2093_run0_eq : (box27686_27_gram2091_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173807387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031)) = box27686_27_gram2093_run0 := by decide +kernel

private def box27686_27_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2093_run0.bind (run row27686Orientation.signs 25 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173))).map Grid.toRows)
private def box27686_27_gram2093_run32 : Option (Grid 12) := box27686_27_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2093_run32_eq : (box27686_27_gram2093_run0.bind (run row27686Orientation.signs 25 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173)) = box27686_27_gram2093_run32 := by decide +kernel

private theorem box27686_27_gram2093_run : box27686_27_gram2091_right.bind (run row27686Orientation.signs 57 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173807387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031) = box27686_27_gram2093_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173807387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031 box27686_27_gram2093_run0_eq (box27686_27_gram2093_run32_eq)

def box27686_27_gram2093 : Tree 12 := .close 57 0x862186b996b898b661a582738173217387a196718261a621862176219840321086b996b884a798b661a5a273827381732173807387a196719731a6218621762198409140321084a761a5a27382738173217380739143904387a182a14031a621321043a787a3a27381732173a37143717031
private theorem box27686_27_gram2093_checked : box27686_27_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2091_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2093_run (by decide +kernel)

def box27686_27_gram2091 : Tree 12 := .split 10 0x87a1817387a143a7617587a375a1a471a3717621 3 7 (38196065456498) box27686_27_gram2092 box27686_27_gram2093
private theorem box27686_27_gram2091_checked : box27686_27_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2090_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2091_run box27686_27_gram2091_left_eq box27686_27_gram2091_right_eq box27686_27_gram2092_checked box27686_27_gram2093_checked

private def box27686_27_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2090_right.bind (run row27686Orientation.signs 8 0x50319143537143a775a1a47154714371))).map Grid.toRows)
private def box27686_27_gram2094_run0 : Option (Grid 12) := box27686_27_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2094_run0_eq : (box27686_27_gram2090_right.bind (run row27686Orientation.signs 8 0x50319143537143a775a1a47154714371)) = box27686_27_gram2094_run0 := by decide +kernel

private theorem box27686_27_gram2094_run : box27686_27_gram2090_right.bind (run row27686Orientation.signs 8 0x50319143537143a775a1a47154714371) = box27686_27_gram2094_run0 :=
  box27686_27_gram2094_run0_eq

private def box27686_27_gram2094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2094_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2094_left : Option (Grid 12) := box27686_27_gram2094_leftRows.map Grid.ofRows
private theorem box27686_27_gram2094_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2094_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2094_left := by decide +kernel

private def box27686_27_gram2094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2094_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2094_right : Option (Grid 12) := box27686_27_gram2094_rightRows.map Grid.ofRows
private theorem box27686_27_gram2094_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2094_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2094_right := by decide +kernel

private def box27686_27_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2094_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130321061a5a974a27321739753954353719731a621954091402130321061a5957475a3a27381732173507350314031a6212130321043a787a32173a37153719731))).map Grid.toRows)
private def box27686_27_gram2095_run0 : Option (Grid 12) := box27686_27_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2095_run0_eq : (box27686_27_gram2094_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130321061a5a974a27321739753954353719731a621954091402130321061a5957475a3a27381732173507350314031a6212130321043a787a32173a37153719731)) = box27686_27_gram2095_run0 := by decide +kernel

private def box27686_27_gram2095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2095_run0.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130))).map Grid.toRows)
private def box27686_27_gram2095_run32 : Option (Grid 12) := box27686_27_gram2095_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2095_run32_eq : (box27686_27_gram2095_run0.bind (run row27686Orientation.signs 23 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130)) = box27686_27_gram2095_run32 := by decide +kernel

private theorem box27686_27_gram2095_run : box27686_27_gram2094_left.bind (run row27686Orientation.signs 55 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130321061a5a974a27321739753954353719731a621954091402130321061a5957475a3a27381732173507350314031a6212130321043a787a32173a37153719731) = box27686_27_gram2095_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130321061a5a974a27321739753954353719731a621954091402130321061a5957475a3a27381732173507350314031a6212130321043a787a32173a37153719731 box27686_27_gram2095_run0_eq (box27686_27_gram2095_run32_eq)

private def box27686_27_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2095_run32 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2095_left : Option (Grid 12) := box27686_27_gram2095_leftRows.map Grid.ofRows
private theorem box27686_27_gram2095_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2095_run32 0 0 1 10 (124242844696180) false = box27686_27_gram2095_left := by decide +kernel

private def box27686_27_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2095_run32 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2095_right : Option (Grid 12) := box27686_27_gram2095_rightRows.map Grid.ofRows
private theorem box27686_27_gram2095_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2095_run32 0 0 1 10 (124242844696180) true = box27686_27_gram2095_right := by decide +kernel

private def box27686_27_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2095_left.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b661a5817398a287a1a621862192a0964064a561a5a97487a392a382a3a2738173a07397539543607287a175a154a182a1a4716471a371a6217621a0216021))).map Grid.toRows)
private def box27686_27_gram2096_run0 : Option (Grid 12) := box27686_27_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2096_run0_eq : (box27686_27_gram2095_left.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b661a5817398a287a1a621862192a0964064a561a5a97487a392a382a3a2738173a07397539543607287a175a154a182a1a4716471a371a6217621a0216021)) = box27686_27_gram2096_run0 := by decide +kernel

private def box27686_27_gram2096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2096_run0.bind (run row27686Orientation.signs 8 0x816281326132826186b963b996b8b398))).map Grid.toRows)
private def box27686_27_gram2096_run32 : Option (Grid 12) := box27686_27_gram2096_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2096_run32_eq : (box27686_27_gram2096_run0.bind (run row27686Orientation.signs 8 0x816281326132826186b963b996b8b398)) = box27686_27_gram2096_run32 := by decide +kernel

private theorem box27686_27_gram2096_run : box27686_27_gram2095_left.bind (run row27686Orientation.signs 40 0x816281326132826186b963b996b8b39898b661a5817398a287a1a621862192a0964064a561a5a97487a392a382a3a2738173a07397539543607287a175a154a182a1a4716471a371a6217621a0216021) = box27686_27_gram2096_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x816281326132826186b963b996b8b39898b661a5817398a287a1a621862192a0964064a561a5a97487a392a382a3a2738173a07397539543607287a175a154a182a1a4716471a371a6217621a0216021 box27686_27_gram2096_run0_eq (box27686_27_gram2096_run32_eq)

def box27686_27_gram2096 : Tree 12 := .close 40 0x816281326132826186b963b996b8b39898b661a5817398a287a1a621862192a0964064a561a5a97487a392a382a3a2738173a07397539543607287a175a154a182a1a4716471a371a6217621a0216021
private theorem box27686_27_gram2096_checked : box27686_27_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2095_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2096_run (by decide +kernel)

private def box27686_27_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2095_right.bind (run row27686Orientation.signs 32 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a382a390a3b783827381739753954391436072b16287a1647153714031a6217621a021602143a761a5a97487a3a273a0739753954375a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2097_run0 : Option (Grid 12) := box27686_27_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2097_run0_eq : (box27686_27_gram2095_right.bind (run row27686Orientation.signs 32 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a382a390a3b783827381739753954391436072b16287a1647153714031a6217621a021602143a761a5a97487a3a273a0739753954375a154a182a1a471a371a621)) = box27686_27_gram2097_run0 := by decide +kernel

private def box27686_27_gram2097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2097_run0.bind (run row27686Orientation.signs 32 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a3))).map Grid.toRows)
private def box27686_27_gram2097_run32 : Option (Grid 12) := box27686_27_gram2097_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2097_run32_eq : (box27686_27_gram2097_run0.bind (run row27686Orientation.signs 32 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a3)) = box27686_27_gram2097_run32 := by decide +kernel

private def box27686_27_gram2097_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2097_run32.bind (run row27686Orientation.signs 2 0xb764b493))).map Grid.toRows)
private def box27686_27_gram2097_run64 : Option (Grid 12) := box27686_27_gram2097_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2097_run64_eq : (box27686_27_gram2097_run32.bind (run row27686Orientation.signs 2 0xb764b493)) = box27686_27_gram2097_run64 := by decide +kernel

private theorem box27686_27_gram2097_run : box27686_27_gram2095_right.bind (run row27686Orientation.signs 66 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a382a390a3b783827381739753954391436072b16287a1647153714031a6217621a021602143a761a5a97487a3a273a0739753954375a154a182a1a471a371a621) = box27686_27_gram2097_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a382a390a3b783827381739753954391436072b16287a1647153714031a6217621a021602143a761a5a97487a3a273a0739753954375a154a182a1a471a371a621 box27686_27_gram2097_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a3 box27686_27_gram2097_run32_eq (box27686_27_gram2097_run64_eq))

def box27686_27_gram2097 : Tree 12 := .close 66 0xb764b4936493b763765364537632b781b371637163b996b8b39898b6b17661a5b193b78398a287a1b781b381a6218621762192a09640b17664a561a5b175b794a97492a382a390a3b783827381739753954391436072b16287a1647153714031a6217621a021602143a761a5a97487a3a273a0739753954375a154a182a1a471a371a621
private theorem box27686_27_gram2097_checked : box27686_27_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2095_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2097_run (by decide +kernel)

def box27686_27_gram2095 : Tree 12 := .split 55 0x61a5a62161a5a62161a5a273a6212130321061a5a27382732173a6212130321061a5a2732173a0737032a6212130321061a5a974a27321739753954353719731a621954091402130321061a5957475a3a27381732173507350314031a6212130321043a787a32173a37153719731 1 10 (124242844696180) box27686_27_gram2096 box27686_27_gram2097
private theorem box27686_27_gram2095_checked : box27686_27_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2094_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2095_run box27686_27_gram2095_left_eq box27686_27_gram2095_right_eq box27686_27_gram2096_checked box27686_27_gram2097_checked

private def box27686_27_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2094_right.bind (run row27686Orientation.signs 32 0x7621602161a56471a62176212130321061a5a27321737032a62121303210a2738173217387a12130321061a582738173217397314031a6212130321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_27_gram2098_run0 : Option (Grid 12) := box27686_27_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2098_run0_eq : (box27686_27_gram2094_right.bind (run row27686Orientation.signs 32 0x7621602161a56471a62176212130321061a5a27321737032a62121303210a2738173217387a12130321061a582738173217397314031a6212130321043a787a32173a37143717031)) = box27686_27_gram2098_run0 := by decide +kernel

private def box27686_27_gram2098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2098_run0.bind (run row27686Orientation.signs 4 0x7621602161a56471))).map Grid.toRows)
private def box27686_27_gram2098_run32 : Option (Grid 12) := box27686_27_gram2098_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2098_run32_eq : (box27686_27_gram2098_run0.bind (run row27686Orientation.signs 4 0x7621602161a56471)) = box27686_27_gram2098_run32 := by decide +kernel

private theorem box27686_27_gram2098_run : box27686_27_gram2094_right.bind (run row27686Orientation.signs 36 0x7621602161a56471a62176212130321061a5a27321737032a62121303210a2738173217387a12130321061a582738173217397314031a6212130321043a787a32173a37143717031) = box27686_27_gram2098_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7621602161a56471a62176212130321061a5a27321737032a62121303210a2738173217387a12130321061a582738173217397314031a6212130321043a787a32173a37143717031 box27686_27_gram2098_run0_eq (box27686_27_gram2098_run32_eq)

private def box27686_27_gram2098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2098_run32 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2098_left : Option (Grid 12) := box27686_27_gram2098_leftRows.map Grid.ofRows
private theorem box27686_27_gram2098_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2098_run32 0 0 1 10 (124242844696180) false = box27686_27_gram2098_left := by decide +kernel

private def box27686_27_gram2098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2098_run32 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2098_right : Option (Grid 12) := box27686_27_gram2098_rightRows.map Grid.ofRows
private theorem box27686_27_gram2098_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2098_run32 0 0 1 10 (124242844696180) true = box27686_27_gram2098_right := by decide +kernel

private def box27686_27_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2098_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a974a68163719731862176219840964086b996b898b664a561a58173807397539543914387a184a1a62186219840964084a764a561a5957487a382a380a3a2738173a073807387a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2099_run0 : Option (Grid 12) := box27686_27_gram2099_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2099_run0_eq : (box27686_27_gram2098_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a974a68163719731862176219840964086b996b898b664a561a58173807397539543914387a184a1a62186219840964084a764a561a5957487a382a380a3a2738173a073807387a154a182a1a471a371a621)) = box27686_27_gram2099_run0 := by decide +kernel

private def box27686_27_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2099_run0.bind (run row27686Orientation.signs 12 0x63a996b898b6a974a68163719731862176219840964086b9))).map Grid.toRows)
private def box27686_27_gram2099_run32 : Option (Grid 12) := box27686_27_gram2099_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2099_run32_eq : (box27686_27_gram2099_run0.bind (run row27686Orientation.signs 12 0x63a996b898b6a974a68163719731862176219840964086b9)) = box27686_27_gram2099_run32 := by decide +kernel

private theorem box27686_27_gram2099_run : box27686_27_gram2098_left.bind (run row27686Orientation.signs 44 0x63a996b898b6a974a68163719731862176219840964086b996b898b664a561a58173807397539543914387a184a1a62186219840964084a764a561a5957487a382a380a3a2738173a073807387a154a182a1a471a371a621) = box27686_27_gram2099_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63a996b898b6a974a68163719731862176219840964086b996b898b664a561a58173807397539543914387a184a1a62186219840964084a764a561a5957487a382a380a3a2738173a073807387a154a182a1a471a371a621 box27686_27_gram2099_run0_eq (box27686_27_gram2099_run32_eq)

def box27686_27_gram2099 : Tree 12 := .close 44 0x63a996b898b6a974a68163719731862176219840964086b996b898b664a561a58173807397539543914387a184a1a62186219840964084a764a561a5957487a382a380a3a2738173a073807387a154a182a1a471a371a621
private theorem box27686_27_gram2099_checked : box27686_27_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2098_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2099_run (by decide +kernel)

private def box27686_27_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2098_right.bind (run row27686Orientation.signs 32 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a5647552738173807384a2605287a16471537142314031a621862176219840964084a743a761a56475617587a382a3a273527381738073507387a175a164a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2100_run0 : Option (Grid 12) := box27686_27_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2100_run0_eq : (box27686_27_gram2098_right.bind (run row27686Orientation.signs 32 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a5647552738173807384a2605287a16471537142314031a621862176219840964084a743a761a56475617587a382a3a273527381738073507387a175a164a154a182a1a471a371a621)) = box27686_27_gram2100_run0 := by decide +kernel

private def box27686_27_gram2100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2100_run0.bind (run row27686Orientation.signs 26 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a56475527381738073))).map Grid.toRows)
private def box27686_27_gram2100_run32 : Option (Grid 12) := box27686_27_gram2100_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2100_run32_eq : (box27686_27_gram2100_run0.bind (run row27686Orientation.signs 26 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a56475527381738073)) = box27686_27_gram2100_run32 := by decide +kernel

private theorem box27686_27_gram2100_run : box27686_27_gram2098_right.bind (run row27686Orientation.signs 58 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a5647552738173807384a2605287a16471537142314031a621862176219840964084a743a761a56475617587a382a3a273527381738073507387a175a164a154a182a1a471a371a621) = box27686_27_gram2100_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a5647552738173807384a2605287a16471537142314031a621862176219840964084a743a761a56475617587a382a3a273527381738073507387a175a164a154a182a1a471a371a621 box27686_27_gram2100_run0_eq (box27686_27_gram2100_run32_eq)

def box27686_27_gram2100 : Tree 12 := .close 58 0x21a52165a27361735263a38276326371826186b963b996b8b39898b661a5a62186219840964096b898b661a5647552738173807384a2605287a16471537142314031a621862176219840964084a743a761a56475617587a382a3a273527381738073507387a175a164a154a182a1a471a371a621
private theorem box27686_27_gram2100_checked : box27686_27_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2098_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2100_run (by decide +kernel)

def box27686_27_gram2098 : Tree 12 := .split 36 0x7621602161a56471a62176212130321061a5a27321737032a62121303210a2738173217387a12130321061a582738173217397314031a6212130321043a787a32173a37143717031 1 10 (124242844696180) box27686_27_gram2099 box27686_27_gram2100
private theorem box27686_27_gram2098_checked : box27686_27_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2094_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2098_run box27686_27_gram2098_left_eq box27686_27_gram2098_right_eq box27686_27_gram2099_checked box27686_27_gram2100_checked

def box27686_27_gram2094 : Tree 12 := .split 8 0x50319143537143a775a1a47154714371 3 7 (38196065456498) box27686_27_gram2095 box27686_27_gram2098
private theorem box27686_27_gram2094_checked : box27686_27_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2090_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2094_run box27686_27_gram2094_left_eq box27686_27_gram2094_right_eq box27686_27_gram2095_checked box27686_27_gram2098_checked

def box27686_27_gram2090 : Tree 12 := .split 5 0x61a5a62161a5a273a371 1 7 (-39416545444152) box27686_27_gram2091 box27686_27_gram2094
theorem box27686_27_gram2090_checked : box27686_27_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2089_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2090_run box27686_27_gram2090_left_eq box27686_27_gram2090_right_eq box27686_27_gram2091_checked box27686_27_gram2094_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
