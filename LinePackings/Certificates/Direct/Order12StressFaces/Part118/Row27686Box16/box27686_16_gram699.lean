module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram685_right.bind (run row27686Orientation.signs 6 0x213032102173321021734371))).map Grid.toRows)
private def box27686_16_gram699_run0 : Option (Grid 12) := box27686_16_gram699_run0Rows.map Grid.ofRows
private theorem box27686_16_gram699_run0_eq : (box27686_16_gram685_right.bind (run row27686Orientation.signs 6 0x213032102173321021734371)) = box27686_16_gram699_run0 := by decide +kernel

private theorem box27686_16_gram699_run : box27686_16_gram685_right.bind (run row27686Orientation.signs 6 0x213032102173321021734371) = box27686_16_gram699_run0 :=
  box27686_16_gram699_run0_eq

private def box27686_16_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram699_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram699_left : Option (Grid 12) := box27686_16_gram699_leftRows.map Grid.ofRows
private theorem box27686_16_gram699_left_eq : splitChild? row27686Orientation.signs box27686_16_gram699_run0 0 0 1 10 (91492429629098) false = box27686_16_gram699_left := by decide +kernel

private def box27686_16_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram699_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram699_right : Option (Grid 12) := box27686_16_gram699_rightRows.map Grid.ofRows
private theorem box27686_16_gram699_right_eq : splitChild? row27686Orientation.signs box27686_16_gram699_run0 0 0 1 10 (91492429629098) true = box27686_16_gram699_right := by decide +kernel

private def box27686_16_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram699_left.bind (run row27686Orientation.signs 7 0x8471321021303210217375a13210))).map Grid.toRows)
private def box27686_16_gram700_run0 : Option (Grid 12) := box27686_16_gram700_run0Rows.map Grid.ofRows
private theorem box27686_16_gram700_run0_eq : (box27686_16_gram699_left.bind (run row27686Orientation.signs 7 0x8471321021303210217375a13210)) = box27686_16_gram700_run0 := by decide +kernel

private theorem box27686_16_gram700_run : box27686_16_gram699_left.bind (run row27686Orientation.signs 7 0x8471321021303210217375a13210) = box27686_16_gram700_run0 :=
  box27686_16_gram700_run0_eq

private def box27686_16_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram700_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram700_left : Option (Grid 12) := box27686_16_gram700_leftRows.map Grid.ofRows
private theorem box27686_16_gram700_left_eq : splitChild? row27686Orientation.signs box27686_16_gram700_run0 0 0 3 7 (51741067376034) false = box27686_16_gram700_left := by decide +kernel

private def box27686_16_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram700_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram700_right : Option (Grid 12) := box27686_16_gram700_rightRows.map Grid.ofRows
private theorem box27686_16_gram700_right_eq : splitChild? row27686Orientation.signs box27686_16_gram700_run0 0 0 3 7 (51741067376034) true = box27686_16_gram700_right := by decide +kernel

private def box27686_16_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram700_left.bind (run row27686Orientation.signs 25 0x9830213052738173807387a132108173703287a1213032108173217387a12130321021732130632032102173607253717031))).map Grid.toRows)
private def box27686_16_gram701_run0 : Option (Grid 12) := box27686_16_gram701_run0Rows.map Grid.ofRows
private theorem box27686_16_gram701_run0_eq : (box27686_16_gram700_left.bind (run row27686Orientation.signs 25 0x9830213052738173807387a132108173703287a1213032108173217387a12130321021732130632032102173607253717031)) = box27686_16_gram701_run0 := by decide +kernel

private theorem box27686_16_gram701_run : box27686_16_gram700_left.bind (run row27686Orientation.signs 25 0x9830213052738173807387a132108173703287a1213032108173217387a12130321021732130632032102173607253717031) = box27686_16_gram701_run0 :=
  box27686_16_gram701_run0_eq

private def box27686_16_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram701_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram701_left : Option (Grid 12) := box27686_16_gram701_leftRows.map Grid.ofRows
private theorem box27686_16_gram701_left_eq : splitChild? row27686Orientation.signs box27686_16_gram701_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram701_left := by decide +kernel

private def box27686_16_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram701_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram701_right : Option (Grid 12) := box27686_16_gram701_rightRows.map Grid.ofRows
private theorem box27686_16_gram701_right_eq : splitChild? row27686Orientation.signs box27686_16_gram701_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram701_right := by decide +kernel

private def box27686_16_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram701_left.bind (run row27686Orientation.signs 32 0x819798b686736352763287a196719731762196b863a861a5a685917497835273a6539843635284a19871857153714371973186218490918084a743a761a591749783827352738173a6537653635287a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram702_run0 : Option (Grid 12) := box27686_16_gram702_run0Rows.map Grid.ofRows
private theorem box27686_16_gram702_run0_eq : (box27686_16_gram701_left.bind (run row27686Orientation.signs 32 0x819798b686736352763287a196719731762196b863a861a5a685917497835273a6539843635284a19871857153714371973186218490918084a743a761a591749783827352738173a6537653635287a175a1a471a371)) = box27686_16_gram702_run0 := by decide +kernel

private def box27686_16_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram702_run0.bind (run row27686Orientation.signs 11 0x819798b686736352763287a196719731762196b863a8))).map Grid.toRows)
private def box27686_16_gram702_run32 : Option (Grid 12) := box27686_16_gram702_run32Rows.map Grid.ofRows
private theorem box27686_16_gram702_run32_eq : (box27686_16_gram702_run0.bind (run row27686Orientation.signs 11 0x819798b686736352763287a196719731762196b863a8)) = box27686_16_gram702_run32 := by decide +kernel

private theorem box27686_16_gram702_run : box27686_16_gram701_left.bind (run row27686Orientation.signs 43 0x819798b686736352763287a196719731762196b863a861a5a685917497835273a6539843635284a19871857153714371973186218490918084a743a761a591749783827352738173a6537653635287a175a1a471a371) = box27686_16_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x819798b686736352763287a196719731762196b863a861a5a685917497835273a6539843635284a19871857153714371973186218490918084a743a761a591749783827352738173a6537653635287a175a1a471a371 box27686_16_gram702_run0_eq (box27686_16_gram702_run32_eq)

def box27686_16_gram702 : Tree 12 := .close 43 0x819798b686736352763287a196719731762196b863a861a5a685917497835273a6539843635284a19871857153714371973186218490918084a743a761a591749783827352738173a6537653635287a175a1a471a371
private theorem box27686_16_gram702_checked : box27686_16_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram702_run (by decide +kernel)

private def box27686_16_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram701_right.bind (run row27686Orientation.signs 29 0x8053856286718571826186217621213032106187617582735273817387a1537176212130321061a581732173a6537653635287a175a1a3715371))).map Grid.toRows)
private def box27686_16_gram703_run0 : Option (Grid 12) := box27686_16_gram703_run0Rows.map Grid.ofRows
private theorem box27686_16_gram703_run0_eq : (box27686_16_gram701_right.bind (run row27686Orientation.signs 29 0x8053856286718571826186217621213032106187617582735273817387a1537176212130321061a581732173a6537653635287a175a1a3715371)) = box27686_16_gram703_run0 := by decide +kernel

private theorem box27686_16_gram703_run : box27686_16_gram701_right.bind (run row27686Orientation.signs 29 0x8053856286718571826186217621213032106187617582735273817387a1537176212130321061a581732173a6537653635287a175a1a3715371) = box27686_16_gram703_run0 :=
  box27686_16_gram703_run0_eq

def box27686_16_gram703 : Tree 12 := .close 29 0x8053856286718571826186217621213032106187617582735273817387a1537176212130321061a581732173a6537653635287a175a1a3715371
private theorem box27686_16_gram703_checked : box27686_16_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram701_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram703_run (by decide +kernel)

def box27686_16_gram701 : Tree 12 := .split 25 0x9830213052738173807387a132108173703287a1213032108173217387a12130321021732130632032102173607253717031 1 7 (-33774600269927) box27686_16_gram702 box27686_16_gram703
private theorem box27686_16_gram701_checked : box27686_16_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram701_run box27686_16_gram701_left_eq box27686_16_gram701_right_eq box27686_16_gram702_checked box27686_16_gram703_checked

private def box27686_16_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram700_right.bind (run row27686Orientation.signs 16 0x21303210817387a121303210817363722130321087a121303210213032102173))).map Grid.toRows)
private def box27686_16_gram704_run0 : Option (Grid 12) := box27686_16_gram704_run0Rows.map Grid.ofRows
private theorem box27686_16_gram704_run0_eq : (box27686_16_gram700_right.bind (run row27686Orientation.signs 16 0x21303210817387a121303210817363722130321087a121303210213032102173)) = box27686_16_gram704_run0 := by decide +kernel

private theorem box27686_16_gram704_run : box27686_16_gram700_right.bind (run row27686Orientation.signs 16 0x21303210817387a121303210817363722130321087a121303210213032102173) = box27686_16_gram704_run0 :=
  box27686_16_gram704_run0_eq

private def box27686_16_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram704_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram704_left : Option (Grid 12) := box27686_16_gram704_leftRows.map Grid.ofRows
private theorem box27686_16_gram704_left_eq : splitChild? row27686Orientation.signs box27686_16_gram704_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram704_left := by decide +kernel

private def box27686_16_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram704_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram704_right : Option (Grid 12) := box27686_16_gram704_rightRows.map Grid.ofRows
private theorem box27686_16_gram704_right_eq : splitChild? row27686Orientation.signs box27686_16_gram704_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram704_right := by decide +kernel

private def box27686_16_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram704_left.bind (run row27686Orientation.signs 32 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a653635287a184719031403191809840321091748493a9839783527381732173807387a184a15471537143714031984084a743a78173807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram705_run0 : Option (Grid 12) := box27686_16_gram705_run0Rows.map Grid.ofRows
private theorem box27686_16_gram705_run0_eq : (box27686_16_gram704_left.bind (run row27686Orientation.signs 32 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a653635287a184719031403191809840321091748493a9839783527381732173807387a184a15471537143714031984084a743a78173807387a175a1a471a37143717031)) = box27686_16_gram705_run0 := by decide +kernel

private def box27686_16_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram705_run0.bind (run row27686Orientation.signs 31 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a6536352))).map Grid.toRows)
private def box27686_16_gram705_run32 : Option (Grid 12) := box27686_16_gram705_run32Rows.map Grid.ofRows
private theorem box27686_16_gram705_run32_eq : (box27686_16_gram705_run0.bind (run row27686Orientation.signs 31 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a6536352)) = box27686_16_gram705_run32 := by decide +kernel

private theorem box27686_16_gram705_run : box27686_16_gram704_left.bind (run row27686Orientation.signs 63 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a653635287a184719031403191809840321091748493a9839783527381732173807387a184a15471537143714031984084a743a78173807387a175a1a471a37143717031) = box27686_16_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a653635287a184719031403191809840321091748493a9839783527381732173807387a184a15471537143714031984084a743a78173807387a175a1a471a37143717031 box27686_16_gram705_run0_eq (box27686_16_gram705_run32_eq)

def box27686_16_gram705 : Tree 12 := .close 63 0xa17661a5a695a6856175a974a67395737632954185419731321063b996b8b39891749783917387a185718621984061a581939783827391732173a653635287a184719031403191809840321091748493a9839783527381732173807387a184a15471537143714031984084a743a78173807387a175a1a471a37143717031
private theorem box27686_16_gram705_checked : box27686_16_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram704_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram705_run (by decide +kernel)

private def box27686_16_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram704_right.bind (run row27686Orientation.signs 32 0x63828672637276327681637182617621321063876187617582738173763287a12130321063a88173635287a1a62186212130321061a5a6858573a273827352738173a65386537653635287a1857153712130321052738173217387a175a1a3715371))).map Grid.toRows)
private def box27686_16_gram706_run0 : Option (Grid 12) := box27686_16_gram706_run0Rows.map Grid.ofRows
private theorem box27686_16_gram706_run0_eq : (box27686_16_gram704_right.bind (run row27686Orientation.signs 32 0x63828672637276327681637182617621321063876187617582738173763287a12130321063a88173635287a1a62186212130321061a5a6858573a273827352738173a65386537653635287a1857153712130321052738173217387a175a1a3715371)) = box27686_16_gram706_run0 := by decide +kernel

private def box27686_16_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram706_run0.bind (run row27686Orientation.signs 17 0x63828672637276327681637182617621321063876187617582738173763287a12130))).map Grid.toRows)
private def box27686_16_gram706_run32 : Option (Grid 12) := box27686_16_gram706_run32Rows.map Grid.ofRows
private theorem box27686_16_gram706_run32_eq : (box27686_16_gram706_run0.bind (run row27686Orientation.signs 17 0x63828672637276327681637182617621321063876187617582738173763287a12130)) = box27686_16_gram706_run32 := by decide +kernel

private theorem box27686_16_gram706_run : box27686_16_gram704_right.bind (run row27686Orientation.signs 49 0x63828672637276327681637182617621321063876187617582738173763287a12130321063a88173635287a1a62186212130321061a5a6858573a273827352738173a65386537653635287a1857153712130321052738173217387a175a1a3715371) = box27686_16_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63828672637276327681637182617621321063876187617582738173763287a12130321063a88173635287a1a62186212130321061a5a6858573a273827352738173a65386537653635287a1857153712130321052738173217387a175a1a3715371 box27686_16_gram706_run0_eq (box27686_16_gram706_run32_eq)

def box27686_16_gram706 : Tree 12 := .close 49 0x63828672637276327681637182617621321063876187617582738173763287a12130321063a88173635287a1a62186212130321061a5a6858573a273827352738173a65386537653635287a1857153712130321052738173217387a175a1a3715371
private theorem box27686_16_gram706_checked : box27686_16_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram704_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram706_run (by decide +kernel)

def box27686_16_gram704 : Tree 12 := .split 16 0x21303210817387a121303210817363722130321087a121303210213032102173 1 7 (-33774600269927) box27686_16_gram705 box27686_16_gram706
private theorem box27686_16_gram704_checked : box27686_16_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram704_run box27686_16_gram704_left_eq box27686_16_gram704_right_eq box27686_16_gram705_checked box27686_16_gram706_checked

def box27686_16_gram700 : Tree 12 := .split 7 0x8471321021303210217375a13210 3 7 (51741067376034) box27686_16_gram701 box27686_16_gram704
private theorem box27686_16_gram700_checked : box27686_16_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram700_run box27686_16_gram700_left_eq box27686_16_gram700_right_eq box27686_16_gram701_checked box27686_16_gram704_checked

private def box27686_16_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram699_right.bind (run row27686Orientation.signs 13 0x63723210765363722130321087a3217375a1a471a37121303210))).map Grid.toRows)
private def box27686_16_gram707_run0 : Option (Grid 12) := box27686_16_gram707_run0Rows.map Grid.ofRows
private theorem box27686_16_gram707_run0_eq : (box27686_16_gram699_right.bind (run row27686Orientation.signs 13 0x63723210765363722130321087a3217375a1a471a37121303210)) = box27686_16_gram707_run0 := by decide +kernel

private theorem box27686_16_gram707_run : box27686_16_gram699_right.bind (run row27686Orientation.signs 13 0x63723210765363722130321087a3217375a1a471a37121303210) = box27686_16_gram707_run0 :=
  box27686_16_gram707_run0_eq

private def box27686_16_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram707_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram707_left : Option (Grid 12) := box27686_16_gram707_leftRows.map Grid.ofRows
private theorem box27686_16_gram707_left_eq : splitChild? row27686Orientation.signs box27686_16_gram707_run0 0 0 3 7 (51741067376034) false = box27686_16_gram707_left := by decide +kernel

private def box27686_16_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram707_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram707_right : Option (Grid 12) := box27686_16_gram707_rightRows.map Grid.ofRows
private theorem box27686_16_gram707_right_eq : splitChild? row27686Orientation.signs box27686_16_gram707_run0 0 0 3 7 (51741067376034) true = box27686_16_gram707_right := by decide +kernel

private def box27686_16_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram707_left.bind (run row27686Orientation.signs 32 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5817387a1a62121303210a2738173217387a12130321061a581732173a653635287a140312130321043a7527381732173637287a1a3715371))).map Grid.toRows)
private def box27686_16_gram708_run0 : Option (Grid 12) := box27686_16_gram708_run0Rows.map Grid.ofRows
private theorem box27686_16_gram708_run0_eq : (box27686_16_gram707_left.bind (run row27686Orientation.signs 32 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5817387a1a62121303210a2738173217387a12130321061a581732173a653635287a140312130321043a7527381732173637287a1a3715371)) = box27686_16_gram708_run0 := by decide +kernel

private def box27686_16_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram708_run0.bind (run row27686Orientation.signs 17 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1))).map Grid.toRows)
private def box27686_16_gram708_run32 : Option (Grid 12) := box27686_16_gram708_run32Rows.map Grid.ofRows
private theorem box27686_16_gram708_run32_eq : (box27686_16_gram708_run0.bind (run row27686Orientation.signs 17 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1)) = box27686_16_gram708_run32 := by decide +kernel

private theorem box27686_16_gram708_run : box27686_16_gram707_left.bind (run row27686Orientation.signs 49 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5817387a1a62121303210a2738173217387a12130321061a581732173a653635287a140312130321043a7527381732173637287a1a3715371) = box27686_16_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5817387a1a62121303210a2738173217387a12130321061a581732173a653635287a140312130321043a7527381732173637287a1a3715371 box27686_16_gram708_run0_eq (box27686_16_gram708_run32_eq)

private def box27686_16_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram708_run32 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram708_left : Option (Grid 12) := box27686_16_gram708_leftRows.map Grid.ofRows
private theorem box27686_16_gram708_left_eq : splitChild? row27686Orientation.signs box27686_16_gram708_run32 0 0 1 7 (-33774600269927) false = box27686_16_gram708_left := by decide +kernel

private def box27686_16_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram708_run32 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram708_right : Option (Grid 12) := box27686_16_gram708_rightRows.map Grid.ofRows
private theorem box27686_16_gram708_right_eq : splitChild? row27686Orientation.signs box27686_16_gram708_run32 0 0 1 7 (-33774600269927) true = box27686_16_gram708_right := by decide +kernel

private def box27686_16_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram708_left.bind (run row27686Orientation.signs 32 0x98b69671973186219840914096b861a584939783827381738073914387a184a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a37143718261703186217621))).map Grid.toRows)
private def box27686_16_gram709_run0 : Option (Grid 12) := box27686_16_gram709_run0Rows.map Grid.ofRows
private theorem box27686_16_gram709_run0_eq : (box27686_16_gram708_left.bind (run row27686Orientation.signs 32 0x98b69671973186219840914096b861a584939783827381738073914387a184a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a37143718261703186217621)) = box27686_16_gram709_run0 := by decide +kernel

private def box27686_16_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram709_run0.bind (run row27686Orientation.signs 7 0x98b69671973186219840914096b8))).map Grid.toRows)
private def box27686_16_gram709_run32 : Option (Grid 12) := box27686_16_gram709_run32Rows.map Grid.ofRows
private theorem box27686_16_gram709_run32_eq : (box27686_16_gram709_run0.bind (run row27686Orientation.signs 7 0x98b69671973186219840914096b8)) = box27686_16_gram709_run32 := by decide +kernel

private theorem box27686_16_gram709_run : box27686_16_gram708_left.bind (run row27686Orientation.signs 39 0x98b69671973186219840914096b861a584939783827381738073914387a184a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a37143718261703186217621) = box27686_16_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69671973186219840914096b861a584939783827381738073914387a184a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a37143718261703186217621 box27686_16_gram709_run0_eq (box27686_16_gram709_run32_eq)

def box27686_16_gram709 : Tree 12 := .close 39 0x98b69671973186219840914096b861a584939783827381738073914387a184a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a37143718261703186217621
private theorem box27686_16_gram709_checked : box27686_16_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram709_run (by decide +kernel)

private def box27686_16_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram708_right.bind (run row27686Orientation.signs 32 0x63b8b376637575a3b783a3828732763287a186716371826176212130321063b8b3a8ba866175a2738173a382873287a1a681a671867153718261a62186217621213032106175a2738173217387a175a1a3717621))).map Grid.toRows)
private def box27686_16_gram710_run0 : Option (Grid 12) := box27686_16_gram710_run0Rows.map Grid.ofRows
private theorem box27686_16_gram710_run0_eq : (box27686_16_gram708_right.bind (run row27686Orientation.signs 32 0x63b8b376637575a3b783a3828732763287a186716371826176212130321063b8b3a8ba866175a2738173a382873287a1a681a671867153718261a62186217621213032106175a2738173217387a175a1a3717621)) = box27686_16_gram710_run0 := by decide +kernel

private def box27686_16_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram710_run0.bind (run row27686Orientation.signs 10 0x63b8b376637575a3b783a3828732763287a18671))).map Grid.toRows)
private def box27686_16_gram710_run32 : Option (Grid 12) := box27686_16_gram710_run32Rows.map Grid.ofRows
private theorem box27686_16_gram710_run32_eq : (box27686_16_gram710_run0.bind (run row27686Orientation.signs 10 0x63b8b376637575a3b783a3828732763287a18671)) = box27686_16_gram710_run32 := by decide +kernel

private theorem box27686_16_gram710_run : box27686_16_gram708_right.bind (run row27686Orientation.signs 42 0x63b8b376637575a3b783a3828732763287a186716371826176212130321063b8b3a8ba866175a2738173a382873287a1a681a671867153718261a62186217621213032106175a2738173217387a175a1a3717621) = box27686_16_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b8b376637575a3b783a3828732763287a186716371826176212130321063b8b3a8ba866175a2738173a382873287a1a681a671867153718261a62186217621213032106175a2738173217387a175a1a3717621 box27686_16_gram710_run0_eq (box27686_16_gram710_run32_eq)

def box27686_16_gram710 : Tree 12 := .close 42 0x63b8b376637575a3b783a3828732763287a186716371826176212130321063b8b3a8ba866175a2738173a382873287a1a681a671867153718261a62186217621213032106175a2738173217387a175a1a3717621
private theorem box27686_16_gram710_checked : box27686_16_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram710_run (by decide +kernel)

def box27686_16_gram708 : Tree 12 := .split 49 0x817387a161a58273817387a1a62161a5a273817387a1a6212130321061a5817387a1a6212130321061a5817387a1a62121303210a2738173217387a12130321061a581732173a653635287a140312130321043a7527381732173637287a1a3715371 1 7 (-33774600269927) box27686_16_gram709 box27686_16_gram710
private theorem box27686_16_gram708_checked : box27686_16_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram707_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram708_run box27686_16_gram708_left_eq box27686_16_gram708_right_eq box27686_16_gram709_checked box27686_16_gram710_checked

private def box27686_16_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram707_right.bind (run row27686Orientation.signs 18 0x817387a13210817387a12130321081732130321087a121303210213032108173217387a1))).map Grid.toRows)
private def box27686_16_gram711_run0 : Option (Grid 12) := box27686_16_gram711_run0Rows.map Grid.ofRows
private theorem box27686_16_gram711_run0_eq : (box27686_16_gram707_right.bind (run row27686Orientation.signs 18 0x817387a13210817387a12130321081732130321087a121303210213032108173217387a1)) = box27686_16_gram711_run0 := by decide +kernel

private theorem box27686_16_gram711_run : box27686_16_gram707_right.bind (run row27686Orientation.signs 18 0x817387a13210817387a12130321081732130321087a121303210213032108173217387a1) = box27686_16_gram711_run0 :=
  box27686_16_gram711_run0_eq

private def box27686_16_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram711_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram711_left : Option (Grid 12) := box27686_16_gram711_leftRows.map Grid.ofRows
private theorem box27686_16_gram711_left_eq : splitChild? row27686Orientation.signs box27686_16_gram711_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram711_left := by decide +kernel

private def box27686_16_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram711_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram711_right : Option (Grid 12) := box27686_16_gram711_rightRows.map Grid.ofRows
private theorem box27686_16_gram711_right_eq : splitChild? row27686Orientation.signs box27686_16_gram711_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram711_right := by decide +kernel

private def box27686_16_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram711_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a2738173217387a197314031a6219840321061a58493a273817321738073a6539143635287a1537143719830321084a743a7527381732173807387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_16_gram712_run0 : Option (Grid 12) := box27686_16_gram712_run0Rows.map Grid.ofRows
private theorem box27686_16_gram712_run0_eq : (box27686_16_gram711_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a2738173217387a197314031a6219840321061a58493a273817321738073a6539143635287a1537143719830321084a743a7527381732173807387a175a1a471a37153717031)) = box27686_16_gram712_run0 := by decide +kernel

private def box27686_16_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram712_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a27381732173))).map Grid.toRows)
private def box27686_16_gram712_run32 : Option (Grid 12) := box27686_16_gram712_run32Rows.map Grid.ofRows
private theorem box27686_16_gram712_run32_eq : (box27686_16_gram712_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a27381732173)) = box27686_16_gram712_run32 := by decide +kernel

private def box27686_16_gram712_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram712_run32.bind (run row27686Orientation.signs 15 0x86b996b898b69671862186b996b86175967186217621984061a521738073))).map Grid.toRows)
private def box27686_16_gram712_run64 : Option (Grid 12) := box27686_16_gram712_run64Rows.map Grid.ofRows
private theorem box27686_16_gram712_run64_eq : (box27686_16_gram712_run32.bind (run row27686Orientation.signs 15 0x86b996b898b69671862186b996b86175967186217621984061a521738073)) = box27686_16_gram712_run64 := by decide +kernel

private theorem box27686_16_gram712_run : box27686_16_gram711_left.bind (run row27686Orientation.signs 79 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a2738173217387a197314031a6219840321061a58493a273817321738073a6539143635287a1537143719830321084a743a7527381732173807387a175a1a471a37153717031) = box27686_16_gram712_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a2738173217387a197314031a6219840321061a58493a273817321738073a6539143635287a1537143719830321084a743a7527381732173807387a175a1a471a37153717031 box27686_16_gram712_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a27381732173 box27686_16_gram712_run32_eq (box27686_16_gram712_run64_eq))

def box27686_16_gram712 : Tree 12 := .close 79 0x86b996b898b69671862186b996b86175967186217621984061a52173807376a284a1a621321061a59783a27382738173217387a1a6219840321061a581732173a621321061a58473a273217387a1a6219140321061a58493a2738173217387a197314031a6219840321061a58493a273817321738073a6539143635287a1537143719830321084a743a7527381732173807387a175a1a471a37153717031
private theorem box27686_16_gram712_checked : box27686_16_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram712_run (by decide +kernel)

private def box27686_16_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram711_right.bind (run row27686Orientation.signs 32 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1a67186718571637182616175817387a186217621213032106175817387a17621213032108273817376536352615287a1537152738173217387a175a1a3715371))).map Grid.toRows)
private def box27686_16_gram713_run0 : Option (Grid 12) := box27686_16_gram713_run0Rows.map Grid.ofRows
private theorem box27686_16_gram713_run0_eq : (box27686_16_gram711_right.bind (run row27686Orientation.signs 32 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1a67186718571637182616175817387a186217621213032106175817387a17621213032108273817376536352615287a1537152738173217387a175a1a3715371)) = box27686_16_gram713_run0 := by decide +kernel

private def box27686_16_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram713_run0.bind (run row27686Orientation.signs 19 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1))).map Grid.toRows)
private def box27686_16_gram713_run32 : Option (Grid 12) := box27686_16_gram713_run32Rows.map Grid.ofRows
private theorem box27686_16_gram713_run32_eq : (box27686_16_gram713_run0.bind (run row27686Orientation.signs 19 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1)) = box27686_16_gram713_run32 := by decide +kernel

private theorem box27686_16_gram713_run : box27686_16_gram711_right.bind (run row27686Orientation.signs 51 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1a67186718571637182616175817387a186217621213032106175817387a17621213032108273817376536352615287a1537152738173217387a175a1a3715371) = box27686_16_gram713_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1a67186718571637182616175817387a186217621213032106175817387a17621213032108273817376536352615287a1537152738173217387a175a1a3715371 box27686_16_gram713_run0_eq (box27686_16_gram713_run32_eq)

def box27686_16_gram713 : Tree 12 := .close 51 0x536263b8b3a6ba86b3755273a382b781a681867163a8b586a685b1838573a2738173873287a1a67186718571637182616175817387a186217621213032106175817387a17621213032108273817376536352615287a1537152738173217387a175a1a3715371
private theorem box27686_16_gram713_checked : box27686_16_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram713_run (by decide +kernel)

def box27686_16_gram711 : Tree 12 := .split 18 0x817387a13210817387a12130321081732130321087a121303210213032108173217387a1 1 7 (-33774600269927) box27686_16_gram712 box27686_16_gram713
private theorem box27686_16_gram711_checked : box27686_16_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram707_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram711_run box27686_16_gram711_left_eq box27686_16_gram711_right_eq box27686_16_gram712_checked box27686_16_gram713_checked

def box27686_16_gram707 : Tree 12 := .split 13 0x63723210765363722130321087a3217375a1a471a37121303210 3 7 (51741067376034) box27686_16_gram708 box27686_16_gram711
private theorem box27686_16_gram707_checked : box27686_16_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram699_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram707_run box27686_16_gram707_left_eq box27686_16_gram707_right_eq box27686_16_gram708_checked box27686_16_gram711_checked

def box27686_16_gram699 : Tree 12 := .split 6 0x213032102173321021734371 1 10 (91492429629098) box27686_16_gram700 box27686_16_gram707
theorem box27686_16_gram699_checked : box27686_16_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram685_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram699_run box27686_16_gram699_left_eq box27686_16_gram699_right_eq box27686_16_gram700_checked box27686_16_gram707_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
