module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram655_left.bind (run row27686Orientation.signs 13 0x2173703221303210217321303210213032102173213032102173))).map Grid.toRows)
private def box27686_3_gram656_run0 : Option (Grid 12) := box27686_3_gram656_run0Rows.map Grid.ofRows
private theorem box27686_3_gram656_run0_eq : (box27686_3_gram655_left.bind (run row27686Orientation.signs 13 0x2173703221303210217321303210213032102173213032102173)) = box27686_3_gram656_run0 := by decide +kernel

private theorem box27686_3_gram656_run : box27686_3_gram655_left.bind (run row27686Orientation.signs 13 0x2173703221303210217321303210213032102173213032102173) = box27686_3_gram656_run0 :=
  box27686_3_gram656_run0_eq

private def box27686_3_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram656_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram656_left : Option (Grid 12) := box27686_3_gram656_leftRows.map Grid.ofRows
private theorem box27686_3_gram656_left_eq : splitChild? row27686Orientation.signs box27686_3_gram656_run0 0 0 1 10 (133535555458154) false = box27686_3_gram656_left := by decide +kernel

private def box27686_3_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram656_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram656_right : Option (Grid 12) := box27686_3_gram656_rightRows.map Grid.ofRows
private theorem box27686_3_gram656_right_eq : splitChild? row27686Orientation.signs box27686_3_gram656_run0 0 0 1 10 (133535555458154) true = box27686_3_gram656_right := by decide +kernel

private def box27686_3_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram656_left.bind (run row27686Orientation.signs 21 0x61a5a6217653615243a787a3a2735273a371537195412130321021736372713275a154a1a47121303210))).map Grid.toRows)
private def box27686_3_gram657_run0 : Option (Grid 12) := box27686_3_gram657_run0Rows.map Grid.ofRows
private theorem box27686_3_gram657_run0_eq : (box27686_3_gram656_left.bind (run row27686Orientation.signs 21 0x61a5a6217653615243a787a3a2735273a371537195412130321021736372713275a154a1a47121303210)) = box27686_3_gram657_run0 := by decide +kernel

private theorem box27686_3_gram657_run : box27686_3_gram656_left.bind (run row27686Orientation.signs 21 0x61a5a6217653615243a787a3a2735273a371537195412130321021736372713275a154a1a47121303210) = box27686_3_gram657_run0 :=
  box27686_3_gram657_run0_eq

private def box27686_3_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram657_run0 0 0 1 7 (-42534325493465) false).map Grid.toRows)
private def box27686_3_gram657_left : Option (Grid 12) := box27686_3_gram657_leftRows.map Grid.ofRows
private theorem box27686_3_gram657_left_eq : splitChild? row27686Orientation.signs box27686_3_gram657_run0 0 0 1 7 (-42534325493465) false = box27686_3_gram657_left := by decide +kernel

private def box27686_3_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram657_run0 0 0 1 7 (-42534325493465) true).map Grid.toRows)
private def box27686_3_gram657_right : Option (Grid 12) := box27686_3_gram657_rightRows.map Grid.ofRows
private theorem box27686_3_gram657_right_eq : splitChild? row27686Orientation.signs box27686_3_gram657_run0 0 0 1 7 (-42534325493465) true = box27686_3_gram657_right := by decide +kernel

private def box27686_3_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram657_left.bind (run row27686Orientation.signs 19 0x8432954061a58573827387a154715371a941423150314031a62187a3a27375a1a471a3714371))).map Grid.toRows)
private def box27686_3_gram658_run0 : Option (Grid 12) := box27686_3_gram658_run0Rows.map Grid.ofRows
private theorem box27686_3_gram658_run0_eq : (box27686_3_gram657_left.bind (run row27686Orientation.signs 19 0x8432954061a58573827387a154715371a941423150314031a62187a3a27375a1a471a3714371)) = box27686_3_gram658_run0 := by decide +kernel

private theorem box27686_3_gram658_run : box27686_3_gram657_left.bind (run row27686Orientation.signs 19 0x8432954061a58573827387a154715371a941423150314031a62187a3a27375a1a471a3714371) = box27686_3_gram658_run0 :=
  box27686_3_gram658_run0_eq

private def box27686_3_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram658_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram658_left : Option (Grid 12) := box27686_3_gram658_leftRows.map Grid.ofRows
private theorem box27686_3_gram658_left_eq : splitChild? row27686Orientation.signs box27686_3_gram658_run0 0 0 3 7 (22773149462196) false = box27686_3_gram658_left := by decide +kernel

private def box27686_3_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram658_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram658_right : Option (Grid 12) := box27686_3_gram658_rightRows.map Grid.ofRows
private theorem box27686_3_gram658_right_eq : splitChild? row27686Orientation.signs box27686_3_gram658_run0 0 0 3 7 (22773149462196) true = box27686_3_gram658_right := by decide +kernel

private def box27686_3_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram658_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a3829671537182619731a6217621984091402130321061a587a375a38493a27321738073a38282614031a621862121303210a27382732173985397539543914384327032a37153714371))).map Grid.toRows)
private def box27686_3_gram659_run0 : Option (Grid 12) := box27686_3_gram659_run0Rows.map Grid.ofRows
private theorem box27686_3_gram659_run0_eq : (box27686_3_gram658_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a3829671537182619731a6217621984091402130321061a587a375a38493a27321738073a38282614031a621862121303210a27382732173985397539543914384327032a37153714371)) = box27686_3_gram659_run0 := by decide +kernel

private def box27686_3_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram659_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b686a5637585a375a38573a3829671537182619731))).map Grid.toRows)
private def box27686_3_gram659_run32 : Option (Grid 12) := box27686_3_gram659_run32Rows.map Grid.ofRows
private theorem box27686_3_gram659_run32_eq : (box27686_3_gram659_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b686a5637585a375a38573a3829671537182619731)) = box27686_3_gram659_run32 := by decide +kernel

private theorem box27686_3_gram659_run : box27686_3_gram658_left.bind (run row27686Orientation.signs 45 0x63b8b39898b686a5637585a375a38573a3829671537182619731a6217621984091402130321061a587a375a38493a27321738073a38282614031a621862121303210a27382732173985397539543914384327032a37153714371) = box27686_3_gram659_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b686a5637585a375a38573a3829671537182619731a6217621984091402130321061a587a375a38493a27321738073a38282614031a621862121303210a27382732173985397539543914384327032a37153714371 box27686_3_gram659_run0_eq (box27686_3_gram659_run32_eq)

def box27686_3_gram659 : Tree 12 := .close 45 0x63b8b39898b686a5637585a375a38573a3829671537182619731a6217621984091402130321061a587a375a38493a27321738073a38282614031a621862121303210a27382732173985397539543914384327032a37153714371
private theorem box27686_3_gram659_checked : box27686_3_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram658_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram659_run (by decide +kernel)

private def box27686_3_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram658_right.bind (run row27686Orientation.signs 32 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b661a58493a27382732173a0738073843270329671973142314031a62186217621984097402130321087a38493a273827321738073985395439143a37143717031))).map Grid.toRows)
private def box27686_3_gram660_run0 : Option (Grid 12) := box27686_3_gram660_run0Rows.map Grid.ofRows
private theorem box27686_3_gram660_run0_eq : (box27686_3_gram658_right.bind (run row27686Orientation.signs 32 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b661a58493a27382732173a0738073843270329671973142314031a62186217621984097402130321087a38493a273827321738073985395439143a37143717031)) = box27686_3_gram660_run0 := by decide +kernel

private def box27686_3_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram660_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b6))).map Grid.toRows)
private def box27686_3_gram660_run32 : Option (Grid 12) := box27686_3_gram660_run32Rows.map Grid.ofRows
private theorem box27686_3_gram660_run32_eq : (box27686_3_gram660_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b6)) = box27686_3_gram660_run32 := by decide +kernel

private def box27686_3_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram660_run32.bind (run row27686Orientation.signs 16 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621))).map Grid.toRows)
private def box27686_3_gram660_run64 : Option (Grid 12) := box27686_3_gram660_run64Rows.map Grid.ofRows
private theorem box27686_3_gram660_run64_eq : (box27686_3_gram660_run32.bind (run row27686Orientation.signs 16 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621)) = box27686_3_gram660_run64 := by decide +kernel

private theorem box27686_3_gram660_run : box27686_3_gram658_right.bind (run row27686Orientation.signs 80 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b661a58493a27382732173a0738073843270329671973142314031a62186217621984097402130321087a38493a273827321738073985395439143a37143717031) = box27686_3_gram660_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b661a58493a27382732173a0738073843270329671973142314031a62186217621984097402130321087a38493a273827321738073985395439143a37143717031 box27686_3_gram660_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b6 box27686_3_gram660_run32_eq (box27686_3_gram660_run64_eq))

def box27686_3_gram660 : Tree 12 := .close 80 0x719696a561a5a685a9749574917497a395a385a3a493a983a173a3828261a621a94098402130321086b996b884a798b661a587a380a384938573a27381732173a0738073a3828732967182619731a62186217621a021984091402130321098b661a58493a27382732173a0738073843270329671973142314031a62186217621984097402130321087a38493a273827321738073985395439143a37143717031
private theorem box27686_3_gram660_checked : box27686_3_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram658_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram660_run (by decide +kernel)

def box27686_3_gram658 : Tree 12 := .split 19 0x8432954061a58573827387a154715371a941423150314031a62187a3a27375a1a471a3714371 3 7 (22773149462196) box27686_3_gram659 box27686_3_gram660
private theorem box27686_3_gram658_checked : box27686_3_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram657_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram658_run box27686_3_gram658_left_eq box27686_3_gram658_right_eq box27686_3_gram659_checked box27686_3_gram660_checked

private def box27686_3_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram657_right.bind (run row27686Orientation.signs 32 0x21a3a273a38282718261a321732121303210617587a375a3a2732173a38271325371826186217621a3217321213032106175a2738273217387a175a1a3717621))).map Grid.toRows)
private def box27686_3_gram661_run0 : Option (Grid 12) := box27686_3_gram661_run0Rows.map Grid.ofRows
private theorem box27686_3_gram661_run0_eq : (box27686_3_gram657_right.bind (run row27686Orientation.signs 32 0x21a3a273a38282718261a321732121303210617587a375a3a2732173a38271325371826186217621a3217321213032106175a2738273217387a175a1a3717621)) = box27686_3_gram661_run0 := by decide +kernel

private theorem box27686_3_gram661_run : box27686_3_gram657_right.bind (run row27686Orientation.signs 32 0x21a3a273a38282718261a321732121303210617587a375a3a2732173a38271325371826186217621a3217321213032106175a2738273217387a175a1a3717621) = box27686_3_gram661_run0 :=
  box27686_3_gram661_run0_eq

def box27686_3_gram661 : Tree 12 := .close 32 0x21a3a273a38282718261a321732121303210617587a375a3a2732173a38271325371826186217621a3217321213032106175a2738273217387a175a1a3717621
private theorem box27686_3_gram661_checked : box27686_3_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram661_run (by decide +kernel)

def box27686_3_gram657 : Tree 12 := .split 21 0x61a5a6217653615243a787a3a2735273a371537195412130321021736372713275a154a1a47121303210 1 7 (-42534325493465) box27686_3_gram658 box27686_3_gram661
private theorem box27686_3_gram657_checked : box27686_3_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram657_run box27686_3_gram657_left_eq box27686_3_gram657_right_eq box27686_3_gram658_checked box27686_3_gram661_checked

private def box27686_3_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram656_right.bind (run row27686Orientation.signs 25 0x6451602161a575a35371a941a621914061a587a34031a6212130321043a761a5a273713287a175a154a1a471a37121303210))).map Grid.toRows)
private def box27686_3_gram662_run0 : Option (Grid 12) := box27686_3_gram662_run0Rows.map Grid.ofRows
private theorem box27686_3_gram662_run0_eq : (box27686_3_gram656_right.bind (run row27686Orientation.signs 25 0x6451602161a575a35371a941a621914061a587a34031a6212130321043a761a5a273713287a175a154a1a471a37121303210)) = box27686_3_gram662_run0 := by decide +kernel

private theorem box27686_3_gram662_run : box27686_3_gram656_right.bind (run row27686Orientation.signs 25 0x6451602161a575a35371a941a621914061a587a34031a6212130321043a761a5a273713287a175a154a1a471a37121303210) = box27686_3_gram662_run0 :=
  box27686_3_gram662_run0_eq

private def box27686_3_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram662_run0 0 0 1 7 (-42534325493465) false).map Grid.toRows)
private def box27686_3_gram662_left : Option (Grid 12) := box27686_3_gram662_leftRows.map Grid.ofRows
private theorem box27686_3_gram662_left_eq : splitChild? row27686Orientation.signs box27686_3_gram662_run0 0 0 1 7 (-42534325493465) false = box27686_3_gram662_left := by decide +kernel

private def box27686_3_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram662_run0 0 0 1 7 (-42534325493465) true).map Grid.toRows)
private def box27686_3_gram662_right : Option (Grid 12) := box27686_3_gram662_rightRows.map Grid.ofRows
private theorem box27686_3_gram662_right_eq : splitChild? row27686Orientation.signs box27686_3_gram662_run0 0 0 1 7 (-42534325493465) true = box27686_3_gram662_right := by decide +kernel

private def box27686_3_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram662_left.bind (run row27686Orientation.signs 10 0x645161a554715371a62187a3a27375a1a471a371))).map Grid.toRows)
private def box27686_3_gram663_run0 : Option (Grid 12) := box27686_3_gram663_run0Rows.map Grid.ofRows
private theorem box27686_3_gram663_run0_eq : (box27686_3_gram662_left.bind (run row27686Orientation.signs 10 0x645161a554715371a62187a3a27375a1a471a371)) = box27686_3_gram663_run0 := by decide +kernel

private theorem box27686_3_gram663_run : box27686_3_gram662_left.bind (run row27686Orientation.signs 10 0x645161a554715371a62187a3a27375a1a471a371) = box27686_3_gram663_run0 :=
  box27686_3_gram663_run0_eq

private def box27686_3_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram663_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram663_left : Option (Grid 12) := box27686_3_gram663_leftRows.map Grid.ofRows
private theorem box27686_3_gram663_left_eq : splitChild? row27686Orientation.signs box27686_3_gram663_run0 0 0 3 7 (22773149462196) false = box27686_3_gram663_left := by decide +kernel

private def box27686_3_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram663_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram663_right : Option (Grid 12) := box27686_3_gram663_rightRows.map Grid.ofRows
private theorem box27686_3_gram663_right_eq : splitChild? row27686Orientation.signs box27686_3_gram663_run0 0 0 3 7 (22773149462196) true = box27686_3_gram663_right := by decide +kernel

private def box27686_3_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram663_left.bind (run row27686Orientation.signs 32 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a58573a273827321736072867154718261a05150314031a62186217621602121309610321043a7957487a375a3a27382732173507391437032a371537143719731))).map Grid.toRows)
private def box27686_3_gram664_run0 : Option (Grid 12) := box27686_3_gram664_run0Rows.map Grid.ofRows
private theorem box27686_3_gram664_run0_eq : (box27686_3_gram663_left.bind (run row27686Orientation.signs 32 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a58573a273827321736072867154718261a05150314031a62186217621602121309610321043a7957487a375a3a27382732173507391437032a371537143719731)) = box27686_3_gram664_run0 := by decide +kernel

private def box27686_3_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram664_run0.bind (run row27686Orientation.signs 30 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a5))).map Grid.toRows)
private def box27686_3_gram664_run32 : Option (Grid 12) := box27686_3_gram664_run32Rows.map Grid.ofRows
private theorem box27686_3_gram664_run32_eq : (box27686_3_gram664_run0.bind (run row27686Orientation.signs 30 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a5)) = box27686_3_gram664_run32 := by decide +kernel

private theorem box27686_3_gram664_run : box27686_3_gram663_left.bind (run row27686Orientation.signs 62 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a58573a273827321736072867154718261a05150314031a62186217621602121309610321043a7957487a375a3a27382732173507391437032a371537143719731) = box27686_3_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a58573a273827321736072867154718261a05150314031a62186217621602121309610321043a7957487a375a3a27382732173507391437032a371537143719731 box27686_3_gram664_run0_eq (box27686_3_gram664_run32_eq)

def box27686_3_gram664 : Tree 12 := .close 62 0x64316490961063b9b39843a798b661a563756394609475a390a3a983a0739853a38264718261a621862176216021a940954021309610321098b661a58573a273827321736072867154718261a05150314031a62186217621602121309610321043a7957487a375a3a27382732173507391437032a371537143719731
private theorem box27686_3_gram664_checked : box27686_3_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram663_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram664_run (by decide +kernel)

private def box27686_3_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram663_right.bind (run row27686Orientation.signs 32 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a62186217621954091402130321043a761a5957487a375a38573a273827350739143a38282614031a621862197402130321043a787a3a27382732173a37143717031))).map Grid.toRows)
private def box27686_3_gram665_run0 : Option (Grid 12) := box27686_3_gram665_run0Rows.map Grid.ofRows
private theorem box27686_3_gram665_run0_eq : (box27686_3_gram663_right.bind (run row27686Orientation.signs 32 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a62186217621954091402130321043a761a5957487a375a38573a273827350739143a38282614031a621862197402130321043a787a3a27382732173a37143717031)) = box27686_3_gram665_run0 := by decide +kernel

private def box27686_3_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram665_run0.bind (run row27686Orientation.signs 32 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a621))).map Grid.toRows)
private def box27686_3_gram665_run32 : Option (Grid 12) := box27686_3_gram665_run32Rows.map Grid.ofRows
private theorem box27686_3_gram665_run32_eq : (box27686_3_gram665_run0.bind (run row27686Orientation.signs 32 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a621)) = box27686_3_gram665_run32 := by decide +kernel

private def box27686_3_gram665_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram665_run32.bind (run row27686Orientation.signs 4 0x7654649376537632))).map Grid.toRows)
private def box27686_3_gram665_run64 : Option (Grid 12) := box27686_3_gram665_run64Rows.map Grid.ofRows
private theorem box27686_3_gram665_run64_eq : (box27686_3_gram665_run32.bind (run row27686Orientation.signs 4 0x7654649376537632)) = box27686_3_gram665_run64 := by decide +kernel

private theorem box27686_3_gram665_run : box27686_3_gram663_right.bind (run row27686Orientation.signs 68 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a62186217621954091402130321043a761a5957487a375a38573a273827350739143a38282614031a621862197402130321043a787a3a27382732173a37143717031) = box27686_3_gram665_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a62186217621954091402130321043a761a5957487a375a38573a273827350739143a38282614031a621862197402130321043a787a3a27382732173a37143717031 box27686_3_gram665_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a621 box27686_3_gram665_run32_eq (box27686_3_gram665_run64_eq))

def box27686_3_gram665 : Tree 12 := .close 68 0x76546493765376326471547163b9b39843a798b6637575a3a3827632967163718261973186212130321063b9b39898b661a5a2738273985395439143a3829671547182619731a62186217621954091402130321043a761a5957487a375a38573a273827350739143a38282614031a621862197402130321043a787a3a27382732173a37143717031
private theorem box27686_3_gram665_checked : box27686_3_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram665_run (by decide +kernel)

def box27686_3_gram663 : Tree 12 := .split 10 0x645161a554715371a62187a3a27375a1a471a371 3 7 (22773149462196) box27686_3_gram664 box27686_3_gram665
private theorem box27686_3_gram663_checked : box27686_3_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram663_run box27686_3_gram663_left_eq box27686_3_gram663_right_eq box27686_3_gram664_checked box27686_3_gram665_checked

private def box27686_3_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram662_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a398539543a3828671857163715371437182718261a621762173216321a940964021307120321043a764756175957487a375a3a2732173a073a0728671a47164715471a37153718271973170317621))).map Grid.toRows)
private def box27686_3_gram666_run0 : Option (Grid 12) := box27686_3_gram666_run0Rows.map Grid.ofRows
private theorem box27686_3_gram666_run0_eq : (box27686_3_gram662_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a398539543a3828671857163715371437182718261a621762173216321a940964021307120321043a764756175957487a375a3a2732173a073a0728671a47164715471a37153718271973170317621)) = box27686_3_gram666_run0 := by decide +kernel

private def box27686_3_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram666_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637596a375a398539543a3828671857163715371))).map Grid.toRows)
private def box27686_3_gram666_run32 : Option (Grid 12) := box27686_3_gram666_run32Rows.map Grid.ofRows
private theorem box27686_3_gram666_run32_eq : (box27686_3_gram666_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637596a375a398539543a3828671857163715371)) = box27686_3_gram666_run32 := by decide +kernel

private theorem box27686_3_gram666_run : box27686_3_gram662_right.bind (run row27686Orientation.signs 45 0x63b8b39898b6637596a375a398539543a3828671857163715371437182718261a621762173216321a940964021307120321043a764756175957487a375a3a2732173a073a0728671a47164715471a37153718271973170317621) = box27686_3_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6637596a375a398539543a3828671857163715371437182718261a621762173216321a940964021307120321043a764756175957487a375a3a2732173a073a0728671a47164715471a37153718271973170317621 box27686_3_gram666_run0_eq (box27686_3_gram666_run32_eq)

def box27686_3_gram666 : Tree 12 := .close 45 0x63b8b39898b6637596a375a398539543a3828671857163715371437182718261a621762173216321a940964021307120321043a764756175957487a375a3a2732173a073a0728671a47164715471a37153718271973170317621
private theorem box27686_3_gram666_checked : box27686_3_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram662_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram666_run (by decide +kernel)

def box27686_3_gram662 : Tree 12 := .split 25 0x6451602161a575a35371a941a621914061a587a34031a6212130321043a761a5a273713287a175a154a1a471a37121303210 1 7 (-42534325493465) box27686_3_gram663 box27686_3_gram666
private theorem box27686_3_gram662_checked : box27686_3_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram662_run box27686_3_gram662_left_eq box27686_3_gram662_right_eq box27686_3_gram663_checked box27686_3_gram666_checked

def box27686_3_gram656 : Tree 12 := .split 13 0x2173703221303210217321303210213032102173213032102173 1 10 (133535555458154) box27686_3_gram657 box27686_3_gram662
theorem box27686_3_gram656_checked : box27686_3_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram656_run box27686_3_gram656_left_eq box27686_3_gram656_right_eq box27686_3_gram657_checked box27686_3_gram662_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
