module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram24_left.bind (run row27785Orientation.signs 6 0xb490b083b3848043b4816481))).map Grid.toRows)
private def box27785_12_gram25_run0 : Option (Grid 12) := box27785_12_gram25_run0Rows.map Grid.ofRows
private theorem box27785_12_gram25_run0_eq : (box27785_12_gram24_left.bind (run row27785Orientation.signs 6 0xb490b083b3848043b4816481)) = box27785_12_gram25_run0 := by decide +kernel

private theorem box27785_12_gram25_run : box27785_12_gram24_left.bind (run row27785Orientation.signs 6 0xb490b083b3848043b4816481) = box27785_12_gram25_run0 :=
  box27785_12_gram25_run0_eq

private def box27785_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram25_run0 0 0 3 4 (106470064197159) false).map Grid.toRows)
private def box27785_12_gram25_left : Option (Grid 12) := box27785_12_gram25_leftRows.map Grid.ofRows
private theorem box27785_12_gram25_left_eq : splitChild? row27785Orientation.signs box27785_12_gram25_run0 0 0 3 4 (106470064197159) false = box27785_12_gram25_left := by decide +kernel

private def box27785_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram25_run0 0 0 3 4 (106470064197159) true).map Grid.toRows)
private def box27785_12_gram25_right : Option (Grid 12) := box27785_12_gram25_rightRows.map Grid.ofRows
private theorem box27785_12_gram25_right_eq : splitChild? row27785Orientation.signs box27785_12_gram25_run0 0 0 3 4 (106470064197159) true = box27785_12_gram25_right := by decide +kernel

private def box27785_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram25_left.bind (run row27785Orientation.signs 5 0xa1939143b04354314031))).map Grid.toRows)
private def box27785_12_gram26_run0 : Option (Grid 12) := box27785_12_gram26_run0Rows.map Grid.ofRows
private theorem box27785_12_gram26_run0_eq : (box27785_12_gram25_left.bind (run row27785Orientation.signs 5 0xa1939143b04354314031)) = box27785_12_gram26_run0 := by decide +kernel

private theorem box27785_12_gram26_run : box27785_12_gram25_left.bind (run row27785Orientation.signs 5 0xa1939143b04354314031) = box27785_12_gram26_run0 :=
  box27785_12_gram26_run0_eq

private def box27785_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram26_run0 0 0 4 8 (-98635187872083) false).map Grid.toRows)
private def box27785_12_gram26_left : Option (Grid 12) := box27785_12_gram26_leftRows.map Grid.ofRows
private theorem box27785_12_gram26_left_eq : splitChild? row27785Orientation.signs box27785_12_gram26_run0 0 0 4 8 (-98635187872083) false = box27785_12_gram26_left := by decide +kernel

private def box27785_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram26_run0 0 0 4 8 (-98635187872083) true).map Grid.toRows)
private def box27785_12_gram26_right : Option (Grid 12) := box27785_12_gram26_rightRows.map Grid.ofRows
private theorem box27785_12_gram26_right_eq : splitChild? row27785Orientation.signs box27785_12_gram26_run0 0 0 4 8 (-98635187872083) true = box27785_12_gram26_right := by decide +kernel

private def box27785_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram26_left.bind (run row27785Orientation.signs 32 0x7620a3b8b7a860b475a470a4ba74a0436072a3b8b7a870a4ba74ba40b7a864b761b7ba74a043b490a3b8b7a8ba84b083ba73a041b490a784b3847384b184a184b08480436481))).map Grid.toRows)
private def box27785_12_gram27_run0 : Option (Grid 12) := box27785_12_gram27_run0Rows.map Grid.ofRows
private theorem box27785_12_gram27_run0_eq : (box27785_12_gram26_left.bind (run row27785Orientation.signs 32 0x7620a3b8b7a860b475a470a4ba74a0436072a3b8b7a870a4ba74ba40b7a864b761b7ba74a043b490a3b8b7a8ba84b083ba73a041b490a784b3847384b184a184b08480436481)) = box27785_12_gram27_run0 := by decide +kernel

private def box27785_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram27_run0.bind (run row27785Orientation.signs 3 0x7620a3b8b7a8))).map Grid.toRows)
private def box27785_12_gram27_run32 : Option (Grid 12) := box27785_12_gram27_run32Rows.map Grid.ofRows
private theorem box27785_12_gram27_run32_eq : (box27785_12_gram27_run0.bind (run row27785Orientation.signs 3 0x7620a3b8b7a8)) = box27785_12_gram27_run32 := by decide +kernel

private theorem box27785_12_gram27_run : box27785_12_gram26_left.bind (run row27785Orientation.signs 35 0x7620a3b8b7a860b475a470a4ba74a0436072a3b8b7a870a4ba74ba40b7a864b761b7ba74a043b490a3b8b7a8ba84b083ba73a041b490a784b3847384b184a184b08480436481) = box27785_12_gram27_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0x7620a3b8b7a860b475a470a4ba74a0436072a3b8b7a870a4ba74ba40b7a864b761b7ba74a043b490a3b8b7a8ba84b083ba73a041b490a784b3847384b184a184b08480436481 box27785_12_gram27_run0_eq (box27785_12_gram27_run32_eq)

private def box27785_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram27_run32 0 0 3 4 (97032089850830) false).map Grid.toRows)
private def box27785_12_gram27_left : Option (Grid 12) := box27785_12_gram27_leftRows.map Grid.ofRows
private theorem box27785_12_gram27_left_eq : splitChild? row27785Orientation.signs box27785_12_gram27_run32 0 0 3 4 (97032089850830) false = box27785_12_gram27_left := by decide +kernel

private def box27785_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram27_run32 0 0 3 4 (97032089850830) true).map Grid.toRows)
private def box27785_12_gram27_right : Option (Grid 12) := box27785_12_gram27_rightRows.map Grid.ofRows
private theorem box27785_12_gram27_right_eq : splitChild? row27785Orientation.signs box27785_12_gram27_run32 0 0 3 4 (97032089850830) true = box27785_12_gram27_right := by decide +kernel

private def box27785_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram27_left.bind (run row27785Orientation.signs 28 0xb46064b7b076648560b4607286b176b18671b4907620617560b485a475a471a470a454a3b193b083a1439143b043a0439043804354314031))).map Grid.toRows)
private def box27785_12_gram28_run0 : Option (Grid 12) := box27785_12_gram28_run0Rows.map Grid.ofRows
private theorem box27785_12_gram28_run0_eq : (box27785_12_gram27_left.bind (run row27785Orientation.signs 28 0xb46064b7b076648560b4607286b176b18671b4907620617560b485a475a471a470a454a3b193b083a1439143b043a0439043804354314031)) = box27785_12_gram28_run0 := by decide +kernel

private theorem box27785_12_gram28_run : box27785_12_gram27_left.bind (run row27785Orientation.signs 28 0xb46064b7b076648560b4607286b176b18671b4907620617560b485a475a471a470a454a3b193b083a1439143b043a0439043804354314031) = box27785_12_gram28_run0 :=
  box27785_12_gram28_run0_eq

def box27785_12_gram28 : Tree 12 := .close 28 0xb46064b7b076648560b4607286b176b18671b4907620617560b485a475a471a470a454a3b193b083a1439143b043a0439043804354314031
private theorem box27785_12_gram28_checked : box27785_12_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram28_run (by decide +kernel)

private def box27785_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram27_right.bind (run row27785Orientation.signs 32 0x7652753276b1b7a852b6617575a471a4ba7475a354a352a3b193a273a143b541b490b27032707620a3b8b7a873b460b470a4b3847384b084ba74b193b4839143b043a043904380434031))).map Grid.toRows)
private def box27785_12_gram29_run0 : Option (Grid 12) := box27785_12_gram29_run0Rows.map Grid.ofRows
private theorem box27785_12_gram29_run0_eq : (box27785_12_gram27_right.bind (run row27785Orientation.signs 32 0x7652753276b1b7a852b6617575a471a4ba7475a354a352a3b193a273a143b541b490b27032707620a3b8b7a873b460b470a4b3847384b084ba74b193b4839143b043a043904380434031)) = box27785_12_gram29_run0 := by decide +kernel

private def box27785_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram29_run0.bind (run row27785Orientation.signs 5 0x7652753276b1b7a852b6))).map Grid.toRows)
private def box27785_12_gram29_run32 : Option (Grid 12) := box27785_12_gram29_run32Rows.map Grid.ofRows
private theorem box27785_12_gram29_run32_eq : (box27785_12_gram29_run0.bind (run row27785Orientation.signs 5 0x7652753276b1b7a852b6)) = box27785_12_gram29_run32 := by decide +kernel

private theorem box27785_12_gram29_run : box27785_12_gram27_right.bind (run row27785Orientation.signs 37 0x7652753276b1b7a852b6617575a471a4ba7475a354a352a3b193a273a143b541b490b27032707620a3b8b7a873b460b470a4b3847384b084ba74b193b4839143b043a043904380434031) = box27785_12_gram29_run32 :=
  run_from_eq row27785Orientation.signs 32 5 0x7652753276b1b7a852b6617575a471a4ba7475a354a352a3b193a273a143b541b490b27032707620a3b8b7a873b460b470a4b3847384b084ba74b193b4839143b043a043904380434031 box27785_12_gram29_run0_eq (box27785_12_gram29_run32_eq)

def box27785_12_gram29 : Tree 12 := .close 37 0x7652753276b1b7a852b6617575a471a4ba7475a354a352a3b193a273a143b541b490b27032707620a3b8b7a873b460b470a4b3847384b084ba74b193b4839143b043a043904380434031
private theorem box27785_12_gram29_checked : box27785_12_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram29_run (by decide +kernel)

def box27785_12_gram27 : Tree 12 := .split 35 0x7620a3b8b7a860b475a470a4ba74a0436072a3b8b7a870a4ba74ba40b7a864b761b7ba74a043b490a3b8b7a8ba84b083ba73a041b490a784b3847384b184a184b08480436481 3 4 (97032089850830) box27785_12_gram28 box27785_12_gram29
private theorem box27785_12_gram27_checked : box27785_12_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram27_run box27785_12_gram27_left_eq box27785_12_gram27_right_eq box27785_12_gram28_checked box27785_12_gram29_checked

private def box27785_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram26_right.bind (run row27785Orientation.signs 4 0xa041b490a784a184))).map Grid.toRows)
private def box27785_12_gram30_run0 : Option (Grid 12) := box27785_12_gram30_run0Rows.map Grid.ofRows
private theorem box27785_12_gram30_run0_eq : (box27785_12_gram26_right.bind (run row27785Orientation.signs 4 0xa041b490a784a184)) = box27785_12_gram30_run0 := by decide +kernel

private theorem box27785_12_gram30_run : box27785_12_gram26_right.bind (run row27785Orientation.signs 4 0xa041b490a784a184) = box27785_12_gram30_run0 :=
  box27785_12_gram30_run0_eq

private def box27785_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram30_run0 0 0 3 4 (97032089850830) false).map Grid.toRows)
private def box27785_12_gram30_left : Option (Grid 12) := box27785_12_gram30_leftRows.map Grid.ofRows
private theorem box27785_12_gram30_left_eq : splitChild? row27785Orientation.signs box27785_12_gram30_run0 0 0 3 4 (97032089850830) false = box27785_12_gram30_left := by decide +kernel

private def box27785_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram30_run0 0 0 3 4 (97032089850830) true).map Grid.toRows)
private def box27785_12_gram30_right : Option (Grid 12) := box27785_12_gram30_rightRows.map Grid.ofRows
private theorem box27785_12_gram30_right_eq : splitChild? row27785Orientation.signs box27785_12_gram30_run0 0 0 3 4 (97032089850830) true = box27785_12_gram30_right := by decide +kernel

private def box27785_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram30_left.bind (run row27785Orientation.signs 32 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a4738454a3b271827121808270b7a864b773a470a450a4ba84a384a08480436072a3418031b490ba4071a470a4a184b084b19391438143b043a0439043804354314031))).map Grid.toRows)
private def box27785_12_gram31_run0 : Option (Grid 12) := box27785_12_gram31_run0Rows.map Grid.ofRows
private theorem box27785_12_gram31_run0_eq : (box27785_12_gram30_left.bind (run row27785Orientation.signs 32 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a4738454a3b271827121808270b7a864b773a470a450a4ba84a384a08480436072a3418031b490ba4071a470a4a184b084b19391438143b043a0439043804354314031)) = box27785_12_gram31_run0 := by decide +kernel

private def box27785_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram31_run0.bind (run row27785Orientation.signs 16 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a47384))).map Grid.toRows)
private def box27785_12_gram31_run32 : Option (Grid 12) := box27785_12_gram31_run32Rows.map Grid.ofRows
private theorem box27785_12_gram31_run32_eq : (box27785_12_gram31_run0.bind (run row27785Orientation.signs 16 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a47384)) = box27785_12_gram31_run32 := by decide +kernel

private theorem box27785_12_gram31_run : box27785_12_gram30_left.bind (run row27785Orientation.signs 48 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a4738454a3b271827121808270b7a864b773a470a450a4ba84a384a08480436072a3418031b490ba4071a470a4a184b084b19391438143b043a0439043804354314031) = box27785_12_gram31_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a4738454a3b271827121808270b7a864b773a470a450a4ba84a384a08480436072a3418031b490ba4071a470a4a184b084b19391438143b043a0439043804354314031 box27785_12_gram31_run0_eq (box27785_12_gram31_run32_eq)

private def box27785_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram31_run32 0 0 4 8 (-93488971701539) false).map Grid.toRows)
private def box27785_12_gram31_left : Option (Grid 12) := box27785_12_gram31_leftRows.map Grid.ofRows
private theorem box27785_12_gram31_left_eq : splitChild? row27785Orientation.signs box27785_12_gram31_run32 0 0 4 8 (-93488971701539) false = box27785_12_gram31_left := by decide +kernel

private def box27785_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram31_run32 0 0 4 8 (-93488971701539) true).map Grid.toRows)
private def box27785_12_gram31_right : Option (Grid 12) := box27785_12_gram31_rightRows.map Grid.ofRows
private theorem box27785_12_gram31_right_eq : splitChild? row27785Orientation.signs box27785_12_gram31_run32 0 0 4 8 (-93488971701539) true = box27785_12_gram31_right := by decide +kernel

private def box27785_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram31_left.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a454a3b19364726072753276b16471762142a0b49021803270b7a8a287617575a471a470a4ba84a784b384a3847384b184a184b084a084b0838043))).map Grid.toRows)
private def box27785_12_gram32_run0 : Option (Grid 12) := box27785_12_gram32_run0Rows.map Grid.ofRows
private theorem box27785_12_gram32_run0_eq : (box27785_12_gram31_left.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a454a3b19364726072753276b16471762142a0b49021803270b7a8a287617575a471a470a4ba84a784b384a3847384b184a184b084a084b0838043)) = box27785_12_gram32_run0 := by decide +kernel

private def box27785_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram32_run0.bind (run row27785Orientation.signs 3 0x10b6b176b076))).map Grid.toRows)
private def box27785_12_gram32_run32 : Option (Grid 12) := box27785_12_gram32_run32Rows.map Grid.ofRows
private theorem box27785_12_gram32_run32_eq : (box27785_12_gram32_run0.bind (run row27785Orientation.signs 3 0x10b6b176b076)) = box27785_12_gram32_run32 := by decide +kernel

private theorem box27785_12_gram32_run : box27785_12_gram31_left.bind (run row27785Orientation.signs 35 0x10b6b176b076617560b475a454a3b19364726072753276b16471762142a0b49021803270b7a8a287617575a471a470a4ba84a784b384a3847384b184a184b084a084b0838043) = box27785_12_gram32_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0x10b6b176b076617560b475a454a3b19364726072753276b16471762142a0b49021803270b7a8a287617575a471a470a4ba84a784b384a3847384b184a184b084a084b0838043 box27785_12_gram32_run0_eq (box27785_12_gram32_run32_eq)

def box27785_12_gram32 : Tree 12 := .close 35 0x10b6b176b076617560b475a454a3b19364726072753276b16471762142a0b49021803270b7a8a287617575a471a470a4ba84a784b384a3847384b184a184b084a084b0838043
private theorem box27785_12_gram32_checked : box27785_12_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram32_run (by decide +kernel)

private def box27785_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram31_right.bind (run row27785Orientation.signs 14 0x21b6617575a454a3b27176212180617575a471a4a784a384a1848043))).map Grid.toRows)
private def box27785_12_gram33_run0 : Option (Grid 12) := box27785_12_gram33_run0Rows.map Grid.ofRows
private theorem box27785_12_gram33_run0_eq : (box27785_12_gram31_right.bind (run row27785Orientation.signs 14 0x21b6617575a454a3b27176212180617575a471a4a784a384a1848043)) = box27785_12_gram33_run0 := by decide +kernel

private theorem box27785_12_gram33_run : box27785_12_gram31_right.bind (run row27785Orientation.signs 14 0x21b6617575a454a3b27176212180617575a471a4a784a384a1848043) = box27785_12_gram33_run0 :=
  box27785_12_gram33_run0_eq

def box27785_12_gram33 : Tree 12 := .close 14 0x21b6617575a454a3b27176212180617575a471a4a784a384a1848043
private theorem box27785_12_gram33_checked : box27785_12_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram33_run (by decide +kernel)

def box27785_12_gram31 : Tree 12 := .split 48 0x76b26150b27660b4a25376b2503152b6b593a273527395415341327075a4738454a3b271827121808270b7a864b773a470a450a4ba84a384a08480436072a3418031b490ba4071a470a4a184b084b19391438143b043a0439043804354314031 4 8 (-93488971701539) box27785_12_gram32 box27785_12_gram33
private theorem box27785_12_gram31_checked : box27785_12_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram31_run box27785_12_gram31_left_eq box27785_12_gram31_right_eq box27785_12_gram32_checked box27785_12_gram33_checked

private def box27785_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram30_right.bind (run row27785Orientation.signs 32 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a0436072a3b8b7a864b7ba4063407620b7a860b470a4a0436072ba40a3b864b770a4ba84a084ba74b193b49080b4b3847384b084b4939143b043a043904380434031))).map Grid.toRows)
private def box27785_12_gram34_run0 : Option (Grid 12) := box27785_12_gram34_run0Rows.map Grid.ofRows
private theorem box27785_12_gram34_run0_eq : (box27785_12_gram30_right.bind (run row27785Orientation.signs 32 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a0436072a3b8b7a864b7ba4063407620b7a860b470a4a0436072ba40a3b864b770a4ba84a084ba74b193b49080b4b3847384b084b4939143b043a043904380434031)) = box27785_12_gram34_run0 := by decide +kernel

private def box27785_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram34_run0.bind (run row27785Orientation.signs 27 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a043))).map Grid.toRows)
private def box27785_12_gram34_run32 : Option (Grid 12) := box27785_12_gram34_run32Rows.map Grid.ofRows
private theorem box27785_12_gram34_run32_eq : (box27785_12_gram34_run0.bind (run row27785Orientation.signs 27 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a043)) = box27785_12_gram34_run32 := by decide +kernel

private theorem box27785_12_gram34_run : box27785_12_gram30_right.bind (run row27785Orientation.signs 59 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a0436072a3b8b7a864b7ba4063407620b7a860b470a4a0436072ba40a3b864b770a4ba84a084ba74b193b49080b4b3847384b084b4939143b043a043904380434031) = box27785_12_gram34_run32 :=
  run_from_eq row27785Orientation.signs 32 27 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a0436072a3b8b7a864b7ba4063407620b7a860b470a4a0436072ba40a3b864b770a4ba84a084ba74b193b49080b4b3847384b084b4939143b043a043904380434031 box27785_12_gram34_run0_eq (box27785_12_gram34_run32_eq)

def box27785_12_gram34 : Tree 12 := .close 59 0x706276b1617560b46453762063b761a560b46453a6406340762064b763b760725341762063b460b475a473a471a470a454a3a143a0436072a3b8b7a864b7ba4063407620b7a860b470a4a0436072ba40a3b864b770a4ba84a084ba74b193b49080b4b3847384b084b4939143b043a043904380434031
private theorem box27785_12_gram34_checked : box27785_12_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram34_run (by decide +kernel)

def box27785_12_gram30 : Tree 12 := .split 4 0xa041b490a784a184 3 4 (97032089850830) box27785_12_gram31 box27785_12_gram34
private theorem box27785_12_gram30_checked : box27785_12_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram30_run box27785_12_gram30_left_eq box27785_12_gram30_right_eq box27785_12_gram31_checked box27785_12_gram34_checked

def box27785_12_gram26 : Tree 12 := .split 5 0xa1939143b04354314031 4 8 (-98635187872083) box27785_12_gram27 box27785_12_gram30
private theorem box27785_12_gram26_checked : box27785_12_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram26_run box27785_12_gram26_left_eq box27785_12_gram26_right_eq box27785_12_gram27_checked box27785_12_gram30_checked

private def box27785_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram25_right.bind (run row27785Orientation.signs 12 0xa1b8ba84b193ba73b490b3847384b0849143b04380434031))).map Grid.toRows)
private def box27785_12_gram35_run0 : Option (Grid 12) := box27785_12_gram35_run0Rows.map Grid.ofRows
private theorem box27785_12_gram35_run0_eq : (box27785_12_gram25_right.bind (run row27785Orientation.signs 12 0xa1b8ba84b193ba73b490b3847384b0849143b04380434031)) = box27785_12_gram35_run0 := by decide +kernel

private theorem box27785_12_gram35_run : box27785_12_gram25_right.bind (run row27785Orientation.signs 12 0xa1b8ba84b193ba73b490b3847384b0849143b04380434031) = box27785_12_gram35_run0 :=
  box27785_12_gram35_run0_eq

private def box27785_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram35_run0 0 0 4 8 (-98635187872083) false).map Grid.toRows)
private def box27785_12_gram35_left : Option (Grid 12) := box27785_12_gram35_leftRows.map Grid.ofRows
private theorem box27785_12_gram35_left_eq : splitChild? row27785Orientation.signs box27785_12_gram35_run0 0 0 4 8 (-98635187872083) false = box27785_12_gram35_left := by decide +kernel

private def box27785_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram35_run0 0 0 4 8 (-98635187872083) true).map Grid.toRows)
private def box27785_12_gram35_right : Option (Grid 12) := box27785_12_gram35_rightRows.map Grid.ofRows
private theorem box27785_12_gram35_right_eq : splitChild? row27785Orientation.signs box27785_12_gram35_run0 0 0 4 8 (-98635187872083) true = box27785_12_gram35_right := by decide +kernel

private def box27785_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram35_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_12_gram36_run0 : Option (Grid 12) := box27785_12_gram36_run0Rows.map Grid.ofRows
private theorem box27785_12_gram36_run0_eq : (box27785_12_gram35_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_12_gram36_run0 := by decide +kernel

private theorem box27785_12_gram36_run : box27785_12_gram35_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_12_gram36_run0 :=
  box27785_12_gram36_run0_eq

def box27785_12_gram36 : Tree 12 := .close 1 0x8043
private theorem box27785_12_gram36_checked : box27785_12_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram36_run (by decide +kernel)

private def box27785_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram35_right.bind (run row27785Orientation.signs 12 0xa0413270a3b8b7a864b7a28770b4ba84b784a7847384a184))).map Grid.toRows)
private def box27785_12_gram37_run0 : Option (Grid 12) := box27785_12_gram37_run0Rows.map Grid.ofRows
private theorem box27785_12_gram37_run0_eq : (box27785_12_gram35_right.bind (run row27785Orientation.signs 12 0xa0413270a3b8b7a864b7a28770b4ba84b784a7847384a184)) = box27785_12_gram37_run0 := by decide +kernel

private theorem box27785_12_gram37_run : box27785_12_gram35_right.bind (run row27785Orientation.signs 12 0xa0413270a3b8b7a864b7a28770b4ba84b784a7847384a184) = box27785_12_gram37_run0 :=
  box27785_12_gram37_run0_eq

private def box27785_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram37_run0 0 0 3 4 (115908038543488) false).map Grid.toRows)
private def box27785_12_gram37_left : Option (Grid 12) := box27785_12_gram37_leftRows.map Grid.ofRows
private theorem box27785_12_gram37_left_eq : splitChild? row27785Orientation.signs box27785_12_gram37_run0 0 0 3 4 (115908038543488) false = box27785_12_gram37_left := by decide +kernel

private def box27785_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram37_run0 0 0 3 4 (115908038543488) true).map Grid.toRows)
private def box27785_12_gram37_right : Option (Grid 12) := box27785_12_gram37_rightRows.map Grid.ofRows
private theorem box27785_12_gram37_right_eq : splitChild? row27785Orientation.signs box27785_12_gram37_run0 0 0 3 4 (115908038543488) true = box27785_12_gram37_right := by decide +kernel

private def box27785_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram37_left.bind (run row27785Orientation.signs 32 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072753232a07620a3b8b7a864b773b481b470b460b4a2736072b54132a0b490ba40a94061b773b470a4738454a352a3b193b083a2739143b043a043904380434031))).map Grid.toRows)
private def box27785_12_gram38_run0 : Option (Grid 12) := box27785_12_gram38_run0Rows.map Grid.ofRows
private theorem box27785_12_gram38_run0_eq : (box27785_12_gram37_left.bind (run row27785Orientation.signs 32 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072753232a07620a3b8b7a864b773b481b470b460b4a2736072b54132a0b490ba40a94061b773b470a4738454a352a3b193b083a2739143b043a043904380434031)) = box27785_12_gram38_run0 := by decide +kernel

private def box27785_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram38_run0.bind (run row27785Orientation.signs 19 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072))).map Grid.toRows)
private def box27785_12_gram38_run32 : Option (Grid 12) := box27785_12_gram38_run32Rows.map Grid.ofRows
private theorem box27785_12_gram38_run32_eq : (box27785_12_gram38_run0.bind (run row27785Orientation.signs 19 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072)) = box27785_12_gram38_run32 := by decide +kernel

private theorem box27785_12_gram38_run : box27785_12_gram37_left.bind (run row27785Orientation.signs 51 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072753232a07620a3b8b7a864b773b481b470b460b4a2736072b54132a0b490ba40a94061b773b470a4738454a352a3b193b083a2739143b043a043904380434031) = box27785_12_gram38_run32 :=
  run_from_eq row27785Orientation.signs 32 19 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072753232a07620a3b8b7a864b773b481b470b460b4a2736072b54132a0b490ba40a94061b773b470a4738454a352a3b193b083a2739143b043a043904380434031 box27785_12_gram38_run0_eq (box27785_12_gram38_run32_eq)

def box27785_12_gram38 : Tree 12 := .close 51 0x706276b1617560b471a4753232a0762064b752b670b460b4a18475a352a3a193b273a2736072753232a07620a3b8b7a864b773b481b470b460b4a2736072b54132a0b490ba40a94061b773b470a4738454a352a3b193b083a2739143b043a043904380434031
private theorem box27785_12_gram38_checked : box27785_12_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram38_run (by decide +kernel)

private def box27785_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram37_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_12_gram39_run0 : Option (Grid 12) := box27785_12_gram39_run0Rows.map Grid.ofRows
private theorem box27785_12_gram39_run0_eq : (box27785_12_gram37_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_12_gram39_run0 := by decide +kernel

private theorem box27785_12_gram39_run : box27785_12_gram37_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_12_gram39_run0 :=
  box27785_12_gram39_run0_eq

def box27785_12_gram39 : Tree 12 := .close 1 0x8043
private theorem box27785_12_gram39_checked : box27785_12_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram39_run (by decide +kernel)

def box27785_12_gram37 : Tree 12 := .split 12 0xa0413270a3b8b7a864b7a28770b4ba84b784a7847384a184 3 4 (115908038543488) box27785_12_gram38 box27785_12_gram39
private theorem box27785_12_gram37_checked : box27785_12_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram37_run box27785_12_gram37_left_eq box27785_12_gram37_right_eq box27785_12_gram38_checked box27785_12_gram39_checked

def box27785_12_gram35 : Tree 12 := .split 12 0xa1b8ba84b193ba73b490b3847384b0849143b04380434031 4 8 (-98635187872083) box27785_12_gram36 box27785_12_gram37
private theorem box27785_12_gram35_checked : box27785_12_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram35_run box27785_12_gram35_left_eq box27785_12_gram35_right_eq box27785_12_gram36_checked box27785_12_gram37_checked

def box27785_12_gram25 : Tree 12 := .split 6 0xb490b083b3848043b4816481 3 4 (106470064197159) box27785_12_gram26 box27785_12_gram35
theorem box27785_12_gram25_checked : box27785_12_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram25_run box27785_12_gram25_left_eq box27785_12_gram25_right_eq box27785_12_gram26_checked box27785_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
