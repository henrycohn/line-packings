module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

/-! # Gram checks for row 27785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram22_left.bind (run row27785Orientation.signs 6 0xa784b384b0838043b4816481))).map Grid.toRows)
private def box27785_8_gram23_run0 : Option (Grid 12) := box27785_8_gram23_run0Rows.map Grid.ofRows
private theorem box27785_8_gram23_run0_eq : (box27785_8_gram22_left.bind (run row27785Orientation.signs 6 0xa784b384b0838043b4816481)) = box27785_8_gram23_run0 := by decide +kernel

private theorem box27785_8_gram23_run : box27785_8_gram22_left.bind (run row27785Orientation.signs 6 0xa784b384b0838043b4816481) = box27785_8_gram23_run0 :=
  box27785_8_gram23_run0_eq

private def box27785_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram23_run0 0 0 3 4 (105876798038587) false).map Grid.toRows)
private def box27785_8_gram23_left : Option (Grid 12) := box27785_8_gram23_leftRows.map Grid.ofRows
private theorem box27785_8_gram23_left_eq : splitChild? row27785Orientation.signs box27785_8_gram23_run0 0 0 3 4 (105876798038587) false = box27785_8_gram23_left := by decide +kernel

private def box27785_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram23_run0 0 0 3 4 (105876798038587) true).map Grid.toRows)
private def box27785_8_gram23_right : Option (Grid 12) := box27785_8_gram23_rightRows.map Grid.ofRows
private theorem box27785_8_gram23_right_eq : splitChild? row27785Orientation.signs box27785_8_gram23_run0 0 0 3 4 (105876798038587) true = box27785_8_gram23_right := by decide +kernel

private def box27785_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram23_left.bind (run row27785Orientation.signs 11 0xa043a051b0435043a18454a3b493a193914354314031))).map Grid.toRows)
private def box27785_8_gram24_run0 : Option (Grid 12) := box27785_8_gram24_run0Rows.map Grid.ofRows
private theorem box27785_8_gram24_run0_eq : (box27785_8_gram23_left.bind (run row27785Orientation.signs 11 0xa043a051b0435043a18454a3b493a193914354314031)) = box27785_8_gram24_run0 := by decide +kernel

private theorem box27785_8_gram24_run : box27785_8_gram23_left.bind (run row27785Orientation.signs 11 0xa043a051b0435043a18454a3b493a193914354314031) = box27785_8_gram24_run0 :=
  box27785_8_gram24_run0_eq

private def box27785_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram24_run0 0 0 4 8 (-97211173272000) false).map Grid.toRows)
private def box27785_8_gram24_left : Option (Grid 12) := box27785_8_gram24_leftRows.map Grid.ofRows
private theorem box27785_8_gram24_left_eq : splitChild? row27785Orientation.signs box27785_8_gram24_run0 0 0 4 8 (-97211173272000) false = box27785_8_gram24_left := by decide +kernel

private def box27785_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram24_run0 0 0 4 8 (-97211173272000) true).map Grid.toRows)
private def box27785_8_gram24_right : Option (Grid 12) := box27785_8_gram24_rightRows.map Grid.ofRows
private theorem box27785_8_gram24_right_eq : splitChild? row27785Orientation.signs box27785_8_gram24_run0 0 0 4 8 (-97211173272000) true = box27785_8_gram24_right := by decide +kernel

private def box27785_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram24_left.bind (run row27785Orientation.signs 32 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3a043b072b490a3b8b7a864b7ba74b0726072b4903270b7a870a4ba74a043b072b490a3b8b7a8ba84b193b083b490ba4070a4a784b3847384b184a184b0848043))).map Grid.toRows)
private def box27785_8_gram25_run0 : Option (Grid 12) := box27785_8_gram25_run0Rows.map Grid.ofRows
private theorem box27785_8_gram25_run0_eq : (box27785_8_gram24_left.bind (run row27785Orientation.signs 32 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3a043b072b490a3b8b7a864b7ba74b0726072b4903270b7a870a4ba74a043b072b490a3b8b7a8ba84b193b083b490ba4070a4a784b3847384b184a184b0848043)) = box27785_8_gram25_run0 := by decide +kernel

private def box27785_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram25_run0.bind (run row27785Orientation.signs 32 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3))).map Grid.toRows)
private def box27785_8_gram25_run32 : Option (Grid 12) := box27785_8_gram25_run32Rows.map Grid.ofRows
private theorem box27785_8_gram25_run32_eq : (box27785_8_gram25_run0.bind (run row27785Orientation.signs 32 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3)) = box27785_8_gram25_run32 := by decide +kernel

private def box27785_8_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram25_run32.bind (run row27785Orientation.signs 6 0x706276b1617575a471a454a3))).map Grid.toRows)
private def box27785_8_gram25_run64 : Option (Grid 12) := box27785_8_gram25_run64Rows.map Grid.ofRows
private theorem box27785_8_gram25_run64_eq : (box27785_8_gram25_run32.bind (run row27785Orientation.signs 6 0x706276b1617575a471a454a3)) = box27785_8_gram25_run64 := by decide +kernel

private theorem box27785_8_gram25_run : box27785_8_gram24_left.bind (run row27785Orientation.signs 70 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3a043b072b490a3b8b7a864b7ba74b0726072b4903270b7a870a4ba74a043b072b490a3b8b7a8ba84b193b083b490ba4070a4a784b3847384b184a184b0848043) = box27785_8_gram25_run64 :=
  run_from_eq row27785Orientation.signs 32 38 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3a043b072b490a3b8b7a864b7ba74b0726072b4903270b7a870a4ba74a043b072b490a3b8b7a8ba84b193b083b490ba4070a4a784b3847384b184a184b0848043 box27785_8_gram25_run0_eq (run_from_eq row27785Orientation.signs 32 6 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3 box27785_8_gram25_run32_eq (box27785_8_gram25_run64_eq))

def box27785_8_gram25 : Tree 12 := .close 70 0x706276b1617575a471a454a3a143753232407620a3b842b761b752b660b470a4ba745273a043b571b490b240324064b742b7b276b072b4907620a3b8b7a8b27660b475a471a470a4ba7454a3a043b072b490a3b8b7a864b7ba74b0726072b4903270b7a870a4ba74a043b072b490a3b8b7a8ba84b193b083b490ba4070a4a784b3847384b184a184b0848043
private theorem box27785_8_gram25_checked : box27785_8_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram25_run (by decide +kernel)

private def box27785_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram24_right.bind (run row27785Orientation.signs 3 0x64b7a784a184))).map Grid.toRows)
private def box27785_8_gram26_run0 : Option (Grid 12) := box27785_8_gram26_run0Rows.map Grid.ofRows
private theorem box27785_8_gram26_run0_eq : (box27785_8_gram24_right.bind (run row27785Orientation.signs 3 0x64b7a784a184)) = box27785_8_gram26_run0 := by decide +kernel

private theorem box27785_8_gram26_run : box27785_8_gram24_right.bind (run row27785Orientation.signs 3 0x64b7a784a184) = box27785_8_gram26_run0 :=
  box27785_8_gram26_run0_eq

private def box27785_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram26_run0 0 0 3 4 (96026499519465) false).map Grid.toRows)
private def box27785_8_gram26_left : Option (Grid 12) := box27785_8_gram26_leftRows.map Grid.ofRows
private theorem box27785_8_gram26_left_eq : splitChild? row27785Orientation.signs box27785_8_gram26_run0 0 0 3 4 (96026499519465) false = box27785_8_gram26_left := by decide +kernel

private def box27785_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram26_run0 0 0 3 4 (96026499519465) true).map Grid.toRows)
private def box27785_8_gram26_right : Option (Grid 12) := box27785_8_gram26_rightRows.map Grid.ofRows
private theorem box27785_8_gram26_right_eq : splitChild? row27785Orientation.signs box27785_8_gram26_run0 0 0 3 4 (96026499519465) true = box27785_8_gram26_right := by decide +kernel

private def box27785_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram26_left.bind (run row27785Orientation.signs 28 0x752152b621b6617575a454a376b2b781b2818271b541b4902180827061a571a470a4a384a184b084a08454a3b19391438143804354314031))).map Grid.toRows)
private def box27785_8_gram27_run0 : Option (Grid 12) := box27785_8_gram27_run0Rows.map Grid.ofRows
private theorem box27785_8_gram27_run0_eq : (box27785_8_gram26_left.bind (run row27785Orientation.signs 28 0x752152b621b6617575a454a376b2b781b2818271b541b4902180827061a571a470a4a384a184b084a08454a3b19391438143804354314031)) = box27785_8_gram27_run0 := by decide +kernel

private theorem box27785_8_gram27_run : box27785_8_gram26_left.bind (run row27785Orientation.signs 28 0x752152b621b6617575a454a376b2b781b2818271b541b4902180827061a571a470a4a384a184b084a08454a3b19391438143804354314031) = box27785_8_gram27_run0 :=
  box27785_8_gram27_run0_eq

def box27785_8_gram27 : Tree 12 := .close 28 0x752152b621b6617575a454a376b2b781b2818271b541b4902180827061a571a470a4a384a184b084a08454a3b19391438143804354314031
private theorem box27785_8_gram27_checked : box27785_8_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram27_run (by decide +kernel)

private def box27785_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram26_right.bind (run row27785Orientation.signs 32 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b07260725341b490ba40a940762064b7b27671a470a454a3a143a043b0727620a3b8b7a860b4ba84b1936072b490ba4070a4b3847384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_8_gram28_run0 : Option (Grid 12) := box27785_8_gram28_run0Rows.map Grid.ofRows
private theorem box27785_8_gram28_run0_eq : (box27785_8_gram26_right.bind (run row27785Orientation.signs 32 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b07260725341b490ba40a940762064b7b27671a470a454a3a143a043b0727620a3b8b7a860b4ba84b1936072b490ba4070a4b3847384b0849143b043a043904380434031)) = box27785_8_gram28_run0 := by decide +kernel

private def box27785_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram28_run0.bind (run row27785Orientation.signs 32 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b0726072))).map Grid.toRows)
private def box27785_8_gram28_run32 : Option (Grid 12) := box27785_8_gram28_run32Rows.map Grid.ofRows
private theorem box27785_8_gram28_run32_eq : (box27785_8_gram28_run0.bind (run row27785Orientation.signs 32 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b0726072)) = box27785_8_gram28_run32 := by decide +kernel

private def box27785_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram28_run32.bind (run row27785Orientation.signs 5 0xb0646453607270627651))).map Grid.toRows)
private def box27785_8_gram28_run64 : Option (Grid 12) := box27785_8_gram28_run64Rows.map Grid.ofRows
private theorem box27785_8_gram28_run64_eq : (box27785_8_gram28_run32.bind (run row27785Orientation.signs 5 0xb0646453607270627651)) = box27785_8_gram28_run64 := by decide +kernel

private theorem box27785_8_gram28_run : box27785_8_gram26_right.bind (run row27785Orientation.signs 69 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b07260725341b490ba40a940762064b7b27671a470a454a3a143a043b0727620a3b8b7a860b4ba84b1936072b490ba4070a4b3847384b0849143b043a043904380434031) = box27785_8_gram28_run64 :=
  run_from_eq row27785Orientation.signs 32 37 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b07260725341b490ba40a940762064b7b27671a470a454a3a143a043b0727620a3b8b7a860b4ba84b1936072b490ba4070a4b3847384b0849143b043a043904380434031 box27785_8_gram28_run0_eq (run_from_eq row27785Orientation.signs 32 5 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b0726072 box27785_8_gram28_run32_eq (box27785_8_gram28_run64_eq))

def box27785_8_gram28 : Tree 12 := .close 69 0xb0646453607270627651b490634064b763b761b775b661a5648586b463b460b485a475a473a454a3a193b0728671b541b4906450a64076206310a3b8b7a864b7b27660b45043b07260725341b490ba40a940762064b7b27671a470a454a3a143a043b0727620a3b8b7a860b4ba84b1936072b490ba4070a4b3847384b0849143b043a043904380434031
private theorem box27785_8_gram28_checked : box27785_8_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram28_run (by decide +kernel)

def box27785_8_gram26 : Tree 12 := .split 3 0x64b7a784a184 3 4 (96026499519465) box27785_8_gram27 box27785_8_gram28
private theorem box27785_8_gram26_checked : box27785_8_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram26_run box27785_8_gram26_left_eq box27785_8_gram26_right_eq box27785_8_gram27_checked box27785_8_gram28_checked

def box27785_8_gram24 : Tree 12 := .split 11 0xa043a051b0435043a18454a3b493a193914354314031 4 8 (-97211173272000) box27785_8_gram25 box27785_8_gram26
private theorem box27785_8_gram24_checked : box27785_8_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram24_run box27785_8_gram24_left_eq box27785_8_gram24_right_eq box27785_8_gram25_checked box27785_8_gram26_checked

private def box27785_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram23_right.bind (run row27785Orientation.signs 14 0xa041b490a184b193b083a19797b4b3849143b043a043904380434031))).map Grid.toRows)
private def box27785_8_gram29_run0 : Option (Grid 12) := box27785_8_gram29_run0Rows.map Grid.ofRows
private theorem box27785_8_gram29_run0_eq : (box27785_8_gram23_right.bind (run row27785Orientation.signs 14 0xa041b490a184b193b083a19797b4b3849143b043a043904380434031)) = box27785_8_gram29_run0 := by decide +kernel

private theorem box27785_8_gram29_run : box27785_8_gram23_right.bind (run row27785Orientation.signs 14 0xa041b490a184b193b083a19797b4b3849143b043a043904380434031) = box27785_8_gram29_run0 :=
  box27785_8_gram29_run0_eq

private def box27785_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram29_run0 0 0 4 8 (-97211173272000) false).map Grid.toRows)
private def box27785_8_gram29_left : Option (Grid 12) := box27785_8_gram29_leftRows.map Grid.ofRows
private theorem box27785_8_gram29_left_eq : splitChild? row27785Orientation.signs box27785_8_gram29_run0 0 0 4 8 (-97211173272000) false = box27785_8_gram29_left := by decide +kernel

private def box27785_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram29_run0 0 0 4 8 (-97211173272000) true).map Grid.toRows)
private def box27785_8_gram29_right : Option (Grid 12) := box27785_8_gram29_rightRows.map Grid.ofRows
private theorem box27785_8_gram29_right_eq : splitChild? row27785Orientation.signs box27785_8_gram29_run0 0 0 4 8 (-97211173272000) true = box27785_8_gram29_right := by decide +kernel

private def box27785_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram29_left.bind (run row27785Orientation.signs 32 0xb562b5415431b27043b9b7a852b6b27670b4b194ba7454a352a3b493b083a2739143b0438043b54154314031b490b270327043b9a3b873b8b7a870a4ba84a784b3847384b184b084a084ba74b4838043))).map Grid.toRows)
private def box27785_8_gram30_run0 : Option (Grid 12) := box27785_8_gram30_run0Rows.map Grid.ofRows
private theorem box27785_8_gram30_run0_eq : (box27785_8_gram29_left.bind (run row27785Orientation.signs 32 0xb562b5415431b27043b9b7a852b6b27670b4b194ba7454a352a3b493b083a2739143b0438043b54154314031b490b270327043b9a3b873b8b7a870a4ba84a784b3847384b184b084a084ba74b4838043)) = box27785_8_gram30_run0 := by decide +kernel

private def box27785_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram30_run0.bind (run row27785Orientation.signs 8 0xb562b5415431b27043b9b7a852b6b276))).map Grid.toRows)
private def box27785_8_gram30_run32 : Option (Grid 12) := box27785_8_gram30_run32Rows.map Grid.ofRows
private theorem box27785_8_gram30_run32_eq : (box27785_8_gram30_run0.bind (run row27785Orientation.signs 8 0xb562b5415431b27043b9b7a852b6b276)) = box27785_8_gram30_run32 := by decide +kernel

private theorem box27785_8_gram30_run : box27785_8_gram29_left.bind (run row27785Orientation.signs 40 0xb562b5415431b27043b9b7a852b6b27670b4b194ba7454a352a3b493b083a2739143b0438043b54154314031b490b270327043b9a3b873b8b7a870a4ba84a784b3847384b184b084a084ba74b4838043) = box27785_8_gram30_run32 :=
  run_from_eq row27785Orientation.signs 32 8 0xb562b5415431b27043b9b7a852b6b27670b4b194ba7454a352a3b493b083a2739143b0438043b54154314031b490b270327043b9a3b873b8b7a870a4ba84a784b3847384b184b084a084ba74b4838043 box27785_8_gram30_run0_eq (box27785_8_gram30_run32_eq)

def box27785_8_gram30 : Tree 12 := .close 40 0xb562b5415431b27043b9b7a852b6b27670b4b194ba7454a352a3b493b083a2739143b0438043b54154314031b490b270327043b9a3b873b8b7a870a4ba84a784b3847384b184b084a084ba74b4838043
private theorem box27785_8_gram30_checked : box27785_8_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram30_run (by decide +kernel)

private def box27785_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram29_right.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b27132a0213052b6a273b27132a02130a27332a052a3a27332a0a273b57132a075a475a354a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084ba74))).map Grid.toRows)
private def box27785_8_gram31_run0 : Option (Grid 12) := box27785_8_gram31_run0Rows.map Grid.ofRows
private theorem box27785_8_gram31_run0_eq : (box27785_8_gram29_right.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b27132a0213052b6a273b27132a02130a27332a052a3a27332a0a273b57132a075a475a354a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084ba74)) = box27785_8_gram31_run0 := by decide +kernel

private def box27785_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram31_run0.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b271))).map Grid.toRows)
private def box27785_8_gram31_run32 : Option (Grid 12) := box27785_8_gram31_run32Rows.map Grid.ofRows
private theorem box27785_8_gram31_run32_eq : (box27785_8_gram31_run0.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b271)) = box27785_8_gram31_run32 := by decide +kernel

private def box27785_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram31_run32.bind (run row27785Orientation.signs 22 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a0))).map Grid.toRows)
private def box27785_8_gram31_run64 : Option (Grid 12) := box27785_8_gram31_run64Rows.map Grid.ofRows
private theorem box27785_8_gram31_run64_eq : (box27785_8_gram31_run32.bind (run row27785Orientation.signs 22 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a0)) = box27785_8_gram31_run64 := by decide +kernel

private theorem box27785_8_gram31_run : box27785_8_gram29_right.bind (run row27785Orientation.signs 86 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b27132a0213052b6a273b27132a02130a27332a052a3a27332a0a273b57132a075a475a354a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084ba74) = box27785_8_gram31_run64 :=
  run_from_eq row27785Orientation.signs 32 54 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b27132a0213052b6a273b27132a02130a27332a052a3a27332a0a273b57132a075a475a354a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084ba74 box27785_8_gram31_run0_eq (run_from_eq row27785Orientation.signs 32 22 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b271 box27785_8_gram31_run32_eq (box27785_8_gram31_run64_eq))

def box27785_8_gram31 : Tree 12 := .close 86 0xb275b26575a352a3a27353a2b56273527532b571b240324042b752b6b26552a3a273a2537532b571b27142a032a0213052b652a3a273a2537532b571b27132a0213052b6a273a2537532b571b27132a0213052b652a3a273a2537532b571b27132a0213052b6a2537532b27132a0213052b6a273b27132a02130a27332a052a3a27332a0a273b57132a075a475a354a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084ba74
private theorem box27785_8_gram31_checked : box27785_8_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram31_run (by decide +kernel)

def box27785_8_gram29 : Tree 12 := .split 14 0xa041b490a184b193b083a19797b4b3849143b043a043904380434031 4 8 (-97211173272000) box27785_8_gram30 box27785_8_gram31
private theorem box27785_8_gram29_checked : box27785_8_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram29_run box27785_8_gram29_left_eq box27785_8_gram29_right_eq box27785_8_gram30_checked box27785_8_gram31_checked

def box27785_8_gram23 : Tree 12 := .split 6 0xa784b384b0838043b4816481 3 4 (105876798038587) box27785_8_gram24 box27785_8_gram29
theorem box27785_8_gram23_checked : box27785_8_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram23_run box27785_8_gram23_left_eq box27785_8_gram23_right_eq box27785_8_gram24_checked box27785_8_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
