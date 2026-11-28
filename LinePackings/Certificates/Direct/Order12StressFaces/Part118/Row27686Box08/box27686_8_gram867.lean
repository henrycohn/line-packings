module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram837_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_8_gram867_run0 : Option (Grid 12) := box27686_8_gram867_run0Rows.map Grid.ofRows
private theorem box27686_8_gram867_run0_eq : (box27686_8_gram837_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_8_gram867_run0 := by decide +kernel

private theorem box27686_8_gram867_run : box27686_8_gram837_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_8_gram867_run0 :=
  box27686_8_gram867_run0_eq

private def box27686_8_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram867_run0 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram867_left : Option (Grid 12) := box27686_8_gram867_leftRows.map Grid.ofRows
private theorem box27686_8_gram867_left_eq : splitChild? row27686Orientation.signs box27686_8_gram867_run0 0 0 1 7 (-88234466724836) false = box27686_8_gram867_left := by decide +kernel

private def box27686_8_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram867_run0 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram867_right : Option (Grid 12) := box27686_8_gram867_rightRows.map Grid.ofRows
private theorem box27686_8_gram867_right_eq : splitChild? row27686Orientation.signs box27686_8_gram867_run0 0 0 1 7 (-88234466724836) true = box27686_8_gram867_right := by decide +kernel

private def box27686_8_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram867_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_8_gram868_run0 : Option (Grid 12) := box27686_8_gram868_run0Rows.map Grid.ofRows
private theorem box27686_8_gram868_run0_eq : (box27686_8_gram867_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_8_gram868_run0 := by decide +kernel

private theorem box27686_8_gram868_run : box27686_8_gram867_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_8_gram868_run0 :=
  box27686_8_gram868_run0_eq

def box27686_8_gram868 : Tree 12 := .close 2 0x71a57531
private theorem box27686_8_gram868_checked : box27686_8_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram868_run (by decide +kernel)

private def box27686_8_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram867_right.bind (run row27686Orientation.signs 5 0x80734371973187317031))).map Grid.toRows)
private def box27686_8_gram869_run0 : Option (Grid 12) := box27686_8_gram869_run0Rows.map Grid.ofRows
private theorem box27686_8_gram869_run0_eq : (box27686_8_gram867_right.bind (run row27686Orientation.signs 5 0x80734371973187317031)) = box27686_8_gram869_run0 := by decide +kernel

private theorem box27686_8_gram869_run : box27686_8_gram867_right.bind (run row27686Orientation.signs 5 0x80734371973187317031) = box27686_8_gram869_run0 :=
  box27686_8_gram869_run0_eq

private def box27686_8_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram869_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram869_left : Option (Grid 12) := box27686_8_gram869_leftRows.map Grid.ofRows
private theorem box27686_8_gram869_left_eq : splitChild? row27686Orientation.signs box27686_8_gram869_run0 0 0 1 10 (135120817922785) false = box27686_8_gram869_left := by decide +kernel

private def box27686_8_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram869_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram869_right : Option (Grid 12) := box27686_8_gram869_rightRows.map Grid.ofRows
private theorem box27686_8_gram869_right_eq : splitChild? row27686Orientation.signs box27686_8_gram869_run0 0 0 1 10 (135120817922785) true = box27686_8_gram869_right := by decide +kernel

private def box27686_8_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram869_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471))).map Grid.toRows)
private def box27686_8_gram870_run0 : Option (Grid 12) := box27686_8_gram870_run0Rows.map Grid.ofRows
private theorem box27686_8_gram870_run0_eq : (box27686_8_gram869_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471)) = box27686_8_gram870_run0 := by decide +kernel

private theorem box27686_8_gram870_run : box27686_8_gram869_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471) = box27686_8_gram870_run0 :=
  box27686_8_gram870_run0_eq

private def box27686_8_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram870_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram870_left : Option (Grid 12) := box27686_8_gram870_leftRows.map Grid.ofRows
private theorem box27686_8_gram870_left_eq : splitChild? row27686Orientation.signs box27686_8_gram870_run0 0 0 3 7 (97007395969161) false = box27686_8_gram870_left := by decide +kernel

private def box27686_8_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram870_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram870_right : Option (Grid 12) := box27686_8_gram870_rightRows.map Grid.ofRows
private theorem box27686_8_gram870_right_eq : splitChild? row27686Orientation.signs box27686_8_gram870_run0 0 0 3 7 (97007395969161) true = box27686_8_gram870_right := by decide +kernel

private def box27686_8_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram870_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031))).map Grid.toRows)
private def box27686_8_gram871_run0 : Option (Grid 12) := box27686_8_gram871_run0Rows.map Grid.ofRows
private theorem box27686_8_gram871_run0_eq : (box27686_8_gram870_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031)) = box27686_8_gram871_run0 := by decide +kernel

private theorem box27686_8_gram871_run : box27686_8_gram870_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031) = box27686_8_gram871_run0 :=
  box27686_8_gram871_run0_eq

private def box27686_8_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram871_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram871_left : Option (Grid 12) := box27686_8_gram871_leftRows.map Grid.ofRows
private theorem box27686_8_gram871_left_eq : splitChild? row27686Orientation.signs box27686_8_gram871_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram871_left := by decide +kernel

private def box27686_8_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram871_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram871_right : Option (Grid 12) := box27686_8_gram871_rightRows.map Grid.ofRows
private theorem box27686_8_gram871_right_eq : splitChild? row27686Orientation.signs box27686_8_gram871_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram871_right := by decide +kernel

private def box27686_8_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram871_left.bind (run row27686Orientation.signs 16 0x87a187a08730a17580a4a084849381938073914375a1a4714371705175317031))).map Grid.toRows)
private def box27686_8_gram872_run0 : Option (Grid 12) := box27686_8_gram872_run0Rows.map Grid.ofRows
private theorem box27686_8_gram872_run0_eq : (box27686_8_gram871_left.bind (run row27686Orientation.signs 16 0x87a187a08730a17580a4a084849381938073914375a1a4714371705175317031)) = box27686_8_gram872_run0 := by decide +kernel

private theorem box27686_8_gram872_run : box27686_8_gram871_left.bind (run row27686Orientation.signs 16 0x87a187a08730a17580a4a084849381938073914375a1a4714371705175317031) = box27686_8_gram872_run0 :=
  box27686_8_gram872_run0_eq

def box27686_8_gram872 : Tree 12 := .close 16 0x87a187a08730a17580a4a084849381938073914375a1a4714371705175317031
private theorem box27686_8_gram872_checked : box27686_8_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram872_run (by decide +kernel)

private def box27686_8_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram871_right.bind (run row27686Orientation.signs 25 0x9084408184a0a4908490a980984084a780a4a084807387a18741403184a087a384938193a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_8_gram873_run0 : Option (Grid 12) := box27686_8_gram873_run0Rows.map Grid.ofRows
private theorem box27686_8_gram873_run0_eq : (box27686_8_gram871_right.bind (run row27686Orientation.signs 25 0x9084408184a0a4908490a980984084a780a4a084807387a18741403184a087a384938193a07380739143a471a37143717031)) = box27686_8_gram873_run0 := by decide +kernel

private theorem box27686_8_gram873_run : box27686_8_gram871_right.bind (run row27686Orientation.signs 25 0x9084408184a0a4908490a980984084a780a4a084807387a18741403184a087a384938193a07380739143a471a37143717031) = box27686_8_gram873_run0 :=
  box27686_8_gram873_run0_eq

def box27686_8_gram873 : Tree 12 := .close 25 0x9084408184a0a4908490a980984084a780a4a084807387a18741403184a087a384938193a07380739143a471a37143717031
private theorem box27686_8_gram873_checked : box27686_8_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram871_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram873_run (by decide +kernel)

def box27686_8_gram871 : Tree 12 := .split 6 0x984084a0a0738073a3717031 1 7 (-76512878925349) box27686_8_gram872 box27686_8_gram873
private theorem box27686_8_gram871_checked : box27686_8_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram871_run box27686_8_gram871_left_eq box27686_8_gram871_right_eq box27686_8_gram872_checked box27686_8_gram873_checked

private def box27686_8_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram870_right.bind (run row27686Orientation.signs 31 0x71a571a4a174a490a980a0848073408187a084a0a4908490a980a9409840807387a38493a983a351403184a09840a375a0738073a3715371437175317031))).map Grid.toRows)
private def box27686_8_gram874_run0 : Option (Grid 12) := box27686_8_gram874_run0Rows.map Grid.ofRows
private theorem box27686_8_gram874_run0_eq : (box27686_8_gram870_right.bind (run row27686Orientation.signs 31 0x71a571a4a174a490a980a0848073408187a084a0a4908490a980a9409840807387a38493a983a351403184a09840a375a0738073a3715371437175317031)) = box27686_8_gram874_run0 := by decide +kernel

private theorem box27686_8_gram874_run : box27686_8_gram870_right.bind (run row27686Orientation.signs 31 0x71a571a4a174a490a980a0848073408187a084a0a4908490a980a9409840807387a38493a983a351403184a09840a375a0738073a3715371437175317031) = box27686_8_gram874_run0 :=
  box27686_8_gram874_run0_eq

def box27686_8_gram874 : Tree 12 := .close 31 0x71a571a4a174a490a980a0848073408187a084a0a4908490a980a9409840807387a38493a983a351403184a09840a375a0738073a3715371437175317031
private theorem box27686_8_gram874_checked : box27686_8_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram870_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram874_run (by decide +kernel)

def box27686_8_gram870 : Tree 12 := .split 11 0x8493a0514031984084935073435184a775a154a1a471 3 7 (97007395969161) box27686_8_gram871 box27686_8_gram874
private theorem box27686_8_gram870_checked : box27686_8_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram869_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram870_run box27686_8_gram870_left_eq box27686_8_gram870_right_eq box27686_8_gram871_checked box27686_8_gram874_checked

private def box27686_8_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram869_right.bind (run row27686Orientation.signs 4 0xa05161a5507375a1))).map Grid.toRows)
private def box27686_8_gram875_run0 : Option (Grid 12) := box27686_8_gram875_run0Rows.map Grid.ofRows
private theorem box27686_8_gram875_run0_eq : (box27686_8_gram869_right.bind (run row27686Orientation.signs 4 0xa05161a5507375a1)) = box27686_8_gram875_run0 := by decide +kernel

private theorem box27686_8_gram875_run : box27686_8_gram869_right.bind (run row27686Orientation.signs 4 0xa05161a5507375a1) = box27686_8_gram875_run0 :=
  box27686_8_gram875_run0_eq

private def box27686_8_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram875_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram875_left : Option (Grid 12) := box27686_8_gram875_leftRows.map Grid.ofRows
private theorem box27686_8_gram875_left_eq : splitChild? row27686Orientation.signs box27686_8_gram875_run0 0 0 3 7 (97007395969161) false = box27686_8_gram875_left := by decide +kernel

private def box27686_8_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram875_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram875_right : Option (Grid 12) := box27686_8_gram875_rightRows.map Grid.ofRows
private theorem box27686_8_gram875_right_eq : splitChild? row27686Orientation.signs box27686_8_gram875_run0 0 0 3 7 (97007395969161) true = box27686_8_gram875_right := by decide +kernel

private theorem box27686_8_gram876_run : box27686_8_gram875_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram875_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram875_left

private def box27686_8_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram875_left 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram876_left : Option (Grid 12) := box27686_8_gram876_leftRows.map Grid.ofRows
private theorem box27686_8_gram876_left_eq : splitChild? row27686Orientation.signs box27686_8_gram875_left 0 0 1 7 (-76512878925349) false = box27686_8_gram876_left := by decide +kernel

private def box27686_8_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram875_left 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram876_right : Option (Grid 12) := box27686_8_gram876_rightRows.map Grid.ofRows
private theorem box27686_8_gram876_right_eq : splitChild? row27686Orientation.signs box27686_8_gram875_left 0 0 1 7 (-76512878925349) true = box27686_8_gram876_right := by decide +kernel

private def box27686_8_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram876_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_8_gram877_run0 : Option (Grid 12) := box27686_8_gram877_run0Rows.map Grid.ofRows
private theorem box27686_8_gram877_run0_eq : (box27686_8_gram876_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_8_gram877_run0 := by decide +kernel

private theorem box27686_8_gram877_run : box27686_8_gram876_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_8_gram877_run0 :=
  box27686_8_gram877_run0_eq

def box27686_8_gram877 : Tree 12 := .close 2 0xa7517531
private theorem box27686_8_gram877_checked : box27686_8_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram877_run (by decide +kernel)

private def box27686_8_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram876_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a0213043a732a787a3a983a273a0738073a451a351543140313270a940984084a7a37587a380a3849354715371705143a732a7a375a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram878_run0 : Option (Grid 12) := box27686_8_gram878_run0Rows.map Grid.ofRows
private theorem box27686_8_gram878_run0_eq : (box27686_8_gram876_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a0213043a732a787a3a983a273a0738073a451a351543140313270a940984084a7a37587a380a3849354715371705143a732a7a375a07375a1a471a371537143717031)) = box27686_8_gram878_run0 := by decide +kernel

private def box27686_8_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram878_run0.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a02130))).map Grid.toRows)
private def box27686_8_gram878_run32 : Option (Grid 12) := box27686_8_gram878_run32Rows.map Grid.ofRows
private theorem box27686_8_gram878_run32_eq : (box27686_8_gram878_run0.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a02130)) = box27686_8_gram878_run32 := by decide +kernel

private theorem box27686_8_gram878_run : box27686_8_gram876_right.bind (run row27686Orientation.signs 64 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a0213043a732a787a3a983a273a0738073a451a351543140313270a940984084a7a37587a380a3849354715371705143a732a7a375a07375a1a471a371537143717031) = box27686_8_gram878_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a0213043a732a787a3a983a273a0738073a451a351543140313270a940984084a7a37587a380a3849354715371705143a732a7a375a07375a1a471a371537143717031 box27686_8_gram878_run0_eq (box27686_8_gram878_run32_eq)

def box27686_8_gram878 : Tree 12 := .close 64 0x862186b996b882a796a561a581939543914395718741a621862184a082a09840974043a761a584938193a273807391439043a45154314031a62198a084a0213043a732a787a3a983a273a0738073a451a351543140313270a940984084a7a37587a380a3849354715371705143a732a7a375a07375a1a471a371537143717031
private theorem box27686_8_gram878_checked : box27686_8_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram876_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram878_run (by decide +kernel)

def box27686_8_gram876 : Tree 12 := .split 0 0x0 1 7 (-76512878925349) box27686_8_gram877 box27686_8_gram878
private theorem box27686_8_gram876_checked : box27686_8_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram875_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram876_run box27686_8_gram876_left_eq box27686_8_gram876_right_eq box27686_8_gram877_checked box27686_8_gram878_checked

private def box27686_8_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram875_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_8_gram879_run0 : Option (Grid 12) := box27686_8_gram879_run0Rows.map Grid.ofRows
private theorem box27686_8_gram879_run0_eq : (box27686_8_gram875_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_8_gram879_run0 := by decide +kernel

private theorem box27686_8_gram879_run : box27686_8_gram875_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_8_gram879_run0 :=
  box27686_8_gram879_run0_eq

def box27686_8_gram879 : Tree 12 := .close 2 0xa1757531
private theorem box27686_8_gram879_checked : box27686_8_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram875_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram879_run (by decide +kernel)

def box27686_8_gram875 : Tree 12 := .split 4 0xa05161a5507375a1 3 7 (97007395969161) box27686_8_gram876 box27686_8_gram879
private theorem box27686_8_gram875_checked : box27686_8_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram869_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram875_run box27686_8_gram875_left_eq box27686_8_gram875_right_eq box27686_8_gram876_checked box27686_8_gram879_checked

def box27686_8_gram869 : Tree 12 := .split 5 0x80734371973187317031 1 10 (135120817922785) box27686_8_gram870 box27686_8_gram875
private theorem box27686_8_gram869_checked : box27686_8_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram867_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram869_run box27686_8_gram869_left_eq box27686_8_gram869_right_eq box27686_8_gram870_checked box27686_8_gram875_checked

def box27686_8_gram867 : Tree 12 := .split 1 0x7531 1 7 (-88234466724836) box27686_8_gram868 box27686_8_gram869
theorem box27686_8_gram867_checked : box27686_8_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram837_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram867_run box27686_8_gram867_left_eq box27686_8_gram867_right_eq box27686_8_gram868_checked box27686_8_gram869_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
