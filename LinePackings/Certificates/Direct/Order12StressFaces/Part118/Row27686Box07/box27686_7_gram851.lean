module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram821_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_7_gram851_run0 : Option (Grid 12) := box27686_7_gram851_run0Rows.map Grid.ofRows
private theorem box27686_7_gram851_run0_eq : (box27686_7_gram821_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_7_gram851_run0 := by decide +kernel

private theorem box27686_7_gram851_run : box27686_7_gram821_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_7_gram851_run0 :=
  box27686_7_gram851_run0_eq

private def box27686_7_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram851_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram851_left : Option (Grid 12) := box27686_7_gram851_leftRows.map Grid.ofRows
private theorem box27686_7_gram851_left_eq : splitChild? row27686Orientation.signs box27686_7_gram851_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram851_left := by decide +kernel

private def box27686_7_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram851_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram851_right : Option (Grid 12) := box27686_7_gram851_rightRows.map Grid.ofRows
private theorem box27686_7_gram851_right_eq : splitChild? row27686Orientation.signs box27686_7_gram851_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram851_right := by decide +kernel

private def box27686_7_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram851_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_7_gram852_run0 : Option (Grid 12) := box27686_7_gram852_run0Rows.map Grid.ofRows
private theorem box27686_7_gram852_run0_eq : (box27686_7_gram851_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_7_gram852_run0 := by decide +kernel

private theorem box27686_7_gram852_run : box27686_7_gram851_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_7_gram852_run0 :=
  box27686_7_gram852_run0_eq

def box27686_7_gram852 : Tree 12 := .close 2 0x71a57531
private theorem box27686_7_gram852_checked : box27686_7_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram852_run (by decide +kernel)

private def box27686_7_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram851_right.bind (run row27686Orientation.signs 5 0x80734371973187317031))).map Grid.toRows)
private def box27686_7_gram853_run0 : Option (Grid 12) := box27686_7_gram853_run0Rows.map Grid.ofRows
private theorem box27686_7_gram853_run0_eq : (box27686_7_gram851_right.bind (run row27686Orientation.signs 5 0x80734371973187317031)) = box27686_7_gram853_run0 := by decide +kernel

private theorem box27686_7_gram853_run : box27686_7_gram851_right.bind (run row27686Orientation.signs 5 0x80734371973187317031) = box27686_7_gram853_run0 :=
  box27686_7_gram853_run0_eq

private def box27686_7_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram853_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram853_left : Option (Grid 12) := box27686_7_gram853_leftRows.map Grid.ofRows
private theorem box27686_7_gram853_left_eq : splitChild? row27686Orientation.signs box27686_7_gram853_run0 0 0 1 10 (134803401766387) false = box27686_7_gram853_left := by decide +kernel

private def box27686_7_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram853_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram853_right : Option (Grid 12) := box27686_7_gram853_rightRows.map Grid.ofRows
private theorem box27686_7_gram853_right_eq : splitChild? row27686Orientation.signs box27686_7_gram853_run0 0 0 1 10 (134803401766387) true = box27686_7_gram853_right := by decide +kernel

private def box27686_7_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram853_left.bind (run row27686Orientation.signs 9 0xa051984084935073435184a775a154a1a471))).map Grid.toRows)
private def box27686_7_gram854_run0 : Option (Grid 12) := box27686_7_gram854_run0Rows.map Grid.ofRows
private theorem box27686_7_gram854_run0_eq : (box27686_7_gram853_left.bind (run row27686Orientation.signs 9 0xa051984084935073435184a775a154a1a471)) = box27686_7_gram854_run0 := by decide +kernel

private theorem box27686_7_gram854_run : box27686_7_gram853_left.bind (run row27686Orientation.signs 9 0xa051984084935073435184a775a154a1a471) = box27686_7_gram854_run0 :=
  box27686_7_gram854_run0_eq

private def box27686_7_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram854_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram854_left : Option (Grid 12) := box27686_7_gram854_leftRows.map Grid.ofRows
private theorem box27686_7_gram854_left_eq : splitChild? row27686Orientation.signs box27686_7_gram854_run0 0 0 3 7 (96699644592924) false = box27686_7_gram854_left := by decide +kernel

private def box27686_7_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram854_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram854_right : Option (Grid 12) := box27686_7_gram854_rightRows.map Grid.ofRows
private theorem box27686_7_gram854_right_eq : splitChild? row27686Orientation.signs box27686_7_gram854_run0 0 0 3 7 (96699644592924) true = box27686_7_gram854_right := by decide +kernel

private def box27686_7_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram854_left.bind (run row27686Orientation.signs 9 0x984084a040318493a0738073a37143717031))).map Grid.toRows)
private def box27686_7_gram855_run0 : Option (Grid 12) := box27686_7_gram855_run0Rows.map Grid.ofRows
private theorem box27686_7_gram855_run0_eq : (box27686_7_gram854_left.bind (run row27686Orientation.signs 9 0x984084a040318493a0738073a37143717031)) = box27686_7_gram855_run0 := by decide +kernel

private theorem box27686_7_gram855_run : box27686_7_gram854_left.bind (run row27686Orientation.signs 9 0x984084a040318493a0738073a37143717031) = box27686_7_gram855_run0 :=
  box27686_7_gram855_run0_eq

private def box27686_7_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram855_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram855_left : Option (Grid 12) := box27686_7_gram855_leftRows.map Grid.ofRows
private theorem box27686_7_gram855_left_eq : splitChild? row27686Orientation.signs box27686_7_gram855_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram855_left := by decide +kernel

private def box27686_7_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram855_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram855_right : Option (Grid 12) := box27686_7_gram855_rightRows.map Grid.ofRows
private theorem box27686_7_gram855_right_eq : splitChild? row27686Orientation.signs box27686_7_gram855_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram855_right := by decide +kernel

private def box27686_7_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram855_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031))).map Grid.toRows)
private def box27686_7_gram856_run0 : Option (Grid 12) := box27686_7_gram856_run0Rows.map Grid.ofRows
private theorem box27686_7_gram856_run0_eq : (box27686_7_gram855_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031)) = box27686_7_gram856_run0 := by decide +kernel

private theorem box27686_7_gram856_run : box27686_7_gram855_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031) = box27686_7_gram856_run0 :=
  box27686_7_gram856_run0_eq

def box27686_7_gram856 : Tree 12 := .close 13 0x87a187a08730a17580a4a084849381939143a471437175317031
private theorem box27686_7_gram856_checked : box27686_7_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram855_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram856_run (by decide +kernel)

private def box27686_7_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram855_right.bind (run row27686Orientation.signs 22 0xa980a940984090a880a4a0848073984387a1403184a0a94087a384938193a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_7_gram857_run0 : Option (Grid 12) := box27686_7_gram857_run0Rows.map Grid.ofRows
private theorem box27686_7_gram857_run0_eq : (box27686_7_gram855_right.bind (run row27686Orientation.signs 22 0xa980a940984090a880a4a0848073984387a1403184a0a94087a384938193a07380739143a471a37143717031)) = box27686_7_gram857_run0 := by decide +kernel

private theorem box27686_7_gram857_run : box27686_7_gram855_right.bind (run row27686Orientation.signs 22 0xa980a940984090a880a4a0848073984387a1403184a0a94087a384938193a07380739143a471a37143717031) = box27686_7_gram857_run0 :=
  box27686_7_gram857_run0_eq

def box27686_7_gram857 : Tree 12 := .close 22 0xa980a940984090a880a4a0848073984387a1403184a0a94087a384938193a07380739143a471a37143717031
private theorem box27686_7_gram857_checked : box27686_7_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram855_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram857_run (by decide +kernel)

def box27686_7_gram855 : Tree 12 := .split 9 0x984084a040318493a0738073a37143717031 1 7 (-76084880933175) box27686_7_gram856 box27686_7_gram857
private theorem box27686_7_gram855_checked : box27686_7_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram855_run box27686_7_gram855_left_eq box27686_7_gram855_right_eq box27686_7_gram856_checked box27686_7_gram857_checked

private def box27686_7_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram854_right.bind (run row27686Orientation.signs 32 0xa17575a471a4a174a490a980984090a854a780a4a0848073408187a084a0a4908490a980a94098408073403184a087a38493a983a0738073a451a3514351543187a09840a3758493a07380735471a3715371437175317031))).map Grid.toRows)
private def box27686_7_gram858_run0 : Option (Grid 12) := box27686_7_gram858_run0Rows.map Grid.ofRows
private theorem box27686_7_gram858_run0_eq : (box27686_7_gram854_right.bind (run row27686Orientation.signs 32 0xa17575a471a4a174a490a980984090a854a780a4a0848073408187a084a0a4908490a980a94098408073403184a087a38493a983a0738073a451a3514351543187a09840a3758493a07380735471a3715371437175317031)) = box27686_7_gram858_run0 := by decide +kernel

private def box27686_7_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram858_run0.bind (run row27686Orientation.signs 12 0xa17575a471a4a174a490a980984090a854a780a4a0848073))).map Grid.toRows)
private def box27686_7_gram858_run32 : Option (Grid 12) := box27686_7_gram858_run32Rows.map Grid.ofRows
private theorem box27686_7_gram858_run32_eq : (box27686_7_gram858_run0.bind (run row27686Orientation.signs 12 0xa17575a471a4a174a490a980984090a854a780a4a0848073)) = box27686_7_gram858_run32 := by decide +kernel

private theorem box27686_7_gram858_run : box27686_7_gram854_right.bind (run row27686Orientation.signs 44 0xa17575a471a4a174a490a980984090a854a780a4a0848073408187a084a0a4908490a980a94098408073403184a087a38493a983a0738073a451a3514351543187a09840a3758493a07380735471a3715371437175317031) = box27686_7_gram858_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa17575a471a4a174a490a980984090a854a780a4a0848073408187a084a0a4908490a980a94098408073403184a087a38493a983a0738073a451a3514351543187a09840a3758493a07380735471a3715371437175317031 box27686_7_gram858_run0_eq (box27686_7_gram858_run32_eq)

def box27686_7_gram858 : Tree 12 := .close 44 0xa17575a471a4a174a490a980984090a854a780a4a0848073408187a084a0a4908490a980a94098408073403184a087a38493a983a0738073a451a3514351543187a09840a3758493a07380735471a3715371437175317031
private theorem box27686_7_gram858_checked : box27686_7_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram854_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram858_run (by decide +kernel)

def box27686_7_gram854 : Tree 12 := .split 9 0xa051984084935073435184a775a154a1a471 3 7 (96699644592924) box27686_7_gram855 box27686_7_gram858
private theorem box27686_7_gram854_checked : box27686_7_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram854_run box27686_7_gram854_left_eq box27686_7_gram854_right_eq box27686_7_gram855_checked box27686_7_gram858_checked

private def box27686_7_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram853_right.bind (run row27686Orientation.signs 14 0xa451a351543143a75371a451a3515341543161a5507375a154a1a471))).map Grid.toRows)
private def box27686_7_gram859_run0 : Option (Grid 12) := box27686_7_gram859_run0Rows.map Grid.ofRows
private theorem box27686_7_gram859_run0_eq : (box27686_7_gram853_right.bind (run row27686Orientation.signs 14 0xa451a351543143a75371a451a3515341543161a5507375a154a1a471)) = box27686_7_gram859_run0 := by decide +kernel

private theorem box27686_7_gram859_run : box27686_7_gram853_right.bind (run row27686Orientation.signs 14 0xa451a351543143a75371a451a3515341543161a5507375a154a1a471) = box27686_7_gram859_run0 :=
  box27686_7_gram859_run0_eq

private def box27686_7_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram859_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram859_left : Option (Grid 12) := box27686_7_gram859_leftRows.map Grid.ofRows
private theorem box27686_7_gram859_left_eq : splitChild? row27686Orientation.signs box27686_7_gram859_run0 0 0 3 7 (96699644592924) false = box27686_7_gram859_left := by decide +kernel

private def box27686_7_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram859_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram859_right : Option (Grid 12) := box27686_7_gram859_rightRows.map Grid.ofRows
private theorem box27686_7_gram859_right_eq : splitChild? row27686Orientation.signs box27686_7_gram859_run0 0 0 3 7 (96699644592924) true = box27686_7_gram859_right := by decide +kernel

private def box27686_7_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram859_left.bind (run row27686Orientation.signs 5 0xa451a0515431403143a7))).map Grid.toRows)
private def box27686_7_gram860_run0 : Option (Grid 12) := box27686_7_gram860_run0Rows.map Grid.ofRows
private theorem box27686_7_gram860_run0_eq : (box27686_7_gram859_left.bind (run row27686Orientation.signs 5 0xa451a0515431403143a7)) = box27686_7_gram860_run0 := by decide +kernel

private theorem box27686_7_gram860_run : box27686_7_gram859_left.bind (run row27686Orientation.signs 5 0xa451a0515431403143a7) = box27686_7_gram860_run0 :=
  box27686_7_gram860_run0_eq

private def box27686_7_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram860_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram860_left : Option (Grid 12) := box27686_7_gram860_leftRows.map Grid.ofRows
private theorem box27686_7_gram860_left_eq : splitChild? row27686Orientation.signs box27686_7_gram860_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram860_left := by decide +kernel

private def box27686_7_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram860_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram860_right : Option (Grid 12) := box27686_7_gram860_rightRows.map Grid.ofRows
private theorem box27686_7_gram860_right_eq : splitChild? row27686Orientation.signs box27686_7_gram860_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram860_right := by decide +kernel

private def box27686_7_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram860_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_7_gram861_run0 : Option (Grid 12) := box27686_7_gram861_run0Rows.map Grid.ofRows
private theorem box27686_7_gram861_run0_eq : (box27686_7_gram860_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_7_gram861_run0 := by decide +kernel

private theorem box27686_7_gram861_run : box27686_7_gram860_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_7_gram861_run0 :=
  box27686_7_gram861_run0_eq

def box27686_7_gram861 : Tree 12 := .close 2 0xa7517531
private theorem box27686_7_gram861_checked : box27686_7_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram860_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram861_run (by decide +kernel)

private def box27686_7_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram860_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a384938193a983a273a07380739143a451a35154314031327043a7a37587a354715371a4517051543198a0a94043a732a7a375a073807375a1a471a37153717031))).map Grid.toRows)
private def box27686_7_gram862_run0 : Option (Grid 12) := box27686_7_gram862_run0Rows.map Grid.ofRows
private theorem box27686_7_gram862_run0_eq : (box27686_7_gram860_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a384938193a983a273a07380739143a451a35154314031327043a7a37587a354715371a4517051543198a0a94043a732a7a375a073807375a1a471a37153717031)) = box27686_7_gram862_run0 := by decide +kernel

private def box27686_7_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram862_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a3))).map Grid.toRows)
private def box27686_7_gram862_run32 : Option (Grid 12) := box27686_7_gram862_run32Rows.map Grid.ofRows
private theorem box27686_7_gram862_run32_eq : (box27686_7_gram862_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a3)) = box27686_7_gram862_run32 := by decide +kernel

private def box27686_7_gram862_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram862_run32.bind (run row27686Orientation.signs 6 0x608280726072768160818261))).map Grid.toRows)
private def box27686_7_gram862_run64 : Option (Grid 12) := box27686_7_gram862_run64Rows.map Grid.ofRows
private theorem box27686_7_gram862_run64_eq : (box27686_7_gram862_run32.bind (run row27686Orientation.signs 6 0x608280726072768160818261)) = box27686_7_gram862_run64 := by decide +kernel

private theorem box27686_7_gram862_run : box27686_7_gram860_right.bind (run row27686Orientation.signs 70 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a384938193a983a273a07380739143a451a35154314031327043a7a37587a354715371a4517051543198a0a94043a732a7a375a073807375a1a471a37153717031) = box27686_7_gram862_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a384938193a983a273a07380739143a451a35154314031327043a7a37587a354715371a4517051543198a0a94043a732a7a375a073807375a1a471a37153717031 box27686_7_gram862_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a3 box27686_7_gram862_run32_eq (box27686_7_gram862_run64_eq))

def box27686_7_gram862 : Tree 12 := .close 70 0x60828072607276816081826186b996b896a561a58193954391439571a621862182a09840974043a782a761a584938193a273807391439043a451874154314031a62184a0213043a732a787a384938193a983a273a07380739143a451a35154314031327043a7a37587a354715371a4517051543198a0a94043a732a7a375a073807375a1a471a37153717031
private theorem box27686_7_gram862_checked : box27686_7_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram860_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram862_run (by decide +kernel)

def box27686_7_gram860 : Tree 12 := .split 5 0xa451a0515431403143a7 1 7 (-76084880933175) box27686_7_gram861 box27686_7_gram862
private theorem box27686_7_gram860_checked : box27686_7_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram859_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram860_run box27686_7_gram860_left_eq box27686_7_gram860_right_eq box27686_7_gram861_checked box27686_7_gram862_checked

private def box27686_7_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram859_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_7_gram863_run0 : Option (Grid 12) := box27686_7_gram863_run0Rows.map Grid.ofRows
private theorem box27686_7_gram863_run0_eq : (box27686_7_gram859_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_7_gram863_run0 := by decide +kernel

private theorem box27686_7_gram863_run : box27686_7_gram859_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_7_gram863_run0 :=
  box27686_7_gram863_run0_eq

def box27686_7_gram863 : Tree 12 := .close 2 0x71a57531
private theorem box27686_7_gram863_checked : box27686_7_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram859_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram863_run (by decide +kernel)

def box27686_7_gram859 : Tree 12 := .split 14 0xa451a351543143a75371a451a3515341543161a5507375a154a1a471 3 7 (96699644592924) box27686_7_gram860 box27686_7_gram863
private theorem box27686_7_gram859_checked : box27686_7_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram853_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram859_run box27686_7_gram859_left_eq box27686_7_gram859_right_eq box27686_7_gram860_checked box27686_7_gram863_checked

def box27686_7_gram853 : Tree 12 := .split 5 0x80734371973187317031 1 10 (134803401766387) box27686_7_gram854 box27686_7_gram859
private theorem box27686_7_gram853_checked : box27686_7_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram853_run box27686_7_gram853_left_eq box27686_7_gram853_right_eq box27686_7_gram854_checked box27686_7_gram859_checked

def box27686_7_gram851 : Tree 12 := .split 1 0x7531 1 7 (-87828585099818) box27686_7_gram852 box27686_7_gram853
theorem box27686_7_gram851_checked : box27686_7_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram821_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram851_run box27686_7_gram851_left_eq box27686_7_gram851_right_eq box27686_7_gram852_checked box27686_7_gram853_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
