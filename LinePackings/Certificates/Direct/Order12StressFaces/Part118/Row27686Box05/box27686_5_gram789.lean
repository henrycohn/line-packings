module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram759_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_5_gram789_run0 : Option (Grid 12) := box27686_5_gram789_run0Rows.map Grid.ofRows
private theorem box27686_5_gram789_run0_eq : (box27686_5_gram759_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_5_gram789_run0 := by decide +kernel

private theorem box27686_5_gram789_run : box27686_5_gram759_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_5_gram789_run0 :=
  box27686_5_gram789_run0_eq

private def box27686_5_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram789_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram789_left : Option (Grid 12) := box27686_5_gram789_leftRows.map Grid.ofRows
private theorem box27686_5_gram789_left_eq : splitChild? row27686Orientation.signs box27686_5_gram789_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram789_left := by decide +kernel

private def box27686_5_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram789_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram789_right : Option (Grid 12) := box27686_5_gram789_rightRows.map Grid.ofRows
private theorem box27686_5_gram789_right_eq : splitChild? row27686Orientation.signs box27686_5_gram789_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram789_right := by decide +kernel

private def box27686_5_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram789_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_5_gram790_run0 : Option (Grid 12) := box27686_5_gram790_run0Rows.map Grid.ofRows
private theorem box27686_5_gram790_run0_eq : (box27686_5_gram789_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_5_gram790_run0 := by decide +kernel

private theorem box27686_5_gram790_run : box27686_5_gram789_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_5_gram790_run0 :=
  box27686_5_gram790_run0_eq

def box27686_5_gram790 : Tree 12 := .close 2 0x71a57531
private theorem box27686_5_gram790_checked : box27686_5_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram790_run (by decide +kernel)

private def box27686_5_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram789_right.bind (run row27686Orientation.signs 5 0x80734371973187317031))).map Grid.toRows)
private def box27686_5_gram791_run0 : Option (Grid 12) := box27686_5_gram791_run0Rows.map Grid.ofRows
private theorem box27686_5_gram791_run0_eq : (box27686_5_gram789_right.bind (run row27686Orientation.signs 5 0x80734371973187317031)) = box27686_5_gram791_run0 := by decide +kernel

private theorem box27686_5_gram791_run : box27686_5_gram789_right.bind (run row27686Orientation.signs 5 0x80734371973187317031) = box27686_5_gram791_run0 :=
  box27686_5_gram791_run0_eq

private def box27686_5_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram791_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram791_left : Option (Grid 12) := box27686_5_gram791_leftRows.map Grid.ofRows
private theorem box27686_5_gram791_left_eq : splitChild? row27686Orientation.signs box27686_5_gram791_run0 0 0 1 10 (134169114948800) false = box27686_5_gram791_left := by decide +kernel

private def box27686_5_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram791_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram791_right : Option (Grid 12) := box27686_5_gram791_rightRows.map Grid.ofRows
private theorem box27686_5_gram791_right_eq : splitChild? row27686Orientation.signs box27686_5_gram791_run0 0 0 1 10 (134169114948800) true = box27686_5_gram791_right := by decide +kernel

private def box27686_5_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram791_left.bind (run row27686Orientation.signs 12 0x4351a05140319840849350735471435184a775a154a1a471))).map Grid.toRows)
private def box27686_5_gram792_run0 : Option (Grid 12) := box27686_5_gram792_run0Rows.map Grid.ofRows
private theorem box27686_5_gram792_run0_eq : (box27686_5_gram791_left.bind (run row27686Orientation.signs 12 0x4351a05140319840849350735471435184a775a154a1a471)) = box27686_5_gram792_run0 := by decide +kernel

private theorem box27686_5_gram792_run : box27686_5_gram791_left.bind (run row27686Orientation.signs 12 0x4351a05140319840849350735471435184a775a154a1a471) = box27686_5_gram792_run0 :=
  box27686_5_gram792_run0_eq

private def box27686_5_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram792_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram792_left : Option (Grid 12) := box27686_5_gram792_leftRows.map Grid.ofRows
private theorem box27686_5_gram792_left_eq : splitChild? row27686Orientation.signs box27686_5_gram792_run0 0 0 3 7 (96085928685271) false = box27686_5_gram792_left := by decide +kernel

private def box27686_5_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram792_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram792_right : Option (Grid 12) := box27686_5_gram792_rightRows.map Grid.ofRows
private theorem box27686_5_gram792_right_eq : splitChild? row27686Orientation.signs box27686_5_gram792_run0 0 0 3 7 (96085928685271) true = box27686_5_gram792_right := by decide +kernel

private def box27686_5_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram792_left.bind (run row27686Orientation.signs 9 0x9840403184a08493a0738073a37143717031))).map Grid.toRows)
private def box27686_5_gram793_run0 : Option (Grid 12) := box27686_5_gram793_run0Rows.map Grid.ofRows
private theorem box27686_5_gram793_run0_eq : (box27686_5_gram792_left.bind (run row27686Orientation.signs 9 0x9840403184a08493a0738073a37143717031)) = box27686_5_gram793_run0 := by decide +kernel

private theorem box27686_5_gram793_run : box27686_5_gram792_left.bind (run row27686Orientation.signs 9 0x9840403184a08493a0738073a37143717031) = box27686_5_gram793_run0 :=
  box27686_5_gram793_run0_eq

private def box27686_5_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram793_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram793_left : Option (Grid 12) := box27686_5_gram793_leftRows.map Grid.ofRows
private theorem box27686_5_gram793_left_eq : splitChild? row27686Orientation.signs box27686_5_gram793_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram793_left := by decide +kernel

private def box27686_5_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram793_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram793_right : Option (Grid 12) := box27686_5_gram793_rightRows.map Grid.ofRows
private theorem box27686_5_gram793_right_eq : splitChild? row27686Orientation.signs box27686_5_gram793_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram793_right := by decide +kernel

private def box27686_5_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram793_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031))).map Grid.toRows)
private def box27686_5_gram794_run0 : Option (Grid 12) := box27686_5_gram794_run0Rows.map Grid.ofRows
private theorem box27686_5_gram794_run0_eq : (box27686_5_gram793_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031)) = box27686_5_gram794_run0 := by decide +kernel

private theorem box27686_5_gram794_run : box27686_5_gram793_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031) = box27686_5_gram794_run0 :=
  box27686_5_gram794_run0_eq

def box27686_5_gram794 : Tree 12 := .close 13 0x87a187a08730a17580a4a084849381939143a471437175317031
private theorem box27686_5_gram794_checked : box27686_5_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram793_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram794_run (by decide +kernel)

private def box27686_5_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram793_right.bind (run row27686Orientation.signs 22 0xa980a91090a880a4a084917497838073984387a1403184a0a94087a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram795_run0 : Option (Grid 12) := box27686_5_gram795_run0Rows.map Grid.ofRows
private theorem box27686_5_gram795_run0_eq : (box27686_5_gram793_right.bind (run row27686Orientation.signs 22 0xa980a91090a880a4a084917497838073984387a1403184a0a94087a384938193a0739143a471a37143717031)) = box27686_5_gram795_run0 := by decide +kernel

private theorem box27686_5_gram795_run : box27686_5_gram793_right.bind (run row27686Orientation.signs 22 0xa980a91090a880a4a084917497838073984387a1403184a0a94087a384938193a0739143a471a37143717031) = box27686_5_gram795_run0 :=
  box27686_5_gram795_run0_eq

def box27686_5_gram795 : Tree 12 := .close 22 0xa980a91090a880a4a084917497838073984387a1403184a0a94087a384938193a0739143a471a37143717031
private theorem box27686_5_gram795_checked : box27686_5_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram793_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram795_run (by decide +kernel)

def box27686_5_gram793 : Tree 12 := .split 9 0x9840403184a08493a0738073a37143717031 1 7 (-75229885023375) box27686_5_gram794 box27686_5_gram795
private theorem box27686_5_gram793_checked : box27686_5_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram792_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram793_run box27686_5_gram793_left_eq box27686_5_gram793_right_eq box27686_5_gram794_checked box27686_5_gram795_checked

private def box27686_5_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram792_right.bind (run row27686Orientation.signs 32 0xa174a490a980984090a880a4a084807387a187a084a0a4908490a940a0988073403198a0a94087a3a983a0738073a3514351403187a09840a3758493a07380735471a3715371437175317031))).map Grid.toRows)
private def box27686_5_gram796_run0 : Option (Grid 12) := box27686_5_gram796_run0Rows.map Grid.ofRows
private theorem box27686_5_gram796_run0_eq : (box27686_5_gram792_right.bind (run row27686Orientation.signs 32 0xa174a490a980984090a880a4a084807387a187a084a0a4908490a940a0988073403198a0a94087a3a983a0738073a3514351403187a09840a3758493a07380735471a3715371437175317031)) = box27686_5_gram796_run0 := by decide +kernel

private def box27686_5_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram796_run0.bind (run row27686Orientation.signs 6 0xa174a490a980984090a880a4))).map Grid.toRows)
private def box27686_5_gram796_run32 : Option (Grid 12) := box27686_5_gram796_run32Rows.map Grid.ofRows
private theorem box27686_5_gram796_run32_eq : (box27686_5_gram796_run0.bind (run row27686Orientation.signs 6 0xa174a490a980984090a880a4)) = box27686_5_gram796_run32 := by decide +kernel

private theorem box27686_5_gram796_run : box27686_5_gram792_right.bind (run row27686Orientation.signs 38 0xa174a490a980984090a880a4a084807387a187a084a0a4908490a940a0988073403198a0a94087a3a983a0738073a3514351403187a09840a3758493a07380735471a3715371437175317031) = box27686_5_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa174a490a980984090a880a4a084807387a187a084a0a4908490a940a0988073403198a0a94087a3a983a0738073a3514351403187a09840a3758493a07380735471a3715371437175317031 box27686_5_gram796_run0_eq (box27686_5_gram796_run32_eq)

def box27686_5_gram796 : Tree 12 := .close 38 0xa174a490a980984090a880a4a084807387a187a084a0a4908490a940a0988073403198a0a94087a3a983a0738073a3514351403187a09840a3758493a07380735471a3715371437175317031
private theorem box27686_5_gram796_checked : box27686_5_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram796_run (by decide +kernel)

def box27686_5_gram792 : Tree 12 := .split 12 0x4351a05140319840849350735471435184a775a154a1a471 3 7 (96085928685271) box27686_5_gram793 box27686_5_gram796
private theorem box27686_5_gram792_checked : box27686_5_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram791_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram792_run box27686_5_gram792_left_eq box27686_5_gram792_right_eq box27686_5_gram793_checked box27686_5_gram796_checked

private def box27686_5_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram791_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471))).map Grid.toRows)
private def box27686_5_gram797_run0 : Option (Grid 12) := box27686_5_gram797_run0Rows.map Grid.ofRows
private theorem box27686_5_gram797_run0_eq : (box27686_5_gram791_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471)) = box27686_5_gram797_run0 := by decide +kernel

private theorem box27686_5_gram797_run : box27686_5_gram791_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471) = box27686_5_gram797_run0 :=
  box27686_5_gram797_run0_eq

private def box27686_5_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram797_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram797_left : Option (Grid 12) := box27686_5_gram797_leftRows.map Grid.ofRows
private theorem box27686_5_gram797_left_eq : splitChild? row27686Orientation.signs box27686_5_gram797_run0 0 0 3 7 (96085928685271) false = box27686_5_gram797_left := by decide +kernel

private def box27686_5_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram797_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram797_right : Option (Grid 12) := box27686_5_gram797_rightRows.map Grid.ofRows
private theorem box27686_5_gram797_right_eq : splitChild? row27686Orientation.signs box27686_5_gram797_run0 0 0 3 7 (96085928685271) true = box27686_5_gram797_right := by decide +kernel

private def box27686_5_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram797_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_5_gram798_run0 : Option (Grid 12) := box27686_5_gram798_run0Rows.map Grid.ofRows
private theorem box27686_5_gram798_run0_eq : (box27686_5_gram797_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_5_gram798_run0 := by decide +kernel

private theorem box27686_5_gram798_run : box27686_5_gram797_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_5_gram798_run0 :=
  box27686_5_gram798_run0_eq

private def box27686_5_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram798_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram798_left : Option (Grid 12) := box27686_5_gram798_leftRows.map Grid.ofRows
private theorem box27686_5_gram798_left_eq : splitChild? row27686Orientation.signs box27686_5_gram798_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram798_left := by decide +kernel

private def box27686_5_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram798_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram798_right : Option (Grid 12) := box27686_5_gram798_rightRows.map Grid.ofRows
private theorem box27686_5_gram798_right_eq : splitChild? row27686Orientation.signs box27686_5_gram798_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram798_right := by decide +kernel

private def box27686_5_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram798_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_5_gram799_run0 : Option (Grid 12) := box27686_5_gram799_run0Rows.map Grid.ofRows
private theorem box27686_5_gram799_run0_eq : (box27686_5_gram798_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_5_gram799_run0 := by decide +kernel

private theorem box27686_5_gram799_run : box27686_5_gram798_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_5_gram799_run0 :=
  box27686_5_gram799_run0_eq

def box27686_5_gram799 : Tree 12 := .close 2 0xa7517531
private theorem box27686_5_gram799_checked : box27686_5_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram798_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram799_run (by decide +kernel)

private def box27686_5_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram798_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a62184a082a098402130632043a732a7a273a451a351a0515431503184a032705471537170515031403143a732a7a375a0738073607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram800_run0 : Option (Grid 12) := box27686_5_gram800_run0Rows.map Grid.ofRows
private theorem box27686_5_gram800_run0_eq : (box27686_5_gram798_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a62184a082a098402130632043a732a7a273a451a351a0515431503184a032705471537170515031403143a732a7a375a0738073607275a1a471a371537143717031)) = box27686_5_gram800_run0 := by decide +kernel

private def box27686_5_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram800_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a621))).map Grid.toRows)
private def box27686_5_gram800_run32 : Option (Grid 12) := box27686_5_gram800_run32Rows.map Grid.ofRows
private theorem box27686_5_gram800_run32_eq : (box27686_5_gram800_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a621)) = box27686_5_gram800_run32 := by decide +kernel

private theorem box27686_5_gram800_run : box27686_5_gram798_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a62184a082a098402130632043a732a7a273a451a351a0515431503184a032705471537170515031403143a732a7a375a0738073607275a1a471a371537143717031) = box27686_5_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a62184a082a098402130632043a732a7a273a451a351a0515431503184a032705471537170515031403143a732a7a375a0738073607275a1a471a371537143717031 box27686_5_gram800_run0_eq (box27686_5_gram800_run32_eq)

def box27686_5_gram800 : Tree 12 := .close 56 0x63b996b8b39898b69675637595439571862176219840974082a761a5765387414031a62161a584938193a2739143a62184a082a098402130632043a732a7a273a451a351a0515431503184a032705471537170515031403143a732a7a375a0738073607275a1a471a371537143717031
private theorem box27686_5_gram800_checked : box27686_5_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram798_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram800_run (by decide +kernel)

def box27686_5_gram798 : Tree 12 := .split 1 0xa051 1 7 (-75229885023375) box27686_5_gram799 box27686_5_gram800
private theorem box27686_5_gram798_checked : box27686_5_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram797_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram798_run box27686_5_gram798_left_eq box27686_5_gram798_right_eq box27686_5_gram799_checked box27686_5_gram800_checked

private def box27686_5_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram797_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_5_gram801_run0 : Option (Grid 12) := box27686_5_gram801_run0Rows.map Grid.ofRows
private theorem box27686_5_gram801_run0_eq : (box27686_5_gram797_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_5_gram801_run0 := by decide +kernel

private theorem box27686_5_gram801_run : box27686_5_gram797_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_5_gram801_run0 :=
  box27686_5_gram801_run0_eq

def box27686_5_gram801 : Tree 12 := .close 2 0x71a57531
private theorem box27686_5_gram801_checked : box27686_5_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram801_run (by decide +kernel)

def box27686_5_gram797 : Tree 12 := .split 5 0x84a761a5507375a1a471 3 7 (96085928685271) box27686_5_gram798 box27686_5_gram801
private theorem box27686_5_gram797_checked : box27686_5_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram797_run box27686_5_gram797_left_eq box27686_5_gram797_right_eq box27686_5_gram798_checked box27686_5_gram801_checked

def box27686_5_gram791 : Tree 12 := .split 5 0x80734371973187317031 1 10 (134169114948800) box27686_5_gram792 box27686_5_gram797
private theorem box27686_5_gram791_checked : box27686_5_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram789_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram791_run box27686_5_gram791_left_eq box27686_5_gram791_right_eq box27686_5_gram792_checked box27686_5_gram797_checked

def box27686_5_gram789 : Tree 12 := .split 1 0x7531 1 7 (-87017731008460) box27686_5_gram790 box27686_5_gram791
theorem box27686_5_gram789_checked : box27686_5_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram789_run box27686_5_gram789_left_eq box27686_5_gram789_right_eq box27686_5_gram790_checked box27686_5_gram791_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
