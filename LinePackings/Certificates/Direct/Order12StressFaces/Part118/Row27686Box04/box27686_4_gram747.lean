module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram717_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_4_gram747_run0 : Option (Grid 12) := box27686_4_gram747_run0Rows.map Grid.ofRows
private theorem box27686_4_gram747_run0_eq : (box27686_4_gram717_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_4_gram747_run0 := by decide +kernel

private theorem box27686_4_gram747_run : box27686_4_gram717_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_4_gram747_run0 :=
  box27686_4_gram747_run0_eq

private def box27686_4_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram747_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram747_left : Option (Grid 12) := box27686_4_gram747_leftRows.map Grid.ofRows
private theorem box27686_4_gram747_left_eq : splitChild? row27686Orientation.signs box27686_4_gram747_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram747_left := by decide +kernel

private def box27686_4_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram747_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram747_right : Option (Grid 12) := box27686_4_gram747_rightRows.map Grid.ofRows
private theorem box27686_4_gram747_right_eq : splitChild? row27686Orientation.signs box27686_4_gram747_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram747_right := by decide +kernel

private def box27686_4_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram747_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_4_gram748_run0 : Option (Grid 12) := box27686_4_gram748_run0Rows.map Grid.ofRows
private theorem box27686_4_gram748_run0_eq : (box27686_4_gram747_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_4_gram748_run0 := by decide +kernel

private theorem box27686_4_gram748_run : box27686_4_gram747_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_4_gram748_run0 :=
  box27686_4_gram748_run0_eq

def box27686_4_gram748 : Tree 12 := .close 2 0x71a57531
private theorem box27686_4_gram748_checked : box27686_4_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram748_run (by decide +kernel)

private def box27686_4_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram747_right.bind (run row27686Orientation.signs 3 0x437197318731))).map Grid.toRows)
private def box27686_4_gram749_run0 : Option (Grid 12) := box27686_4_gram749_run0Rows.map Grid.ofRows
private theorem box27686_4_gram749_run0_eq : (box27686_4_gram747_right.bind (run row27686Orientation.signs 3 0x437197318731)) = box27686_4_gram749_run0 := by decide +kernel

private theorem box27686_4_gram749_run : box27686_4_gram747_right.bind (run row27686Orientation.signs 3 0x437197318731) = box27686_4_gram749_run0 :=
  box27686_4_gram749_run0_eq

private def box27686_4_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram749_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram749_left : Option (Grid 12) := box27686_4_gram749_leftRows.map Grid.ofRows
private theorem box27686_4_gram749_left_eq : splitChild? row27686Orientation.signs box27686_4_gram749_run0 0 0 1 10 (133852244287610) false = box27686_4_gram749_left := by decide +kernel

private def box27686_4_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram749_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram749_right : Option (Grid 12) := box27686_4_gram749_rightRows.map Grid.ofRows
private theorem box27686_4_gram749_right_eq : splitChild? row27686Orientation.signs box27686_4_gram749_run0 0 0 1 10 (133852244287610) true = box27686_4_gram749_right := by decide +kernel

private def box27686_4_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram749_left.bind (run row27686Orientation.signs 10 0xa0514031849350734351705184a775a154a1a471))).map Grid.toRows)
private def box27686_4_gram750_run0 : Option (Grid 12) := box27686_4_gram750_run0Rows.map Grid.ofRows
private theorem box27686_4_gram750_run0_eq : (box27686_4_gram749_left.bind (run row27686Orientation.signs 10 0xa0514031849350734351705184a775a154a1a471)) = box27686_4_gram750_run0 := by decide +kernel

private theorem box27686_4_gram750_run : box27686_4_gram749_left.bind (run row27686Orientation.signs 10 0xa0514031849350734351705184a775a154a1a471) = box27686_4_gram750_run0 :=
  box27686_4_gram750_run0_eq

private def box27686_4_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram750_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram750_left : Option (Grid 12) := box27686_4_gram750_leftRows.map Grid.ofRows
private theorem box27686_4_gram750_left_eq : splitChild? row27686Orientation.signs box27686_4_gram750_run0 0 0 3 7 (95779963080124) false = box27686_4_gram750_left := by decide +kernel

private def box27686_4_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram750_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram750_right : Option (Grid 12) := box27686_4_gram750_rightRows.map Grid.ofRows
private theorem box27686_4_gram750_right_eq : splitChild? row27686Orientation.signs box27686_4_gram750_run0 0 0 3 7 (95779963080124) true = box27686_4_gram750_right := by decide +kernel

private def box27686_4_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram750_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031))).map Grid.toRows)
private def box27686_4_gram751_run0 : Option (Grid 12) := box27686_4_gram751_run0Rows.map Grid.ofRows
private theorem box27686_4_gram751_run0_eq : (box27686_4_gram750_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031)) = box27686_4_gram751_run0 := by decide +kernel

private theorem box27686_4_gram751_run : box27686_4_gram750_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031) = box27686_4_gram751_run0 :=
  box27686_4_gram751_run0_eq

private def box27686_4_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram751_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram751_left : Option (Grid 12) := box27686_4_gram751_leftRows.map Grid.ofRows
private theorem box27686_4_gram751_left_eq : splitChild? row27686Orientation.signs box27686_4_gram751_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram751_left := by decide +kernel

private def box27686_4_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram751_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram751_right : Option (Grid 12) := box27686_4_gram751_rightRows.map Grid.ofRows
private theorem box27686_4_gram751_right_eq : splitChild? row27686Orientation.signs box27686_4_gram751_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram751_right := by decide +kernel

private def box27686_4_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram751_left.bind (run row27686Orientation.signs 14 0x87a187a08730a17580a4a08484938193914375a1a471437175317031))).map Grid.toRows)
private def box27686_4_gram752_run0 : Option (Grid 12) := box27686_4_gram752_run0Rows.map Grid.ofRows
private theorem box27686_4_gram752_run0_eq : (box27686_4_gram751_left.bind (run row27686Orientation.signs 14 0x87a187a08730a17580a4a08484938193914375a1a471437175317031)) = box27686_4_gram752_run0 := by decide +kernel

private theorem box27686_4_gram752_run : box27686_4_gram751_left.bind (run row27686Orientation.signs 14 0x87a187a08730a17580a4a08484938193914375a1a471437175317031) = box27686_4_gram752_run0 :=
  box27686_4_gram752_run0_eq

def box27686_4_gram752 : Tree 12 := .close 14 0x87a187a08730a17580a4a08484938193914375a1a471437175317031
private theorem box27686_4_gram752_checked : box27686_4_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram752_run (by decide +kernel)

private def box27686_4_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram751_right.bind (run row27686Orientation.signs 20 0x40a8409884a7a4878073984387a184a1874184a087a380a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_4_gram753_run0 : Option (Grid 12) := box27686_4_gram753_run0Rows.map Grid.ofRows
private theorem box27686_4_gram753_run0_eq : (box27686_4_gram751_right.bind (run row27686Orientation.signs 20 0x40a8409884a7a4878073984387a184a1874184a087a380a384938193a0739143a471a37143717031)) = box27686_4_gram753_run0 := by decide +kernel

private theorem box27686_4_gram753_run : box27686_4_gram751_right.bind (run row27686Orientation.signs 20 0x40a8409884a7a4878073984387a184a1874184a087a380a384938193a0739143a471a37143717031) = box27686_4_gram753_run0 :=
  box27686_4_gram753_run0_eq

def box27686_4_gram753 : Tree 12 := .close 20 0x40a8409884a7a4878073984387a184a1874184a087a380a384938193a0739143a471a37143717031
private theorem box27686_4_gram753_checked : box27686_4_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram753_run (by decide +kernel)

def box27686_4_gram751 : Tree 12 := .split 10 0x984084a0849340319840a0738073a37143717031 1 7 (-74802887105749) box27686_4_gram752 box27686_4_gram753
private theorem box27686_4_gram751_checked : box27686_4_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram750_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram751_run box27686_4_gram751_left_eq box27686_4_gram751_right_eq box27686_4_gram752_checked box27686_4_gram753_checked

private def box27686_4_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram750_right.bind (run row27686Orientation.signs 30 0xa174a490a980984090a8a084807387a187a084a0a4908490a9408073403198a0a94087a3a983a073a351984084a7a375807353714371873175317031))).map Grid.toRows)
private def box27686_4_gram754_run0 : Option (Grid 12) := box27686_4_gram754_run0Rows.map Grid.ofRows
private theorem box27686_4_gram754_run0_eq : (box27686_4_gram750_right.bind (run row27686Orientation.signs 30 0xa174a490a980984090a8a084807387a187a084a0a4908490a9408073403198a0a94087a3a983a073a351984084a7a375807353714371873175317031)) = box27686_4_gram754_run0 := by decide +kernel

private theorem box27686_4_gram754_run : box27686_4_gram750_right.bind (run row27686Orientation.signs 30 0xa174a490a980984090a8a084807387a187a084a0a4908490a9408073403198a0a94087a3a983a073a351984084a7a375807353714371873175317031) = box27686_4_gram754_run0 :=
  box27686_4_gram754_run0_eq

def box27686_4_gram754 : Tree 12 := .close 30 0xa174a490a980984090a8a084807387a187a084a0a4908490a9408073403198a0a94087a3a983a073a351984084a7a375807353714371873175317031
private theorem box27686_4_gram754_checked : box27686_4_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram750_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram754_run (by decide +kernel)

def box27686_4_gram750 : Tree 12 := .split 10 0xa0514031849350734351705184a775a154a1a471 3 7 (95779963080124) box27686_4_gram751 box27686_4_gram754
private theorem box27686_4_gram750_checked : box27686_4_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram749_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram750_run box27686_4_gram750_left_eq box27686_4_gram750_right_eq box27686_4_gram751_checked box27686_4_gram754_checked

private def box27686_4_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram749_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471))).map Grid.toRows)
private def box27686_4_gram755_run0 : Option (Grid 12) := box27686_4_gram755_run0Rows.map Grid.ofRows
private theorem box27686_4_gram755_run0_eq : (box27686_4_gram749_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471)) = box27686_4_gram755_run0 := by decide +kernel

private theorem box27686_4_gram755_run : box27686_4_gram749_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471) = box27686_4_gram755_run0 :=
  box27686_4_gram755_run0_eq

private def box27686_4_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram755_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram755_left : Option (Grid 12) := box27686_4_gram755_leftRows.map Grid.ofRows
private theorem box27686_4_gram755_left_eq : splitChild? row27686Orientation.signs box27686_4_gram755_run0 0 0 3 7 (95779963080124) false = box27686_4_gram755_left := by decide +kernel

private def box27686_4_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram755_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram755_right : Option (Grid 12) := box27686_4_gram755_rightRows.map Grid.ofRows
private theorem box27686_4_gram755_right_eq : splitChild? row27686Orientation.signs box27686_4_gram755_run0 0 0 3 7 (95779963080124) true = box27686_4_gram755_right := by decide +kernel

private def box27686_4_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram755_left.bind (run row27686Orientation.signs 9 0x403143a7a451543143a7a351a05150315371))).map Grid.toRows)
private def box27686_4_gram756_run0 : Option (Grid 12) := box27686_4_gram756_run0Rows.map Grid.ofRows
private theorem box27686_4_gram756_run0_eq : (box27686_4_gram755_left.bind (run row27686Orientation.signs 9 0x403143a7a451543143a7a351a05150315371)) = box27686_4_gram756_run0 := by decide +kernel

private theorem box27686_4_gram756_run : box27686_4_gram755_left.bind (run row27686Orientation.signs 9 0x403143a7a451543143a7a351a05150315371) = box27686_4_gram756_run0 :=
  box27686_4_gram756_run0_eq

private def box27686_4_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram756_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram756_left : Option (Grid 12) := box27686_4_gram756_leftRows.map Grid.ofRows
private theorem box27686_4_gram756_left_eq : splitChild? row27686Orientation.signs box27686_4_gram756_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram756_left := by decide +kernel

private def box27686_4_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram756_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram756_right : Option (Grid 12) := box27686_4_gram756_rightRows.map Grid.ofRows
private theorem box27686_4_gram756_right_eq : splitChild? row27686Orientation.signs box27686_4_gram756_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram756_right := by decide +kernel

private def box27686_4_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram756_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_4_gram757_run0 : Option (Grid 12) := box27686_4_gram757_run0Rows.map Grid.ofRows
private theorem box27686_4_gram757_run0_eq : (box27686_4_gram756_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_4_gram757_run0 := by decide +kernel

private theorem box27686_4_gram757_run : box27686_4_gram756_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_4_gram757_run0 :=
  box27686_4_gram757_run0_eq

def box27686_4_gram757 : Tree 12 := .close 2 0xa1757531
private theorem box27686_4_gram757_checked : box27686_4_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram756_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram757_run (by decide +kernel)

private def box27686_4_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram756_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372a45154314031a62184a0213043a732a78493a273a372a451a3513270a273547153717051543198a03270a94043a732a7a073807375a1a471a371437170517031))).map Grid.toRows)
private def box27686_4_gram758_run0 : Option (Grid 12) := box27686_4_gram758_run0Rows.map Grid.ofRows
private theorem box27686_4_gram758_run0_eq : (box27686_4_gram756_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372a45154314031a62184a0213043a732a78493a273a372a451a3513270a273547153717051543198a03270a94043a732a7a073807375a1a471a371437170517031)) = box27686_4_gram758_run0 := by decide +kernel

private def box27686_4_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram758_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372))).map Grid.toRows)
private def box27686_4_gram758_run32 : Option (Grid 12) := box27686_4_gram758_run32Rows.map Grid.ofRows
private theorem box27686_4_gram758_run32_eq : (box27686_4_gram758_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372)) = box27686_4_gram758_run32 := by decide +kernel

private def box27686_4_gram758_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram758_run32.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_4_gram758_run64 : Option (Grid 12) := box27686_4_gram758_run64Rows.map Grid.ofRows
private theorem box27686_4_gram758_run64_eq : (box27686_4_gram758_run32.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_4_gram758_run64 := by decide +kernel

private theorem box27686_4_gram758_run : box27686_4_gram756_right.bind (run row27686Orientation.signs 66 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372a45154314031a62184a0213043a732a78493a273a372a451a3513270a273547153717051543198a03270a94043a732a7a073807375a1a471a371437170517031) = box27686_4_gram758_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372a45154314031a62184a0213043a732a78493a273a372a451a3513270a273547153717051543198a03270a94043a732a7a073807375a1a471a371437170517031 box27686_4_gram758_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372 box27686_4_gram758_run32_eq (box27686_4_gram758_run64_eq))

def box27686_4_gram758 : Tree 12 := .close 66 0x63b996b8b39898b696756375954395718621762182a098409740632043a782a761a58193914376a2a451874154314031a62184a0984043a761a584938193a2739143a372a45154314031a62184a0213043a732a78493a273a372a451a3513270a273547153717051543198a03270a94043a732a7a073807375a1a471a371437170517031
private theorem box27686_4_gram758_checked : box27686_4_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram756_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram758_run (by decide +kernel)

def box27686_4_gram756 : Tree 12 := .split 9 0x403143a7a451543143a7a351a05150315371 1 7 (-74802887105749) box27686_4_gram757 box27686_4_gram758
private theorem box27686_4_gram756_checked : box27686_4_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram755_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram756_run box27686_4_gram756_left_eq box27686_4_gram756_right_eq box27686_4_gram757_checked box27686_4_gram758_checked

private def box27686_4_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram755_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_4_gram759_run0 : Option (Grid 12) := box27686_4_gram759_run0Rows.map Grid.ofRows
private theorem box27686_4_gram759_run0_eq : (box27686_4_gram755_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_4_gram759_run0 := by decide +kernel

private theorem box27686_4_gram759_run : box27686_4_gram755_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_4_gram759_run0 :=
  box27686_4_gram759_run0_eq

def box27686_4_gram759 : Tree 12 := .close 2 0x71a57531
private theorem box27686_4_gram759_checked : box27686_4_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram755_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram759_run (by decide +kernel)

def box27686_4_gram755 : Tree 12 := .split 4 0x61a5507375a1a471 3 7 (95779963080124) box27686_4_gram756 box27686_4_gram759
private theorem box27686_4_gram755_checked : box27686_4_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram749_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram755_run box27686_4_gram755_left_eq box27686_4_gram755_right_eq box27686_4_gram756_checked box27686_4_gram759_checked

def box27686_4_gram749 : Tree 12 := .split 3 0x437197318731 1 10 (133852244287610) box27686_4_gram750 box27686_4_gram755
private theorem box27686_4_gram749_checked : box27686_4_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram749_run box27686_4_gram749_left_eq box27686_4_gram749_right_eq box27686_4_gram750_checked box27686_4_gram755_checked

def box27686_4_gram747 : Tree 12 := .split 1 0x7531 1 7 (-86612758542121) box27686_4_gram748 box27686_4_gram749
theorem box27686_4_gram747_checked : box27686_4_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram747_run box27686_4_gram747_left_eq box27686_4_gram747_right_eq box27686_4_gram748_checked box27686_4_gram749_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
