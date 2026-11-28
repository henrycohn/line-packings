module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram773_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_6_gram803_run0 : Option (Grid 12) := box27686_6_gram803_run0Rows.map Grid.ofRows
private theorem box27686_6_gram803_run0_eq : (box27686_6_gram773_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_6_gram803_run0 := by decide +kernel

private theorem box27686_6_gram803_run : box27686_6_gram773_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_6_gram803_run0 :=
  box27686_6_gram803_run0_eq

private def box27686_6_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram803_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram803_left : Option (Grid 12) := box27686_6_gram803_leftRows.map Grid.ofRows
private theorem box27686_6_gram803_left_eq : splitChild? row27686Orientation.signs box27686_6_gram803_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram803_left := by decide +kernel

private def box27686_6_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram803_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram803_right : Option (Grid 12) := box27686_6_gram803_rightRows.map Grid.ofRows
private theorem box27686_6_gram803_right_eq : splitChild? row27686Orientation.signs box27686_6_gram803_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram803_right := by decide +kernel

private def box27686_6_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram803_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_6_gram804_run0 : Option (Grid 12) := box27686_6_gram804_run0Rows.map Grid.ofRows
private theorem box27686_6_gram804_run0_eq : (box27686_6_gram803_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_6_gram804_run0 := by decide +kernel

private theorem box27686_6_gram804_run : box27686_6_gram803_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_6_gram804_run0 :=
  box27686_6_gram804_run0_eq

def box27686_6_gram804 : Tree 12 := .close 2 0x71a57531
private theorem box27686_6_gram804_checked : box27686_6_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram804_run (by decide +kernel)

private def box27686_6_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram803_right.bind (run row27686Orientation.signs 3 0x437197318731))).map Grid.toRows)
private def box27686_6_gram805_run0 : Option (Grid 12) := box27686_6_gram805_run0Rows.map Grid.ofRows
private theorem box27686_6_gram805_run0_eq : (box27686_6_gram803_right.bind (run row27686Orientation.signs 3 0x437197318731)) = box27686_6_gram805_run0 := by decide +kernel

private theorem box27686_6_gram805_run : box27686_6_gram803_right.bind (run row27686Orientation.signs 3 0x437197318731) = box27686_6_gram805_run0 :=
  box27686_6_gram805_run0_eq

private def box27686_6_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram805_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram805_left : Option (Grid 12) := box27686_6_gram805_leftRows.map Grid.ofRows
private theorem box27686_6_gram805_left_eq : splitChild? row27686Orientation.signs box27686_6_gram805_run0 0 0 1 10 (134486167441727) false = box27686_6_gram805_left := by decide +kernel

private def box27686_6_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram805_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram805_right : Option (Grid 12) := box27686_6_gram805_rightRows.map Grid.ofRows
private theorem box27686_6_gram805_right_eq : splitChild? row27686Orientation.signs box27686_6_gram805_run0 0 0 1 10 (134486167441727) true = box27686_6_gram805_right := by decide +kernel

private def box27686_6_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram805_left.bind (run row27686Orientation.signs 12 0x4351a05140315073547153714351705184a775a154a1a471))).map Grid.toRows)
private def box27686_6_gram806_run0 : Option (Grid 12) := box27686_6_gram806_run0Rows.map Grid.ofRows
private theorem box27686_6_gram806_run0_eq : (box27686_6_gram805_left.bind (run row27686Orientation.signs 12 0x4351a05140315073547153714351705184a775a154a1a471)) = box27686_6_gram806_run0 := by decide +kernel

private theorem box27686_6_gram806_run : box27686_6_gram805_left.bind (run row27686Orientation.signs 12 0x4351a05140315073547153714351705184a775a154a1a471) = box27686_6_gram806_run0 :=
  box27686_6_gram806_run0_eq

private def box27686_6_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram806_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram806_left : Option (Grid 12) := box27686_6_gram806_leftRows.map Grid.ofRows
private theorem box27686_6_gram806_left_eq : splitChild? row27686Orientation.signs box27686_6_gram806_run0 0 0 3 7 (96392489010586) false = box27686_6_gram806_left := by decide +kernel

private def box27686_6_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram806_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram806_right : Option (Grid 12) := box27686_6_gram806_rightRows.map Grid.ofRows
private theorem box27686_6_gram806_right_eq : splitChild? row27686Orientation.signs box27686_6_gram806_run0 0 0 3 7 (96392489010586) true = box27686_6_gram806_right := by decide +kernel

private def box27686_6_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram806_left.bind (run row27686Orientation.signs 9 0x984084a040318493a0738073a37143717031))).map Grid.toRows)
private def box27686_6_gram807_run0 : Option (Grid 12) := box27686_6_gram807_run0Rows.map Grid.ofRows
private theorem box27686_6_gram807_run0_eq : (box27686_6_gram806_left.bind (run row27686Orientation.signs 9 0x984084a040318493a0738073a37143717031)) = box27686_6_gram807_run0 := by decide +kernel

private theorem box27686_6_gram807_run : box27686_6_gram806_left.bind (run row27686Orientation.signs 9 0x984084a040318493a0738073a37143717031) = box27686_6_gram807_run0 :=
  box27686_6_gram807_run0_eq

private def box27686_6_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram807_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram807_left : Option (Grid 12) := box27686_6_gram807_leftRows.map Grid.ofRows
private theorem box27686_6_gram807_left_eq : splitChild? row27686Orientation.signs box27686_6_gram807_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram807_left := by decide +kernel

private def box27686_6_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram807_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram807_right : Option (Grid 12) := box27686_6_gram807_rightRows.map Grid.ofRows
private theorem box27686_6_gram807_right_eq : splitChild? row27686Orientation.signs box27686_6_gram807_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram807_right := by decide +kernel

private def box27686_6_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram807_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031))).map Grid.toRows)
private def box27686_6_gram808_run0 : Option (Grid 12) := box27686_6_gram808_run0Rows.map Grid.ofRows
private theorem box27686_6_gram808_run0_eq : (box27686_6_gram807_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031)) = box27686_6_gram808_run0 := by decide +kernel

private theorem box27686_6_gram808_run : box27686_6_gram807_left.bind (run row27686Orientation.signs 13 0x87a187a08730a17580a4a084849381939143a471437175317031) = box27686_6_gram808_run0 :=
  box27686_6_gram808_run0_eq

def box27686_6_gram808 : Tree 12 := .close 13 0x87a187a08730a17580a4a084849381939143a471437175317031
private theorem box27686_6_gram808_checked : box27686_6_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram808_run (by decide +kernel)

private def box27686_6_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram807_right.bind (run row27686Orientation.signs 22 0xa980a940984090a884a780a4a084807387a187314031a94087a384938193a983a0739143a471a37143717031))).map Grid.toRows)
private def box27686_6_gram809_run0 : Option (Grid 12) := box27686_6_gram809_run0Rows.map Grid.ofRows
private theorem box27686_6_gram809_run0_eq : (box27686_6_gram807_right.bind (run row27686Orientation.signs 22 0xa980a940984090a884a780a4a084807387a187314031a94087a384938193a983a0739143a471a37143717031)) = box27686_6_gram809_run0 := by decide +kernel

private theorem box27686_6_gram809_run : box27686_6_gram807_right.bind (run row27686Orientation.signs 22 0xa980a940984090a884a780a4a084807387a187314031a94087a384938193a983a0739143a471a37143717031) = box27686_6_gram809_run0 :=
  box27686_6_gram809_run0_eq

def box27686_6_gram809 : Tree 12 := .close 22 0xa980a940984090a884a780a4a084807387a187314031a94087a384938193a983a0739143a471a37143717031
private theorem box27686_6_gram809_checked : box27686_6_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram809_run (by decide +kernel)

def box27686_6_gram807 : Tree 12 := .split 9 0x984084a040318493a0738073a37143717031 1 7 (-75657216299185) box27686_6_gram808 box27686_6_gram809
private theorem box27686_6_gram807_checked : box27686_6_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram807_run box27686_6_gram807_left_eq box27686_6_gram807_right_eq box27686_6_gram808_checked box27686_6_gram809_checked

private def box27686_6_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram806_right.bind (run row27686Orientation.signs 32 0xa09490848073408187a084a0a4908490a980984090a880a4a0848073408187a084a0a4908490a980a9409840a098807398a084a0a94087a38493a983a0738073a351403187a09840a3758493a0738073a3715371437175317031))).map Grid.toRows)
private def box27686_6_gram810_run0 : Option (Grid 12) := box27686_6_gram810_run0Rows.map Grid.ofRows
private theorem box27686_6_gram810_run0_eq : (box27686_6_gram806_right.bind (run row27686Orientation.signs 32 0xa09490848073408187a084a0a4908490a980984090a880a4a0848073408187a084a0a4908490a980a9409840a098807398a084a0a94087a38493a983a0738073a351403187a09840a3758493a0738073a3715371437175317031)) = box27686_6_gram810_run0 := by decide +kernel

private def box27686_6_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram810_run0.bind (run row27686Orientation.signs 13 0xa09490848073408187a084a0a4908490a980984090a880a4a084))).map Grid.toRows)
private def box27686_6_gram810_run32 : Option (Grid 12) := box27686_6_gram810_run32Rows.map Grid.ofRows
private theorem box27686_6_gram810_run32_eq : (box27686_6_gram810_run0.bind (run row27686Orientation.signs 13 0xa09490848073408187a084a0a4908490a980984090a880a4a084)) = box27686_6_gram810_run32 := by decide +kernel

private theorem box27686_6_gram810_run : box27686_6_gram806_right.bind (run row27686Orientation.signs 45 0xa09490848073408187a084a0a4908490a980984090a880a4a0848073408187a084a0a4908490a980a9409840a098807398a084a0a94087a38493a983a0738073a351403187a09840a3758493a0738073a3715371437175317031) = box27686_6_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa09490848073408187a084a0a4908490a980984090a880a4a0848073408187a084a0a4908490a980a9409840a098807398a084a0a94087a38493a983a0738073a351403187a09840a3758493a0738073a3715371437175317031 box27686_6_gram810_run0_eq (box27686_6_gram810_run32_eq)

def box27686_6_gram810 : Tree 12 := .close 45 0xa09490848073408187a084a0a4908490a980984090a880a4a0848073408187a084a0a4908490a980a9409840a098807398a084a0a94087a38493a983a0738073a351403187a09840a3758493a0738073a3715371437175317031
private theorem box27686_6_gram810_checked : box27686_6_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram806_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram810_run (by decide +kernel)

def box27686_6_gram806 : Tree 12 := .split 12 0x4351a05140315073547153714351705184a775a154a1a471 3 7 (96392489010586) box27686_6_gram807 box27686_6_gram810
private theorem box27686_6_gram806_checked : box27686_6_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram805_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram806_run box27686_6_gram806_left_eq box27686_6_gram806_right_eq box27686_6_gram807_checked box27686_6_gram810_checked

private def box27686_6_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram805_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471))).map Grid.toRows)
private def box27686_6_gram811_run0 : Option (Grid 12) := box27686_6_gram811_run0Rows.map Grid.ofRows
private theorem box27686_6_gram811_run0_eq : (box27686_6_gram805_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471)) = box27686_6_gram811_run0 := by decide +kernel

private theorem box27686_6_gram811_run : box27686_6_gram805_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471) = box27686_6_gram811_run0 :=
  box27686_6_gram811_run0_eq

private def box27686_6_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram811_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram811_left : Option (Grid 12) := box27686_6_gram811_leftRows.map Grid.ofRows
private theorem box27686_6_gram811_left_eq : splitChild? row27686Orientation.signs box27686_6_gram811_run0 0 0 3 7 (96392489010586) false = box27686_6_gram811_left := by decide +kernel

private def box27686_6_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram811_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram811_right : Option (Grid 12) := box27686_6_gram811_rightRows.map Grid.ofRows
private theorem box27686_6_gram811_right_eq : splitChild? row27686Orientation.signs box27686_6_gram811_run0 0 0 3 7 (96392489010586) true = box27686_6_gram811_right := by decide +kernel

private def box27686_6_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram811_left.bind (run row27686Orientation.signs 8 0x403143a7a451a351a051543150315371))).map Grid.toRows)
private def box27686_6_gram812_run0 : Option (Grid 12) := box27686_6_gram812_run0Rows.map Grid.ofRows
private theorem box27686_6_gram812_run0_eq : (box27686_6_gram811_left.bind (run row27686Orientation.signs 8 0x403143a7a451a351a051543150315371)) = box27686_6_gram812_run0 := by decide +kernel

private theorem box27686_6_gram812_run : box27686_6_gram811_left.bind (run row27686Orientation.signs 8 0x403143a7a451a351a051543150315371) = box27686_6_gram812_run0 :=
  box27686_6_gram812_run0_eq

private def box27686_6_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram812_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram812_left : Option (Grid 12) := box27686_6_gram812_leftRows.map Grid.ofRows
private theorem box27686_6_gram812_left_eq : splitChild? row27686Orientation.signs box27686_6_gram812_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram812_left := by decide +kernel

private def box27686_6_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram812_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram812_right : Option (Grid 12) := box27686_6_gram812_rightRows.map Grid.ofRows
private theorem box27686_6_gram812_right_eq : splitChild? row27686Orientation.signs box27686_6_gram812_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram812_right := by decide +kernel

private def box27686_6_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram812_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_6_gram813_run0 : Option (Grid 12) := box27686_6_gram813_run0Rows.map Grid.ofRows
private theorem box27686_6_gram813_run0_eq : (box27686_6_gram812_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_6_gram813_run0 := by decide +kernel

private theorem box27686_6_gram813_run : box27686_6_gram812_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_6_gram813_run0 :=
  box27686_6_gram813_run0_eq

def box27686_6_gram813 : Tree 12 := .close 2 0xa7517531
private theorem box27686_6_gram813_checked : box27686_6_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram812_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram813_run (by decide +kernel)

private def box27686_6_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram812_right.bind (run row27686Orientation.signs 32 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a62184a0213043a732a787a384938193a273a07380739143a351327043a7a37587a3547153717051403198a0a94032a7a375a073807375a1a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram814_run0 : Option (Grid 12) := box27686_6_gram814_run0Rows.map Grid.ofRows
private theorem box27686_6_gram814_run0_eq : (box27686_6_gram812_right.bind (run row27686Orientation.signs 32 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a62184a0213043a732a787a384938193a273a07380739143a351327043a7a37587a3547153717051403198a0a94032a7a375a073807375a1a471a371537143717031)) = box27686_6_gram814_run0 := by decide +kernel

private def box27686_6_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram814_run0.bind (run row27686Orientation.signs 28 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a621))).map Grid.toRows)
private def box27686_6_gram814_run32 : Option (Grid 12) := box27686_6_gram814_run32Rows.map Grid.ofRows
private theorem box27686_6_gram814_run32_eq : (box27686_6_gram814_run0.bind (run row27686Orientation.signs 28 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a621)) = box27686_6_gram814_run32 := by decide +kernel

private theorem box27686_6_gram814_run : box27686_6_gram812_right.bind (run row27686Orientation.signs 60 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a62184a0213043a732a787a384938193a273a07380739143a351327043a7a37587a3547153717051403198a0a94032a7a375a073807375a1a471a371537143717031) = box27686_6_gram814_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a62184a0213043a732a787a384938193a273a07380739143a351327043a7a37587a3547153717051403198a0a94032a7a375a073807375a1a471a371537143717031 box27686_6_gram814_run0_eq (box27686_6_gram814_run32_eq)

def box27686_6_gram814 : Tree 12 := .close 60 0x98b6967595439571862176219840974096b861a54031a621862184a082a0984043a782a761a58193a27380739143a451874154314031a62184a0213043a732a787a384938193a273a07380739143a351327043a7a37587a3547153717051403198a0a94032a7a375a073807375a1a471a371537143717031
private theorem box27686_6_gram814_checked : box27686_6_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram812_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram814_run (by decide +kernel)

def box27686_6_gram812 : Tree 12 := .split 8 0x403143a7a451a351a051543150315371 1 7 (-75657216299185) box27686_6_gram813 box27686_6_gram814
private theorem box27686_6_gram812_checked : box27686_6_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram811_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram812_run box27686_6_gram812_left_eq box27686_6_gram812_right_eq box27686_6_gram813_checked box27686_6_gram814_checked

private def box27686_6_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram811_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_6_gram815_run0 : Option (Grid 12) := box27686_6_gram815_run0Rows.map Grid.ofRows
private theorem box27686_6_gram815_run0_eq : (box27686_6_gram811_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_6_gram815_run0 := by decide +kernel

private theorem box27686_6_gram815_run : box27686_6_gram811_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_6_gram815_run0 :=
  box27686_6_gram815_run0_eq

def box27686_6_gram815 : Tree 12 := .close 2 0x71a57531
private theorem box27686_6_gram815_checked : box27686_6_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram815_run (by decide +kernel)

def box27686_6_gram811 : Tree 12 := .split 4 0x61a5507375a1a471 3 7 (96392489010586) box27686_6_gram812 box27686_6_gram815
private theorem box27686_6_gram811_checked : box27686_6_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram805_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram811_run box27686_6_gram811_left_eq box27686_6_gram811_right_eq box27686_6_gram812_checked box27686_6_gram815_checked

def box27686_6_gram805 : Tree 12 := .split 3 0x437197318731 1 10 (134486167441727) box27686_6_gram806 box27686_6_gram811
private theorem box27686_6_gram805_checked : box27686_6_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram803_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram805_run box27686_6_gram805_left_eq box27686_6_gram805_right_eq box27686_6_gram806_checked box27686_6_gram811_checked

def box27686_6_gram803 : Tree 12 := .split 1 0x7531 1 7 (-87423006527693) box27686_6_gram804 box27686_6_gram805
theorem box27686_6_gram803_checked : box27686_6_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram773_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram803_run box27686_6_gram803_left_eq box27686_6_gram803_right_eq box27686_6_gram804_checked box27686_6_gram805_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
