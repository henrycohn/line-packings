module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram795_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram801_run0 : Option (Grid 11) := box36647_12_gram801_run0Rows.map Grid.ofRows
private theorem box36647_12_gram801_run0_eq : (box36647_12_gram795_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram801_run0 := by decide +kernel

private theorem box36647_12_gram801_run : box36647_12_gram795_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram801_run0 :=
  box36647_12_gram801_run0_eq

private def box36647_12_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram801_run0 0 0 4 5 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram801_left : Option (Grid 11) := box36647_12_gram801_leftRows.map Grid.ofRows
private theorem box36647_12_gram801_left_eq : splitChild? row36647Orientation.signs box36647_12_gram801_run0 0 0 4 5 (174951694146125) false = box36647_12_gram801_left := by decide +kernel

private def box36647_12_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram801_run0 0 0 4 5 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram801_right : Option (Grid 11) := box36647_12_gram801_rightRows.map Grid.ofRows
private theorem box36647_12_gram801_right_eq : splitChild? row36647Orientation.signs box36647_12_gram801_run0 0 0 4 5 (174951694146125) true = box36647_12_gram801_right := by decide +kernel

private def box36647_12_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram801_left.bind (run row36647Orientation.signs 7 0x4051504191547154745140515041))).map Grid.toRows)
private def box36647_12_gram802_run0 : Option (Grid 11) := box36647_12_gram802_run0Rows.map Grid.ofRows
private theorem box36647_12_gram802_run0_eq : (box36647_12_gram801_left.bind (run row36647Orientation.signs 7 0x4051504191547154745140515041)) = box36647_12_gram802_run0 := by decide +kernel

private theorem box36647_12_gram802_run : box36647_12_gram801_left.bind (run row36647Orientation.signs 7 0x4051504191547154745140515041) = box36647_12_gram802_run0 :=
  box36647_12_gram802_run0_eq

private def box36647_12_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram802_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram802_left : Option (Grid 11) := box36647_12_gram802_leftRows.map Grid.ofRows
private theorem box36647_12_gram802_left_eq : splitChild? row36647Orientation.signs box36647_12_gram802_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram802_left := by decide +kernel

private def box36647_12_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram802_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram802_right : Option (Grid 11) := box36647_12_gram802_rightRows.map Grid.ofRows
private theorem box36647_12_gram802_right_eq : splitChild? row36647Orientation.signs box36647_12_gram802_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram802_right := by decide +kernel

private def box36647_12_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram802_left.bind (run row36647Orientation.signs 8 0x715474517496769171547451749676917154749676917154745174967691615221a6618481a991a4a964a496769498648654))).map Grid.toRows)
private def box36647_12_gram803_run0 : Option (Grid 11) := box36647_12_gram803_run0Rows.map Grid.ofRows
private theorem box36647_12_gram803_run0_eq : (box36647_12_gram802_left.bind (run row36647Orientation.signs 8 0x715474517496769171547451749676917154749676917154745174967691615221a6618481a991a4a964a496769498648654)) = box36647_12_gram803_run0 := by decide +kernel

private def box36647_12_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram803_run0.bind (run row36647Orientation.signs 8 0x715474517496769171547451749676917154749676917154745174967691615221a6))).map Grid.toRows)
private def box36647_12_gram803_run8 : Option (Grid 11) := box36647_12_gram803_run8Rows.map Grid.ofRows
private theorem box36647_12_gram803_run8_eq : (box36647_12_gram803_run0.bind (run row36647Orientation.signs 8 0x715474517496769171547451749676917154749676917154745174967691615221a6)) = box36647_12_gram803_run8 := by decide +kernel

private def box36647_12_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram803_run8.bind (run row36647Orientation.signs 8 0x715474517496769171547451749676917154))).map Grid.toRows)
private def box36647_12_gram803_run16 : Option (Grid 11) := box36647_12_gram803_run16Rows.map Grid.ofRows
private theorem box36647_12_gram803_run16_eq : (box36647_12_gram803_run8.bind (run row36647Orientation.signs 8 0x715474517496769171547451749676917154)) = box36647_12_gram803_run16 := by decide +kernel

private def box36647_12_gram803_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram803_run16.bind (run row36647Orientation.signs 1 0x7154))).map Grid.toRows)
private def box36647_12_gram803_run24 : Option (Grid 11) := box36647_12_gram803_run24Rows.map Grid.ofRows
private theorem box36647_12_gram803_run24_eq : (box36647_12_gram803_run16.bind (run row36647Orientation.signs 1 0x7154)) = box36647_12_gram803_run24 := by decide +kernel

private theorem box36647_12_gram803_run : box36647_12_gram802_left.bind (run row36647Orientation.signs 25 0x715474517496769171547451749676917154749676917154745174967691615221a6618481a991a4a964a496769498648654) = box36647_12_gram803_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x715474517496769171547451749676917154749676917154745174967691615221a6618481a991a4a964a496769498648654 box36647_12_gram803_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x715474517496769171547451749676917154749676917154745174967691615221a6 box36647_12_gram803_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x715474517496769171547451749676917154 box36647_12_gram803_run16_eq (box36647_12_gram803_run24_eq)))

private def box36647_12_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram803_run24 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram803_left : Option (Grid 11) := box36647_12_gram803_leftRows.map Grid.ofRows
private theorem box36647_12_gram803_left_eq : splitChild? row36647Orientation.signs box36647_12_gram803_run24 0 0 5 6 (75534551577465) false = box36647_12_gram803_left := by decide +kernel

private def box36647_12_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram803_run24 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram803_right : Option (Grid 11) := box36647_12_gram803_rightRows.map Grid.ofRows
private theorem box36647_12_gram803_right_eq : splitChild? row36647Orientation.signs box36647_12_gram803_run24 0 0 5 6 (75534551577465) true = box36647_12_gram803_right := by decide +kernel

private def box36647_12_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram803_left.bind (run row36647Orientation.signs 8 0x7154a791a96182a674967465a26561527691))).map Grid.toRows)
private def box36647_12_gram804_run0 : Option (Grid 11) := box36647_12_gram804_run0Rows.map Grid.ofRows
private theorem box36647_12_gram804_run0_eq : (box36647_12_gram803_left.bind (run row36647Orientation.signs 8 0x7154a791a96182a674967465a26561527691)) = box36647_12_gram804_run0 := by decide +kernel

private def box36647_12_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram804_run0.bind (run row36647Orientation.signs 1 0x7154))).map Grid.toRows)
private def box36647_12_gram804_run8 : Option (Grid 11) := box36647_12_gram804_run8Rows.map Grid.ofRows
private theorem box36647_12_gram804_run8_eq : (box36647_12_gram804_run0.bind (run row36647Orientation.signs 1 0x7154)) = box36647_12_gram804_run8 := by decide +kernel

private theorem box36647_12_gram804_run : box36647_12_gram803_left.bind (run row36647Orientation.signs 9 0x7154a791a96182a674967465a26561527691) = box36647_12_gram804_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x7154a791a96182a674967465a26561527691 box36647_12_gram804_run0_eq (box36647_12_gram804_run8_eq)

private def box36647_12_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram804_run8 0 0 4 5 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram804_left : Option (Grid 11) := box36647_12_gram804_leftRows.map Grid.ofRows
private theorem box36647_12_gram804_left_eq : splitChild? row36647Orientation.signs box36647_12_gram804_run8 0 0 4 5 (162524551325042) false = box36647_12_gram804_left := by decide +kernel

private def box36647_12_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram804_run8 0 0 4 5 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram804_right : Option (Grid 11) := box36647_12_gram804_rightRows.map Grid.ofRows
private theorem box36647_12_gram804_right_eq : splitChild? row36647Orientation.signs box36647_12_gram804_run8 0 0 4 5 (162524551325042) true = box36647_12_gram804_right := by decide +kernel

private def box36647_12_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram804_left.bind (run row36647Orientation.signs 8 0x405171547496769191a47154504242517496a475a7652165618481547691))).map Grid.toRows)
private def box36647_12_gram805_run0 : Option (Grid 11) := box36647_12_gram805_run0Rows.map Grid.ofRows
private theorem box36647_12_gram805_run0_eq : (box36647_12_gram804_left.bind (run row36647Orientation.signs 8 0x405171547496769191a47154504242517496a475a7652165618481547691)) = box36647_12_gram805_run0 := by decide +kernel

private def box36647_12_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram805_run0.bind (run row36647Orientation.signs 7 0x405171547496769191a471545042))).map Grid.toRows)
private def box36647_12_gram805_run8 : Option (Grid 11) := box36647_12_gram805_run8Rows.map Grid.ofRows
private theorem box36647_12_gram805_run8_eq : (box36647_12_gram805_run0.bind (run row36647Orientation.signs 7 0x405171547496769191a471545042)) = box36647_12_gram805_run8 := by decide +kernel

private theorem box36647_12_gram805_run : box36647_12_gram804_left.bind (run row36647Orientation.signs 15 0x405171547496769191a47154504242517496a475a7652165618481547691) = box36647_12_gram805_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x405171547496769191a47154504242517496a475a7652165618481547691 box36647_12_gram805_run0_eq (box36647_12_gram805_run8_eq)

private def box36647_12_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram805_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram805_left : Option (Grid 11) := box36647_12_gram805_leftRows.map Grid.ofRows
private theorem box36647_12_gram805_left_eq : splitChild? row36647Orientation.signs box36647_12_gram805_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram805_left := by decide +kernel

private def box36647_12_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram805_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram805_right : Option (Grid 11) := box36647_12_gram805_rightRows.map Grid.ofRows
private theorem box36647_12_gram805_right_eq : splitChild? row36647Orientation.signs box36647_12_gram805_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram805_right := by decide +kernel

private def box36647_12_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram805_left.bind (run row36647Orientation.signs 2 0xa054a496))).map Grid.toRows)
private def box36647_12_gram806_run0 : Option (Grid 11) := box36647_12_gram806_run0Rows.map Grid.ofRows
private theorem box36647_12_gram806_run0_eq : (box36647_12_gram805_left.bind (run row36647Orientation.signs 2 0xa054a496)) = box36647_12_gram806_run0 := by decide +kernel

private theorem box36647_12_gram806_run : box36647_12_gram805_left.bind (run row36647Orientation.signs 2 0xa054a496) = box36647_12_gram806_run0 :=
  box36647_12_gram806_run0_eq

def box36647_12_gram806 : Tree 11 := .close 2 0xa054a496
private theorem box36647_12_gram806_checked : box36647_12_gram806.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram805_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram806_run (by decide +kernel)

private def box36647_12_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram805_right.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a67496716521656184a964986495647691))).map Grid.toRows)
private def box36647_12_gram807_run0 : Option (Grid 11) := box36647_12_gram807_run0Rows.map Grid.ofRows
private theorem box36647_12_gram807_run0_eq : (box36647_12_gram805_right.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a67496716521656184a964986495647691)) = box36647_12_gram807_run0 := by decide +kernel

private def box36647_12_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram807_run0.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a6))).map Grid.toRows)
private def box36647_12_gram807_run8 : Option (Grid 11) := box36647_12_gram807_run8Rows.map Grid.ofRows
private theorem box36647_12_gram807_run8_eq : (box36647_12_gram807_run0.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a6)) = box36647_12_gram807_run8 := by decide +kernel

private def box36647_12_gram807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram807_run8.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a3857165825453427042))).map Grid.toRows)
private def box36647_12_gram807_run16 : Option (Grid 11) := box36647_12_gram807_run16Rows.map Grid.ofRows
private theorem box36647_12_gram807_run16_eq : (box36647_12_gram807_run8.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a3857165825453427042)) = box36647_12_gram807_run16 := by decide +kernel

private def box36647_12_gram807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram807_run16.bind (run row36647Orientation.signs 8 0x428782a6749676857285867576947482873232407496438243727691405150413210749631766385716591546372874253427691405185413270))).map Grid.toRows)
private def box36647_12_gram807_run24 : Option (Grid 11) := box36647_12_gram807_run24Rows.map Grid.ofRows
private theorem box36647_12_gram807_run24_eq : (box36647_12_gram807_run16.bind (run row36647Orientation.signs 8 0x428782a6749676857285867576947482873232407496438243727691405150413210749631766385716591546372874253427691405185413270)) = box36647_12_gram807_run24 := by decide +kernel

private def box36647_12_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram807_run24.bind (run row36647Orientation.signs 8 0x428782a67496768572858675769474828732324074964382437276914051504132107496317663857165))).map Grid.toRows)
private def box36647_12_gram807_run32 : Option (Grid 11) := box36647_12_gram807_run32Rows.map Grid.ofRows
private theorem box36647_12_gram807_run32_eq : (box36647_12_gram807_run24.bind (run row36647Orientation.signs 8 0x428782a67496768572858675769474828732324074964382437276914051504132107496317663857165)) = box36647_12_gram807_run32 := by decide +kernel

private def box36647_12_gram807_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram807_run32.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372))).map Grid.toRows)
private def box36647_12_gram807_run40 : Option (Grid 11) := box36647_12_gram807_run40Rows.map Grid.ofRows
private theorem box36647_12_gram807_run40_eq : (box36647_12_gram807_run32.bind (run row36647Orientation.signs 8 0x428782a674967685728586757694748287323240749643824372)) = box36647_12_gram807_run40 := by decide +kernel

private def box36647_12_gram807_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram807_run40.bind (run row36647Orientation.signs 5 0x428782a6749676857285))).map Grid.toRows)
private def box36647_12_gram807_run48 : Option (Grid 11) := box36647_12_gram807_run48Rows.map Grid.ofRows
private theorem box36647_12_gram807_run48_eq : (box36647_12_gram807_run40.bind (run row36647Orientation.signs 5 0x428782a6749676857285)) = box36647_12_gram807_run48 := by decide +kernel

private theorem box36647_12_gram807_run : box36647_12_gram805_right.bind (run row36647Orientation.signs 53 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a67496716521656184a964986495647691) = box36647_12_gram807_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a67496716521656184a964986495647691 box36647_12_gram807_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a6 box36647_12_gram807_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a3857165825453427042 box36647_12_gram807_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x428782a6749676857285867576947482873232407496438243727691405150413210749631766385716591546372874253427691405185413270 box36647_12_gram807_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x428782a67496768572858675769474828732324074964382437276914051504132107496317663857165 box36647_12_gram807_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x428782a674967685728586757694748287323240749643824372 box36647_12_gram807_run40_eq (box36647_12_gram807_run48_eq))))))

def box36647_12_gram807 : Tree 11 := .close 53 0x428782a674967685728586757694748287323240749643824372769140515041321074963176638571659154637287425342769140518541327081a963a895a6a385716582545342704250427691a96142518541312081a942a67496716521656184a964986495647691
private theorem box36647_12_gram807_checked : box36647_12_gram807.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram805_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram807_run (by decide +kernel)

def box36647_12_gram805 : Tree 11 := .split 15 0x405171547496769191a47154504242517496a475a7652165618481547691 4 6 (-187378836967209) box36647_12_gram806 box36647_12_gram807
private theorem box36647_12_gram805_checked : box36647_12_gram805.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram804_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram805_run box36647_12_gram805_left_eq box36647_12_gram805_right_eq box36647_12_gram806_checked box36647_12_gram807_checked

private def box36647_12_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram804_right.bind (run row36647Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36647_12_gram808_run0 : Option (Grid 11) := box36647_12_gram808_run0Rows.map Grid.ofRows
private theorem box36647_12_gram808_run0_eq : (box36647_12_gram804_right.bind (run row36647Orientation.signs 1 0xa054)) = box36647_12_gram808_run0 := by decide +kernel

private theorem box36647_12_gram808_run : box36647_12_gram804_right.bind (run row36647Orientation.signs 1 0xa054) = box36647_12_gram808_run0 :=
  box36647_12_gram808_run0_eq

def box36647_12_gram808 : Tree 11 := .close 1 0xa054
private theorem box36647_12_gram808_checked : box36647_12_gram808.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram804_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram808_run (by decide +kernel)

def box36647_12_gram804 : Tree 11 := .split 9 0x7154a791a96182a674967465a26561527691 4 5 (162524551325042) box36647_12_gram805 box36647_12_gram808
private theorem box36647_12_gram804_checked : box36647_12_gram804.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram803_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram804_run box36647_12_gram804_left_eq box36647_12_gram804_right_eq box36647_12_gram805_checked box36647_12_gram808_checked

private def box36647_12_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram803_right.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5a4657465a26571652165865461527691))).map Grid.toRows)
private def box36647_12_gram809_run0 : Option (Grid 11) := box36647_12_gram809_run0Rows.map Grid.ofRows
private theorem box36647_12_gram809_run0_eq : (box36647_12_gram803_right.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5a4657465a26571652165865461527691)) = box36647_12_gram809_run0 := by decide +kernel

private def box36647_12_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run0.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5))).map Grid.toRows)
private def box36647_12_gram809_run8 : Option (Grid 11) := box36647_12_gram809_run8Rows.map Grid.ofRows
private theorem box36647_12_gram809_run8_eq : (box36647_12_gram809_run0.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5)) = box36647_12_gram809_run8 := by decide +kernel

private def box36647_12_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run8.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694))).map Grid.toRows)
private def box36647_12_gram809_run16 : Option (Grid 11) := box36647_12_gram809_run16Rows.map Grid.ofRows
private theorem box36647_12_gram809_run16_eq : (box36647_12_gram809_run8.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694)) = box36647_12_gram809_run16 := by decide +kernel

private def box36647_12_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run16.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120))).map Grid.toRows)
private def box36647_12_gram809_run24 : Option (Grid 11) := box36647_12_gram809_run24Rows.map Grid.ofRows
private theorem box36647_12_gram809_run24_eq : (box36647_12_gram809_run16.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120)) = box36647_12_gram809_run24 := by decide +kernel

private def box36647_12_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run24.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694))).map Grid.toRows)
private def box36647_12_gram809_run32 : Option (Grid 11) := box36647_12_gram809_run32Rows.map Grid.ofRows
private theorem box36647_12_gram809_run32_eq : (box36647_12_gram809_run24.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694)) = box36647_12_gram809_run32 := by decide +kernel

private def box36647_12_gram809_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run32.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a9613210))).map Grid.toRows)
private def box36647_12_gram809_run40 : Option (Grid 11) := box36647_12_gram809_run40Rows.map Grid.ofRows
private theorem box36647_12_gram809_run40_eq : (box36647_12_gram809_run32.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a9613210)) = box36647_12_gram809_run40 := by decide +kernel

private def box36647_12_gram809_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run40.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a9749692763176))).map Grid.toRows)
private def box36647_12_gram809_run48 : Option (Grid 11) := box36647_12_gram809_run48Rows.map Grid.ofRows
private theorem box36647_12_gram809_run48_eq : (box36647_12_gram809_run40.bind (run row36647Orientation.signs 8 0x9784987474829872874287324251321021a9749692763176)) = box36647_12_gram809_run48 := by decide +kernel

private def box36647_12_gram809_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram809_run48.bind (run row36647Orientation.signs 4 0x9784987474829872))).map Grid.toRows)
private def box36647_12_gram809_run56 : Option (Grid 11) := box36647_12_gram809_run56Rows.map Grid.ofRows
private theorem box36647_12_gram809_run56_eq : (box36647_12_gram809_run48.bind (run row36647Orientation.signs 4 0x9784987474829872)) = box36647_12_gram809_run56 := by decide +kernel

private theorem box36647_12_gram809_run : box36647_12_gram803_right.bind (run row36647Orientation.signs 60 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5a4657465a26571652165865461527691) = box36647_12_gram809_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5a4657465a26571652165865461527691 box36647_12_gram809_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5 box36647_12_gram809_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694 box36647_12_gram809_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120 box36647_12_gram809_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694 box36647_12_gram809_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a9613210 box36647_12_gram809_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x9784987474829872874287324251321021a9749692763176 box36647_12_gram809_run48_eq (box36647_12_gram809_run56_eq)))))))

def box36647_12_gram809 : Tree 11 := .close 60 0x9784987474829872874287324251321021a974969276317698a491a461a4715463727691a961321064a963a87496a475a76591a431a47694218471544382a342a961425132403120749672a542a5a475a76591a4a7947694218443824372a961425182a6749642a5a4657465a26571652165865461527691
private theorem box36647_12_gram809_checked : box36647_12_gram809.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram803_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram809_run (by decide +kernel)

def box36647_12_gram803 : Tree 11 := .split 25 0x715474517496769171547451749676917154749676917154745174967691615221a6618481a991a4a964a496769498648654 5 6 (75534551577465) box36647_12_gram804 box36647_12_gram809
private theorem box36647_12_gram803_checked : box36647_12_gram803.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram802_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram803_run box36647_12_gram803_left_eq box36647_12_gram803_right_eq box36647_12_gram804_checked box36647_12_gram809_checked

private def box36647_12_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram802_right.bind (run row36647Orientation.signs 8 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864))).map Grid.toRows)
private def box36647_12_gram810_run0 : Option (Grid 11) := box36647_12_gram810_run0Rows.map Grid.ofRows
private theorem box36647_12_gram810_run0_eq : (box36647_12_gram802_right.bind (run row36647Orientation.signs 8 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864)) = box36647_12_gram810_run0 := by decide +kernel

private def box36647_12_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram810_run0.bind (run row36647Orientation.signs 6 0x618481a991a4a96121a66184))).map Grid.toRows)
private def box36647_12_gram810_run8 : Option (Grid 11) := box36647_12_gram810_run8Rows.map Grid.ofRows
private theorem box36647_12_gram810_run8_eq : (box36647_12_gram810_run0.bind (run row36647Orientation.signs 6 0x618481a991a4a96121a66184)) = box36647_12_gram810_run8 := by decide +kernel

private theorem box36647_12_gram810_run : box36647_12_gram802_right.bind (run row36647Orientation.signs 14 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864) = box36647_12_gram810_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864 box36647_12_gram810_run0_eq (box36647_12_gram810_run8_eq)

private def box36647_12_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram810_run8 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram810_left : Option (Grid 11) := box36647_12_gram810_leftRows.map Grid.ofRows
private theorem box36647_12_gram810_left_eq : splitChild? row36647Orientation.signs box36647_12_gram810_run8 0 0 5 6 (75534551577465) false = box36647_12_gram810_left := by decide +kernel

private def box36647_12_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram810_run8 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram810_right : Option (Grid 11) := box36647_12_gram810_rightRows.map Grid.ofRows
private theorem box36647_12_gram810_right_eq : splitChild? row36647Orientation.signs box36647_12_gram810_run8 0 0 5 6 (75534551577465) true = box36647_12_gram810_right := by decide +kernel

private def box36647_12_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram810_left.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a79176917165769174517165769171657691a961425142a6a26521656152))).map Grid.toRows)
private def box36647_12_gram811_run0 : Option (Grid 11) := box36647_12_gram811_run0Rows.map Grid.ofRows
private theorem box36647_12_gram811_run0_eq : (box36647_12_gram810_left.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a79176917165769174517165769171657691a961425142a6a26521656152)) = box36647_12_gram811_run0 := by decide +kernel

private def box36647_12_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram811_run0.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a791769171657691745171657691))).map Grid.toRows)
private def box36647_12_gram811_run8 : Option (Grid 11) := box36647_12_gram811_run8Rows.map Grid.ofRows
private theorem box36647_12_gram811_run8_eq : (box36647_12_gram811_run0.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a791769171657691745171657691)) = box36647_12_gram811_run8 := by decide +kernel

private def box36647_12_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram811_run8.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a765))).map Grid.toRows)
private def box36647_12_gram811_run16 : Option (Grid 11) := box36647_12_gram811_run16Rows.map Grid.ofRows
private theorem box36647_12_gram811_run16_eq : (box36647_12_gram811_run8.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a765)) = box36647_12_gram811_run16 := by decide +kernel

private def box36647_12_gram811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram811_run16.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691))).map Grid.toRows)
private def box36647_12_gram811_run24 : Option (Grid 11) := box36647_12_gram811_run24Rows.map Grid.ofRows
private theorem box36647_12_gram811_run24_eq : (box36647_12_gram811_run16.bind (run row36647Orientation.signs 8 0x81a9716591a47691a475716576917451716591a47691a47571657691)) = box36647_12_gram811_run24 := by decide +kernel

private def box36647_12_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram811_run24.bind (run row36647Orientation.signs 6 0x81a9716591a47691a4757165))).map Grid.toRows)
private def box36647_12_gram811_run32 : Option (Grid 11) := box36647_12_gram811_run32Rows.map Grid.ofRows
private theorem box36647_12_gram811_run32_eq : (box36647_12_gram811_run24.bind (run row36647Orientation.signs 6 0x81a9716591a47691a4757165)) = box36647_12_gram811_run32 := by decide +kernel

private theorem box36647_12_gram811_run : box36647_12_gram810_left.bind (run row36647Orientation.signs 38 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a79176917165769174517165769171657691a961425142a6a26521656152) = box36647_12_gram811_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a79176917165769174517165769171657691a961425142a6a26521656152 box36647_12_gram811_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a791769171657691745171657691 box36647_12_gram811_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a765 box36647_12_gram811_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x81a9716591a47691a475716576917451716591a47691a47571657691 box36647_12_gram811_run24_eq (box36647_12_gram811_run32_eq))))

private def box36647_12_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram811_run32 0 0 4 5 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram811_left : Option (Grid 11) := box36647_12_gram811_leftRows.map Grid.ofRows
private theorem box36647_12_gram811_left_eq : splitChild? row36647Orientation.signs box36647_12_gram811_run32 0 0 4 5 (162524551325042) false = box36647_12_gram811_left := by decide +kernel

private def box36647_12_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram811_run32 0 0 4 5 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram811_right : Option (Grid 11) := box36647_12_gram811_rightRows.map Grid.ofRows
private theorem box36647_12_gram811_right_eq : splitChild? row36647Orientation.signs box36647_12_gram811_run32 0 0 4 5 (162524551325042) true = box36647_12_gram811_right := by decide +kernel

private def box36647_12_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram811_left.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4504276914251a4757165216561848154))).map Grid.toRows)
private def box36647_12_gram812_run0 : Option (Grid 11) := box36647_12_gram812_run0Rows.map Grid.ofRows
private theorem box36647_12_gram812_run0_eq : (box36647_12_gram811_left.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4504276914251a4757165216561848154)) = box36647_12_gram812_run0 := by decide +kernel

private def box36647_12_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram812_run0.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4))).map Grid.toRows)
private def box36647_12_gram812_run8 : Option (Grid 11) := box36647_12_gram812_run8Rows.map Grid.ofRows
private theorem box36647_12_gram812_run8_eq : (box36647_12_gram812_run0.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4)) = box36647_12_gram812_run8 := by decide +kernel

private def box36647_12_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram812_run8.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a6))).map Grid.toRows)
private def box36647_12_gram812_run16 : Option (Grid 11) := box36647_12_gram812_run16Rows.map Grid.ofRows
private theorem box36647_12_gram812_run16_eq : (box36647_12_gram812_run8.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a6)) = box36647_12_gram812_run16 := by decide +kernel

private def box36647_12_gram812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram812_run16.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a1))).map Grid.toRows)
private def box36647_12_gram812_run24 : Option (Grid 11) := box36647_12_gram812_run24Rows.map Grid.ofRows
private theorem box36647_12_gram812_run24_eq : (box36647_12_gram812_run16.bind (run row36647Orientation.signs 8 0x716591547042504295a1769195a67165915495a1)) = box36647_12_gram812_run24 := by decide +kernel

private def box36647_12_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram812_run24.bind (run row36647Orientation.signs 2 0x71659154))).map Grid.toRows)
private def box36647_12_gram812_run32 : Option (Grid 11) := box36647_12_gram812_run32Rows.map Grid.ofRows
private theorem box36647_12_gram812_run32_eq : (box36647_12_gram812_run24.bind (run row36647Orientation.signs 2 0x71659154)) = box36647_12_gram812_run32 := by decide +kernel

private theorem box36647_12_gram812_run : box36647_12_gram811_left.bind (run row36647Orientation.signs 34 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4504276914251a4757165216561848154) = box36647_12_gram812_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4504276914251a4757165216561848154 box36647_12_gram812_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4 box36647_12_gram812_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a6 box36647_12_gram812_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x716591547042504295a1769195a67165915495a1 box36647_12_gram812_run24_eq (box36647_12_gram812_run32_eq))))

private def box36647_12_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram812_run32 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram812_left : Option (Grid 11) := box36647_12_gram812_leftRows.map Grid.ofRows
private theorem box36647_12_gram812_left_eq : splitChild? row36647Orientation.signs box36647_12_gram812_run32 0 0 4 6 (-162524551325044) false = box36647_12_gram812_left := by decide +kernel

private def box36647_12_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram812_run32 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram812_right : Option (Grid 11) := box36647_12_gram812_rightRows.map Grid.ofRows
private theorem box36647_12_gram812_right_eq : splitChild? row36647Orientation.signs box36647_12_gram812_run32 0 0 4 6 (-162524551325044) true = box36647_12_gram812_right := by decide +kernel

private def box36647_12_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram812_left.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a496716521656184986491648654615470427691a961405150413270))).map Grid.toRows)
private def box36647_12_gram813_run0 : Option (Grid 11) := box36647_12_gram813_run0Rows.map Grid.ofRows
private theorem box36647_12_gram813_run0_eq : (box36647_12_gram812_left.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a496716521656184986491648654615470427691a961405150413270)) = box36647_12_gram813_run0 := by decide +kernel

private def box36647_12_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run0.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a49671652165618498649164))).map Grid.toRows)
private def box36647_12_gram813_run8 : Option (Grid 11) := box36647_12_gram813_run8Rows.map Grid.ofRows
private theorem box36647_12_gram813_run8_eq : (box36647_12_gram813_run0.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a49671652165618498649164)) = box36647_12_gram813_run8 := by decide +kernel

private def box36647_12_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run8.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a9))).map Grid.toRows)
private def box36647_12_gram813_run16 : Option (Grid 11) := box36647_12_gram813_run16Rows.map Grid.ofRows
private theorem box36647_12_gram813_run16_eq : (box36647_12_gram813_run8.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a9)) = box36647_12_gram813_run16 := by decide +kernel

private def box36647_12_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run16.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691))).map Grid.toRows)
private def box36647_12_gram813_run24 : Option (Grid 11) := box36647_12_gram813_run24Rows.map Grid.ofRows
private theorem box36647_12_gram813_run24_eq : (box36647_12_gram813_run16.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691)) = box36647_12_gram813_run24 := by decide +kernel

private def box36647_12_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run24.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385))).map Grid.toRows)
private def box36647_12_gram813_run32 : Option (Grid 11) := box36647_12_gram813_run32Rows.map Grid.ofRows
private theorem box36647_12_gram813_run32_eq : (box36647_12_gram813_run24.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385)) = box36647_12_gram813_run32 := by decide +kernel

private def box36647_12_gram813_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run32.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051))).map Grid.toRows)
private def box36647_12_gram813_run40 : Option (Grid 11) := box36647_12_gram813_run40Rows.map Grid.ofRows
private theorem box36647_12_gram813_run40_eq : (box36647_12_gram813_run32.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051)) = box36647_12_gram813_run40 := by decide +kernel

private def box36647_12_gram813_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run40.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a342873276918541312043103210))).map Grid.toRows)
private def box36647_12_gram813_run48 : Option (Grid 11) := box36647_12_gram813_run48Rows.map Grid.ofRows
private theorem box36647_12_gram813_run48_eq : (box36647_12_gram813_run40.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a342873276918541312043103210)) = box36647_12_gram813_run48 := by decide +kernel

private def box36647_12_gram813_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run48.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a6749631766385867587657165638443826372))).map Grid.toRows)
private def box36647_12_gram813_run56 : Option (Grid 11) := box36647_12_gram813_run56Rows.map Grid.ofRows
private theorem box36647_12_gram813_run56_eq : (box36647_12_gram813_run48.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a6749631766385867587657165638443826372)) = box36647_12_gram813_run56 := by decide +kernel

private def box36647_12_gram813_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run56.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496))).map Grid.toRows)
private def box36647_12_gram813_run64 : Option (Grid 11) := box36647_12_gram813_run64Rows.map Grid.ofRows
private theorem box36647_12_gram813_run64_eq : (box36647_12_gram813_run56.bind (run row36647Orientation.signs 8 0x876576947483648386434382637243728732321063a882a642a67496)) = box36647_12_gram813_run64 := by decide +kernel

private def box36647_12_gram813_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram813_run64.bind (run row36647Orientation.signs 6 0x876576947483648386434382))).map Grid.toRows)
private def box36647_12_gram813_run72 : Option (Grid 11) := box36647_12_gram813_run72Rows.map Grid.ofRows
private theorem box36647_12_gram813_run72_eq : (box36647_12_gram813_run64.bind (run row36647Orientation.signs 6 0x876576947483648386434382)) = box36647_12_gram813_run72 := by decide +kernel

private theorem box36647_12_gram813_run : box36647_12_gram812_left.bind (run row36647Orientation.signs 78 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a496716521656184986491648654615470427691a961405150413270) = box36647_12_gram813_run72 :=
  run_from_eq row36647Orientation.signs 8 70 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a496716521656184986491648654615470427691a961405150413270 box36647_12_gram813_run0_eq (run_from_eq row36647Orientation.signs 8 62 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a49671652165618498649164 box36647_12_gram813_run8_eq (run_from_eq row36647Orientation.signs 8 54 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a9 box36647_12_gram813_run16_eq (run_from_eq row36647Orientation.signs 8 46 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691 box36647_12_gram813_run24_eq (run_from_eq row36647Orientation.signs 8 38 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385 box36647_12_gram813_run32_eq (run_from_eq row36647Orientation.signs 8 30 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051 box36647_12_gram813_run40_eq (run_from_eq row36647Orientation.signs 8 22 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a342873276918541312043103210 box36647_12_gram813_run48_eq (run_from_eq row36647Orientation.signs 8 14 0x876576947483648386434382637243728732321063a882a642a6749631766385867587657165638443826372 box36647_12_gram813_run56_eq (run_from_eq row36647Orientation.signs 8 6 0x876576947483648386434382637243728732321063a882a642a67496 box36647_12_gram813_run64_eq (box36647_12_gram813_run72_eq)))))))))

def box36647_12_gram813 : Tree 11 := .close 78 0x876576947483648386434382637243728732321063a882a642a67496317663858675876571656384438263724372a34287327691854131204310321081a953763176716563727691a9614051324031204310321063a874963176a385a4757165916482546372534250427691745142514051854150213270312081a982a642a6a496716521656184986491648654615470427691a961405150413270
private theorem box36647_12_gram813_checked : box36647_12_gram813.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram812_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram813_run (by decide +kernel)

private def box36647_12_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram812_right.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_12_gram814_run0 : Option (Grid 11) := box36647_12_gram814_run0Rows.map Grid.ofRows
private theorem box36647_12_gram814_run0_eq : (box36647_12_gram812_right.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_12_gram814_run0 := by decide +kernel

private theorem box36647_12_gram814_run : box36647_12_gram812_right.bind (run row36647Orientation.signs 2 0x51646154) = box36647_12_gram814_run0 :=
  box36647_12_gram814_run0_eq

def box36647_12_gram814 : Tree 11 := .close 2 0x51646154
private theorem box36647_12_gram814_checked : box36647_12_gram814.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram812_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram814_run (by decide +kernel)

def box36647_12_gram812 : Tree 11 := .split 34 0x716591547042504295a1769195a67165915495a17691a961405171659154749295a692a642a67691a96195617496716592a491a4504276914251a4757165216561848154 4 6 (-162524551325044) box36647_12_gram813 box36647_12_gram814
private theorem box36647_12_gram812_checked : box36647_12_gram812.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram811_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram812_run box36647_12_gram812_left_eq box36647_12_gram812_right_eq box36647_12_gram813_checked box36647_12_gram814_checked

private def box36647_12_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram811_right.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a461848654815450427691a961a4517451))).map Grid.toRows)
private def box36647_12_gram815_run0 : Option (Grid 11) := box36647_12_gram815_run0Rows.map Grid.ofRows
private theorem box36647_12_gram815_run0_eq : (box36647_12_gram811_right.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a461848654815450427691a961a4517451)) = box36647_12_gram815_run0 := by decide +kernel

private def box36647_12_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run0.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a4))).map Grid.toRows)
private def box36647_12_gram815_run8 : Option (Grid 11) := box36647_12_gram815_run8Rows.map Grid.ofRows
private theorem box36647_12_gram815_run8_eq : (box36647_12_gram815_run0.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a4)) = box36647_12_gram815_run8 := by decide +kernel

private def box36647_12_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run8.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a48254534270427691745142514051854150213120))).map Grid.toRows)
private def box36647_12_gram815_run16 : Option (Grid 11) := box36647_12_gram815_run16Rows.map Grid.ofRows
private theorem box36647_12_gram815_run16_eq : (box36647_12_gram815_run8.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a48254534270427691745142514051854150213120)) = box36647_12_gram815_run16 := by decide +kernel

private def box36647_12_gram815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run16.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a482545342))).map Grid.toRows)
private def box36647_12_gram815_run24 : Option (Grid 11) := box36647_12_gram815_run24Rows.map Grid.ofRows
private theorem box36647_12_gram815_run24_eq : (box36647_12_gram815_run16.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a482545342)) = box36647_12_gram815_run24 := by decide +kernel

private def box36647_12_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run24.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961))).map Grid.toRows)
private def box36647_12_gram815_run32 : Option (Grid 11) := box36647_12_gram815_run32Rows.map Grid.ofRows
private theorem box36647_12_gram815_run32_eq : (box36647_12_gram815_run24.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961)) = box36647_12_gram815_run32 := by decide +kernel

private def box36647_12_gram815_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run32.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9))).map Grid.toRows)
private def box36647_12_gram815_run40 : Option (Grid 11) := box36647_12_gram815_run40Rows.map Grid.ofRows
private theorem box36647_12_gram815_run40_eq : (box36647_12_gram815_run32.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9)) = box36647_12_gram815_run40 := by decide +kernel

private def box36647_12_gram815_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run40.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273))).map Grid.toRows)
private def box36647_12_gram815_run48 : Option (Grid 11) := box36647_12_gram815_run48Rows.map Grid.ofRows
private theorem box36647_12_gram815_run48_eq : (box36647_12_gram815_run40.bind (run row36647Orientation.signs 8 0x31203210328782a63176217672a563858675a765876571658273)) = box36647_12_gram815_run48 := by decide +kernel

private def box36647_12_gram815_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram815_run48.bind (run row36647Orientation.signs 5 0x31203210328782a63176))).map Grid.toRows)
private def box36647_12_gram815_run56 : Option (Grid 11) := box36647_12_gram815_run56Rows.map Grid.ofRows
private theorem box36647_12_gram815_run56_eq : (box36647_12_gram815_run48.bind (run row36647Orientation.signs 5 0x31203210328782a63176)) = box36647_12_gram815_run56 := by decide +kernel

private theorem box36647_12_gram815_run : box36647_12_gram811_right.bind (run row36647Orientation.signs 61 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a461848654815450427691a961a4517451) = box36647_12_gram815_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a461848654815450427691a961a4517451 box36647_12_gram815_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a4 box36647_12_gram815_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a48254534270427691745142514051854150213120 box36647_12_gram815_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a482545342 box36647_12_gram815_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961 box36647_12_gram815_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9 box36647_12_gram815_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x31203210328782a63176217672a563858675a765876571658273 box36647_12_gram815_run48_eq (box36647_12_gram815_run56_eq)))))))

def box36647_12_gram815 : Tree 11 := .close 61 0x31203210328782a63176217672a563858675a765876571658273538263728732769185413120321081a9537631768765716591a463727691a961327063a8a385a475716591a4825453427042769174514251405185415021312081a982a642a67496a4757165216591a461848654815450427691a961a4517451
private theorem box36647_12_gram815_checked : box36647_12_gram815.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram811_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram815_run (by decide +kernel)

def box36647_12_gram811 : Tree 11 := .split 38 0x81a9716591a47691a475716576917451716591a47691a47571657691745171657691716591a47691a475a7657165a79176917165769174517165769171657691a961425142a6a26521656152 4 5 (162524551325042) box36647_12_gram812 box36647_12_gram815
private theorem box36647_12_gram811_checked : box36647_12_gram811.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram810_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram811_run box36647_12_gram811_left_eq box36647_12_gram811_right_eq box36647_12_gram812_checked box36647_12_gram815_checked

private def box36647_12_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram810_right.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451425182a6a26571652165916486546152))).map Grid.toRows)
private def box36647_12_gram816_run0 : Option (Grid 11) := box36647_12_gram816_run0Rows.map Grid.ofRows
private theorem box36647_12_gram816_run0_eq : (box36647_12_gram810_right.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451425182a6a26571652165916486546152)) = box36647_12_gram816_run0 := by decide +kernel

private def box36647_12_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run0.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451))).map Grid.toRows)
private def box36647_12_gram816_run8 : Option (Grid 11) := box36647_12_gram816_run8Rows.map Grid.ofRows
private theorem box36647_12_gram816_run8_eq : (box36647_12_gram816_run0.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451)) = box36647_12_gram816_run8 := by decide +kernel

private def box36647_12_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run8.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496))).map Grid.toRows)
private def box36647_12_gram816_run16 : Option (Grid 11) := box36647_12_gram816_run16Rows.map Grid.ofRows
private theorem box36647_12_gram816_run16_eq : (box36647_12_gram816_run8.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496)) = box36647_12_gram816_run16 := by decide +kernel

private def box36647_12_gram816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run16.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691))).map Grid.toRows)
private def box36647_12_gram816_run24 : Option (Grid 11) := box36647_12_gram816_run24Rows.map Grid.ofRows
private theorem box36647_12_gram816_run24_eq : (box36647_12_gram816_run16.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691)) = box36647_12_gram816_run24 := by decide +kernel

private def box36647_12_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run24.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496))).map Grid.toRows)
private def box36647_12_gram816_run32 : Option (Grid 11) := box36647_12_gram816_run32Rows.map Grid.ofRows
private theorem box36647_12_gram816_run32_eq : (box36647_12_gram816_run24.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496)) = box36647_12_gram816_run32 := by decide +kernel

private def box36647_12_gram816_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run32.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a4715476917451))).map Grid.toRows)
private def box36647_12_gram816_run40 : Option (Grid 11) := box36647_12_gram816_run40Rows.map Grid.ofRows
private theorem box36647_12_gram816_run40_eq : (box36647_12_gram816_run32.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a47154769174969276a475a76591a4715476917451)) = box36647_12_gram816_run40 := by decide +kernel

private def box36647_12_gram816_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run40.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a471547691))).map Grid.toRows)
private def box36647_12_gram816_run48 : Option (Grid 11) := box36647_12_gram816_run48Rows.map Grid.ofRows
private theorem box36647_12_gram816_run48_eq : (box36647_12_gram816_run40.bind (run row36647Orientation.signs 8 0x74967154769174517496429692a491a471547691)) = box36647_12_gram816_run48 := by decide +kernel

private def box36647_12_gram816_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_run48.bind (run row36647Orientation.signs 2 0x74967154))).map Grid.toRows)
private def box36647_12_gram816_run56 : Option (Grid 11) := box36647_12_gram816_run56Rows.map Grid.ofRows
private theorem box36647_12_gram816_run56_eq : (box36647_12_gram816_run48.bind (run row36647Orientation.signs 2 0x74967154)) = box36647_12_gram816_run56 := by decide +kernel

private theorem box36647_12_gram816_run : box36647_12_gram810_right.bind (run row36647Orientation.signs 58 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451425182a6a26571652165916486546152) = box36647_12_gram816_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451425182a6a26571652165916486546152 box36647_12_gram816_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451 box36647_12_gram816_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496 box36647_12_gram816_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691 box36647_12_gram816_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496 box36647_12_gram816_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x74967154769174517496429692a491a47154769174969276a475a76591a4715476917451 box36647_12_gram816_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x74967154769174517496429692a491a471547691 box36647_12_gram816_run48_eq (box36647_12_gram816_run56_eq)))))))

private def box36647_12_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram816_run56 0 0 4 5 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram816_left : Option (Grid 11) := box36647_12_gram816_leftRows.map Grid.ofRows
private theorem box36647_12_gram816_left_eq : splitChild? row36647Orientation.signs box36647_12_gram816_run56 0 0 4 5 (162524551325042) false = box36647_12_gram816_left := by decide +kernel

private def box36647_12_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram816_run56 0 0 4 5 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram816_right : Option (Grid 11) := box36647_12_gram816_rightRows.map Grid.ofRows
private theorem box36647_12_gram816_right_eq : splitChild? row36647Orientation.signs box36647_12_gram816_run56 0 0 4 5 (162524551325042) true = box36647_12_gram816_right := by decide +kernel

private def box36647_12_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_left.bind (run row36647Orientation.signs 8 0x749676a5a785a7657694748287323240438285424051504132407496429692a4825443724051a475a7655042769174514251))).map Grid.toRows)
private def box36647_12_gram817_run0 : Option (Grid 11) := box36647_12_gram817_run0Rows.map Grid.ofRows
private theorem box36647_12_gram817_run0_eq : (box36647_12_gram816_left.bind (run row36647Orientation.signs 8 0x749676a5a785a7657694748287323240438285424051504132407496429692a4825443724051a475a7655042769174514251)) = box36647_12_gram817_run0 := by decide +kernel

private def box36647_12_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram817_run0.bind (run row36647Orientation.signs 8 0x749676a5a785a7657694748287323240438285424051504132407496429692a48254))).map Grid.toRows)
private def box36647_12_gram817_run8 : Option (Grid 11) := box36647_12_gram817_run8Rows.map Grid.ofRows
private theorem box36647_12_gram817_run8_eq : (box36647_12_gram817_run0.bind (run row36647Orientation.signs 8 0x749676a5a785a7657694748287323240438285424051504132407496429692a48254)) = box36647_12_gram817_run8 := by decide +kernel

private def box36647_12_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram817_run8.bind (run row36647Orientation.signs 8 0x749676a5a785a76576947482873232404382))).map Grid.toRows)
private def box36647_12_gram817_run16 : Option (Grid 11) := box36647_12_gram817_run16Rows.map Grid.ofRows
private theorem box36647_12_gram817_run16_eq : (box36647_12_gram817_run8.bind (run row36647Orientation.signs 8 0x749676a5a785a76576947482873232404382)) = box36647_12_gram817_run16 := by decide +kernel

private def box36647_12_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram817_run16.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_12_gram817_run24 : Option (Grid 11) := box36647_12_gram817_run24Rows.map Grid.ofRows
private theorem box36647_12_gram817_run24_eq : (box36647_12_gram817_run16.bind (run row36647Orientation.signs 1 0x7496)) = box36647_12_gram817_run24 := by decide +kernel

private theorem box36647_12_gram817_run : box36647_12_gram816_left.bind (run row36647Orientation.signs 25 0x749676a5a785a7657694748287323240438285424051504132407496429692a4825443724051a475a7655042769174514251) = box36647_12_gram817_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x749676a5a785a7657694748287323240438285424051504132407496429692a4825443724051a475a7655042769174514251 box36647_12_gram817_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x749676a5a785a7657694748287323240438285424051504132407496429692a48254 box36647_12_gram817_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x749676a5a785a76576947482873232404382 box36647_12_gram817_run16_eq (box36647_12_gram817_run24_eq)))

def box36647_12_gram817 : Tree 11 := .close 25 0x749676a5a785a7657694748287323240438285424051504132407496429692a4825443724051a475a7655042769174514251
private theorem box36647_12_gram817_checked : box36647_12_gram817.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram816_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram817_run (by decide +kernel)

private def box36647_12_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram816_right.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654825481547154854250427691a4517451))).map Grid.toRows)
private def box36647_12_gram818_run0 : Option (Grid 11) := box36647_12_gram818_run0Rows.map Grid.ofRows
private theorem box36647_12_gram818_run0_eq : (box36647_12_gram816_right.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654825481547154854250427691a4517451)) = box36647_12_gram818_run0 := by decide +kernel

private def box36647_12_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run0.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654))).map Grid.toRows)
private def box36647_12_gram818_run8 : Option (Grid 11) := box36647_12_gram818_run8Rows.map Grid.ofRows
private theorem box36647_12_gram818_run8_eq : (box36647_12_gram818_run0.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654)) = box36647_12_gram818_run8 := by decide +kernel

private def box36647_12_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run8.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285))).map Grid.toRows)
private def box36647_12_gram818_run16 : Option (Grid 11) := box36647_12_gram818_run16Rows.map Grid.ofRows
private theorem box36647_12_gram818_run16_eq : (box36647_12_gram818_run8.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285)) = box36647_12_gram818_run16 := by decide +kernel

private def box36647_12_gram818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run16.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a482547154438243728542))).map Grid.toRows)
private def box36647_12_gram818_run24 : Option (Grid 11) := box36647_12_gram818_run24Rows.map Grid.ofRows
private theorem box36647_12_gram818_run24_eq : (box36647_12_gram818_run16.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a482547154438243728542)) = box36647_12_gram818_run24 := by decide +kernel

private def box36647_12_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run24.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276))).map Grid.toRows)
private def box36647_12_gram818_run32 : Option (Grid 11) := box36647_12_gram818_run32Rows.map Grid.ofRows
private theorem box36647_12_gram818_run32_eq : (box36647_12_gram818_run24.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276)) = box36647_12_gram818_run32 := by decide +kernel

private def box36647_12_gram818_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run32.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a47154748243828672437295628742))).map Grid.toRows)
private def box36647_12_gram818_run40 : Option (Grid 11) := box36647_12_gram818_run40Rows.map Grid.ofRows
private theorem box36647_12_gram818_run40_eq : (box36647_12_gram818_run32.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a47154748243828672437295628742)) = box36647_12_gram818_run40 := by decide +kernel

private def box36647_12_gram818_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run40.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a67496217672854285))).map Grid.toRows)
private def box36647_12_gram818_run48 : Option (Grid 11) := box36647_12_gram818_run48Rows.map Grid.ofRows
private theorem box36647_12_gram818_run48_eq : (box36647_12_gram818_run40.bind (run row36647Orientation.signs 8 0x75437482438243725362873274324251321063a85397319782a67496217672854285)) = box36647_12_gram818_run48 := by decide +kernel

private def box36647_12_gram818_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run48.bind (run row36647Orientation.signs 8 0x754374824382437253628732743242513210))).map Grid.toRows)
private def box36647_12_gram818_run56 : Option (Grid 11) := box36647_12_gram818_run56Rows.map Grid.ofRows
private theorem box36647_12_gram818_run56_eq : (box36647_12_gram818_run48.bind (run row36647Orientation.signs 8 0x754374824382437253628732743242513210)) = box36647_12_gram818_run56 := by decide +kernel

private def box36647_12_gram818_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram818_run56.bind (run row36647Orientation.signs 1 0x7543))).map Grid.toRows)
private def box36647_12_gram818_run64 : Option (Grid 11) := box36647_12_gram818_run64Rows.map Grid.ofRows
private theorem box36647_12_gram818_run64_eq : (box36647_12_gram818_run56.bind (run row36647Orientation.signs 1 0x7543)) = box36647_12_gram818_run64 := by decide +kernel

private theorem box36647_12_gram818_run : box36647_12_gram816_right.bind (run row36647Orientation.signs 65 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654825481547154854250427691a4517451) = box36647_12_gram818_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654825481547154854250427691a4517451 box36647_12_gram818_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654 box36647_12_gram818_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285 box36647_12_gram818_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a482547154438243728542 box36647_12_gram818_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276 box36647_12_gram818_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a47154748243828672437295628742 box36647_12_gram818_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x75437482438243725362873274324251321063a85397319782a67496217672854285 box36647_12_gram818_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x754374824382437253628732743242513210 box36647_12_gram818_run56_eq (box36647_12_gram818_run64_eq))))))))

def box36647_12_gram818 : Tree 11 := .close 65 0x75437482438243725362873274324251321063a85397319782a6749621767285428593a471547482438286724372956287428542a34287327691a961324074969276428592a491a4825471544382437285427691425140515021312082a674964285a475a7657465216591a4618481648654825481547154854250427691a4517451
private theorem box36647_12_gram818_checked : box36647_12_gram818.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram816_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram818_run (by decide +kernel)

def box36647_12_gram816 : Tree 11 := .split 58 0x74967154769174517496429692a491a47154769174969276a475a76591a47154769174517496a475a76591a47154769174517496a475a765715476917451749671547691749672a5a7657154a791769174517496715476917451749671547691a9617451425182a6a26571652165916486546152 4 5 (162524551325042) box36647_12_gram817 box36647_12_gram818
private theorem box36647_12_gram816_checked : box36647_12_gram816.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram810_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram816_run box36647_12_gram816_left_eq box36647_12_gram816_right_eq box36647_12_gram817_checked box36647_12_gram818_checked

def box36647_12_gram810 : Tree 11 := .split 14 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864 5 6 (75534551577465) box36647_12_gram811 box36647_12_gram816
private theorem box36647_12_gram810_checked : box36647_12_gram810.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram802_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram810_run box36647_12_gram810_left_eq box36647_12_gram810_right_eq box36647_12_gram811_checked box36647_12_gram816_checked

def box36647_12_gram802 : Tree 11 := .split 7 0x4051504191547154745140515041 4 6 (-174951694146126) box36647_12_gram803 box36647_12_gram810
private theorem box36647_12_gram802_checked : box36647_12_gram802.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram801_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram802_run box36647_12_gram802_left_eq box36647_12_gram802_right_eq box36647_12_gram803_checked box36647_12_gram810_checked

private def box36647_12_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram801_right.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694a9648654915481547154a45174519541))).map Grid.toRows)
private def box36647_12_gram819_run0 : Option (Grid 11) := box36647_12_gram819_run0Rows.map Grid.ofRows
private theorem box36647_12_gram819_run0_eq : (box36647_12_gram801_right.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694a9648654915481547154a45174519541)) = box36647_12_gram819_run0 := by decide +kernel

private def box36647_12_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run0.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694))).map Grid.toRows)
private def box36647_12_gram819_run8 : Option (Grid 11) := box36647_12_gram819_run8Rows.map Grid.ofRows
private theorem box36647_12_gram819_run8_eq : (box36647_12_gram819_run0.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694)) = box36647_12_gram819_run8 := by decide +kernel

private def box36647_12_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run8.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a98661849864715461527451))).map Grid.toRows)
private def box36647_12_gram819_run16 : Option (Grid 11) := box36647_12_gram819_run16Rows.map Grid.ofRows
private theorem box36647_12_gram819_run16_eq : (box36647_12_gram819_run8.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a98661849864715461527451)) = box36647_12_gram819_run16 := by decide +kernel

private def box36647_12_gram819_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run16.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a9617451))).map Grid.toRows)
private def box36647_12_gram819_run24 : Option (Grid 11) := box36647_12_gram819_run24Rows.map Grid.ofRows
private theorem box36647_12_gram819_run24_eq : (box36647_12_gram819_run16.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a9617451)) = box36647_12_gram819_run24 := by decide +kernel

private def box36647_12_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run24.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a9617451))).map Grid.toRows)
private def box36647_12_gram819_run32 : Option (Grid 11) := box36647_12_gram819_run32Rows.map Grid.ofRows
private theorem box36647_12_gram819_run32_eq : (box36647_12_gram819_run24.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a9617451)) = box36647_12_gram819_run32 := by decide +kernel

private def box36647_12_gram819_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run32.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a9))).map Grid.toRows)
private def box36647_12_gram819_run40 : Option (Grid 11) := box36647_12_gram819_run40Rows.map Grid.ofRows
private theorem box36647_12_gram819_run40_eq : (box36647_12_gram819_run32.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a9)) = box36647_12_gram819_run40 := by decide +kernel

private def box36647_12_gram819_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run40.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a97496))).map Grid.toRows)
private def box36647_12_gram819_run48 : Option (Grid 11) := box36647_12_gram819_run48Rows.map Grid.ofRows
private theorem box36647_12_gram819_run48_eq : (box36647_12_gram819_run40.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a97496)) = box36647_12_gram819_run48 := by decide +kernel

private def box36647_12_gram819_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run48.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4))).map Grid.toRows)
private def box36647_12_gram819_run56 : Option (Grid 11) := box36647_12_gram819_run56Rows.map Grid.ofRows
private theorem box36647_12_gram819_run56_eq : (box36647_12_gram819_run48.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4)) = box36647_12_gram819_run56 := by decide +kernel

private def box36647_12_gram819_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run56.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496))).map Grid.toRows)
private def box36647_12_gram819_run64 : Option (Grid 11) := box36647_12_gram819_run64Rows.map Grid.ofRows
private theorem box36647_12_gram819_run64_eq : (box36647_12_gram819_run56.bind (run row36647Orientation.signs 8 0x64a981a9618498647154a961745164a97496)) = box36647_12_gram819_run64 := by decide +kernel

private def box36647_12_gram819_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_run64.bind (run row36647Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box36647_12_gram819_run72 : Option (Grid 11) := box36647_12_gram819_run72Rows.map Grid.ofRows
private theorem box36647_12_gram819_run72_eq : (box36647_12_gram819_run64.bind (run row36647Orientation.signs 1 0x64a9)) = box36647_12_gram819_run72 := by decide +kernel

private theorem box36647_12_gram819_run : box36647_12_gram801_right.bind (run row36647Orientation.signs 73 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694a9648654915481547154a45174519541) = box36647_12_gram819_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694a9648654915481547154a45174519541 box36647_12_gram819_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694 box36647_12_gram819_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a98661849864715461527451 box36647_12_gram819_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a9617451 box36647_12_gram819_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a9617451 box36647_12_gram819_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a9 box36647_12_gram819_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a97496 box36647_12_gram819_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4 box36647_12_gram819_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x64a981a9618498647154a961745164a97496 box36647_12_gram819_run64_eq (box36647_12_gram819_run72_eq)))))))))

private def box36647_12_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram819_run72 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram819_left : Option (Grid 11) := box36647_12_gram819_leftRows.map Grid.ofRows
private theorem box36647_12_gram819_left_eq : splitChild? row36647Orientation.signs box36647_12_gram819_run72 0 0 5 6 (75534551577465) false = box36647_12_gram819_left := by decide +kernel

private def box36647_12_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram819_run72 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram819_right : Option (Grid 11) := box36647_12_gram819_rightRows.map Grid.ofRows
private theorem box36647_12_gram819_right_eq : splitChild? row36647Orientation.signs box36647_12_gram819_run72 0 0 5 6 (75534551577465) true = box36647_12_gram819_right := by decide +kernel

private def box36647_12_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_left.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265716521656184986461527691a9618541))).map Grid.toRows)
private def box36647_12_gram820_run0 : Option (Grid 11) := box36647_12_gram820_run0Rows.map Grid.ofRows
private theorem box36647_12_gram820_run0_eq : (box36647_12_gram819_left.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265716521656184986461527691a9618541)) = box36647_12_gram820_run0 := by decide +kernel

private def box36647_12_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run0.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265))).map Grid.toRows)
private def box36647_12_gram820_run8 : Option (Grid 11) := box36647_12_gram820_run8Rows.map Grid.ofRows
private theorem box36647_12_gram820_run8_eq : (box36647_12_gram820_run0.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265)) = box36647_12_gram820_run8 := by decide +kernel

private def box36647_12_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run8.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a96174514251))).map Grid.toRows)
private def box36647_12_gram820_run16 : Option (Grid 11) := box36647_12_gram820_run16Rows.map Grid.ofRows
private theorem box36647_12_gram820_run16_eq : (box36647_12_gram820_run8.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a96174514251)) = box36647_12_gram820_run16 := by decide +kernel

private def box36647_12_gram820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run16.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765))).map Grid.toRows)
private def box36647_12_gram820_run24 : Option (Grid 11) := box36647_12_gram820_run24Rows.map Grid.ofRows
private theorem box36647_12_gram820_run24_eq : (box36647_12_gram820_run16.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765)) = box36647_12_gram820_run24 := by decide +kernel

private def box36647_12_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run24.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691))).map Grid.toRows)
private def box36647_12_gram820_run32 : Option (Grid 11) := box36647_12_gram820_run32Rows.map Grid.ofRows
private theorem box36647_12_gram820_run32_eq : (box36647_12_gram820_run24.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691)) = box36647_12_gram820_run32 := by decide +kernel

private def box36647_12_gram820_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run32.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a46184637276913210))).map Grid.toRows)
private def box36647_12_gram820_run40 : Option (Grid 11) := box36647_12_gram820_run40Rows.map Grid.ofRows
private theorem box36647_12_gram820_run40_eq : (box36647_12_gram820_run32.bind (run row36647Orientation.signs 8 0x319693769176768563856372873276918541312032105376317663857165216591a46184637276913210)) = box36647_12_gram820_run40 := by decide +kernel

private def box36647_12_gram820_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run40.bind (run row36647Orientation.signs 8 0x3196937691767685638563728732769185413120321053763176))).map Grid.toRows)
private def box36647_12_gram820_run48 : Option (Grid 11) := box36647_12_gram820_run48Rows.map Grid.ofRows
private theorem box36647_12_gram820_run48_eq : (box36647_12_gram820_run40.bind (run row36647Orientation.signs 8 0x3196937691767685638563728732769185413120321053763176)) = box36647_12_gram820_run48 := by decide +kernel

private def box36647_12_gram820_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram820_run48.bind (run row36647Orientation.signs 5 0x31969376917676856385))).map Grid.toRows)
private def box36647_12_gram820_run56 : Option (Grid 11) := box36647_12_gram820_run56Rows.map Grid.ofRows
private theorem box36647_12_gram820_run56_eq : (box36647_12_gram820_run48.bind (run row36647Orientation.signs 5 0x31969376917676856385)) = box36647_12_gram820_run56 := by decide +kernel

private theorem box36647_12_gram820_run : box36647_12_gram819_left.bind (run row36647Orientation.signs 61 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265716521656184986461527691a9618541) = box36647_12_gram820_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265716521656184986461527691a9618541 box36647_12_gram820_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265 box36647_12_gram820_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a96174514251 box36647_12_gram820_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765 box36647_12_gram820_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691 box36647_12_gram820_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x319693769176768563856372873276918541312032105376317663857165216591a46184637276913210 box36647_12_gram820_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x3196937691767685638563728732769185413120321053763176 box36647_12_gram820_run48_eq (box36647_12_gram820_run56_eq)))))))

def box36647_12_gram820 : Tree 11 := .close 61 0x319693769176768563856372873276918541312032105376317663857165216591a4618463727691321064a981a953763176a475716561847691745164a963a85387a3856385a4758765716561848742a7917691a961745142518541312064a981a9538782a68765a265716521656184986461527691a9618541
private theorem box36647_12_gram820_checked : box36647_12_gram820.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram819_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram820_run (by decide +kernel)

private def box36647_12_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram819_right.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a2652165859495846184985486546152a791769195618541))).map Grid.toRows)
private def box36647_12_gram821_run0 : Option (Grid 11) := box36647_12_gram821_run0Rows.map Grid.ofRows
private theorem box36647_12_gram821_run0_eq : (box36647_12_gram819_right.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a2652165859495846184985486546152a791769195618541)) = box36647_12_gram821_run0 := by decide +kernel

private def box36647_12_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram821_run0.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a265216585949584))).map Grid.toRows)
private def box36647_12_gram821_run8 : Option (Grid 11) := box36647_12_gram821_run8Rows.map Grid.ofRows
private theorem box36647_12_gram821_run8_eq : (box36647_12_gram821_run0.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a265216585949584)) = box36647_12_gram821_run8 := by decide +kernel

private def box36647_12_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram821_run8.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a385))).map Grid.toRows)
private def box36647_12_gram821_run16 : Option (Grid 11) := box36647_12_gram821_run16Rows.map Grid.ofRows
private theorem box36647_12_gram821_run16_eq : (box36647_12_gram821_run8.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a385)) = box36647_12_gram821_run16 := by decide +kernel

private def box36647_12_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram821_run16.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561))).map Grid.toRows)
private def box36647_12_gram821_run24 : Option (Grid 11) := box36647_12_gram821_run24Rows.map Grid.ofRows
private theorem box36647_12_gram821_run24_eq : (box36647_12_gram821_run16.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561)) = box36647_12_gram821_run24 := by decide +kernel

private def box36647_12_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram821_run24.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a85397))).map Grid.toRows)
private def box36647_12_gram821_run32 : Option (Grid 11) := box36647_12_gram821_run32Rows.map Grid.ofRows
private theorem box36647_12_gram821_run32_eq : (box36647_12_gram821_run24.bind (run row36647Orientation.signs 8 0xa8636372a36263527691321063a85397)) = box36647_12_gram821_run32 := by decide +kernel

private theorem box36647_12_gram821_run : box36647_12_gram819_right.bind (run row36647Orientation.signs 40 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a2652165859495846184985486546152a791769195618541) = box36647_12_gram821_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a2652165859495846184985486546152a791769195618541 box36647_12_gram821_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a265216585949584 box36647_12_gram821_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a385 box36647_12_gram821_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa8636372a36263527691321063a853973176719591a495846184986476919561 box36647_12_gram821_run24_eq (box36647_12_gram821_run32_eq))))

def box36647_12_gram821 : Tree 11 := .close 40 0xa8636372a36263527691321063a853973176719591a495846184986476919561a3619361312064a963a872a57195a3856385a475a7657465a2652165859495846184985486546152a791769195618541
private theorem box36647_12_gram821_checked : box36647_12_gram821.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram819_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram821_run (by decide +kernel)

def box36647_12_gram819 : Tree 11 := .split 73 0x64a981a9618498647154a961745164a97496618471547691a961745164a9749691a4618471547691a961745164a981a9749691a46184986461527691a96164a981a921a991a46184986471546152a961745164a981a921a991a461847154a961745164a981a9a9866184986471546152745164a981a921a9a986927698a491a47694a9648654915481547154a45174519541 5 6 (75534551577465) box36647_12_gram820 box36647_12_gram821
private theorem box36647_12_gram819_checked : box36647_12_gram819.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram801_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram819_run box36647_12_gram819_left_eq box36647_12_gram819_right_eq box36647_12_gram820_checked box36647_12_gram821_checked

def box36647_12_gram801 : Tree 11 := .split 1 0xa265 4 5 (174951694146125) box36647_12_gram802 box36647_12_gram819
theorem box36647_12_gram801_checked : box36647_12_gram801.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram795_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram801_run box36647_12_gram801_left_eq box36647_12_gram801_right_eq box36647_12_gram802_checked box36647_12_gram819_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
