module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box1373_2_start : Option (Grid 12) := box1373_2_startRows.map Grid.ofRows
private theorem box1373_2_start_eq : (some (angleStart row1373Pattern row1373Cuts (204526754952379, 204896190859312))) = box1373_2_start := by decide +kernel

private def box1373_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_start.bind (run row1373Orientation.signs 7 0x65a8a285a865826565a8a8656582))).map Grid.toRows)
private def box1373_2_gram0_run0 : Option (Grid 12) := box1373_2_gram0_run0Rows.map Grid.ofRows
private theorem box1373_2_gram0_run0_eq : (box1373_2_start.bind (run row1373Orientation.signs 7 0x65a8a285a865826565a8a8656582)) = box1373_2_gram0_run0 := by decide +kernel

private theorem box1373_2_gram0_run : box1373_2_start.bind (run row1373Orientation.signs 7 0x65a8a285a865826565a8a8656582) = box1373_2_gram0_run0 :=
  box1373_2_gram0_run0_eq

private def box1373_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram0_run0 0 0 0 5 (110324860391599) false).map Grid.toRows)
private def box1373_2_gram0_left : Option (Grid 12) := box1373_2_gram0_leftRows.map Grid.ofRows
private theorem box1373_2_gram0_left_eq : splitChild? row1373Orientation.signs box1373_2_gram0_run0 0 0 0 5 (110324860391599) false = box1373_2_gram0_left := by decide +kernel

private def box1373_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram0_run0 0 0 0 5 (110324860391599) true).map Grid.toRows)
private def box1373_2_gram0_right : Option (Grid 12) := box1373_2_gram0_rightRows.map Grid.ofRows
private theorem box1373_2_gram0_right_eq : splitChild? row1373Orientation.signs box1373_2_gram0_run0 0 0 0 5 (110324860391599) true = box1373_2_gram0_right := by decide +kernel

private def box1373_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram0_left.bind (run row1373Orientation.signs 4 0x7120a86582652150))).map Grid.toRows)
private def box1373_2_gram1_run0 : Option (Grid 12) := box1373_2_gram1_run0Rows.map Grid.ofRows
private theorem box1373_2_gram1_run0_eq : (box1373_2_gram0_left.bind (run row1373Orientation.signs 4 0x7120a86582652150)) = box1373_2_gram1_run0 := by decide +kernel

private theorem box1373_2_gram1_run : box1373_2_gram0_left.bind (run row1373Orientation.signs 4 0x7120a86582652150) = box1373_2_gram1_run0 :=
  box1373_2_gram1_run0_eq

private def box1373_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram1_run0 0 0 3 5 (-113498243421714) false).map Grid.toRows)
private def box1373_2_gram1_left : Option (Grid 12) := box1373_2_gram1_leftRows.map Grid.ofRows
private theorem box1373_2_gram1_left_eq : splitChild? row1373Orientation.signs box1373_2_gram1_run0 0 0 3 5 (-113498243421714) false = box1373_2_gram1_left := by decide +kernel

private def box1373_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram1_run0 0 0 3 5 (-113498243421714) true).map Grid.toRows)
private def box1373_2_gram1_right : Option (Grid 12) := box1373_2_gram1_rightRows.map Grid.ofRows
private theorem box1373_2_gram1_right_eq : splitChild? row1373Orientation.signs box1373_2_gram1_run0 0 0 3 5 (-113498243421714) true = box1373_2_gram1_right := by decide +kernel

private def box1373_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram1_left.bind (run row1373Orientation.signs 3 0x40313175a365))).map Grid.toRows)
private def box1373_2_gram2_run0 : Option (Grid 12) := box1373_2_gram2_run0Rows.map Grid.ofRows
private theorem box1373_2_gram2_run0_eq : (box1373_2_gram1_left.bind (run row1373Orientation.signs 3 0x40313175a365)) = box1373_2_gram2_run0 := by decide +kernel

private theorem box1373_2_gram2_run : box1373_2_gram1_left.bind (run row1373Orientation.signs 3 0x40313175a365) = box1373_2_gram2_run0 :=
  box1373_2_gram2_run0_eq

private def box1373_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram2_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box1373_2_gram2_left : Option (Grid 12) := box1373_2_gram2_leftRows.map Grid.ofRows
private theorem box1373_2_gram2_left_eq : splitChild? row1373Orientation.signs box1373_2_gram2_run0 0 0 0 5 (63039195157742) false = box1373_2_gram2_left := by decide +kernel

private def box1373_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram2_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box1373_2_gram2_right : Option (Grid 12) := box1373_2_gram2_rightRows.map Grid.ofRows
private theorem box1373_2_gram2_right_eq : splitChild? row1373Orientation.signs box1373_2_gram2_run0 0 0 0 5 (63039195157742) true = box1373_2_gram2_right := by decide +kernel

private def box1373_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram2_left.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120317560536481536184315021715031502150643071206120a063605350212150))).map Grid.toRows)
private def box1373_2_gram3_run0 : Option (Grid 12) := box1373_2_gram3_run0Rows.map Grid.ofRows
private theorem box1373_2_gram3_run0_eq : (box1373_2_gram2_left.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120317560536481536184315021715031502150643071206120a063605350212150)) = box1373_2_gram3_run0 := by decide +kernel

private def box1373_2_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run0.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a06561536053645165315431403150212150612031756053648153618431502171503150))).map Grid.toRows)
private def box1373_2_gram3_run8 : Option (Grid 12) := box1373_2_gram3_run8Rows.map Grid.ofRows
private theorem box1373_2_gram3_run8_eq : (box1373_2_gram3_run0.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a06561536053645165315431403150212150612031756053648153618431502171503150)) = box1373_2_gram3_run8 := by decide +kernel

private def box1373_2_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run8.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120))).map Grid.toRows)
private def box1373_2_gram3_run16 : Option (Grid 12) := box1373_2_gram3_run16Rows.map Grid.ofRows
private theorem box1373_2_gram3_run16_eq : (box1373_2_gram3_run8.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120)) = box1373_2_gram3_run16 := by decide +kernel

private def box1373_2_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run16.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a0656153))).map Grid.toRows)
private def box1373_2_gram3_run24 : Option (Grid 12) := box1373_2_gram3_run24Rows.map Grid.ofRows
private theorem box1373_2_gram3_run24_eq : (box1373_2_gram3_run16.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a0656153)) = box1373_2_gram3_run24 := by decide +kernel

private def box1373_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run24.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a450))).map Grid.toRows)
private def box1373_2_gram3_run32 : Option (Grid 12) := box1373_2_gram3_run32Rows.map Grid.ofRows
private theorem box1373_2_gram3_run32_eq : (box1373_2_gram3_run24.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a450)) = box1373_2_gram3_run32 := by decide +kernel

private def box1373_2_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run32.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a174))).map Grid.toRows)
private def box1373_2_gram3_run40 : Option (Grid 12) := box1373_2_gram3_run40Rows.map Grid.ofRows
private theorem box1373_2_gram3_run40_eq : (box1373_2_gram3_run32.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a174)) = box1373_2_gram3_run40 := by decide +kernel

private def box1373_2_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run40.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021))).map Grid.toRows)
private def box1373_2_gram3_run48 : Option (Grid 12) := box1373_2_gram3_run48Rows.map Grid.ofRows
private theorem box1373_2_gram3_run48_eq : (box1373_2_gram3_run40.bind (run row1373Orientation.signs 8 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021)) = box1373_2_gram3_run48 := by decide +kernel

private def box1373_2_gram3_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram3_run48.bind (run row1373Orientation.signs 6 0x3062605265a1a150a065a174))).map Grid.toRows)
private def box1373_2_gram3_run56 : Option (Grid 12) := box1373_2_gram3_run56Rows.map Grid.ofRows
private theorem box1373_2_gram3_run56_eq : (box1373_2_gram3_run48.bind (run row1373Orientation.signs 6 0x3062605265a1a150a065a174)) = box1373_2_gram3_run56 := by decide +kernel

private theorem box1373_2_gram3_run : box1373_2_gram2_left.bind (run row1373Orientation.signs 62 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120317560536481536184315021715031502150643071206120a063605350212150) = box1373_2_gram3_run56 :=
  run_from_eq row1373Orientation.signs 8 54 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120317560536481536184315021715031502150643071206120a063605350212150 box1373_2_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 46 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a06561536053645165315431403150212150612031756053648153618431502171503150 box1373_2_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 38 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120 box1373_2_gram3_run16_eq (run_from_eq row1373Orientation.signs 8 30 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a0656153 box1373_2_gram3_run24_eq (run_from_eq row1373Orientation.signs 8 22 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a450 box1373_2_gram3_run32_eq (run_from_eq row1373Orientation.signs 8 14 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a174 box1373_2_gram3_run40_eq (run_from_eq row1373Orientation.signs 8 6 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021 box1373_2_gram3_run48_eq (box1373_2_gram3_run56_eq)))))))

def box1373_2_gram3 : Tree 12 := .close 62 0x3062605265a1a150a065a174a1636153a052a381a861a25165315021a45021506120a18681753175a865a1748753603254715361873165315021a45032507150215061205486a075a065615360536451653154314031502121506120317560536481536184315021715031502150643071206120a063605350212150
private theorem box1373_2_gram3_checked : box1373_2_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_2_gram3_run (by decide +kernel)

private def box1373_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram2_right.bind (run row1373Orientation.signs 6 0x648184316120643061536053))).map Grid.toRows)
private def box1373_2_gram4_run0 : Option (Grid 12) := box1373_2_gram4_run0Rows.map Grid.ofRows
private theorem box1373_2_gram4_run0_eq : (box1373_2_gram2_right.bind (run row1373Orientation.signs 6 0x648184316120643061536053)) = box1373_2_gram4_run0 := by decide +kernel

private theorem box1373_2_gram4_run : box1373_2_gram2_right.bind (run row1373Orientation.signs 6 0x648184316120643061536053) = box1373_2_gram4_run0 :=
  box1373_2_gram4_run0_eq

private def box1373_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram4_run0 0 0 3 5 (-141609432732483) false).map Grid.toRows)
private def box1373_2_gram4_left : Option (Grid 12) := box1373_2_gram4_leftRows.map Grid.ofRows
private theorem box1373_2_gram4_left_eq : splitChild? row1373Orientation.signs box1373_2_gram4_run0 0 0 3 5 (-141609432732483) false = box1373_2_gram4_left := by decide +kernel

private def box1373_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram4_run0 0 0 3 5 (-141609432732483) true).map Grid.toRows)
private def box1373_2_gram4_right : Option (Grid 12) := box1373_2_gram4_rightRows.map Grid.ofRows
private theorem box1373_2_gram4_right_eq : splitChild? row1373Orientation.signs box1373_2_gram4_run0 0 0 3 5 (-141609432732483) true = box1373_2_gram4_right := by decide +kernel

private def box1373_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram4_left.bind (run row1373Orientation.signs 1 0x6053))).map Grid.toRows)
private def box1373_2_gram5_run0 : Option (Grid 12) := box1373_2_gram5_run0Rows.map Grid.ofRows
private theorem box1373_2_gram5_run0_eq : (box1373_2_gram4_left.bind (run row1373Orientation.signs 1 0x6053)) = box1373_2_gram5_run0 := by decide +kernel

private theorem box1373_2_gram5_run : box1373_2_gram4_left.bind (run row1373Orientation.signs 1 0x6053) = box1373_2_gram5_run0 :=
  box1373_2_gram5_run0_eq

def box1373_2_gram5 : Tree 12 := .close 1 0x6053
private theorem box1373_2_gram5_checked : box1373_2_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box1373_2_gram5_run (by decide +kernel)

private def box1373_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram4_right.bind (run row1373Orientation.signs 8 0x406364a7a45054867685a865a06571836451653154314031316565313165a06365317620612087536053))).map Grid.toRows)
private def box1373_2_gram6_run0 : Option (Grid 12) := box1373_2_gram6_run0Rows.map Grid.ofRows
private theorem box1373_2_gram6_run0_eq : (box1373_2_gram4_right.bind (run row1373Orientation.signs 8 0x406364a7a45054867685a865a06571836451653154314031316565313165a06365317620612087536053)) = box1373_2_gram6_run0 := by decide +kernel

private def box1373_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram6_run0.bind (run row1373Orientation.signs 8 0x406364a7a45054867685a865a065718364516531543140313165))).map Grid.toRows)
private def box1373_2_gram6_run8 : Option (Grid 12) := box1373_2_gram6_run8Rows.map Grid.ofRows
private theorem box1373_2_gram6_run8_eq : (box1373_2_gram6_run0.bind (run row1373Orientation.signs 8 0x406364a7a45054867685a865a065718364516531543140313165)) = box1373_2_gram6_run8 := by decide +kernel

private def box1373_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram6_run8.bind (run row1373Orientation.signs 5 0x406364a7a45054867685))).map Grid.toRows)
private def box1373_2_gram6_run16 : Option (Grid 12) := box1373_2_gram6_run16Rows.map Grid.ofRows
private theorem box1373_2_gram6_run16_eq : (box1373_2_gram6_run8.bind (run row1373Orientation.signs 5 0x406364a7a45054867685)) = box1373_2_gram6_run16 := by decide +kernel

private theorem box1373_2_gram6_run : box1373_2_gram4_right.bind (run row1373Orientation.signs 21 0x406364a7a45054867685a865a06571836451653154314031316565313165a06365317620612087536053) = box1373_2_gram6_run16 :=
  run_from_eq row1373Orientation.signs 8 13 0x406364a7a45054867685a865a06571836451653154314031316565313165a06365317620612087536053 box1373_2_gram6_run0_eq (run_from_eq row1373Orientation.signs 8 5 0x406364a7a45054867685a865a065718364516531543140313165 box1373_2_gram6_run8_eq (box1373_2_gram6_run16_eq))

private def box1373_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram6_run16 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box1373_2_gram6_left : Option (Grid 12) := box1373_2_gram6_leftRows.map Grid.ofRows
private theorem box1373_2_gram6_left_eq : splitChild? row1373Orientation.signs box1373_2_gram6_run16 0 0 0 5 (86682027774670) false = box1373_2_gram6_left := by decide +kernel

private def box1373_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram6_run16 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box1373_2_gram6_right : Option (Grid 12) := box1373_2_gram6_rightRows.map Grid.ofRows
private theorem box1373_2_gram6_right_eq : splitChild? row1373Orientation.signs box1373_2_gram6_run16 0 0 0 5 (86682027774670) true = box1373_2_gram6_right := by decide +kernel

private def box1373_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram6_left.bind (run row1373Orientation.signs 8 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170a4507150712064a7a075a065a4502150))).map Grid.toRows)
private def box1373_2_gram7_run0 : Option (Grid 12) := box1373_2_gram7_run0Rows.map Grid.ofRows
private theorem box1373_2_gram7_run0_eq : (box1373_2_gram6_left.bind (run row1373Orientation.signs 8 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170a4507150712064a7a075a065a4502150)) = box1373_2_gram7_run0 := by decide +kernel

private def box1373_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram7_run0.bind (run row1373Orientation.signs 8 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170))).map Grid.toRows)
private def box1373_2_gram7_run8 : Option (Grid 12) := box1373_2_gram7_run8Rows.map Grid.ofRows
private theorem box1373_2_gram7_run8_eq : (box1373_2_gram7_run0.bind (run row1373Orientation.signs 8 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170)) = box1373_2_gram7_run8 := by decide +kernel

private def box1373_2_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram7_run8.bind (run row1373Orientation.signs 8 0x605265a1a150a065a1747183a0516531))).map Grid.toRows)
private def box1373_2_gram7_run16 : Option (Grid 12) := box1373_2_gram7_run16Rows.map Grid.ofRows
private theorem box1373_2_gram7_run16_eq : (box1373_2_gram7_run8.bind (run row1373Orientation.signs 8 0x605265a1a150a065a1747183a0516531)) = box1373_2_gram7_run16 := by decide +kernel

private theorem box1373_2_gram7_run : box1373_2_gram6_left.bind (run row1373Orientation.signs 24 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170a4507150712064a7a075a065a4502150) = box1373_2_gram7_run16 :=
  run_from_eq row1373Orientation.signs 8 16 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170a4507150712064a7a075a065a4502150 box1373_2_gram7_run0_eq (run_from_eq row1373Orientation.signs 8 8 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170 box1373_2_gram7_run8_eq (box1373_2_gram7_run16_eq))

def box1373_2_gram7 : Tree 12 := .close 24 0x605265a1a150a065a1747183a0516531a4505410a18681753175a1744063a170a4507150712064a7a075a065a4502150
private theorem box1373_2_gram7_checked : box1373_2_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box1373_2_gram7_run (by decide +kernel)

private def box1373_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram6_right.bind (run row1373Orientation.signs 8 0xa540541040a7a065a084a05380536053405184315470a45065305410))).map Grid.toRows)
private def box1373_2_gram8_run0 : Option (Grid 12) := box1373_2_gram8_run0Rows.map Grid.ofRows
private theorem box1373_2_gram8_run0_eq : (box1373_2_gram6_right.bind (run row1373Orientation.signs 8 0xa540541040a7a065a084a05380536053405184315470a45065305410)) = box1373_2_gram8_run0 := by decide +kernel

private def box1373_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram8_run0.bind (run row1373Orientation.signs 6 0xa540541040a7a065a084a053))).map Grid.toRows)
private def box1373_2_gram8_run8 : Option (Grid 12) := box1373_2_gram8_run8Rows.map Grid.ofRows
private theorem box1373_2_gram8_run8_eq : (box1373_2_gram8_run0.bind (run row1373Orientation.signs 6 0xa540541040a7a065a084a053)) = box1373_2_gram8_run8 := by decide +kernel

private theorem box1373_2_gram8_run : box1373_2_gram6_right.bind (run row1373Orientation.signs 14 0xa540541040a7a065a084a05380536053405184315470a45065305410) = box1373_2_gram8_run8 :=
  run_from_eq row1373Orientation.signs 8 6 0xa540541040a7a065a084a05380536053405184315470a45065305410 box1373_2_gram8_run0_eq (box1373_2_gram8_run8_eq)

def box1373_2_gram8 : Tree 12 := .close 14 0xa540541040a7a065a084a05380536053405184315470a45065305410
private theorem box1373_2_gram8_checked : box1373_2_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box1373_2_gram8_run (by decide +kernel)

def box1373_2_gram6 : Tree 12 := .split 21 0x406364a7a45054867685a865a06571836451653154314031316565313165a06365317620612087536053 0 5 (86682027774670) box1373_2_gram7 box1373_2_gram8
private theorem box1373_2_gram6_checked : box1373_2_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box1373_2_gram6_run box1373_2_gram6_left_eq box1373_2_gram6_right_eq box1373_2_gram7_checked box1373_2_gram8_checked

def box1373_2_gram4 : Tree 12 := .split 6 0x648184316120643061536053 3 5 (-141609432732483) box1373_2_gram5 box1373_2_gram6
private theorem box1373_2_gram4_checked : box1373_2_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box1373_2_gram4_run box1373_2_gram4_left_eq box1373_2_gram4_right_eq box1373_2_gram5_checked box1373_2_gram6_checked

def box1373_2_gram2 : Tree 12 := .split 3 0x40313175a365 0 5 (63039195157742) box1373_2_gram3 box1373_2_gram4
private theorem box1373_2_gram2_checked : box1373_2_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_2_gram2_run box1373_2_gram2_left_eq box1373_2_gram2_right_eq box1373_2_gram3_checked box1373_2_gram4_checked

private def box1373_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram1_right.bind (run row1373Orientation.signs 6 0x54738753a385a37553845473))).map Grid.toRows)
private def box1373_2_gram9_run0 : Option (Grid 12) := box1373_2_gram9_run0Rows.map Grid.ofRows
private theorem box1373_2_gram9_run0_eq : (box1373_2_gram1_right.bind (run row1373Orientation.signs 6 0x54738753a385a37553845473)) = box1373_2_gram9_run0 := by decide +kernel

private theorem box1373_2_gram9_run : box1373_2_gram1_right.bind (run row1373Orientation.signs 6 0x54738753a385a37553845473) = box1373_2_gram9_run0 :=
  box1373_2_gram9_run0_eq

private def box1373_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram9_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box1373_2_gram9_left : Option (Grid 12) := box1373_2_gram9_leftRows.map Grid.ofRows
private theorem box1373_2_gram9_left_eq : splitChild? row1373Orientation.signs box1373_2_gram9_run0 0 0 0 5 (63039195157742) false = box1373_2_gram9_left := by decide +kernel

private def box1373_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram9_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box1373_2_gram9_right : Option (Grid 12) := box1373_2_gram9_rightRows.map Grid.ofRows
private theorem box1373_2_gram9_right_eq : splitChild? row1373Orientation.signs box1373_2_gram9_run0 0 0 0 5 (63039195157742) true = box1373_2_gram9_right := by decide +kernel

private def box1373_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram9_left.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a4535471502171502150502121505021215050212150502121505021215050212150807550212150))).map Grid.toRows)
private def box1373_2_gram10_run0 : Option (Grid 12) := box1373_2_gram10_run0Rows.map Grid.ofRows
private theorem box1373_2_gram10_run0_eq : (box1373_2_gram9_left.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a4535471502171502150502121505021215050212150502121505021215050212150807550212150)) = box1373_2_gram10_run0 := by decide +kernel

private def box1373_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_run0.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a45354715021715021505021215050212150502121505021))).map Grid.toRows)
private def box1373_2_gram10_run8 : Option (Grid 12) := box1373_2_gram10_run8Rows.map Grid.ofRows
private theorem box1373_2_gram10_run8_eq : (box1373_2_gram10_run0.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a45354715021715021505021215050212150502121505021)) = box1373_2_gram10_run8 := by decide +kernel

private def box1373_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_run8.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a453547150217150))).map Grid.toRows)
private def box1373_2_gram10_run16 : Option (Grid 12) := box1373_2_gram10_run16Rows.map Grid.ofRows
private theorem box1373_2_gram10_run16_eq : (box1373_2_gram10_run8.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a453547150217150)) = box1373_2_gram10_run16 := by decide +kernel

private def box1373_2_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_run16.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281))).map Grid.toRows)
private def box1373_2_gram10_run24 : Option (Grid 12) := box1373_2_gram10_run24Rows.map Grid.ofRows
private theorem box1373_2_gram10_run24_eq : (box1373_2_gram10_run16.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281)) = box1373_2_gram10_run24 := by decide +kernel

private def box1373_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_run24.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174))).map Grid.toRows)
private def box1373_2_gram10_run32 : Option (Grid 12) := box1373_2_gram10_run32Rows.map Grid.ofRows
private theorem box1373_2_gram10_run32_eq : (box1373_2_gram10_run24.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174)) = box1373_2_gram10_run32 := by decide +kernel

private def box1373_2_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_run32.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453))).map Grid.toRows)
private def box1373_2_gram10_run40 : Option (Grid 12) := box1373_2_gram10_run40Rows.map Grid.ofRows
private theorem box1373_2_gram10_run40_eq : (box1373_2_gram10_run32.bind (run row1373Orientation.signs 8 0x82a581753174a28150217150215082a58175a174a453)) = box1373_2_gram10_run40 := by decide +kernel

private def box1373_2_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_run40.bind (run row1373Orientation.signs 3 0x82a581753174))).map Grid.toRows)
private def box1373_2_gram10_run48 : Option (Grid 12) := box1373_2_gram10_run48Rows.map Grid.ofRows
private theorem box1373_2_gram10_run48_eq : (box1373_2_gram10_run40.bind (run row1373Orientation.signs 3 0x82a581753174)) = box1373_2_gram10_run48 := by decide +kernel

private theorem box1373_2_gram10_run : box1373_2_gram9_left.bind (run row1373Orientation.signs 51 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a4535471502171502150502121505021215050212150502121505021215050212150807550212150) = box1373_2_gram10_run48 :=
  run_from_eq row1373Orientation.signs 8 43 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a4535471502171502150502121505021215050212150502121505021215050212150807550212150 box1373_2_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 35 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a45354715021715021505021215050212150502121505021 box1373_2_gram10_run8_eq (run_from_eq row1373Orientation.signs 8 27 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a453547150217150 box1373_2_gram10_run16_eq (run_from_eq row1373Orientation.signs 8 19 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281 box1373_2_gram10_run24_eq (run_from_eq row1373Orientation.signs 8 11 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174 box1373_2_gram10_run32_eq (run_from_eq row1373Orientation.signs 8 3 0x82a581753174a28150217150215082a58175a174a453 box1373_2_gram10_run40_eq (box1373_2_gram10_run48_eq))))))

private def box1373_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram10_run48 0 0 3 5 (-71374771724228) false).map Grid.toRows)
private def box1373_2_gram10_left : Option (Grid 12) := box1373_2_gram10_leftRows.map Grid.ofRows
private theorem box1373_2_gram10_left_eq : splitChild? row1373Orientation.signs box1373_2_gram10_run48 0 0 3 5 (-71374771724228) false = box1373_2_gram10_left := by decide +kernel

private def box1373_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram10_run48 0 0 3 5 (-71374771724228) true).map Grid.toRows)
private def box1373_2_gram10_right : Option (Grid 12) := box1373_2_gram10_rightRows.map Grid.ofRows
private theorem box1373_2_gram10_right_eq : splitChild? row1373Orientation.signs box1373_2_gram10_run48 0 0 3 5 (-71374771724228) true = box1373_2_gram10_right := by decide +kernel

private def box1373_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_left.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753a4538053a28154718021502171502150))).map Grid.toRows)
private def box1373_2_gram11_run0 : Option (Grid 12) := box1373_2_gram11_run0Rows.map Grid.ofRows
private theorem box1373_2_gram11_run0_eq : (box1373_2_gram10_left.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753a4538053a28154718021502171502150)) = box1373_2_gram11_run0 := by decide +kernel

private def box1373_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram11_run0.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753))).map Grid.toRows)
private def box1373_2_gram11_run8 : Option (Grid 12) := box1373_2_gram11_run8Rows.map Grid.ofRows
private theorem box1373_2_gram11_run8_eq : (box1373_2_gram11_run0.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753)) = box1373_2_gram11_run8 := by decide +kernel

private def box1373_2_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram11_run8.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5))).map Grid.toRows)
private def box1373_2_gram11_run16 : Option (Grid 12) := box1373_2_gram11_run16Rows.map Grid.ofRows
private theorem box1373_2_gram11_run16_eq : (box1373_2_gram11_run8.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5)) = box1373_2_gram11_run16 := by decide +kernel

private def box1373_2_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram11_run16.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471))).map Grid.toRows)
private def box1373_2_gram11_run24 : Option (Grid 12) := box1373_2_gram11_run24Rows.map Grid.ofRows
private theorem box1373_2_gram11_run24_eq : (box1373_2_gram11_run16.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471)) = box1373_2_gram11_run24 := by decide +kernel

private def box1373_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram11_run24.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a054))).map Grid.toRows)
private def box1373_2_gram11_run32 : Option (Grid 12) := box1373_2_gram11_run32Rows.map Grid.ofRows
private theorem box1373_2_gram11_run32_eq : (box1373_2_gram11_run24.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a054)) = box1373_2_gram11_run32 := by decide +kernel

private def box1373_2_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram11_run32.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150))).map Grid.toRows)
private def box1373_2_gram11_run40 : Option (Grid 12) := box1373_2_gram11_run40Rows.map Grid.ofRows
private theorem box1373_2_gram11_run40_eq : (box1373_2_gram11_run32.bind (run row1373Orientation.signs 8 0x325032a6a354a453a281a351325154315021a870547082503150)) = box1373_2_gram11_run40 := by decide +kernel

private def box1373_2_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram11_run40.bind (run row1373Orientation.signs 5 0x325032a6a354a453a281))).map Grid.toRows)
private def box1373_2_gram11_run48 : Option (Grid 12) := box1373_2_gram11_run48Rows.map Grid.ofRows
private theorem box1373_2_gram11_run48_eq : (box1373_2_gram11_run40.bind (run row1373Orientation.signs 5 0x325032a6a354a453a281)) = box1373_2_gram11_run48 := by decide +kernel

private theorem box1373_2_gram11_run : box1373_2_gram10_left.bind (run row1373Orientation.signs 53 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753a4538053a28154718021502171502150) = box1373_2_gram11_run48 :=
  run_from_eq row1373Orientation.signs 8 45 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753a4538053a28154718021502171502150 box1373_2_gram11_run0_eq (run_from_eq row1373Orientation.signs 8 37 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753 box1373_2_gram11_run8_eq (run_from_eq row1373Orientation.signs 8 29 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5 box1373_2_gram11_run16_eq (run_from_eq row1373Orientation.signs 8 21 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471 box1373_2_gram11_run24_eq (run_from_eq row1373Orientation.signs 8 13 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a054 box1373_2_gram11_run32_eq (run_from_eq row1373Orientation.signs 8 5 0x325032a6a354a453a281a351325154315021a870547082503150 box1373_2_gram11_run40_eq (box1373_2_gram11_run48_eq))))))

def box1373_2_gram11 : Tree 12 := .close 53 0x325032a6a354a453a281a351325154315021a870547082503150215040a782a580a581753175a174a0547083a453a062a0526032a28140815471803140315021825071502150321082a5a875a37581753175a174708354738753a4538053a28154718021502171502150
private theorem box1373_2_gram11_checked : box1373_2_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box1373_2_gram11_run (by decide +kernel)

private def box1373_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram10_right.bind (run row1373Orientation.signs 8 0xa0545473a0636032a35132515431403131503210))).map Grid.toRows)
private def box1373_2_gram12_run0 : Option (Grid 12) := box1373_2_gram12_run0Rows.map Grid.ofRows
private theorem box1373_2_gram12_run0_eq : (box1373_2_gram10_right.bind (run row1373Orientation.signs 8 0xa0545473a0636032a35132515431403131503210)) = box1373_2_gram12_run0 := by decide +kernel

private def box1373_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram12_run0.bind (run row1373Orientation.signs 2 0xa0545473))).map Grid.toRows)
private def box1373_2_gram12_run8 : Option (Grid 12) := box1373_2_gram12_run8Rows.map Grid.ofRows
private theorem box1373_2_gram12_run8_eq : (box1373_2_gram12_run0.bind (run row1373Orientation.signs 2 0xa0545473)) = box1373_2_gram12_run8 := by decide +kernel

private theorem box1373_2_gram12_run : box1373_2_gram10_right.bind (run row1373Orientation.signs 10 0xa0545473a0636032a35132515431403131503210) = box1373_2_gram12_run8 :=
  run_from_eq row1373Orientation.signs 8 2 0xa0545473a0636032a35132515431403131503210 box1373_2_gram12_run0_eq (box1373_2_gram12_run8_eq)

def box1373_2_gram12 : Tree 12 := .close 10 0xa0545473a0636032a35132515431403131503210
private theorem box1373_2_gram12_checked : box1373_2_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box1373_2_gram12_run (by decide +kernel)

def box1373_2_gram10 : Tree 12 := .split 51 0x82a581753174a28150217150215082a58175a174a453a281547150217150215082a58175a174a453a281547150217150215082a5a281502121508175a174a4535471502171502150502121505021215050212150502121505021215050212150807550212150 3 5 (-71374771724228) box1373_2_gram11 box1373_2_gram12
private theorem box1373_2_gram10_checked : box1373_2_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box1373_2_gram10_run box1373_2_gram10_left_eq box1373_2_gram10_right_eq box1373_2_gram11_checked box1373_2_gram12_checked

private theorem box1373_2_gram13_run : box1373_2_gram9_right.bind (run row1373Orientation.signs 0 0x0) = box1373_2_gram9_right :=
  run_from_zero row1373Orientation.signs 0 box1373_2_gram9_right

private def box1373_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram9_right 0 0 3 5 (-71374771724228) false).map Grid.toRows)
private def box1373_2_gram13_left : Option (Grid 12) := box1373_2_gram13_leftRows.map Grid.ofRows
private theorem box1373_2_gram13_left_eq : splitChild? row1373Orientation.signs box1373_2_gram9_right 0 0 3 5 (-71374771724228) false = box1373_2_gram13_left := by decide +kernel

private def box1373_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram9_right 0 0 3 5 (-71374771724228) true).map Grid.toRows)
private def box1373_2_gram13_right : Option (Grid 12) := box1373_2_gram13_rightRows.map Grid.ofRows
private theorem box1373_2_gram13_right_eq : splitChild? row1373Orientation.signs box1373_2_gram9_right 0 0 3 5 (-71374771724228) true = box1373_2_gram13_right := by decide +kernel

private def box1373_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram13_left.bind (run row1373Orientation.signs 8 0x643064a7403176a8a48731848473547387536053))).map Grid.toRows)
private def box1373_2_gram14_run0 : Option (Grid 12) := box1373_2_gram14_run0Rows.map Grid.ofRows
private theorem box1373_2_gram14_run0_eq : (box1373_2_gram13_left.bind (run row1373Orientation.signs 8 0x643064a7403176a8a48731848473547387536053)) = box1373_2_gram14_run0 := by decide +kernel

private def box1373_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram14_run0.bind (run row1373Orientation.signs 2 0x643064a7))).map Grid.toRows)
private def box1373_2_gram14_run8 : Option (Grid 12) := box1373_2_gram14_run8Rows.map Grid.ofRows
private theorem box1373_2_gram14_run8_eq : (box1373_2_gram14_run0.bind (run row1373Orientation.signs 2 0x643064a7)) = box1373_2_gram14_run8 := by decide +kernel

private theorem box1373_2_gram14_run : box1373_2_gram13_left.bind (run row1373Orientation.signs 10 0x643064a7403176a8a48731848473547387536053) = box1373_2_gram14_run8 :=
  run_from_eq row1373Orientation.signs 8 2 0x643064a7403176a8a48731848473547387536053 box1373_2_gram14_run0_eq (box1373_2_gram14_run8_eq)

private def box1373_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram14_run8 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box1373_2_gram14_left : Option (Grid 12) := box1373_2_gram14_leftRows.map Grid.ofRows
private theorem box1373_2_gram14_left_eq : splitChild? row1373Orientation.signs box1373_2_gram14_run8 0 0 0 5 (86682027774670) false = box1373_2_gram14_left := by decide +kernel

private def box1373_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram14_run8 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box1373_2_gram14_right : Option (Grid 12) := box1373_2_gram14_rightRows.map Grid.ofRows
private theorem box1373_2_gram14_right_eq : splitChild? row1373Orientation.signs box1373_2_gram14_run8 0 0 0 5 (86682027774670) true = box1373_2_gram14_right := by decide +kernel

private def box1373_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram14_left.bind (run row1373Orientation.signs 3 0x715071202150))).map Grid.toRows)
private def box1373_2_gram15_run0 : Option (Grid 12) := box1373_2_gram15_run0Rows.map Grid.ofRows
private theorem box1373_2_gram15_run0_eq : (box1373_2_gram14_left.bind (run row1373Orientation.signs 3 0x715071202150)) = box1373_2_gram15_run0 := by decide +kernel

private theorem box1373_2_gram15_run : box1373_2_gram14_left.bind (run row1373Orientation.signs 3 0x715071202150) = box1373_2_gram15_run0 :=
  box1373_2_gram15_run0_eq

private def box1373_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram15_run0 0 0 3 5 (-92436507572971) false).map Grid.toRows)
private def box1373_2_gram15_left : Option (Grid 12) := box1373_2_gram15_leftRows.map Grid.ofRows
private theorem box1373_2_gram15_left_eq : splitChild? row1373Orientation.signs box1373_2_gram15_run0 0 0 3 5 (-92436507572971) false = box1373_2_gram15_left := by decide +kernel

private def box1373_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram15_run0 0 0 3 5 (-92436507572971) true).map Grid.toRows)
private def box1373_2_gram15_right : Option (Grid 12) := box1373_2_gram15_rightRows.map Grid.ofRows
private theorem box1373_2_gram15_right_eq : splitChild? row1373Orientation.signs box1373_2_gram15_run0 0 0 3 5 (-92436507572971) true = box1373_2_gram15_right := by decide +kernel

private def box1373_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram15_left.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a37581753175807584738753765361536053))).map Grid.toRows)
private def box1373_2_gram16_run0 : Option (Grid 12) := box1373_2_gram16_run0Rows.map Grid.ofRows
private theorem box1373_2_gram16_run0_eq : (box1373_2_gram15_left.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a37581753175807584738753765361536053)) = box1373_2_gram16_run0 := by decide +kernel

private def box1373_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run0.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a375))).map Grid.toRows)
private def box1373_2_gram16_run8 : Option (Grid 12) := box1373_2_gram16_run8Rows.map Grid.ofRows
private theorem box1373_2_gram16_run8_eq : (box1373_2_gram16_run0.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a375)) = box1373_2_gram16_run8 := by decide +kernel

private def box1373_2_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run8.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a174))).map Grid.toRows)
private def box1373_2_gram16_run16 : Option (Grid 12) := box1373_2_gram16_run16Rows.map Grid.ofRows
private theorem box1373_2_gram16_run16_eq : (box1373_2_gram16_run8.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a174)) = box1373_2_gram16_run16 := by decide +kernel

private def box1373_2_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run16.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a0515470))).map Grid.toRows)
private def box1373_2_gram16_run24 : Option (Grid 12) := box1373_2_gram16_run24Rows.map Grid.ofRows
private theorem box1373_2_gram16_run24_eq : (box1373_2_gram16_run16.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a0515470)) = box1373_2_gram16_run24 := by decide +kernel

private def box1373_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run24.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186))).map Grid.toRows)
private def box1373_2_gram16_run32 : Option (Grid 12) := box1373_2_gram16_run32Rows.map Grid.ofRows
private theorem box1373_2_gram16_run32_eq : (box1373_2_gram16_run24.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186)) = box1373_2_gram16_run32 := by decide +kernel

private def box1373_2_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run32.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063))).map Grid.toRows)
private def box1373_2_gram16_run40 : Option (Grid 12) := box1373_2_gram16_run40Rows.map Grid.ofRows
private theorem box1373_2_gram16_run40_eq : (box1373_2_gram16_run32.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063)) = box1373_2_gram16_run40 := by decide +kernel

private def box1373_2_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run40.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051))).map Grid.toRows)
private def box1373_2_gram16_run48 : Option (Grid 12) := box1373_2_gram16_run48Rows.map Grid.ofRows
private theorem box1373_2_gram16_run48_eq : (box1373_2_gram16_run40.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051)) = box1373_2_gram16_run48 := by decide +kernel

private def box1373_2_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run48.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7))).map Grid.toRows)
private def box1373_2_gram16_run56 : Option (Grid 12) := box1373_2_gram16_run56Rows.map Grid.ofRows
private theorem box1373_2_gram16_run56_eq : (box1373_2_gram16_run48.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7)) = box1373_2_gram16_run56 := by decide +kernel

private def box1373_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run56.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487))).map Grid.toRows)
private def box1373_2_gram16_run64 : Option (Grid 12) := box1373_2_gram16_run64Rows.map Grid.ofRows
private theorem box1373_2_gram16_run64_eq : (box1373_2_gram16_run56.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487)) = box1373_2_gram16_run64 := by decide +kernel

private def box1373_2_gram16_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run64.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a7))).map Grid.toRows)
private def box1373_2_gram16_run72 : Option (Grid 12) := box1373_2_gram16_run72Rows.map Grid.ofRows
private theorem box1373_2_gram16_run72_eq : (box1373_2_gram16_run64.bind (run row1373Orientation.signs 8 0x31a661a5a385a354a861546165206120541061a864a760a7)) = box1373_2_gram16_run72 := by decide +kernel

private def box1373_2_gram16_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram16_run72.bind (run row1373Orientation.signs 4 0x31a661a5a385a354))).map Grid.toRows)
private def box1373_2_gram16_run80 : Option (Grid 12) := box1373_2_gram16_run80Rows.map Grid.ofRows
private theorem box1373_2_gram16_run80_eq : (box1373_2_gram16_run72.bind (run row1373Orientation.signs 4 0x31a661a5a385a354)) = box1373_2_gram16_run80 := by decide +kernel

private theorem box1373_2_gram16_run : box1373_2_gram15_left.bind (run row1373Orientation.signs 84 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a37581753175807584738753765361536053) = box1373_2_gram16_run80 :=
  run_from_eq row1373Orientation.signs 8 76 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a37581753175807584738753765361536053 box1373_2_gram16_run0_eq (run_from_eq row1373Orientation.signs 8 68 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a375 box1373_2_gram16_run8_eq (run_from_eq row1373Orientation.signs 8 60 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a174 box1373_2_gram16_run16_eq (run_from_eq row1373Orientation.signs 8 52 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a0515470 box1373_2_gram16_run24_eq (run_from_eq row1373Orientation.signs 8 44 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186 box1373_2_gram16_run32_eq (run_from_eq row1373Orientation.signs 8 36 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063 box1373_2_gram16_run40_eq (run_from_eq row1373Orientation.signs 8 28 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051 box1373_2_gram16_run48_eq (run_from_eq row1373Orientation.signs 8 20 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7 box1373_2_gram16_run56_eq (run_from_eq row1373Orientation.signs 8 12 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487 box1373_2_gram16_run64_eq (run_from_eq row1373Orientation.signs 8 4 0x31a661a5a385a354a861546165206120541061a864a760a7 box1373_2_gram16_run72_eq (box1373_2_gram16_run80_eq))))))))))

def box1373_2_gram16 : Tree 12 := .close 84 0x31a661a5a385a354a861546165206120541061a864a760a740a7a1748673a062a251a05176a8a487a186a265a174a861a8706520612060a7a48780a5a1748673a062a861a251a051612076a861a860a7a487a186a265a063a381a861a051a8706520612060a7a186a063a870612060a780a5a354a051547054104063a0726481a25164a7a186a1748673a0634031612076a8a487a875a37581753175807584738753765361536053
private theorem box1373_2_gram16_checked : box1373_2_gram16.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box1373_2_gram16_run (by decide +kernel)

private def box1373_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram15_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753))).map Grid.toRows)
private def box1373_2_gram17_run0 : Option (Grid 12) := box1373_2_gram17_run0Rows.map Grid.ofRows
private theorem box1373_2_gram17_run0_eq : (box1373_2_gram15_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753)) = box1373_2_gram17_run0 := by decide +kernel

private theorem box1373_2_gram17_run : box1373_2_gram15_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753) = box1373_2_gram17_run0 :=
  box1373_2_gram17_run0_eq

def box1373_2_gram17 : Tree 12 := .close 4 0x908797a4a4878753
private theorem box1373_2_gram17_checked : box1373_2_gram17.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box1373_2_gram17_run (by decide +kernel)

def box1373_2_gram15 : Tree 12 := .split 3 0x715071202150 3 5 (-92436507572971) box1373_2_gram16 box1373_2_gram17
private theorem box1373_2_gram15_checked : box1373_2_gram15.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box1373_2_gram15_run box1373_2_gram15_left_eq box1373_2_gram15_right_eq box1373_2_gram16_checked box1373_2_gram17_checked

private def box1373_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram14_right.bind (run row1373Orientation.signs 8 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a453405154707150643071205410a075a0634063605340512150))).map Grid.toRows)
private def box1373_2_gram18_run0 : Option (Grid 12) := box1373_2_gram18_run0Rows.map Grid.ofRows
private theorem box1373_2_gram18_run0_eq : (box1373_2_gram14_right.bind (run row1373Orientation.signs 8 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a453405154707150643071205410a075a0634063605340512150)) = box1373_2_gram18_run0 := by decide +kernel

private def box1373_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram18_run0.bind (run row1373Orientation.signs 8 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a4534051547071506430))).map Grid.toRows)
private def box1373_2_gram18_run8 : Option (Grid 12) := box1373_2_gram18_run8Rows.map Grid.ofRows
private theorem box1373_2_gram18_run8_eq : (box1373_2_gram18_run0.bind (run row1373Orientation.signs 8 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a4534051547071506430)) = box1373_2_gram18_run8 := by decide +kernel

private def box1373_2_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram18_run8.bind (run row1373Orientation.signs 8 0x605265a1a150a1206120a174a074a06360434051a47054706430))).map Grid.toRows)
private def box1373_2_gram18_run16 : Option (Grid 12) := box1373_2_gram18_run16Rows.map Grid.ofRows
private theorem box1373_2_gram18_run16_eq : (box1373_2_gram18_run8.bind (run row1373Orientation.signs 8 0x605265a1a150a1206120a174a074a06360434051a47054706430)) = box1373_2_gram18_run16 := by decide +kernel

private def box1373_2_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram18_run16.bind (run row1373Orientation.signs 5 0x605265a1a150a1206120))).map Grid.toRows)
private def box1373_2_gram18_run24 : Option (Grid 12) := box1373_2_gram18_run24Rows.map Grid.ofRows
private theorem box1373_2_gram18_run24_eq : (box1373_2_gram18_run16.bind (run row1373Orientation.signs 5 0x605265a1a150a1206120)) = box1373_2_gram18_run24 := by decide +kernel

private theorem box1373_2_gram18_run : box1373_2_gram14_right.bind (run row1373Orientation.signs 29 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a453405154707150643071205410a075a0634063605340512150) = box1373_2_gram18_run24 :=
  run_from_eq row1373Orientation.signs 8 21 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a453405154707150643071205410a075a0634063605340512150 box1373_2_gram18_run0_eq (run_from_eq row1373Orientation.signs 8 13 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a4534051547071506430 box1373_2_gram18_run8_eq (run_from_eq row1373Orientation.signs 8 5 0x605265a1a150a1206120a174a074a06360434051a47054706430 box1373_2_gram18_run16_eq (box1373_2_gram18_run24_eq)))

def box1373_2_gram18 : Tree 12 := .close 29 0x605265a1a150a1206120a174a074a06360434051a47054706430a354a0544063a453405154707150643071205410a075a0634063605340512150
private theorem box1373_2_gram18_checked : box1373_2_gram18.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box1373_2_gram18_run (by decide +kernel)

def box1373_2_gram14 : Tree 12 := .split 10 0x643064a7403176a8a48731848473547387536053 0 5 (86682027774670) box1373_2_gram15 box1373_2_gram18
private theorem box1373_2_gram14_checked : box1373_2_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box1373_2_gram14_run box1373_2_gram14_left_eq box1373_2_gram14_right_eq box1373_2_gram15_checked box1373_2_gram18_checked

private def box1373_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram13_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_2_gram19_run0 : Option (Grid 12) := box1373_2_gram19_run0Rows.map Grid.ofRows
private theorem box1373_2_gram19_run0_eq : (box1373_2_gram13_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_2_gram19_run0 := by decide +kernel

private theorem box1373_2_gram19_run : box1373_2_gram13_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_2_gram19_run0 :=
  box1373_2_gram19_run0_eq

def box1373_2_gram19 : Tree 12 := .close 2 0x80748753
private theorem box1373_2_gram19_checked : box1373_2_gram19.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box1373_2_gram19_run (by decide +kernel)

def box1373_2_gram13 : Tree 12 := .split 0 0x0 3 5 (-71374771724228) box1373_2_gram14 box1373_2_gram19
private theorem box1373_2_gram13_checked : box1373_2_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box1373_2_gram13_run box1373_2_gram13_left_eq box1373_2_gram13_right_eq box1373_2_gram14_checked box1373_2_gram19_checked

def box1373_2_gram9 : Tree 12 := .split 6 0x54738753a385a37553845473 0 5 (63039195157742) box1373_2_gram10 box1373_2_gram13
private theorem box1373_2_gram9_checked : box1373_2_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_2_gram9_run box1373_2_gram9_left_eq box1373_2_gram9_right_eq box1373_2_gram10_checked box1373_2_gram13_checked

def box1373_2_gram1 : Tree 12 := .split 4 0x7120a86582652150 3 5 (-113498243421714) box1373_2_gram2 box1373_2_gram9
private theorem box1373_2_gram1_checked : box1373_2_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_2_gram1_run box1373_2_gram1_left_eq box1373_2_gram1_right_eq box1373_2_gram2_checked box1373_2_gram9_checked

private def box1373_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram0_right.bind (run row1373Orientation.signs 8 0x64a776436430608380a5a495a075605240515470))).map Grid.toRows)
private def box1373_2_gram20_run0 : Option (Grid 12) := box1373_2_gram20_run0Rows.map Grid.ofRows
private theorem box1373_2_gram20_run0_eq : (box1373_2_gram0_right.bind (run row1373Orientation.signs 8 0x64a776436430608380a5a495a075605240515470)) = box1373_2_gram20_run0 := by decide +kernel

private def box1373_2_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram20_run0.bind (run row1373Orientation.signs 2 0x64a77643))).map Grid.toRows)
private def box1373_2_gram20_run8 : Option (Grid 12) := box1373_2_gram20_run8Rows.map Grid.ofRows
private theorem box1373_2_gram20_run8_eq : (box1373_2_gram20_run0.bind (run row1373Orientation.signs 2 0x64a77643)) = box1373_2_gram20_run8 := by decide +kernel

private theorem box1373_2_gram20_run : box1373_2_gram0_right.bind (run row1373Orientation.signs 10 0x64a776436430608380a5a495a075605240515470) = box1373_2_gram20_run8 :=
  run_from_eq row1373Orientation.signs 8 2 0x64a776436430608380a5a495a075605240515470 box1373_2_gram20_run0_eq (box1373_2_gram20_run8_eq)

private def box1373_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram20_run8 0 0 3 5 (-98433346584425) false).map Grid.toRows)
private def box1373_2_gram20_left : Option (Grid 12) := box1373_2_gram20_leftRows.map Grid.ofRows
private theorem box1373_2_gram20_left_eq : splitChild? row1373Orientation.signs box1373_2_gram20_run8 0 0 3 5 (-98433346584425) false = box1373_2_gram20_left := by decide +kernel

private def box1373_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_2_gram20_run8 0 0 3 5 (-98433346584425) true).map Grid.toRows)
private def box1373_2_gram20_right : Option (Grid 12) := box1373_2_gram20_rightRows.map Grid.ofRows
private theorem box1373_2_gram20_right_eq : splitChild? row1373Orientation.signs box1373_2_gram20_run8 0 0 3 5 (-98433346584425) true = box1373_2_gram20_right := by decide +kernel

private def box1373_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram20_left.bind (run row1373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box1373_2_gram21_run0 : Option (Grid 12) := box1373_2_gram21_run0Rows.map Grid.ofRows
private theorem box1373_2_gram21_run0_eq : (box1373_2_gram20_left.bind (run row1373Orientation.signs 1 0x5130)) = box1373_2_gram21_run0 := by decide +kernel

private theorem box1373_2_gram21_run : box1373_2_gram20_left.bind (run row1373Orientation.signs 1 0x5130) = box1373_2_gram21_run0 :=
  box1373_2_gram21_run0_eq

def box1373_2_gram21 : Tree 12 := .close 1 0x5130
private theorem box1373_2_gram21_checked : box1373_2_gram21.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box1373_2_gram21_run (by decide +kernel)

private def box1373_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram20_right.bind (run row1373Orientation.signs 8 0xa074a063406360434051648064a7a48780a5a385a375a0846084847354738753))).map Grid.toRows)
private def box1373_2_gram22_run0 : Option (Grid 12) := box1373_2_gram22_run0Rows.map Grid.ofRows
private theorem box1373_2_gram22_run0_eq : (box1373_2_gram20_right.bind (run row1373Orientation.signs 8 0xa074a063406360434051648064a7a48780a5a385a375a0846084847354738753)) = box1373_2_gram22_run0 := by decide +kernel

private def box1373_2_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_2_gram22_run0.bind (run row1373Orientation.signs 8 0xa074a063406360434051648064a7a487))).map Grid.toRows)
private def box1373_2_gram22_run8 : Option (Grid 12) := box1373_2_gram22_run8Rows.map Grid.ofRows
private theorem box1373_2_gram22_run8_eq : (box1373_2_gram22_run0.bind (run row1373Orientation.signs 8 0xa074a063406360434051648064a7a487)) = box1373_2_gram22_run8 := by decide +kernel

private theorem box1373_2_gram22_run : box1373_2_gram20_right.bind (run row1373Orientation.signs 16 0xa074a063406360434051648064a7a48780a5a385a375a0846084847354738753) = box1373_2_gram22_run8 :=
  run_from_eq row1373Orientation.signs 8 8 0xa074a063406360434051648064a7a48780a5a385a375a0846084847354738753 box1373_2_gram22_run0_eq (box1373_2_gram22_run8_eq)

def box1373_2_gram22 : Tree 12 := .close 16 0xa074a063406360434051648064a7a48780a5a385a375a0846084847354738753
private theorem box1373_2_gram22_checked : box1373_2_gram22.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box1373_2_gram22_run (by decide +kernel)

def box1373_2_gram20 : Tree 12 := .split 10 0x64a776436430608380a5a495a075605240515470 3 5 (-98433346584425) box1373_2_gram21 box1373_2_gram22
private theorem box1373_2_gram20_checked : box1373_2_gram20.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box1373_2_gram20_run box1373_2_gram20_left_eq box1373_2_gram20_right_eq box1373_2_gram21_checked box1373_2_gram22_checked

def box1373_2_gram0 : Tree 12 := .split 7 0x65a8a285a865826565a8a8656582 0 5 (110324860391599) box1373_2_gram1 box1373_2_gram20
private theorem box1373_2_gram0_checked : box1373_2_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_2_start = true :=
  Tree.checkToFrom_split_eq box1373_2_gram0_run box1373_2_gram0_left_eq box1373_2_gram0_right_eq box1373_2_gram1_checked box1373_2_gram20_checked

def box1373_2 : CoherenceTree 12 := .box box1373_2_gram0

theorem box1373_2_checked : box1373_2.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box1373_2_gram0)
    box1373_2_start_eq box1373_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
