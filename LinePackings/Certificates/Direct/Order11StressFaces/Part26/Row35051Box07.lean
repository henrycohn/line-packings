module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
private def box35051_7_start : Option (Grid 11) := box35051_7_startRows.map Grid.ofRows
private theorem box35051_7_start_eq : (some (angleStart row35051Pattern row35051Cuts (197226789392319, 197656654458315))) = box35051_7_start := by decide +kernel

private def box35051_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_start.bind (run row35051Orientation.signs 8 0x32105263213032102130321021303210a39891849563615321303210))).map Grid.toRows)
private def box35051_7_gram0_run0 : Option (Grid 11) := box35051_7_gram0_run0Rows.map Grid.ofRows
private theorem box35051_7_gram0_run0_eq : (box35051_7_start.bind (run row35051Orientation.signs 8 0x32105263213032102130321021303210a39891849563615321303210)) = box35051_7_gram0_run0 := by decide +kernel

private def box35051_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram0_run0.bind (run row35051Orientation.signs 6 0x321052632130321021303210))).map Grid.toRows)
private def box35051_7_gram0_run8 : Option (Grid 11) := box35051_7_gram0_run8Rows.map Grid.ofRows
private theorem box35051_7_gram0_run8_eq : (box35051_7_gram0_run0.bind (run row35051Orientation.signs 6 0x321052632130321021303210)) = box35051_7_gram0_run8 := by decide +kernel

private theorem box35051_7_gram0_run : box35051_7_start.bind (run row35051Orientation.signs 14 0x32105263213032102130321021303210a39891849563615321303210) = box35051_7_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x32105263213032102130321021303210a39891849563615321303210 box35051_7_gram0_run0_eq (box35051_7_gram0_run8_eq)

private def box35051_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram0_run8 0 0 5 9 (-100609502921263) false).map Grid.toRows)
private def box35051_7_gram0_left : Option (Grid 11) := box35051_7_gram0_leftRows.map Grid.ofRows
private theorem box35051_7_gram0_left_eq : splitChild? row35051Orientation.signs box35051_7_gram0_run8 0 0 5 9 (-100609502921263) false = box35051_7_gram0_left := by decide +kernel

private def box35051_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram0_run8 0 0 5 9 (-100609502921263) true).map Grid.toRows)
private def box35051_7_gram0_right : Option (Grid 11) := box35051_7_gram0_rightRows.map Grid.ofRows
private theorem box35051_7_gram0_right_eq : splitChild? row35051Orientation.signs box35051_7_gram0_run8 0 0 5 9 (-100609502921263) true = box35051_7_gram0_right := by decide +kernel

private theorem box35051_7_gram1_run : box35051_7_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram0_left

private def box35051_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram0_left 0 0 1 9 (90639376942370) false).map Grid.toRows)
private def box35051_7_gram1_left : Option (Grid 11) := box35051_7_gram1_leftRows.map Grid.ofRows
private theorem box35051_7_gram1_left_eq : splitChild? row35051Orientation.signs box35051_7_gram0_left 0 0 1 9 (90639376942370) false = box35051_7_gram1_left := by decide +kernel

private def box35051_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram0_left 0 0 1 9 (90639376942370) true).map Grid.toRows)
private def box35051_7_gram1_right : Option (Grid 11) := box35051_7_gram1_rightRows.map Grid.ofRows
private theorem box35051_7_gram1_right_eq : splitChild? row35051Orientation.signs box35051_7_gram0_left 0 0 1 9 (90639376942370) true = box35051_7_gram1_right := by decide +kernel

private def box35051_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram1_left.bind (run row35051Orientation.signs 2 0x85318193))).map Grid.toRows)
private def box35051_7_gram2_run0 : Option (Grid 11) := box35051_7_gram2_run0Rows.map Grid.ofRows
private theorem box35051_7_gram2_run0_eq : (box35051_7_gram1_left.bind (run row35051Orientation.signs 2 0x85318193)) = box35051_7_gram2_run0 := by decide +kernel

private theorem box35051_7_gram2_run : box35051_7_gram1_left.bind (run row35051Orientation.signs 2 0x85318193) = box35051_7_gram2_run0 :=
  box35051_7_gram2_run0_eq

private def box35051_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram2_run0 0 0 5 9 (-149133078689789) false).map Grid.toRows)
private def box35051_7_gram2_left : Option (Grid 11) := box35051_7_gram2_leftRows.map Grid.ofRows
private theorem box35051_7_gram2_left_eq : splitChild? row35051Orientation.signs box35051_7_gram2_run0 0 0 5 9 (-149133078689789) false = box35051_7_gram2_left := by decide +kernel

private def box35051_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram2_run0 0 0 5 9 (-149133078689789) true).map Grid.toRows)
private def box35051_7_gram2_right : Option (Grid 11) := box35051_7_gram2_rightRows.map Grid.ofRows
private theorem box35051_7_gram2_right_eq : splitChild? row35051Orientation.signs box35051_7_gram2_run0 0 0 5 9 (-149133078689789) true = box35051_7_gram2_right := by decide +kernel

private def box35051_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram2_left.bind (run row35051Orientation.signs 6 0xa398a983a398a983a398a965))).map Grid.toRows)
private def box35051_7_gram3_run0 : Option (Grid 11) := box35051_7_gram3_run0Rows.map Grid.ofRows
private theorem box35051_7_gram3_run0_eq : (box35051_7_gram2_left.bind (run row35051Orientation.signs 6 0xa398a983a398a983a398a965)) = box35051_7_gram3_run0 := by decide +kernel

private theorem box35051_7_gram3_run : box35051_7_gram2_left.bind (run row35051Orientation.signs 6 0xa398a983a398a983a398a965) = box35051_7_gram3_run0 :=
  box35051_7_gram3_run0_eq

private def box35051_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram3_run0 0 0 1 9 (59605315314246) false).map Grid.toRows)
private def box35051_7_gram3_left : Option (Grid 11) := box35051_7_gram3_leftRows.map Grid.ofRows
private theorem box35051_7_gram3_left_eq : splitChild? row35051Orientation.signs box35051_7_gram3_run0 0 0 1 9 (59605315314246) false = box35051_7_gram3_left := by decide +kernel

private def box35051_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram3_run0 0 0 1 9 (59605315314246) true).map Grid.toRows)
private def box35051_7_gram3_right : Option (Grid 11) := box35051_7_gram3_rightRows.map Grid.ofRows
private theorem box35051_7_gram3_right_eq : splitChild? row35051Orientation.signs box35051_7_gram3_run0 0 0 1 9 (59605315314246) true = box35051_7_gram3_right := by decide +kernel

private def box35051_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram3_left.bind (run row35051Orientation.signs 8 0xa9839083a263a65380918041a398a1988193a98384914031a398918484938193a9834391))).map Grid.toRows)
private def box35051_7_gram4_run0 : Option (Grid 11) := box35051_7_gram4_run0Rows.map Grid.ofRows
private theorem box35051_7_gram4_run0_eq : (box35051_7_gram3_left.bind (run row35051Orientation.signs 8 0xa9839083a263a65380918041a398a1988193a98384914031a398918484938193a9834391)) = box35051_7_gram4_run0 := by decide +kernel

private def box35051_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram4_run0.bind (run row35051Orientation.signs 8 0xa9839083a263a65380918041a398a1988193a983))).map Grid.toRows)
private def box35051_7_gram4_run8 : Option (Grid 11) := box35051_7_gram4_run8Rows.map Grid.ofRows
private theorem box35051_7_gram4_run8_eq : (box35051_7_gram4_run0.bind (run row35051Orientation.signs 8 0xa9839083a263a65380918041a398a1988193a983)) = box35051_7_gram4_run8 := by decide +kernel

private def box35051_7_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram4_run8.bind (run row35051Orientation.signs 2 0xa9839083))).map Grid.toRows)
private def box35051_7_gram4_run16 : Option (Grid 11) := box35051_7_gram4_run16Rows.map Grid.ofRows
private theorem box35051_7_gram4_run16_eq : (box35051_7_gram4_run8.bind (run row35051Orientation.signs 2 0xa9839083)) = box35051_7_gram4_run16 := by decide +kernel

private theorem box35051_7_gram4_run : box35051_7_gram3_left.bind (run row35051Orientation.signs 18 0xa9839083a263a65380918041a398a1988193a98384914031a398918484938193a9834391) = box35051_7_gram4_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0xa9839083a263a65380918041a398a1988193a98384914031a398918484938193a9834391 box35051_7_gram4_run0_eq (run_from_eq row35051Orientation.signs 8 2 0xa9839083a263a65380918041a398a1988193a983 box35051_7_gram4_run8_eq (box35051_7_gram4_run16_eq))

private def box35051_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram4_run16 0 0 5 9 (-173394866574052) false).map Grid.toRows)
private def box35051_7_gram4_left : Option (Grid 11) := box35051_7_gram4_leftRows.map Grid.ofRows
private theorem box35051_7_gram4_left_eq : splitChild? row35051Orientation.signs box35051_7_gram4_run16 0 0 5 9 (-173394866574052) false = box35051_7_gram4_left := by decide +kernel

private def box35051_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram4_run16 0 0 5 9 (-173394866574052) true).map Grid.toRows)
private def box35051_7_gram4_right : Option (Grid 11) := box35051_7_gram4_rightRows.map Grid.ofRows
private theorem box35051_7_gram4_right_eq : splitChild? row35051Orientation.signs box35051_7_gram4_run16 0 0 5 9 (-173394866574052) true = box35051_7_gram4_right := by decide +kernel

private def box35051_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram4_left.bind (run row35051Orientation.signs 8 0x92809240824082a742a7a263a653a4538741a398a965715442535491))).map Grid.toRows)
private def box35051_7_gram5_run0 : Option (Grid 11) := box35051_7_gram5_run0Rows.map Grid.ofRows
private theorem box35051_7_gram5_run0_eq : (box35051_7_gram4_left.bind (run row35051Orientation.signs 8 0x92809240824082a742a7a263a653a4538741a398a965715442535491)) = box35051_7_gram5_run0 := by decide +kernel

private def box35051_7_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram5_run0.bind (run row35051Orientation.signs 6 0x92809240824082a742a7a263))).map Grid.toRows)
private def box35051_7_gram5_run8 : Option (Grid 11) := box35051_7_gram5_run8Rows.map Grid.ofRows
private theorem box35051_7_gram5_run8_eq : (box35051_7_gram5_run0.bind (run row35051Orientation.signs 6 0x92809240824082a742a7a263)) = box35051_7_gram5_run8 := by decide +kernel

private theorem box35051_7_gram5_run : box35051_7_gram4_left.bind (run row35051Orientation.signs 14 0x92809240824082a742a7a263a653a4538741a398a965715442535491) = box35051_7_gram5_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x92809240824082a742a7a263a653a4538741a398a965715442535491 box35051_7_gram5_run0_eq (box35051_7_gram5_run8_eq)

def box35051_7_gram5 : Tree 11 := .close 14 0x92809240824082a742a7a263a653a4538741a398a965715442535491
private theorem box35051_7_gram5_checked : box35051_7_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram5_run (by decide +kernel)

private theorem box35051_7_gram6_run : box35051_7_gram4_right.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram4_right :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram4_right

private def box35051_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram4_right 0 0 1 9 (45190598735016) false).map Grid.toRows)
private def box35051_7_gram6_left : Option (Grid 11) := box35051_7_gram6_leftRows.map Grid.ofRows
private theorem box35051_7_gram6_left_eq : splitChild? row35051Orientation.signs box35051_7_gram4_right 0 0 1 9 (45190598735016) false = box35051_7_gram6_left := by decide +kernel

private def box35051_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram4_right 0 0 1 9 (45190598735016) true).map Grid.toRows)
private def box35051_7_gram6_right : Option (Grid 11) := box35051_7_gram6_rightRows.map Grid.ofRows
private theorem box35051_7_gram6_right_eq : splitChild? row35051Orientation.signs box35051_7_gram4_right 0 0 1 9 (45190598735016) true = box35051_7_gram6_right := by decide +kernel

private def box35051_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram6_left.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093a083914354914391a091809140919041))).map Grid.toRows)
private def box35051_7_gram7_run0 : Option (Grid 11) := box35051_7_gram7_run0Rows.map Grid.ofRows
private theorem box35051_7_gram7_run0_eq : (box35051_7_gram6_left.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093a083914354914391a091809140919041)) = box35051_7_gram7_run0 := by decide +kernel

private def box35051_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run0.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093))).map Grid.toRows)
private def box35051_7_gram7_run8 : Option (Grid 11) := box35051_7_gram7_run8Rows.map Grid.ofRows
private theorem box35051_7_gram7_run8_eq : (box35051_7_gram7_run0.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093)) = box35051_7_gram7_run8 := by decide +kernel

private def box35051_7_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run8.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391))).map Grid.toRows)
private def box35051_7_gram7_run16 : Option (Grid 11) := box35051_7_gram7_run16Rows.map Grid.ofRows
private theorem box35051_7_gram7_run16_eq : (box35051_7_gram7_run8.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391)) = box35051_7_gram7_run16 := by decide +kernel

private def box35051_7_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run16.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a7869573948094))).map Grid.toRows)
private def box35051_7_gram7_run24 : Option (Grid 11) := box35051_7_gram7_run24Rows.map Grid.ofRows
private theorem box35051_7_gram7_run24_eq : (box35051_7_gram7_run16.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a7869573948094)) = box35051_7_gram7_run24 := by decide +kernel

private def box35051_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run24.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480))).map Grid.toRows)
private def box35051_7_gram7_run32 : Option (Grid 11) := box35051_7_gram7_run32Rows.map Grid.ofRows
private theorem box35051_7_gram7_run32_eq : (box35051_7_gram7_run24.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480)) = box35051_7_gram7_run32 := by decide +kernel

private def box35051_7_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run32.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a2748264))).map Grid.toRows)
private def box35051_7_gram7_run40 : Option (Grid 11) := box35051_7_gram7_run40Rows.map Grid.ofRows
private theorem box35051_7_gram7_run40_eq : (box35051_7_gram7_run32.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a2748264)) = box35051_7_gram7_run40 := by decide +kernel

private def box35051_7_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run40.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a280))).map Grid.toRows)
private def box35051_7_gram7_run48 : Option (Grid 11) := box35051_7_gram7_run48Rows.map Grid.ofRows
private theorem box35051_7_gram7_run48_eq : (box35051_7_gram7_run40.bind (run row35051Orientation.signs 8 0x705475a354a373927092a472974232919281428132412190a280)) = box35051_7_gram7_run48 := by decide +kernel

private def box35051_7_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram7_run48.bind (run row35051Orientation.signs 5 0x705475a354a373927092))).map Grid.toRows)
private def box35051_7_gram7_run56 : Option (Grid 11) := box35051_7_gram7_run56Rows.map Grid.ofRows
private theorem box35051_7_gram7_run56_eq : (box35051_7_gram7_run48.bind (run row35051Orientation.signs 5 0x705475a354a373927092)) = box35051_7_gram7_run56 := by decide +kernel

private theorem box35051_7_gram7_run : box35051_7_gram6_left.bind (run row35051Orientation.signs 61 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093a083914354914391a091809140919041) = box35051_7_gram7_run56 :=
  run_from_eq row35051Orientation.signs 8 53 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093a083914354914391a091809140919041 box35051_7_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 45 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093 box35051_7_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 37 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391 box35051_7_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 29 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a7869573948094 box35051_7_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 21 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480 box35051_7_gram7_run32_eq (run_from_eq row35051Orientation.signs 8 13 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a2748264 box35051_7_gram7_run40_eq (run_from_eq row35051Orientation.signs 8 5 0x705475a354a373927092a472974232919281428132412190a280 box35051_7_gram7_run48_eq (box35051_7_gram7_run56_eq)))))))

def box35051_7_gram7 : Tree 11 := .close 61 0x705475a354a373927092a472974232919281428132412190a2809280824042a7a38686948094a27482648493819386914391a09180914031a480428061406420a19842a78695739480946094918484938193a083645391434391a09180914031a48042808230a1988093a083914354914391a091809140919041
private theorem box35051_7_gram7_checked : box35051_7_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram7_run (by decide +kernel)

private def box35051_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram6_right.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491809182618531403182308695619585948193a083a45364535491439180919031))).map Grid.toRows)
private def box35051_7_gram8_run0 : Option (Grid 11) := box35051_7_gram8_run0Rows.map Grid.ofRows
private theorem box35051_7_gram8_run0_eq : (box35051_7_gram6_right.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491809182618531403182308695619585948193a083a45364535491439180919031)) = box35051_7_gram8_run0 := by decide +kernel

private def box35051_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram8_run0.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a26332108261218082612180826142802180826121808691849180918261853140318230869561958594))).map Grid.toRows)
private def box35051_7_gram8_run8 : Option (Grid 11) := box35051_7_gram8_run8Rows.map Grid.ofRows
private theorem box35051_7_gram8_run8_eq : (box35051_7_gram8_run0.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a26332108261218082612180826142802180826121808691849180918261853140318230869561958594)) = box35051_7_gram8_run8 := by decide +kernel

private def box35051_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram8_run8.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491))).map Grid.toRows)
private def box35051_7_gram8_run16 : Option (Grid 11) := box35051_7_gram8_run16Rows.map Grid.ofRows
private theorem box35051_7_gram8_run16_eq : (box35051_7_gram8_run8.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491)) = box35051_7_gram8_run16 := by decide +kernel

private def box35051_7_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram8_run16.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a2633210826121808261))).map Grid.toRows)
private def box35051_7_gram8_run24 : Option (Grid 11) := box35051_7_gram8_run24Rows.map Grid.ofRows
private theorem box35051_7_gram8_run24_eq : (box35051_7_gram8_run16.bind (run row35051Orientation.signs 8 0x826121806120609482612180642042a76094a2633210826121808261)) = box35051_7_gram8_run24 := by decide +kernel

private def box35051_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram8_run24.bind (run row35051Orientation.signs 6 0x826121806120609482612180))).map Grid.toRows)
private def box35051_7_gram8_run32 : Option (Grid 11) := box35051_7_gram8_run32Rows.map Grid.ofRows
private theorem box35051_7_gram8_run32_eq : (box35051_7_gram8_run24.bind (run row35051Orientation.signs 6 0x826121806120609482612180)) = box35051_7_gram8_run32 := by decide +kernel

private theorem box35051_7_gram8_run : box35051_7_gram6_right.bind (run row35051Orientation.signs 38 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491809182618531403182308695619585948193a083a45364535491439180919031) = box35051_7_gram8_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491809182618531403182308695619585948193a083a45364535491439180919031 box35051_7_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 22 0x826121806120609482612180642042a76094a26332108261218082612180826142802180826121808691849180918261853140318230869561958594 box35051_7_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 14 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491 box35051_7_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 6 0x826121806120609482612180642042a76094a2633210826121808261 box35051_7_gram8_run24_eq (box35051_7_gram8_run32_eq))))

private def box35051_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram8_run32 0 0 5 9 (-161263972631921) false).map Grid.toRows)
private def box35051_7_gram8_left : Option (Grid 11) := box35051_7_gram8_leftRows.map Grid.ofRows
private theorem box35051_7_gram8_left_eq : splitChild? row35051Orientation.signs box35051_7_gram8_run32 0 0 5 9 (-161263972631921) false = box35051_7_gram8_left := by decide +kernel

private def box35051_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram8_run32 0 0 5 9 (-161263972631921) true).map Grid.toRows)
private def box35051_7_gram8_right : Option (Grid 11) := box35051_7_gram8_rightRows.map Grid.ofRows
private theorem box35051_7_gram8_right_eq : splitChild? row35051Orientation.signs box35051_7_gram8_run32 0 0 5 9 (-161263972631921) true = box35051_7_gram8_right := by decide +kernel

private def box35051_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram8_left.bind (run row35051Orientation.signs 8 0x42a7a274a453a253429092808240524042a7a486a386a6958695a9658254a26352638591549150913210))).map Grid.toRows)
private def box35051_7_gram9_run0 : Option (Grid 11) := box35051_7_gram9_run0Rows.map Grid.ofRows
private theorem box35051_7_gram9_run0_eq : (box35051_7_gram8_left.bind (run row35051Orientation.signs 8 0x42a7a274a453a253429092808240524042a7a486a386a6958695a9658254a26352638591549150913210)) = box35051_7_gram9_run0 := by decide +kernel

private def box35051_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram9_run0.bind (run row35051Orientation.signs 8 0x42a7a274a453a253429092808240524042a7a486a386a6958695))).map Grid.toRows)
private def box35051_7_gram9_run8 : Option (Grid 11) := box35051_7_gram9_run8Rows.map Grid.ofRows
private theorem box35051_7_gram9_run8_eq : (box35051_7_gram9_run0.bind (run row35051Orientation.signs 8 0x42a7a274a453a253429092808240524042a7a486a386a6958695)) = box35051_7_gram9_run8 := by decide +kernel

private def box35051_7_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram9_run8.bind (run row35051Orientation.signs 5 0x42a7a274a453a2534290))).map Grid.toRows)
private def box35051_7_gram9_run16 : Option (Grid 11) := box35051_7_gram9_run16Rows.map Grid.ofRows
private theorem box35051_7_gram9_run16_eq : (box35051_7_gram9_run8.bind (run row35051Orientation.signs 5 0x42a7a274a453a2534290)) = box35051_7_gram9_run16 := by decide +kernel

private theorem box35051_7_gram9_run : box35051_7_gram8_left.bind (run row35051Orientation.signs 21 0x42a7a274a453a253429092808240524042a7a486a386a6958695a9658254a26352638591549150913210) = box35051_7_gram9_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x42a7a274a453a253429092808240524042a7a486a386a6958695a9658254a26352638591549150913210 box35051_7_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a274a453a253429092808240524042a7a486a386a6958695 box35051_7_gram9_run8_eq (box35051_7_gram9_run16_eq))

def box35051_7_gram9 : Tree 11 := .close 21 0x42a7a274a453a253429092808240524042a7a486a386a6958695a9658254a26352638591549150913210
private theorem box35051_7_gram9_checked : box35051_7_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram9_run (by decide +kernel)

private def box35051_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram8_right.bind (run row35051Orientation.signs 8 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653a453869182613210a386869561952180))).map Grid.toRows)
private def box35051_7_gram10_run0 : Option (Grid 11) := box35051_7_gram10_run0Rows.map Grid.ofRows
private theorem box35051_7_gram10_run0_eq : (box35051_7_gram8_right.bind (run row35051Orientation.signs 8 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653a453869182613210a386869561952180)) = box35051_7_gram10_run0 := by decide +kernel

private def box35051_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram10_run0.bind (run row35051Orientation.signs 8 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653))).map Grid.toRows)
private def box35051_7_gram10_run8 : Option (Grid 11) := box35051_7_gram10_run8Rows.map Grid.ofRows
private theorem box35051_7_gram10_run8_eq : (box35051_7_gram10_run0.bind (run row35051Orientation.signs 8 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653)) = box35051_7_gram10_run8 := by decide +kernel

private def box35051_7_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram10_run8.bind (run row35051Orientation.signs 8 0x40a7a486a074a653a4537092a0829742928142818621))).map Grid.toRows)
private def box35051_7_gram10_run16 : Option (Grid 11) := box35051_7_gram10_run16Rows.map Grid.ofRows
private theorem box35051_7_gram10_run16_eq : (box35051_7_gram10_run8.bind (run row35051Orientation.signs 8 0x40a7a486a074a653a4537092a0829742928142818621)) = box35051_7_gram10_run16 := by decide +kernel

private def box35051_7_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram10_run16.bind (run row35051Orientation.signs 3 0x40a7a486a074))).map Grid.toRows)
private def box35051_7_gram10_run24 : Option (Grid 11) := box35051_7_gram10_run24Rows.map Grid.ofRows
private theorem box35051_7_gram10_run24_eq : (box35051_7_gram10_run16.bind (run row35051Orientation.signs 3 0x40a7a486a074)) = box35051_7_gram10_run24 := by decide +kernel

private theorem box35051_7_gram10_run : box35051_7_gram8_right.bind (run row35051Orientation.signs 27 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653a453869182613210a386869561952180) = box35051_7_gram10_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653a453869182613210a386869561952180 box35051_7_gram10_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653 box35051_7_gram10_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x40a7a486a074a653a4537092a0829742928142818621 box35051_7_gram10_run16_eq (box35051_7_gram10_run24_eq)))

def box35051_7_gram10 : Tree 11 := .close 27 0x40a7a486a074a653a4537092a0829742928142818621219092808240642042a7a386a263a653a453869182613210a386869561952180
private theorem box35051_7_gram10_checked : box35051_7_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram10_run (by decide +kernel)

def box35051_7_gram8 : Tree 11 := .split 38 0x826121806120609482612180642042a76094a263321082612180826121808261428021808261218086918491809182618531403182308695619585948193a083a45364535491439180919031 5 9 (-161263972631921) box35051_7_gram9 box35051_7_gram10
private theorem box35051_7_gram8_checked : box35051_7_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram8_run box35051_7_gram8_left_eq box35051_7_gram8_right_eq box35051_7_gram9_checked box35051_7_gram10_checked

def box35051_7_gram6 : Tree 11 := .split 0 0x0 1 9 (45190598735016) box35051_7_gram7 box35051_7_gram8
private theorem box35051_7_gram6_checked : box35051_7_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram6_run box35051_7_gram6_left_eq box35051_7_gram6_right_eq box35051_7_gram7_checked box35051_7_gram8_checked

def box35051_7_gram4 : Tree 11 := .split 18 0xa9839083a263a65380918041a398a1988193a98384914031a398918484938193a9834391 5 9 (-173394866574052) box35051_7_gram5 box35051_7_gram6
private theorem box35051_7_gram4_checked : box35051_7_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram4_run box35051_7_gram4_left_eq box35051_7_gram4_right_eq box35051_7_gram5_checked box35051_7_gram6_checked

private def box35051_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram3_right.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510a3988193a98364535491439150919031))).map Grid.toRows)
private def box35051_7_gram11_run0 : Option (Grid 11) := box35051_7_gram11_run0Rows.map Grid.ofRows
private theorem box35051_7_gram11_run0_eq : (box35051_7_gram3_right.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510a3988193a98364535491439150919031)) = box35051_7_gram11_run0 := by decide +kernel

private def box35051_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram11_run0.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510))).map Grid.toRows)
private def box35051_7_gram11_run8 : Option (Grid 11) := box35051_7_gram11_run8Rows.map Grid.ofRows
private theorem box35051_7_gram11_run8_eq : (box35051_7_gram11_run0.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510)) = box35051_7_gram11_run8 := by decide +kernel

private def box35051_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram11_run8.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398))).map Grid.toRows)
private def box35051_7_gram11_run16 : Option (Grid 11) := box35051_7_gram11_run16Rows.map Grid.ofRows
private theorem box35051_7_gram11_run16_eq : (box35051_7_gram11_run8.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398)) = box35051_7_gram11_run16 := by decide +kernel

private def box35051_7_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram11_run16.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a26332108261823021303254))).map Grid.toRows)
private def box35051_7_gram11_run24 : Option (Grid 11) := box35051_7_gram11_run24Rows.map Grid.ofRows
private theorem box35051_7_gram11_run24_eq : (box35051_7_gram11_run16.bind (run row35051Orientation.signs 8 0x924042a7a253425392818240524042a7a26332108261823021303254)) = box35051_7_gram11_run24 := by decide +kernel

private def box35051_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram11_run24.bind (run row35051Orientation.signs 6 0x924042a7a253425392818240))).map Grid.toRows)
private def box35051_7_gram11_run32 : Option (Grid 11) := box35051_7_gram11_run32Rows.map Grid.ofRows
private theorem box35051_7_gram11_run32_eq : (box35051_7_gram11_run24.bind (run row35051Orientation.signs 6 0x924042a7a253425392818240)) = box35051_7_gram11_run32 := by decide +kernel

private theorem box35051_7_gram11_run : box35051_7_gram3_right.bind (run row35051Orientation.signs 38 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510a3988193a98364535491439150919031) = box35051_7_gram11_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510a3988193a98364535491439150919031 box35051_7_gram11_run0_eq (run_from_eq row35051Orientation.signs 8 22 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510 box35051_7_gram11_run8_eq (run_from_eq row35051Orientation.signs 8 14 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398 box35051_7_gram11_run16_eq (run_from_eq row35051Orientation.signs 8 6 0x924042a7a253425392818240524042a7a26332108261823021303254 box35051_7_gram11_run24_eq (box35051_7_gram11_run32_eq))))

def box35051_7_gram11 : Tree 11 := .close 38 0x924042a7a253425392818240524042a7a2633210826182302130325442a7a26352633210a653a4532160a398869561956094a9838591809140319510a3988193a98364535491439150919031
private theorem box35051_7_gram11_checked : box35051_7_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram11_run (by decide +kernel)

def box35051_7_gram3 : Tree 11 := .split 6 0xa398a983a398a983a398a965 1 9 (59605315314246) box35051_7_gram4 box35051_7_gram11
private theorem box35051_7_gram3_checked : box35051_7_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram3_run box35051_7_gram3_left_eq box35051_7_gram3_right_eq box35051_7_gram4_checked box35051_7_gram11_checked

private def box35051_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram2_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_7_gram12_run0 : Option (Grid 11) := box35051_7_gram12_run0Rows.map Grid.ofRows
private theorem box35051_7_gram12_run0_eq : (box35051_7_gram2_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_7_gram12_run0 := by decide +kernel

private theorem box35051_7_gram12_run : box35051_7_gram2_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_7_gram12_run0 :=
  box35051_7_gram12_run0_eq

private def box35051_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram12_run0 0 0 1 9 (59605315314246) false).map Grid.toRows)
private def box35051_7_gram12_left : Option (Grid 11) := box35051_7_gram12_leftRows.map Grid.ofRows
private theorem box35051_7_gram12_left_eq : splitChild? row35051Orientation.signs box35051_7_gram12_run0 0 0 1 9 (59605315314246) false = box35051_7_gram12_left := by decide +kernel

private def box35051_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram12_run0 0 0 1 9 (59605315314246) true).map Grid.toRows)
private def box35051_7_gram12_right : Option (Grid 11) := box35051_7_gram12_rightRows.map Grid.ofRows
private theorem box35051_7_gram12_right_eq : splitChild? row35051Orientation.signs box35051_7_gram12_run0 0 0 1 9 (59605315314246) true = box35051_7_gram12_right := by decide +kernel

private def box35051_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram12_left.bind (run row35051Orientation.signs 8 0x9083804150418193a083849154918091))).map Grid.toRows)
private def box35051_7_gram13_run0 : Option (Grid 11) := box35051_7_gram13_run0Rows.map Grid.ofRows
private theorem box35051_7_gram13_run0_eq : (box35051_7_gram12_left.bind (run row35051Orientation.signs 8 0x9083804150418193a083849154918091)) = box35051_7_gram13_run0 := by decide +kernel

private theorem box35051_7_gram13_run : box35051_7_gram12_left.bind (run row35051Orientation.signs 8 0x9083804150418193a083849154918091) = box35051_7_gram13_run0 :=
  box35051_7_gram13_run0_eq

private def box35051_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram13_run0 0 0 5 9 (-124871290805526) false).map Grid.toRows)
private def box35051_7_gram13_left : Option (Grid 11) := box35051_7_gram13_leftRows.map Grid.ofRows
private theorem box35051_7_gram13_left_eq : splitChild? row35051Orientation.signs box35051_7_gram13_run0 0 0 5 9 (-124871290805526) false = box35051_7_gram13_left := by decide +kernel

private def box35051_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram13_run0 0 0 5 9 (-124871290805526) true).map Grid.toRows)
private def box35051_7_gram13_right : Option (Grid 11) := box35051_7_gram13_rightRows.map Grid.ofRows
private theorem box35051_7_gram13_right_eq : splitChild? row35051Orientation.signs box35051_7_gram13_run0 0 0 5 9 (-124871290805526) true = box35051_7_gram13_right := by decide +kernel

private theorem box35051_7_gram14_run : box35051_7_gram13_left.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram13_left :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram13_left

private def box35051_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram13_left 0 0 1 9 (45190598735016) false).map Grid.toRows)
private def box35051_7_gram14_left : Option (Grid 11) := box35051_7_gram14_leftRows.map Grid.ofRows
private theorem box35051_7_gram14_left_eq : splitChild? row35051Orientation.signs box35051_7_gram13_left 0 0 1 9 (45190598735016) false = box35051_7_gram14_left := by decide +kernel

private def box35051_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram13_left 0 0 1 9 (45190598735016) true).map Grid.toRows)
private def box35051_7_gram14_right : Option (Grid 11) := box35051_7_gram14_rightRows.map Grid.ofRows
private theorem box35051_7_gram14_right_eq : splitChild? row35051Orientation.signs box35051_7_gram13_left 0 0 1 9 (45190598735016) true = box35051_7_gram14_right := by decide +kernel

private def box35051_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram14_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a695a095a985859154918091509140919041))).map Grid.toRows)
private def box35051_7_gram15_run0 : Option (Grid 11) := box35051_7_gram15_run0Rows.map Grid.ofRows
private theorem box35051_7_gram15_run0_eq : (box35051_7_gram14_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a695a095a985859154918091509140919041)) = box35051_7_gram15_run0 := by decide +kernel

private def box35051_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram15_run0.bind (run row35051Orientation.signs 6 0x42a7a263a48042503250a695))).map Grid.toRows)
private def box35051_7_gram15_run8 : Option (Grid 11) := box35051_7_gram15_run8Rows.map Grid.ofRows
private theorem box35051_7_gram15_run8_eq : (box35051_7_gram15_run0.bind (run row35051Orientation.signs 6 0x42a7a263a48042503250a695)) = box35051_7_gram15_run8 := by decide +kernel

private theorem box35051_7_gram15_run : box35051_7_gram14_left.bind (run row35051Orientation.signs 14 0x42a7a263a48042503250a695a095a985859154918091509140919041) = box35051_7_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a263a48042503250a695a095a985859154918091509140919041 box35051_7_gram15_run0_eq (box35051_7_gram15_run8_eq)

def box35051_7_gram15 : Tree 11 := .close 14 0x42a7a263a48042503250a695a095a985859154918091509140919041
private theorem box35051_7_gram15_checked : box35051_7_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram15_run (by decide +kernel)

private def box35051_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram14_right.bind (run row35051Orientation.signs 5 0x40318230819343919031))).map Grid.toRows)
private def box35051_7_gram16_run0 : Option (Grid 11) := box35051_7_gram16_run0Rows.map Grid.ofRows
private theorem box35051_7_gram16_run0_eq : (box35051_7_gram14_right.bind (run row35051Orientation.signs 5 0x40318230819343919031)) = box35051_7_gram16_run0 := by decide +kernel

private theorem box35051_7_gram16_run : box35051_7_gram14_right.bind (run row35051Orientation.signs 5 0x40318230819343919031) = box35051_7_gram16_run0 :=
  box35051_7_gram16_run0_eq

private def box35051_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram16_run0 0 0 5 9 (-137002184747658) false).map Grid.toRows)
private def box35051_7_gram16_left : Option (Grid 11) := box35051_7_gram16_leftRows.map Grid.ofRows
private theorem box35051_7_gram16_left_eq : splitChild? row35051Orientation.signs box35051_7_gram16_run0 0 0 5 9 (-137002184747658) false = box35051_7_gram16_left := by decide +kernel

private def box35051_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram16_run0 0 0 5 9 (-137002184747658) true).map Grid.toRows)
private def box35051_7_gram16_right : Option (Grid 11) := box35051_7_gram16_rightRows.map Grid.ofRows
private theorem box35051_7_gram16_right_eq : splitChild? row35051Orientation.signs box35051_7_gram16_run0 0 0 5 9 (-137002184747658) true = box35051_7_gram16_right := by decide +kernel

private def box35051_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram16_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a453a386a653a386a653a386a695869585935491))).map Grid.toRows)
private def box35051_7_gram17_run0 : Option (Grid 11) := box35051_7_gram17_run0Rows.map Grid.ofRows
private theorem box35051_7_gram17_run0_eq : (box35051_7_gram16_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a453a386a653a386a653a386a695869585935491)) = box35051_7_gram17_run0 := by decide +kernel

private def box35051_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram17_run0.bind (run row35051Orientation.signs 5 0x42a7a263a653a453a386))).map Grid.toRows)
private def box35051_7_gram17_run8 : Option (Grid 11) := box35051_7_gram17_run8Rows.map Grid.ofRows
private theorem box35051_7_gram17_run8_eq : (box35051_7_gram17_run0.bind (run row35051Orientation.signs 5 0x42a7a263a653a453a386)) = box35051_7_gram17_run8 := by decide +kernel

private theorem box35051_7_gram17_run : box35051_7_gram16_left.bind (run row35051Orientation.signs 13 0x42a7a263a653a453a386a653a386a653a386a695869585935491) = box35051_7_gram17_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x42a7a263a653a453a386a653a386a653a386a695869585935491 box35051_7_gram17_run0_eq (box35051_7_gram17_run8_eq)

private def box35051_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram17_run8 0 0 1 9 (52397957024631) false).map Grid.toRows)
private def box35051_7_gram17_left : Option (Grid 11) := box35051_7_gram17_leftRows.map Grid.ofRows
private theorem box35051_7_gram17_left_eq : splitChild? row35051Orientation.signs box35051_7_gram17_run8 0 0 1 9 (52397957024631) false = box35051_7_gram17_left := by decide +kernel

private def box35051_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram17_run8 0 0 1 9 (52397957024631) true).map Grid.toRows)
private def box35051_7_gram17_right : Option (Grid 11) := box35051_7_gram17_rightRows.map Grid.ofRows
private theorem box35051_7_gram17_right_eq : splitChild? row35051Orientation.signs box35051_7_gram17_run8 0 0 1 9 (52397957024631) true = box35051_7_gram17_right := by decide +kernel

private def box35051_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram17_left.bind (run row35051Orientation.signs 8 0x542042a7a48554938591539150919031))).map Grid.toRows)
private def box35051_7_gram18_run0 : Option (Grid 11) := box35051_7_gram18_run0Rows.map Grid.ofRows
private theorem box35051_7_gram18_run0_eq : (box35051_7_gram17_left.bind (run row35051Orientation.signs 8 0x542042a7a48554938591539150919031)) = box35051_7_gram18_run0 := by decide +kernel

private theorem box35051_7_gram18_run : box35051_7_gram17_left.bind (run row35051Orientation.signs 8 0x542042a7a48554938591539150919031) = box35051_7_gram18_run0 :=
  box35051_7_gram18_run0_eq

def box35051_7_gram18 : Tree 11 := .close 8 0x542042a7a48554938591539150919031
private theorem box35051_7_gram18_checked : box35051_7_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram18_run (by decide +kernel)

private def box35051_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram17_right.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a0836453a053549143918091509140919031))).map Grid.toRows)
private def box35051_7_gram19_run0 : Option (Grid 11) := box35051_7_gram19_run0Rows.map Grid.ofRows
private theorem box35051_7_gram19_run0_eq : (box35051_7_gram17_right.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a0836453a053549143918091509140919031)) = box35051_7_gram19_run0 := by decide +kernel

private def box35051_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram19_run0.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a083))).map Grid.toRows)
private def box35051_7_gram19_run8 : Option (Grid 11) := box35051_7_gram19_run8Rows.map Grid.ofRows
private theorem box35051_7_gram19_run8_eq : (box35051_7_gram19_run0.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a083)) = box35051_7_gram19_run8 := by decide +kernel

private def box35051_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram19_run8.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031))).map Grid.toRows)
private def box35051_7_gram19_run16 : Option (Grid 11) := box35051_7_gram19_run16Rows.map Grid.ofRows
private theorem box35051_7_gram19_run16_eq : (box35051_7_gram19_run8.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031)) = box35051_7_gram19_run16 := by decide +kernel

private def box35051_7_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram19_run16.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a4806420))).map Grid.toRows)
private def box35051_7_gram19_run24 : Option (Grid 11) := box35051_7_gram19_run24Rows.map Grid.ofRows
private theorem box35051_7_gram19_run24_eq : (box35051_7_gram19_run16.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240524042a75496a263a6538261a4806420)) = box35051_7_gram19_run24 := by decide +kernel

private def box35051_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram19_run24.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240))).map Grid.toRows)
private def box35051_7_gram19_run32 : Option (Grid 11) := box35051_7_gram19_run32Rows.map Grid.ofRows
private theorem box35051_7_gram19_run32_eq : (box35051_7_gram19_run24.bind (run row35051Orientation.signs 8 0x50425291509192415021219092808240)) = box35051_7_gram19_run32 := by decide +kernel

private theorem box35051_7_gram19_run : box35051_7_gram17_right.bind (run row35051Orientation.signs 40 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a0836453a053549143918091509140919031) = box35051_7_gram19_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a0836453a053549143918091509140919031 box35051_7_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a083 box35051_7_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031 box35051_7_gram19_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x50425291509192415021219092808240524042a75496a263a6538261a4806420 box35051_7_gram19_run24_eq (box35051_7_gram19_run32_eq))))

def box35051_7_gram19 : Tree 11 := .close 40 0x50425291509192415021219092808240524042a75496a263a6538261a480642042a7a386609486918491a09180914031a4804280a1866195825484938193a0836453a053549143918091509140919031
private theorem box35051_7_gram19_checked : box35051_7_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram19_run (by decide +kernel)

def box35051_7_gram17 : Tree 11 := .split 13 0x42a7a263a653a453a386a653a386a653a386a695869585935491 1 9 (52397957024631) box35051_7_gram18 box35051_7_gram19
private theorem box35051_7_gram17_checked : box35051_7_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram17_run box35051_7_gram17_left_eq box35051_7_gram17_right_eq box35051_7_gram18_checked box35051_7_gram19_checked

private def box35051_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram16_right.bind (run row35051Orientation.signs 8 0xa274a263a653a453549142503250a386a69586956395a98554935263859153915091))).map Grid.toRows)
private def box35051_7_gram20_run0 : Option (Grid 11) := box35051_7_gram20_run0Rows.map Grid.ofRows
private theorem box35051_7_gram20_run0_eq : (box35051_7_gram16_right.bind (run row35051Orientation.signs 8 0xa274a263a653a453549142503250a386a69586956395a98554935263859153915091)) = box35051_7_gram20_run0 := by decide +kernel

private def box35051_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram20_run0.bind (run row35051Orientation.signs 8 0xa274a263a653a453549142503250a386a695))).map Grid.toRows)
private def box35051_7_gram20_run8 : Option (Grid 11) := box35051_7_gram20_run8Rows.map Grid.ofRows
private theorem box35051_7_gram20_run8_eq : (box35051_7_gram20_run0.bind (run row35051Orientation.signs 8 0xa274a263a653a453549142503250a386a695)) = box35051_7_gram20_run8 := by decide +kernel

private def box35051_7_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram20_run8.bind (run row35051Orientation.signs 1 0xa274))).map Grid.toRows)
private def box35051_7_gram20_run16 : Option (Grid 11) := box35051_7_gram20_run16Rows.map Grid.ofRows
private theorem box35051_7_gram20_run16_eq : (box35051_7_gram20_run8.bind (run row35051Orientation.signs 1 0xa274)) = box35051_7_gram20_run16 := by decide +kernel

private theorem box35051_7_gram20_run : box35051_7_gram16_right.bind (run row35051Orientation.signs 17 0xa274a263a653a453549142503250a386a69586956395a98554935263859153915091) = box35051_7_gram20_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0xa274a263a653a453549142503250a386a69586956395a98554935263859153915091 box35051_7_gram20_run0_eq (run_from_eq row35051Orientation.signs 8 1 0xa274a263a653a453549142503250a386a695 box35051_7_gram20_run8_eq (box35051_7_gram20_run16_eq))

def box35051_7_gram20 : Tree 11 := .close 17 0xa274a263a653a453549142503250a386a69586956395a98554935263859153915091
private theorem box35051_7_gram20_checked : box35051_7_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram20_run (by decide +kernel)

def box35051_7_gram16 : Tree 11 := .split 5 0x40318230819343919031 5 9 (-137002184747658) box35051_7_gram17 box35051_7_gram20
private theorem box35051_7_gram16_checked : box35051_7_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram16_run box35051_7_gram16_left_eq box35051_7_gram16_right_eq box35051_7_gram17_checked box35051_7_gram20_checked

def box35051_7_gram14 : Tree 11 := .split 0 0x0 1 9 (45190598735016) box35051_7_gram15 box35051_7_gram16
private theorem box35051_7_gram14_checked : box35051_7_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram14_run box35051_7_gram14_left_eq box35051_7_gram14_right_eq box35051_7_gram15_checked box35051_7_gram16_checked

private def box35051_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram13_right.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250a398a695a095a9855263859153915091))).map Grid.toRows)
private def box35051_7_gram21_run0 : Option (Grid 11) := box35051_7_gram21_run0Rows.map Grid.ofRows
private theorem box35051_7_gram21_run0_eq : (box35051_7_gram13_right.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250a398a695a095a9855263859153915091)) = box35051_7_gram21_run0 := by decide +kernel

private def box35051_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram21_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250))).map Grid.toRows)
private def box35051_7_gram21_run8 : Option (Grid 11) := box35051_7_gram21_run8Rows.map Grid.ofRows
private theorem box35051_7_gram21_run8_eq : (box35051_7_gram21_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250)) = box35051_7_gram21_run8 := by decide +kernel

private def box35051_7_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram21_run8.bind (run row35051Orientation.signs 1 0x5420))).map Grid.toRows)
private def box35051_7_gram21_run16 : Option (Grid 11) := box35051_7_gram21_run16Rows.map Grid.ofRows
private theorem box35051_7_gram21_run16_eq : (box35051_7_gram21_run8.bind (run row35051Orientation.signs 1 0x5420)) = box35051_7_gram21_run16 := by decide +kernel

private theorem box35051_7_gram21_run : box35051_7_gram13_right.bind (run row35051Orientation.signs 17 0x542042a75296a2635041a490549092503250a398a695a095a9855263859153915091) = box35051_7_gram21_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x542042a75296a2635041a490549092503250a398a695a095a9855263859153915091 box35051_7_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x542042a75296a2635041a490549092503250 box35051_7_gram21_run8_eq (box35051_7_gram21_run16_eq))

def box35051_7_gram21 : Tree 11 := .close 17 0x542042a75296a2635041a490549092503250a398a695a095a9855263859153915091
private theorem box35051_7_gram21_checked : box35051_7_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram21_run (by decide +kernel)

def box35051_7_gram13 : Tree 11 := .split 8 0x9083804150418193a083849154918091 5 9 (-124871290805526) box35051_7_gram14 box35051_7_gram21
private theorem box35051_7_gram13_checked : box35051_7_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram13_run box35051_7_gram13_left_eq box35051_7_gram13_right_eq box35051_7_gram14_checked box35051_7_gram21_checked

private def box35051_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram12_right.bind (run row35051Orientation.signs 1 0x8193))).map Grid.toRows)
private def box35051_7_gram22_run0 : Option (Grid 11) := box35051_7_gram22_run0Rows.map Grid.ofRows
private theorem box35051_7_gram22_run0_eq : (box35051_7_gram12_right.bind (run row35051Orientation.signs 1 0x8193)) = box35051_7_gram22_run0 := by decide +kernel

private theorem box35051_7_gram22_run : box35051_7_gram12_right.bind (run row35051Orientation.signs 1 0x8193) = box35051_7_gram22_run0 :=
  box35051_7_gram22_run0_eq

private def box35051_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram22_run0 0 0 5 9 (-124871290805526) false).map Grid.toRows)
private def box35051_7_gram22_left : Option (Grid 11) := box35051_7_gram22_leftRows.map Grid.ofRows
private theorem box35051_7_gram22_left_eq : splitChild? row35051Orientation.signs box35051_7_gram22_run0 0 0 5 9 (-124871290805526) false = box35051_7_gram22_left := by decide +kernel

private def box35051_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram22_run0 0 0 5 9 (-124871290805526) true).map Grid.toRows)
private def box35051_7_gram22_right : Option (Grid 11) := box35051_7_gram22_rightRows.map Grid.ofRows
private theorem box35051_7_gram22_right_eq : splitChild? row35051Orientation.signs box35051_7_gram22_run0 0 0 5 9 (-124871290805526) true = box35051_7_gram22_right := by decide +kernel

private def box35051_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram22_left.bind (run row35051Orientation.signs 3 0xa69586958593))).map Grid.toRows)
private def box35051_7_gram23_run0 : Option (Grid 11) := box35051_7_gram23_run0Rows.map Grid.ofRows
private theorem box35051_7_gram23_run0_eq : (box35051_7_gram22_left.bind (run row35051Orientation.signs 3 0xa69586958593)) = box35051_7_gram23_run0 := by decide +kernel

private theorem box35051_7_gram23_run : box35051_7_gram22_left.bind (run row35051Orientation.signs 3 0xa69586958593) = box35051_7_gram23_run0 :=
  box35051_7_gram23_run0_eq

private def box35051_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram23_run0 0 0 1 9 (75122346128308) false).map Grid.toRows)
private def box35051_7_gram23_left : Option (Grid 11) := box35051_7_gram23_leftRows.map Grid.ofRows
private theorem box35051_7_gram23_left_eq : splitChild? row35051Orientation.signs box35051_7_gram23_run0 0 0 1 9 (75122346128308) false = box35051_7_gram23_left := by decide +kernel

private def box35051_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram23_run0 0 0 1 9 (75122346128308) true).map Grid.toRows)
private def box35051_7_gram23_right : Option (Grid 11) := box35051_7_gram23_rightRows.map Grid.ofRows
private theorem box35051_7_gram23_right_eq : splitChild? row35051Orientation.signs box35051_7_gram23_run0 0 0 1 9 (75122346128308) true = box35051_7_gram23_right := by decide +kernel

private def box35051_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram23_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031))).map Grid.toRows)
private def box35051_7_gram24_run0 : Option (Grid 11) := box35051_7_gram24_run0Rows.map Grid.ofRows
private theorem box35051_7_gram24_run0_eq : (box35051_7_gram23_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031)) = box35051_7_gram24_run0 := by decide +kernel

private theorem box35051_7_gram24_run : box35051_7_gram23_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031) = box35051_7_gram24_run0 :=
  box35051_7_gram24_run0_eq

private def box35051_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram24_run0 0 0 5 9 (-137002184747658) false).map Grid.toRows)
private def box35051_7_gram24_left : Option (Grid 11) := box35051_7_gram24_leftRows.map Grid.ofRows
private theorem box35051_7_gram24_left_eq : splitChild? row35051Orientation.signs box35051_7_gram24_run0 0 0 5 9 (-137002184747658) false = box35051_7_gram24_left := by decide +kernel

private def box35051_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram24_run0 0 0 5 9 (-137002184747658) true).map Grid.toRows)
private def box35051_7_gram24_right : Option (Grid 11) := box35051_7_gram24_rightRows.map Grid.ofRows
private theorem box35051_7_gram24_right_eq : splitChild? row35051Orientation.signs box35051_7_gram24_run0 0 0 5 9 (-137002184747658) true = box35051_7_gram24_right := by decide +kernel

private def box35051_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram24_left.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386a6958695619560948593645354915091))).map Grid.toRows)
private def box35051_7_gram25_run0 : Option (Grid 11) := box35051_7_gram25_run0Rows.map Grid.ofRows
private theorem box35051_7_gram25_run0_eq : (box35051_7_gram24_left.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386a6958695619560948593645354915091)) = box35051_7_gram25_run0 := by decide +kernel

private def box35051_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram25_run0.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386))).map Grid.toRows)
private def box35051_7_gram25_run8 : Option (Grid 11) := box35051_7_gram25_run8Rows.map Grid.ofRows
private theorem box35051_7_gram25_run8_eq : (box35051_7_gram25_run0.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386)) = box35051_7_gram25_run8 := by decide +kernel

private def box35051_7_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram25_run8.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a453))).map Grid.toRows)
private def box35051_7_gram25_run16 : Option (Grid 11) := box35051_7_gram25_run16Rows.map Grid.ofRows
private theorem box35051_7_gram25_run16_eq : (box35051_7_gram25_run8.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a453)) = box35051_7_gram25_run16 := by decide +kernel

private def box35051_7_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram25_run16.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a472974292414290))).map Grid.toRows)
private def box35051_7_gram25_run24 : Option (Grid 11) := box35051_7_gram25_run24Rows.map Grid.ofRows
private theorem box35051_7_gram25_run24_eq : (box35051_7_gram25_run16.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a082a472974292414290)) = box35051_7_gram25_run24 := by decide +kernel

private def box35051_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram25_run24.bind (run row35051Orientation.signs 1 0x40a5))).map Grid.toRows)
private def box35051_7_gram25_run32 : Option (Grid 11) := box35051_7_gram25_run32Rows.map Grid.ofRows
private theorem box35051_7_gram25_run32_eq : (box35051_7_gram25_run24.bind (run row35051Orientation.signs 1 0x40a5)) = box35051_7_gram25_run32 := by decide +kernel

private theorem box35051_7_gram25_run : box35051_7_gram24_left.bind (run row35051Orientation.signs 33 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386a6958695619560948593645354915091) = box35051_7_gram25_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386a6958695619560948593645354915091 box35051_7_gram25_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386 box35051_7_gram25_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a453 box35051_7_gram25_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x40a5a074a4537092a082a472974292414290 box35051_7_gram25_run24_eq (box35051_7_gram25_run32_eq))))

def box35051_7_gram25 : Tree 11 := .close 33 0x40a5a074a4537092a082a47297429241429021909280824042a7a386a263a653a4538261a0513210a386a186a6532160a386a6958695619560948593645354915091
private theorem box35051_7_gram25_checked : box35051_7_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram25_run (by decide +kernel)

private def box35051_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram24_right.bind (run row35051Orientation.signs 5 0xa386a6958695a9858593))).map Grid.toRows)
private def box35051_7_gram26_run0 : Option (Grid 11) := box35051_7_gram26_run0Rows.map Grid.ofRows
private theorem box35051_7_gram26_run0_eq : (box35051_7_gram24_right.bind (run row35051Orientation.signs 5 0xa386a6958695a9858593)) = box35051_7_gram26_run0 := by decide +kernel

private theorem box35051_7_gram26_run : box35051_7_gram24_right.bind (run row35051Orientation.signs 5 0xa386a6958695a9858593) = box35051_7_gram26_run0 :=
  box35051_7_gram26_run0_eq

private def box35051_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram26_run0 0 0 1 9 (67363830721277) false).map Grid.toRows)
private def box35051_7_gram26_left : Option (Grid 11) := box35051_7_gram26_leftRows.map Grid.ofRows
private theorem box35051_7_gram26_left_eq : splitChild? row35051Orientation.signs box35051_7_gram26_run0 0 0 1 9 (67363830721277) false = box35051_7_gram26_left := by decide +kernel

private def box35051_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram26_run0 0 0 1 9 (67363830721277) true).map Grid.toRows)
private def box35051_7_gram26_right : Option (Grid 11) := box35051_7_gram26_rightRows.map Grid.ofRows
private theorem box35051_7_gram26_right_eq : splitChild? row35051Orientation.signs box35051_7_gram26_run0 0 0 1 9 (67363830721277) true = box35051_7_gram26_right := by decide +kernel

private def box35051_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram26_left.bind (run row35051Orientation.signs 8 0x542042a7a48584935493a263526385915491539143915091))).map Grid.toRows)
private def box35051_7_gram27_run0 : Option (Grid 11) := box35051_7_gram27_run0Rows.map Grid.ofRows
private theorem box35051_7_gram27_run0_eq : (box35051_7_gram26_left.bind (run row35051Orientation.signs 8 0x542042a7a48584935493a263526385915491539143915091)) = box35051_7_gram27_run0 := by decide +kernel

private def box35051_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram27_run0.bind (run row35051Orientation.signs 4 0x542042a7a4858493))).map Grid.toRows)
private def box35051_7_gram27_run8 : Option (Grid 11) := box35051_7_gram27_run8Rows.map Grid.ofRows
private theorem box35051_7_gram27_run8_eq : (box35051_7_gram27_run0.bind (run row35051Orientation.signs 4 0x542042a7a4858493)) = box35051_7_gram27_run8 := by decide +kernel

private theorem box35051_7_gram27_run : box35051_7_gram26_left.bind (run row35051Orientation.signs 12 0x542042a7a48584935493a263526385915491539143915091) = box35051_7_gram27_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x542042a7a48584935493a263526385915491539143915091 box35051_7_gram27_run0_eq (box35051_7_gram27_run8_eq)

def box35051_7_gram27 : Tree 11 := .close 12 0x542042a7a48584935493a263526385915491539143915091
private theorem box35051_7_gram27_checked : box35051_7_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram27_run (by decide +kernel)

private def box35051_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram26_right.bind (run row35051Orientation.signs 8 0x543232909240524042a7a263a653a453425354915391439150919031))).map Grid.toRows)
private def box35051_7_gram28_run0 : Option (Grid 11) := box35051_7_gram28_run0Rows.map Grid.ofRows
private theorem box35051_7_gram28_run0_eq : (box35051_7_gram26_right.bind (run row35051Orientation.signs 8 0x543232909240524042a7a263a653a453425354915391439150919031)) = box35051_7_gram28_run0 := by decide +kernel

private def box35051_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram28_run0.bind (run row35051Orientation.signs 6 0x543232909240524042a7a263))).map Grid.toRows)
private def box35051_7_gram28_run8 : Option (Grid 11) := box35051_7_gram28_run8Rows.map Grid.ofRows
private theorem box35051_7_gram28_run8_eq : (box35051_7_gram28_run0.bind (run row35051Orientation.signs 6 0x543232909240524042a7a263)) = box35051_7_gram28_run8 := by decide +kernel

private theorem box35051_7_gram28_run : box35051_7_gram26_right.bind (run row35051Orientation.signs 14 0x543232909240524042a7a263a653a453425354915391439150919031) = box35051_7_gram28_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x543232909240524042a7a263a653a453425354915391439150919031 box35051_7_gram28_run0_eq (box35051_7_gram28_run8_eq)

def box35051_7_gram28 : Tree 11 := .close 14 0x543232909240524042a7a263a653a453425354915391439150919031
private theorem box35051_7_gram28_checked : box35051_7_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram28_run (by decide +kernel)

def box35051_7_gram26 : Tree 11 := .split 5 0xa386a6958695a9858593 1 9 (67363830721277) box35051_7_gram27 box35051_7_gram28
private theorem box35051_7_gram26_checked : box35051_7_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram26_run box35051_7_gram26_left_eq box35051_7_gram26_right_eq box35051_7_gram27_checked box35051_7_gram28_checked

def box35051_7_gram24 : Tree 11 := .split 7 0x8091403182308193439180919031 5 9 (-137002184747658) box35051_7_gram25 box35051_7_gram26
private theorem box35051_7_gram24_checked : box35051_7_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram24_run box35051_7_gram24_left_eq box35051_7_gram24_right_eq box35051_7_gram25_checked box35051_7_gram26_checked

private def box35051_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram23_right.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a186619560948493819364535491439140919031))).map Grid.toRows)
private def box35051_7_gram29_run0 : Option (Grid 11) := box35051_7_gram29_run0Rows.map Grid.ofRows
private theorem box35051_7_gram29_run0_eq : (box35051_7_gram23_right.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a186619560948493819364535491439140919031)) = box35051_7_gram29_run0 := by decide +kernel

private def box35051_7_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run0.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a1866195))).map Grid.toRows)
private def box35051_7_gram29_run8 : Option (Grid 11) := box35051_7_gram29_run8Rows.map Grid.ofRows
private theorem box35051_7_gram29_run8_eq : (box35051_7_gram29_run0.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a1866195)) = box35051_7_gram29_run8 := by decide +kernel

private def box35051_7_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run8.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a3867062))).map Grid.toRows)
private def box35051_7_gram29_run16 : Option (Grid 11) := box35051_7_gram29_run16Rows.map Grid.ofRows
private theorem box35051_7_gram29_run16_eq : (box35051_7_gram29_run8.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a3867062)) = box35051_7_gram29_run16 := by decide +kernel

private def box35051_7_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run16.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a3867194826121809740))).map Grid.toRows)
private def box35051_7_gram29_run24 : Option (Grid 11) := box35051_7_gram29_run24Rows.map Grid.ofRows
private theorem box35051_7_gram29_run24_eq : (box35051_7_gram29_run16.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a3867194826121809740)) = box35051_7_gram29_run24 := by decide +kernel

private def box35051_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run24.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653))).map Grid.toRows)
private def box35051_7_gram29_run32 : Option (Grid 11) := box35051_7_gram29_run32Rows.map Grid.ofRows
private theorem box35051_7_gram29_run32_eq : (box35051_7_gram29_run24.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653)) = box35051_7_gram29_run32 := by decide +kernel

private def box35051_7_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run32.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281))).map Grid.toRows)
private def box35051_7_gram29_run40 : Option (Grid 11) := box35051_7_gram29_run40Rows.map Grid.ofRows
private theorem box35051_7_gram29_run40_eq : (box35051_7_gram29_run32.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281)) = box35051_7_gram29_run40 := by decide +kernel

private def box35051_7_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run40.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653))).map Grid.toRows)
private def box35051_7_gram29_run48 : Option (Grid 11) := box35051_7_gram29_run48Rows.map Grid.ofRows
private theorem box35051_7_gram29_run48_eq : (box35051_7_gram29_run40.bind (run row35051Orientation.signs 8 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653)) = box35051_7_gram29_run48 := by decide +kernel

private def box35051_7_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run48.bind (run row35051Orientation.signs 8 0x408787a575a37092753292818741734171903280))).map Grid.toRows)
private def box35051_7_gram29_run56 : Option (Grid 11) := box35051_7_gram29_run56Rows.map Grid.ofRows
private theorem box35051_7_gram29_run56_eq : (box35051_7_gram29_run48.bind (run row35051Orientation.signs 8 0x408787a575a37092753292818741734171903280)) = box35051_7_gram29_run56 := by decide +kernel

private def box35051_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram29_run56.bind (run row35051Orientation.signs 2 0x408787a5))).map Grid.toRows)
private def box35051_7_gram29_run64 : Option (Grid 11) := box35051_7_gram29_run64Rows.map Grid.ofRows
private theorem box35051_7_gram29_run64_eq : (box35051_7_gram29_run56.bind (run row35051Orientation.signs 2 0x408787a5)) = box35051_7_gram29_run64 := by decide +kernel

private theorem box35051_7_gram29_run : box35051_7_gram23_right.bind (run row35051Orientation.signs 66 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a186619560948493819364535491439140919031) = box35051_7_gram29_run64 :=
  run_from_eq row35051Orientation.signs 8 58 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a186619560948493819364535491439140919031 box35051_7_gram29_run0_eq (run_from_eq row35051Orientation.signs 8 50 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a1866195 box35051_7_gram29_run8_eq (run_from_eq row35051Orientation.signs 8 42 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a3867062 box35051_7_gram29_run16_eq (run_from_eq row35051Orientation.signs 8 34 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a3867194826121809740 box35051_7_gram29_run24_eq (run_from_eq row35051Orientation.signs 8 26 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653 box35051_7_gram29_run32_eq (run_from_eq row35051Orientation.signs 8 18 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281 box35051_7_gram29_run40_eq (run_from_eq row35051Orientation.signs 8 10 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653 box35051_7_gram29_run48_eq (run_from_eq row35051Orientation.signs 8 2 0x408787a575a37092753292818741734171903280 box35051_7_gram29_run56_eq (box35051_7_gram29_run64_eq))))))))

def box35051_7_gram29 : Tree 11 := .close 66 0x408787a575a3709275329281874173417190328097408240321082a742a7a2635263a653a453706221903210a38676a3a6539281218082a77354a263321075a8a386a653874173412180a386719482612180974082a79784a263a65387403210a386706286918091a381543140312160a186619560948493819364535491439140919031
private theorem box35051_7_gram29_checked : box35051_7_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram29_run (by decide +kernel)

def box35051_7_gram23 : Tree 11 := .split 3 0xa69586958593 1 9 (75122346128308) box35051_7_gram24 box35051_7_gram29
private theorem box35051_7_gram23_checked : box35051_7_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram23_run box35051_7_gram23_left_eq box35051_7_gram23_right_eq box35051_7_gram24_checked box35051_7_gram29_checked

private def box35051_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram22_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_7_gram30_run0 : Option (Grid 11) := box35051_7_gram30_run0Rows.map Grid.ofRows
private theorem box35051_7_gram30_run0_eq : (box35051_7_gram22_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_7_gram30_run0 := by decide +kernel

private theorem box35051_7_gram30_run : box35051_7_gram22_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_7_gram30_run0 :=
  box35051_7_gram30_run0_eq

private def box35051_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram30_run0 0 0 1 9 (75122346128308) false).map Grid.toRows)
private def box35051_7_gram30_left : Option (Grid 11) := box35051_7_gram30_leftRows.map Grid.ofRows
private theorem box35051_7_gram30_left_eq : splitChild? row35051Orientation.signs box35051_7_gram30_run0 0 0 1 9 (75122346128308) false = box35051_7_gram30_left := by decide +kernel

private def box35051_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram30_run0 0 0 1 9 (75122346128308) true).map Grid.toRows)
private def box35051_7_gram30_right : Option (Grid 11) := box35051_7_gram30_rightRows.map Grid.ofRows
private theorem box35051_7_gram30_right_eq : splitChild? row35051Orientation.signs box35051_7_gram30_run0 0 0 1 9 (75122346128308) true = box35051_7_gram30_right := by decide +kernel

private def box35051_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram30_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a398a695a095a985a065526360538591549153918091509140919031))).map Grid.toRows)
private def box35051_7_gram31_run0 : Option (Grid 11) := box35051_7_gram31_run0Rows.map Grid.ofRows
private theorem box35051_7_gram31_run0_eq : (box35051_7_gram30_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a398a695a095a985a065526360538591549153918091509140919031)) = box35051_7_gram31_run0 := by decide +kernel

private def box35051_7_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram31_run0.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a398a695a095a985a0655263))).map Grid.toRows)
private def box35051_7_gram31_run8 : Option (Grid 11) := box35051_7_gram31_run8Rows.map Grid.ofRows
private theorem box35051_7_gram31_run8_eq : (box35051_7_gram31_run0.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a398a695a095a985a0655263)) = box35051_7_gram31_run8 := by decide +kernel

private def box35051_7_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram31_run8.bind (run row35051Orientation.signs 3 0x42a7a263a480))).map Grid.toRows)
private def box35051_7_gram31_run16 : Option (Grid 11) := box35051_7_gram31_run16Rows.map Grid.ofRows
private theorem box35051_7_gram31_run16_eq : (box35051_7_gram31_run8.bind (run row35051Orientation.signs 3 0x42a7a263a480)) = box35051_7_gram31_run16 := by decide +kernel

private theorem box35051_7_gram31_run : box35051_7_gram30_left.bind (run row35051Orientation.signs 19 0x42a7a263a48042503250a398a695a095a985a065526360538591549153918091509140919031) = box35051_7_gram31_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x42a7a263a48042503250a398a695a095a985a065526360538591549153918091509140919031 box35051_7_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x42a7a263a48042503250a398a695a095a985a0655263 box35051_7_gram31_run8_eq (box35051_7_gram31_run16_eq))

def box35051_7_gram31 : Tree 11 := .close 19 0x42a7a263a48042503250a398a695a095a985a065526360538591549153918091509140919031
private theorem box35051_7_gram31_checked : box35051_7_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram31_run (by decide +kernel)

private def box35051_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram30_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031))).map Grid.toRows)
private def box35051_7_gram32_run0 : Option (Grid 11) := box35051_7_gram32_run0Rows.map Grid.ofRows
private theorem box35051_7_gram32_run0_eq : (box35051_7_gram30_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031)) = box35051_7_gram32_run0 := by decide +kernel

private theorem box35051_7_gram32_run : box35051_7_gram30_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031) = box35051_7_gram32_run0 :=
  box35051_7_gram32_run0_eq

private def box35051_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram32_run0 0 0 5 9 (-112740396863395) false).map Grid.toRows)
private def box35051_7_gram32_left : Option (Grid 11) := box35051_7_gram32_leftRows.map Grid.ofRows
private theorem box35051_7_gram32_left_eq : splitChild? row35051Orientation.signs box35051_7_gram32_run0 0 0 5 9 (-112740396863395) false = box35051_7_gram32_left := by decide +kernel

private def box35051_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram32_run0 0 0 5 9 (-112740396863395) true).map Grid.toRows)
private def box35051_7_gram32_right : Option (Grid 11) := box35051_7_gram32_rightRows.map Grid.ofRows
private theorem box35051_7_gram32_right_eq : splitChild? row35051Orientation.signs box35051_7_gram32_run0 0 0 5 9 (-112740396863395) true = box35051_7_gram32_right := by decide +kernel

private def box35051_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram32_left.bind (run row35051Orientation.signs 8 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a6958695a095a98560948593645354915091))).map Grid.toRows)
private def box35051_7_gram33_run0 : Option (Grid 11) := box35051_7_gram33_run0Rows.map Grid.ofRows
private theorem box35051_7_gram33_run0_eq : (box35051_7_gram32_left.bind (run row35051Orientation.signs 8 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a6958695a095a98560948593645354915091)) = box35051_7_gram33_run0 := by decide +kernel

private def box35051_7_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram33_run0.bind (run row35051Orientation.signs 8 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a695))).map Grid.toRows)
private def box35051_7_gram33_run8 : Option (Grid 11) := box35051_7_gram33_run8Rows.map Grid.ofRows
private theorem box35051_7_gram33_run8_eq : (box35051_7_gram33_run0.bind (run row35051Orientation.signs 8 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a695)) = box35051_7_gram33_run8 := by decide +kernel

private def box35051_7_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram33_run8.bind (run row35051Orientation.signs 8 0x90429261219092808240612082a761946094))).map Grid.toRows)
private def box35051_7_gram33_run16 : Option (Grid 11) := box35051_7_gram33_run16Rows.map Grid.ofRows
private theorem box35051_7_gram33_run16_eq : (box35051_7_gram33_run8.bind (run row35051Orientation.signs 8 0x90429261219092808240612082a761946094)) = box35051_7_gram33_run16 := by decide +kernel

private def box35051_7_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram33_run16.bind (run row35051Orientation.signs 1 0x9042))).map Grid.toRows)
private def box35051_7_gram33_run24 : Option (Grid 11) := box35051_7_gram33_run24Rows.map Grid.ofRows
private theorem box35051_7_gram33_run24_eq : (box35051_7_gram33_run16.bind (run row35051Orientation.signs 1 0x9042)) = box35051_7_gram33_run24 := by decide +kernel

private theorem box35051_7_gram33_run : box35051_7_gram32_left.bind (run row35051Orientation.signs 25 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a6958695a095a98560948593645354915091) = box35051_7_gram33_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a6958695a095a98560948593645354915091 box35051_7_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a695 box35051_7_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x90429261219092808240612082a761946094 box35051_7_gram33_run16_eq (box35051_7_gram33_run24_eq)))

def box35051_7_gram33 : Tree 11 := .close 25 0x90429261219092808240612082a7619460948740642042a7a2637062a480a386a6958695a095a98560948593645354915091
private theorem box35051_7_gram33_checked : box35051_7_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram33_run (by decide +kernel)

private def box35051_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram32_right.bind (run row35051Orientation.signs 8 0x64324250325052406420542042a76495a2956095a985a48552639253425385915491539150915490))).map Grid.toRows)
private def box35051_7_gram34_run0 : Option (Grid 11) := box35051_7_gram34_run0Rows.map Grid.ofRows
private theorem box35051_7_gram34_run0_eq : (box35051_7_gram32_right.bind (run row35051Orientation.signs 8 0x64324250325052406420542042a76495a2956095a985a48552639253425385915491539150915490)) = box35051_7_gram34_run0 := by decide +kernel

private def box35051_7_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram34_run0.bind (run row35051Orientation.signs 8 0x64324250325052406420542042a76495a2956095a985a485))).map Grid.toRows)
private def box35051_7_gram34_run8 : Option (Grid 11) := box35051_7_gram34_run8Rows.map Grid.ofRows
private theorem box35051_7_gram34_run8_eq : (box35051_7_gram34_run0.bind (run row35051Orientation.signs 8 0x64324250325052406420542042a76495a2956095a985a485)) = box35051_7_gram34_run8 := by decide +kernel

private def box35051_7_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram34_run8.bind (run row35051Orientation.signs 4 0x6432425032505240))).map Grid.toRows)
private def box35051_7_gram34_run16 : Option (Grid 11) := box35051_7_gram34_run16Rows.map Grid.ofRows
private theorem box35051_7_gram34_run16_eq : (box35051_7_gram34_run8.bind (run row35051Orientation.signs 4 0x6432425032505240)) = box35051_7_gram34_run16 := by decide +kernel

private theorem box35051_7_gram34_run : box35051_7_gram32_right.bind (run row35051Orientation.signs 20 0x64324250325052406420542042a76495a2956095a985a48552639253425385915491539150915490) = box35051_7_gram34_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x64324250325052406420542042a76495a2956095a985a48552639253425385915491539150915490 box35051_7_gram34_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x64324250325052406420542042a76495a2956095a985a485 box35051_7_gram34_run8_eq (box35051_7_gram34_run16_eq))

def box35051_7_gram34 : Tree 11 := .close 20 0x64324250325052406420542042a76495a2956095a985a48552639253425385915491539150915490
private theorem box35051_7_gram34_checked : box35051_7_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram34_run (by decide +kernel)

def box35051_7_gram32 : Tree 11 := .split 8 0x8490809140318193a083439180919031 5 9 (-112740396863395) box35051_7_gram33 box35051_7_gram34
private theorem box35051_7_gram32_checked : box35051_7_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram32_run box35051_7_gram32_left_eq box35051_7_gram32_right_eq box35051_7_gram33_checked box35051_7_gram34_checked

def box35051_7_gram30 : Tree 11 := .split 1 0x8593 1 9 (75122346128308) box35051_7_gram31 box35051_7_gram32
private theorem box35051_7_gram30_checked : box35051_7_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram30_run box35051_7_gram30_left_eq box35051_7_gram30_right_eq box35051_7_gram31_checked box35051_7_gram32_checked

def box35051_7_gram22 : Tree 11 := .split 1 0x8193 5 9 (-124871290805526) box35051_7_gram23 box35051_7_gram30
private theorem box35051_7_gram22_checked : box35051_7_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram22_run box35051_7_gram22_left_eq box35051_7_gram22_right_eq box35051_7_gram23_checked box35051_7_gram30_checked

def box35051_7_gram12 : Tree 11 := .split 1 0x8593 1 9 (59605315314246) box35051_7_gram13 box35051_7_gram22
private theorem box35051_7_gram12_checked : box35051_7_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram12_run box35051_7_gram12_left_eq box35051_7_gram12_right_eq box35051_7_gram13_checked box35051_7_gram22_checked

def box35051_7_gram2 : Tree 11 := .split 2 0x85318193 5 9 (-149133078689789) box35051_7_gram3 box35051_7_gram12
private theorem box35051_7_gram2_checked : box35051_7_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram2_run box35051_7_gram2_left_eq box35051_7_gram2_right_eq box35051_7_gram3_checked box35051_7_gram12_checked

private theorem box35051_7_gram35_run : box35051_7_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram1_right

private def box35051_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram1_right 0 0 5 9 (-134287382671803) false).map Grid.toRows)
private def box35051_7_gram35_left : Option (Grid 11) := box35051_7_gram35_leftRows.map Grid.ofRows
private theorem box35051_7_gram35_left_eq : splitChild? row35051Orientation.signs box35051_7_gram1_right 0 0 5 9 (-134287382671803) false = box35051_7_gram35_left := by decide +kernel

private def box35051_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram1_right 0 0 5 9 (-134287382671803) true).map Grid.toRows)
private def box35051_7_gram35_right : Option (Grid 11) := box35051_7_gram35_rightRows.map Grid.ofRows
private theorem box35051_7_gram35_right_eq : splitChild? row35051Orientation.signs box35051_7_gram1_right 0 0 5 9 (-134287382671803) true = box35051_7_gram35_right := by decide +kernel

private def box35051_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram35_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_7_gram36_run0 : Option (Grid 11) := box35051_7_gram36_run0Rows.map Grid.ofRows
private theorem box35051_7_gram36_run0_eq : (box35051_7_gram35_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_7_gram36_run0 := by decide +kernel

private theorem box35051_7_gram36_run : box35051_7_gram35_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_7_gram36_run0 :=
  box35051_7_gram36_run0_eq

def box35051_7_gram36 : Tree 11 := .close 1 0x9051
private theorem box35051_7_gram36_checked : box35051_7_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram36_run (by decide +kernel)

private theorem box35051_7_gram37_run : box35051_7_gram35_right.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram35_right :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram35_right

private def box35051_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram35_right 0 0 1 9 (121673438570493) false).map Grid.toRows)
private def box35051_7_gram37_left : Option (Grid 11) := box35051_7_gram37_leftRows.map Grid.ofRows
private theorem box35051_7_gram37_left_eq : splitChild? row35051Orientation.signs box35051_7_gram35_right 0 0 1 9 (121673438570493) false = box35051_7_gram37_left := by decide +kernel

private def box35051_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram35_right 0 0 1 9 (121673438570493) true).map Grid.toRows)
private def box35051_7_gram37_right : Option (Grid 11) := box35051_7_gram37_rightRows.map Grid.ofRows
private theorem box35051_7_gram37_right_eq : splitChild? row35051Orientation.signs box35051_7_gram35_right 0 0 1 9 (121673438570493) true = box35051_7_gram37_right := by decide +kernel

private def box35051_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram37_left.bind (run row35051Orientation.signs 6 0x543140318193439150919031))).map Grid.toRows)
private def box35051_7_gram38_run0 : Option (Grid 11) := box35051_7_gram38_run0Rows.map Grid.ofRows
private theorem box35051_7_gram38_run0_eq : (box35051_7_gram37_left.bind (run row35051Orientation.signs 6 0x543140318193439150919031)) = box35051_7_gram38_run0 := by decide +kernel

private theorem box35051_7_gram38_run : box35051_7_gram37_left.bind (run row35051Orientation.signs 6 0x543140318193439150919031) = box35051_7_gram38_run0 :=
  box35051_7_gram38_run0_eq

private def box35051_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram38_run0 0 0 5 9 (-117448442796533) false).map Grid.toRows)
private def box35051_7_gram38_left : Option (Grid 11) := box35051_7_gram38_leftRows.map Grid.ofRows
private theorem box35051_7_gram38_left_eq : splitChild? row35051Orientation.signs box35051_7_gram38_run0 0 0 5 9 (-117448442796533) false = box35051_7_gram38_left := by decide +kernel

private def box35051_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram38_run0 0 0 5 9 (-117448442796533) true).map Grid.toRows)
private def box35051_7_gram38_right : Option (Grid 11) := box35051_7_gram38_rightRows.map Grid.ofRows
private theorem box35051_7_gram38_right_eq : splitChild? row35051Orientation.signs box35051_7_gram38_run0 0 0 5 9 (-117448442796533) true = box35051_7_gram38_right := by decide +kernel

private def box35051_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram38_left.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a69586956195a98560948593645354915091))).map Grid.toRows)
private def box35051_7_gram39_run0 : Option (Grid 11) := box35051_7_gram39_run0Rows.map Grid.ofRows
private theorem box35051_7_gram39_run0_eq : (box35051_7_gram38_left.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a69586956195a98560948593645354915091)) = box35051_7_gram39_run0 := by decide +kernel

private def box35051_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram39_run0.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a695))).map Grid.toRows)
private def box35051_7_gram39_run8 : Option (Grid 11) := box35051_7_gram39_run8Rows.map Grid.ofRows
private theorem box35051_7_gram39_run8_eq : (box35051_7_gram39_run0.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a695)) = box35051_7_gram39_run8 := by decide +kernel

private def box35051_7_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram39_run8.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a45342532160))).map Grid.toRows)
private def box35051_7_gram39_run16 : Option (Grid 11) := box35051_7_gram39_run16Rows.map Grid.ofRows
private theorem box35051_7_gram39_run16_eq : (box35051_7_gram39_run8.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a45342532160)) = box35051_7_gram39_run16 := by decide +kernel

private def box35051_7_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram39_run16.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263))).map Grid.toRows)
private def box35051_7_gram39_run24 : Option (Grid 11) := box35051_7_gram39_run24Rows.map Grid.ofRows
private theorem box35051_7_gram39_run24_eq : (box35051_7_gram39_run16.bind (run row35051Orientation.signs 8 0x42304320321042a73254a2535240213042a754963254a2635263)) = box35051_7_gram39_run24 := by decide +kernel

private def box35051_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram39_run24.bind (run row35051Orientation.signs 5 0x42304320321042a73254))).map Grid.toRows)
private def box35051_7_gram39_run32 : Option (Grid 11) := box35051_7_gram39_run32Rows.map Grid.ofRows
private theorem box35051_7_gram39_run32_eq : (box35051_7_gram39_run24.bind (run row35051Orientation.signs 5 0x42304320321042a73254)) = box35051_7_gram39_run32 := by decide +kernel

private theorem box35051_7_gram39_run : box35051_7_gram38_left.bind (run row35051Orientation.signs 37 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a69586956195a98560948593645354915091) = box35051_7_gram39_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a69586956195a98560948593645354915091 box35051_7_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 21 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a695 box35051_7_gram39_run8_eq (run_from_eq row35051Orientation.signs 8 13 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a45342532160 box35051_7_gram39_run16_eq (run_from_eq row35051Orientation.signs 8 5 0x42304320321042a73254a2535240213042a754963254a2635263 box35051_7_gram39_run24_eq (box35051_7_gram39_run32_eq))))

def box35051_7_gram39 : Tree 11 := .close 37 0x42304320321042a73254a2535240213042a754963254a2635263a6536420321042a7a263a453425321603210a3866094a65364812160a386a69586956195a98560948593645354915091
private theorem box35051_7_gram39_checked : box35051_7_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram39_run (by decide +kernel)

private def box35051_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram38_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593))).map Grid.toRows)
private def box35051_7_gram40_run0 : Option (Grid 11) := box35051_7_gram40_run0Rows.map Grid.ofRows
private theorem box35051_7_gram40_run0_eq : (box35051_7_gram38_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593)) = box35051_7_gram40_run0 := by decide +kernel

private theorem box35051_7_gram40_run : box35051_7_gram38_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593) = box35051_7_gram40_run0 :=
  box35051_7_gram40_run0_eq

private def box35051_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram40_run0 0 0 1 9 (106156407756431) false).map Grid.toRows)
private def box35051_7_gram40_left : Option (Grid 11) := box35051_7_gram40_leftRows.map Grid.ofRows
private theorem box35051_7_gram40_left_eq : splitChild? row35051Orientation.signs box35051_7_gram40_run0 0 0 1 9 (106156407756431) false = box35051_7_gram40_left := by decide +kernel

private def box35051_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram40_run0 0 0 1 9 (106156407756431) true).map Grid.toRows)
private def box35051_7_gram40_right : Option (Grid 11) := box35051_7_gram40_rightRows.map Grid.ofRows
private theorem box35051_7_gram40_right_eq : splitChild? row35051Orientation.signs box35051_7_gram40_run0 0 0 1 9 (106156407756431) true = box35051_7_gram40_right := by decide +kernel

private def box35051_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram40_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6957062a980a480a09560948493439180919031))).map Grid.toRows)
private def box35051_7_gram41_run0 : Option (Grid 11) := box35051_7_gram41_run0Rows.map Grid.ofRows
private theorem box35051_7_gram41_run0_eq : (box35051_7_gram40_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6957062a980a480a09560948493439180919031)) = box35051_7_gram41_run0 := by decide +kernel

private def box35051_7_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram41_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6957062))).map Grid.toRows)
private def box35051_7_gram41_run8 : Option (Grid 11) := box35051_7_gram41_run8Rows.map Grid.ofRows
private theorem box35051_7_gram41_run8_eq : (box35051_7_gram41_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6957062)) = box35051_7_gram41_run8 := by decide +kernel

private def box35051_7_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram41_run8.bind (run row35051Orientation.signs 2 0x32808240))).map Grid.toRows)
private def box35051_7_gram41_run16 : Option (Grid 11) := box35051_7_gram41_run16Rows.map Grid.ofRows
private theorem box35051_7_gram41_run16_eq : (box35051_7_gram41_run8.bind (run row35051Orientation.signs 2 0x32808240)) = box35051_7_gram41_run16 := by decide +kernel

private theorem box35051_7_gram41_run : box35051_7_gram40_left.bind (run row35051Orientation.signs 18 0x32808240324082a742a7a2638740a398a6957062a980a480a09560948493439180919031) = box35051_7_gram41_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x32808240324082a742a7a2638740a398a6957062a980a480a09560948493439180919031 box35051_7_gram41_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x32808240324082a742a7a2638740a398a6957062 box35051_7_gram41_run8_eq (box35051_7_gram41_run16_eq))

def box35051_7_gram41 : Tree 11 := .close 18 0x32808240324082a742a7a2638740a398a6957062a980a480a09560948493439180919031
private theorem box35051_7_gram41_checked : box35051_7_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram41_run (by decide +kernel)

private def box35051_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram40_right.bind (run row35051Orientation.signs 8 0x42a7a274a26342533210a398a695a980a48021606195a0956094849354914391809150919031))).map Grid.toRows)
private def box35051_7_gram42_run0 : Option (Grid 11) := box35051_7_gram42_run0Rows.map Grid.ofRows
private theorem box35051_7_gram42_run0_eq : (box35051_7_gram40_right.bind (run row35051Orientation.signs 8 0x42a7a274a26342533210a398a695a980a48021606195a0956094849354914391809150919031)) = box35051_7_gram42_run0 := by decide +kernel

private def box35051_7_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram42_run0.bind (run row35051Orientation.signs 8 0x42a7a274a26342533210a398a695a980a48021606195))).map Grid.toRows)
private def box35051_7_gram42_run8 : Option (Grid 11) := box35051_7_gram42_run8Rows.map Grid.ofRows
private theorem box35051_7_gram42_run8_eq : (box35051_7_gram42_run0.bind (run row35051Orientation.signs 8 0x42a7a274a26342533210a398a695a980a48021606195)) = box35051_7_gram42_run8 := by decide +kernel

private def box35051_7_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram42_run8.bind (run row35051Orientation.signs 3 0x42a7a274a263))).map Grid.toRows)
private def box35051_7_gram42_run16 : Option (Grid 11) := box35051_7_gram42_run16Rows.map Grid.ofRows
private theorem box35051_7_gram42_run16_eq : (box35051_7_gram42_run8.bind (run row35051Orientation.signs 3 0x42a7a274a263)) = box35051_7_gram42_run16 := by decide +kernel

private theorem box35051_7_gram42_run : box35051_7_gram40_right.bind (run row35051Orientation.signs 19 0x42a7a274a26342533210a398a695a980a48021606195a0956094849354914391809150919031) = box35051_7_gram42_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x42a7a274a26342533210a398a695a980a48021606195a0956094849354914391809150919031 box35051_7_gram42_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x42a7a274a26342533210a398a695a980a48021606195 box35051_7_gram42_run8_eq (box35051_7_gram42_run16_eq))

def box35051_7_gram42 : Tree 11 := .close 19 0x42a7a274a26342533210a398a695a980a48021606195a0956094849354914391809150919031
private theorem box35051_7_gram42_checked : box35051_7_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram42_run (by decide +kernel)

def box35051_7_gram40 : Tree 11 := .split 7 0x6481a0518695a1956195a9858593 1 9 (106156407756431) box35051_7_gram41 box35051_7_gram42
private theorem box35051_7_gram40_checked : box35051_7_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram40_run box35051_7_gram40_left_eq box35051_7_gram40_right_eq box35051_7_gram41_checked box35051_7_gram42_checked

def box35051_7_gram38 : Tree 11 := .split 6 0x543140318193439150919031 5 9 (-117448442796533) box35051_7_gram39 box35051_7_gram40
private theorem box35051_7_gram38_checked : box35051_7_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram38_run box35051_7_gram38_left_eq box35051_7_gram38_right_eq box35051_7_gram39_checked box35051_7_gram40_checked

private def box35051_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram37_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_7_gram43_run0 : Option (Grid 11) := box35051_7_gram43_run0Rows.map Grid.ofRows
private theorem box35051_7_gram43_run0_eq : (box35051_7_gram37_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_7_gram43_run0 := by decide +kernel

private theorem box35051_7_gram43_run : box35051_7_gram37_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_7_gram43_run0 :=
  box35051_7_gram43_run0_eq

def box35051_7_gram43 : Tree 11 := .close 1 0x9051
private theorem box35051_7_gram43_checked : box35051_7_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram43_run (by decide +kernel)

def box35051_7_gram37 : Tree 11 := .split 0 0x0 1 9 (121673438570493) box35051_7_gram38 box35051_7_gram43
private theorem box35051_7_gram37_checked : box35051_7_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram37_run box35051_7_gram37_left_eq box35051_7_gram37_right_eq box35051_7_gram38_checked box35051_7_gram43_checked

def box35051_7_gram35 : Tree 11 := .split 0 0x0 5 9 (-134287382671803) box35051_7_gram36 box35051_7_gram37
private theorem box35051_7_gram35_checked : box35051_7_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram35_run box35051_7_gram35_left_eq box35051_7_gram35_right_eq box35051_7_gram36_checked box35051_7_gram37_checked

def box35051_7_gram1 : Tree 11 := .split 0 0x0 1 9 (90639376942370) box35051_7_gram2 box35051_7_gram35
private theorem box35051_7_gram1_checked : box35051_7_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram1_run box35051_7_gram1_left_eq box35051_7_gram1_right_eq box35051_7_gram2_checked box35051_7_gram35_checked

private theorem box35051_7_gram44_run : box35051_7_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram0_right

private def box35051_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram0_right 0 0 1 9 (113113954072219) false).map Grid.toRows)
private def box35051_7_gram44_left : Option (Grid 11) := box35051_7_gram44_leftRows.map Grid.ofRows
private theorem box35051_7_gram44_left_eq : splitChild? row35051Orientation.signs box35051_7_gram0_right 0 0 1 9 (113113954072219) false = box35051_7_gram44_left := by decide +kernel

private def box35051_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram0_right 0 0 1 9 (113113954072219) true).map Grid.toRows)
private def box35051_7_gram44_right : Option (Grid 11) := box35051_7_gram44_rightRows.map Grid.ofRows
private theorem box35051_7_gram44_right_eq : splitChild? row35051Orientation.signs box35051_7_gram0_right 0 0 1 9 (113113954072219) true = box35051_7_gram44_right := by decide +kernel

private theorem box35051_7_gram45_run : box35051_7_gram44_left.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram44_left :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram44_left

private def box35051_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram44_left 0 0 5 9 (-52085927152737) false).map Grid.toRows)
private def box35051_7_gram45_left : Option (Grid 11) := box35051_7_gram45_leftRows.map Grid.ofRows
private theorem box35051_7_gram45_left_eq : splitChild? row35051Orientation.signs box35051_7_gram44_left 0 0 5 9 (-52085927152737) false = box35051_7_gram45_left := by decide +kernel

private def box35051_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram44_left 0 0 5 9 (-52085927152737) true).map Grid.toRows)
private def box35051_7_gram45_right : Option (Grid 11) := box35051_7_gram45_rightRows.map Grid.ofRows
private theorem box35051_7_gram45_right_eq : splitChild? row35051Orientation.signs box35051_7_gram44_left 0 0 5 9 (-52085927152737) true = box35051_7_gram45_right := by decide +kernel

private def box35051_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram45_left.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_7_gram46_run0 : Option (Grid 11) := box35051_7_gram46_run0Rows.map Grid.ofRows
private theorem box35051_7_gram46_run0_eq : (box35051_7_gram45_left.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_7_gram46_run0 := by decide +kernel

private theorem box35051_7_gram46_run : box35051_7_gram45_left.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_7_gram46_run0 :=
  box35051_7_gram46_run0_eq

private def box35051_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram46_run0 0 0 1 9 (70842603879171) false).map Grid.toRows)
private def box35051_7_gram46_left : Option (Grid 11) := box35051_7_gram46_leftRows.map Grid.ofRows
private theorem box35051_7_gram46_left_eq : splitChild? row35051Orientation.signs box35051_7_gram46_run0 0 0 1 9 (70842603879171) false = box35051_7_gram46_left := by decide +kernel

private def box35051_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram46_run0 0 0 1 9 (70842603879171) true).map Grid.toRows)
private def box35051_7_gram46_right : Option (Grid 11) := box35051_7_gram46_rightRows.map Grid.ofRows
private theorem box35051_7_gram46_right_eq : splitChild? row35051Orientation.signs box35051_7_gram46_run0 0 0 1 9 (70842603879171) true = box35051_7_gram46_right := by decide +kernel

private def box35051_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram46_left.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a195a985526385415490a1903250a0958193a08380915091))).map Grid.toRows)
private def box35051_7_gram47_run0 : Option (Grid 11) := box35051_7_gram47_run0Rows.map Grid.ofRows
private theorem box35051_7_gram47_run0_eq : (box35051_7_gram46_left.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a195a985526385415490a1903250a0958193a08380915091)) = box35051_7_gram47_run0 := by decide +kernel

private def box35051_7_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram47_run0.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a195a98552638541))).map Grid.toRows)
private def box35051_7_gram47_run8 : Option (Grid 11) := box35051_7_gram47_run8Rows.map Grid.ofRows
private theorem box35051_7_gram47_run8_eq : (box35051_7_gram47_run0.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a195a98552638541)) = box35051_7_gram47_run8 := by decide +kernel

private def box35051_7_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram47_run8.bind (run row35051Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box35051_7_gram47_run16 : Option (Grid 11) := box35051_7_gram47_run16Rows.map Grid.ofRows
private theorem box35051_7_gram47_run16_eq : (box35051_7_gram47_run8.bind (run row35051Orientation.signs 1 0x42a7)) = box35051_7_gram47_run16 := by decide +kernel

private theorem box35051_7_gram47_run : box35051_7_gram46_left.bind (run row35051Orientation.signs 17 0x42a7a253a4814250a398a195a985526385415490a1903250a0958193a08380915091) = box35051_7_gram47_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x42a7a253a4814250a398a195a985526385415490a1903250a0958193a08380915091 box35051_7_gram47_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x42a7a253a4814250a398a195a98552638541 box35051_7_gram47_run8_eq (box35051_7_gram47_run16_eq))

def box35051_7_gram47 : Tree 11 := .close 17 0x42a7a253a4814250a398a195a985526385415490a1903250a0958193a08380915091
private theorem box35051_7_gram47_checked : box35051_7_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram47_run (by decide +kernel)

private def box35051_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram46_right.bind (run row35051Orientation.signs 5 0x40318193439180919031))).map Grid.toRows)
private def box35051_7_gram48_run0 : Option (Grid 11) := box35051_7_gram48_run0Rows.map Grid.ofRows
private theorem box35051_7_gram48_run0_eq : (box35051_7_gram46_right.bind (run row35051Orientation.signs 5 0x40318193439180919031)) = box35051_7_gram48_run0 := by decide +kernel

private theorem box35051_7_gram48_run : box35051_7_gram46_right.bind (run row35051Orientation.signs 5 0x40318193439180919031) = box35051_7_gram48_run0 :=
  box35051_7_gram48_run0_eq

private def box35051_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram48_run0 0 0 5 9 (-76347715037000) false).map Grid.toRows)
private def box35051_7_gram48_left : Option (Grid 11) := box35051_7_gram48_leftRows.map Grid.ofRows
private theorem box35051_7_gram48_left_eq : splitChild? row35051Orientation.signs box35051_7_gram48_run0 0 0 5 9 (-76347715037000) false = box35051_7_gram48_left := by decide +kernel

private def box35051_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram48_run0 0 0 5 9 (-76347715037000) true).map Grid.toRows)
private def box35051_7_gram48_right : Option (Grid 11) := box35051_7_gram48_rightRows.map Grid.ofRows
private theorem box35051_7_gram48_right_eq : splitChild? row35051Orientation.signs box35051_7_gram48_run0 0 0 5 9 (-76347715037000) true = box35051_7_gram48_right := by decide +kernel

private def box35051_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram48_left.bind (run row35051Orientation.signs 3 0xa395a9858593))).map Grid.toRows)
private def box35051_7_gram49_run0 : Option (Grid 11) := box35051_7_gram49_run0Rows.map Grid.ofRows
private theorem box35051_7_gram49_run0_eq : (box35051_7_gram48_left.bind (run row35051Orientation.signs 3 0xa395a9858593)) = box35051_7_gram49_run0 := by decide +kernel

private theorem box35051_7_gram49_run : box35051_7_gram48_left.bind (run row35051Orientation.signs 3 0xa395a9858593) = box35051_7_gram49_run0 :=
  box35051_7_gram49_run0_eq

private def box35051_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram49_run0 0 0 1 9 (91978278975695) false).map Grid.toRows)
private def box35051_7_gram49_left : Option (Grid 11) := box35051_7_gram49_leftRows.map Grid.ofRows
private theorem box35051_7_gram49_left_eq : splitChild? row35051Orientation.signs box35051_7_gram49_run0 0 0 1 9 (91978278975695) false = box35051_7_gram49_left := by decide +kernel

private def box35051_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram49_run0 0 0 1 9 (91978278975695) true).map Grid.toRows)
private def box35051_7_gram49_right : Option (Grid 11) := box35051_7_gram49_rightRows.map Grid.ofRows
private theorem box35051_7_gram49_right_eq : splitChild? row35051Orientation.signs box35051_7_gram49_run0 0 0 1 9 (91978278975695) true = box35051_7_gram49_right := by decide +kernel

private def box35051_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram49_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a49054903250a398a9858593539150919031))).map Grid.toRows)
private def box35051_7_gram50_run0 : Option (Grid 11) := box35051_7_gram50_run0Rows.map Grid.ofRows
private theorem box35051_7_gram50_run0_eq : (box35051_7_gram49_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a49054903250a398a9858593539150919031)) = box35051_7_gram50_run0 := by decide +kernel

private def box35051_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram50_run0.bind (run row35051Orientation.signs 6 0x542042a7a2635263a653a490))).map Grid.toRows)
private def box35051_7_gram50_run8 : Option (Grid 11) := box35051_7_gram50_run8Rows.map Grid.ofRows
private theorem box35051_7_gram50_run8_eq : (box35051_7_gram50_run0.bind (run row35051Orientation.signs 6 0x542042a7a2635263a653a490)) = box35051_7_gram50_run8 := by decide +kernel

private theorem box35051_7_gram50_run : box35051_7_gram49_left.bind (run row35051Orientation.signs 14 0x542042a7a2635263a653a49054903250a398a9858593539150919031) = box35051_7_gram50_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x542042a7a2635263a653a49054903250a398a9858593539150919031 box35051_7_gram50_run0_eq (box35051_7_gram50_run8_eq)

def box35051_7_gram50 : Tree 11 := .close 14 0x542042a7a2635263a653a49054903250a398a9858593539150919031
private theorem box35051_7_gram50_checked : box35051_7_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram50_run (by decide +kernel)

private def box35051_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram49_right.bind (run row35051Orientation.signs 8 0x8490a48080914031a09584938193a083439150919031))).map Grid.toRows)
private def box35051_7_gram51_run0 : Option (Grid 11) := box35051_7_gram51_run0Rows.map Grid.ofRows
private theorem box35051_7_gram51_run0_eq : (box35051_7_gram49_right.bind (run row35051Orientation.signs 8 0x8490a48080914031a09584938193a083439150919031)) = box35051_7_gram51_run0 := by decide +kernel

private def box35051_7_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram51_run0.bind (run row35051Orientation.signs 3 0x8490a4808091))).map Grid.toRows)
private def box35051_7_gram51_run8 : Option (Grid 11) := box35051_7_gram51_run8Rows.map Grid.ofRows
private theorem box35051_7_gram51_run8_eq : (box35051_7_gram51_run0.bind (run row35051Orientation.signs 3 0x8490a4808091)) = box35051_7_gram51_run8 := by decide +kernel

private theorem box35051_7_gram51_run : box35051_7_gram49_right.bind (run row35051Orientation.signs 11 0x8490a48080914031a09584938193a083439150919031) = box35051_7_gram51_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x8490a48080914031a09584938193a083439150919031 box35051_7_gram51_run0_eq (box35051_7_gram51_run8_eq)

private def box35051_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram51_run8 0 0 5 9 (-88478608979132) false).map Grid.toRows)
private def box35051_7_gram51_left : Option (Grid 11) := box35051_7_gram51_leftRows.map Grid.ofRows
private theorem box35051_7_gram51_left_eq : splitChild? row35051Orientation.signs box35051_7_gram51_run8 0 0 5 9 (-88478608979132) false = box35051_7_gram51_left := by decide +kernel

private def box35051_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram51_run8 0 0 5 9 (-88478608979132) true).map Grid.toRows)
private def box35051_7_gram51_right : Option (Grid 11) := box35051_7_gram51_rightRows.map Grid.ofRows
private theorem box35051_7_gram51_right_eq : splitChild? row35051Orientation.signs box35051_7_gram51_run8 0 0 5 9 (-88478608979132) true = box35051_7_gram51_right := by decide +kernel

private def box35051_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram51_left.bind (run row35051Orientation.signs 8 0x5432324042a7a263a480a398a6956395a095a9854253859154915091))).map Grid.toRows)
private def box35051_7_gram52_run0 : Option (Grid 11) := box35051_7_gram52_run0Rows.map Grid.ofRows
private theorem box35051_7_gram52_run0_eq : (box35051_7_gram51_left.bind (run row35051Orientation.signs 8 0x5432324042a7a263a480a398a6956395a095a9854253859154915091)) = box35051_7_gram52_run0 := by decide +kernel

private def box35051_7_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram52_run0.bind (run row35051Orientation.signs 6 0x5432324042a7a263a480a398))).map Grid.toRows)
private def box35051_7_gram52_run8 : Option (Grid 11) := box35051_7_gram52_run8Rows.map Grid.ofRows
private theorem box35051_7_gram52_run8_eq : (box35051_7_gram52_run0.bind (run row35051Orientation.signs 6 0x5432324042a7a263a480a398)) = box35051_7_gram52_run8 := by decide +kernel

private theorem box35051_7_gram52_run : box35051_7_gram51_left.bind (run row35051Orientation.signs 14 0x5432324042a7a263a480a398a6956395a095a9854253859154915091) = box35051_7_gram52_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x5432324042a7a263a480a398a6956395a095a9854253859154915091 box35051_7_gram52_run0_eq (box35051_7_gram52_run8_eq)

def box35051_7_gram52 : Tree 11 := .close 14 0x5432324042a7a263a480a398a6956395a095a9854253859154915091
private theorem box35051_7_gram52_checked : box35051_7_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram52_run (by decide +kernel)

private def box35051_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram51_right.bind (run row35051Orientation.signs 8 0x92644263645353415490425032509240642042a7a2956095a9855263925342538591549153915091))).map Grid.toRows)
private def box35051_7_gram53_run0 : Option (Grid 11) := box35051_7_gram53_run0Rows.map Grid.ofRows
private theorem box35051_7_gram53_run0_eq : (box35051_7_gram51_right.bind (run row35051Orientation.signs 8 0x92644263645353415490425032509240642042a7a2956095a9855263925342538591549153915091)) = box35051_7_gram53_run0 := by decide +kernel

private def box35051_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram53_run0.bind (run row35051Orientation.signs 8 0x92644263645353415490425032509240642042a7a2956095))).map Grid.toRows)
private def box35051_7_gram53_run8 : Option (Grid 11) := box35051_7_gram53_run8Rows.map Grid.ofRows
private theorem box35051_7_gram53_run8_eq : (box35051_7_gram53_run0.bind (run row35051Orientation.signs 8 0x92644263645353415490425032509240642042a7a2956095)) = box35051_7_gram53_run8 := by decide +kernel

private def box35051_7_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram53_run8.bind (run row35051Orientation.signs 4 0x9264426364535341))).map Grid.toRows)
private def box35051_7_gram53_run16 : Option (Grid 11) := box35051_7_gram53_run16Rows.map Grid.ofRows
private theorem box35051_7_gram53_run16_eq : (box35051_7_gram53_run8.bind (run row35051Orientation.signs 4 0x9264426364535341)) = box35051_7_gram53_run16 := by decide +kernel

private theorem box35051_7_gram53_run : box35051_7_gram51_right.bind (run row35051Orientation.signs 20 0x92644263645353415490425032509240642042a7a2956095a9855263925342538591549153915091) = box35051_7_gram53_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x92644263645353415490425032509240642042a7a2956095a9855263925342538591549153915091 box35051_7_gram53_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x92644263645353415490425032509240642042a7a2956095 box35051_7_gram53_run8_eq (box35051_7_gram53_run16_eq))

def box35051_7_gram53 : Tree 11 := .close 20 0x92644263645353415490425032509240642042a7a2956095a9855263925342538591549153915091
private theorem box35051_7_gram53_checked : box35051_7_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram53_run (by decide +kernel)

def box35051_7_gram51 : Tree 11 := .split 11 0x8490a48080914031a09584938193a083439150919031 5 9 (-88478608979132) box35051_7_gram52 box35051_7_gram53
private theorem box35051_7_gram51_checked : box35051_7_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram51_run box35051_7_gram51_left_eq box35051_7_gram51_right_eq box35051_7_gram52_checked box35051_7_gram53_checked

def box35051_7_gram49 : Tree 11 := .split 3 0xa395a9858593 1 9 (91978278975695) box35051_7_gram50 box35051_7_gram51
private theorem box35051_7_gram49_checked : box35051_7_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram49_run box35051_7_gram49_left_eq box35051_7_gram49_right_eq box35051_7_gram50_checked box35051_7_gram51_checked

private def box35051_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram48_right.bind (run row35051Orientation.signs 8 0x84218240213042a7a29682968695a9858593a493a953a6539253534154903250a398a695a395a98585935091))).map Grid.toRows)
private def box35051_7_gram54_run0 : Option (Grid 11) := box35051_7_gram54_run0Rows.map Grid.ofRows
private theorem box35051_7_gram54_run0_eq : (box35051_7_gram48_right.bind (run row35051Orientation.signs 8 0x84218240213042a7a29682968695a9858593a493a953a6539253534154903250a398a695a395a98585935091)) = box35051_7_gram54_run0 := by decide +kernel

private def box35051_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram54_run0.bind (run row35051Orientation.signs 8 0x84218240213042a7a29682968695a9858593a493a953a65392535341))).map Grid.toRows)
private def box35051_7_gram54_run8 : Option (Grid 11) := box35051_7_gram54_run8Rows.map Grid.ofRows
private theorem box35051_7_gram54_run8_eq : (box35051_7_gram54_run0.bind (run row35051Orientation.signs 8 0x84218240213042a7a29682968695a9858593a493a953a65392535341)) = box35051_7_gram54_run8 := by decide +kernel

private def box35051_7_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram54_run8.bind (run row35051Orientation.signs 6 0x84218240213042a7a2968296))).map Grid.toRows)
private def box35051_7_gram54_run16 : Option (Grid 11) := box35051_7_gram54_run16Rows.map Grid.ofRows
private theorem box35051_7_gram54_run16_eq : (box35051_7_gram54_run8.bind (run row35051Orientation.signs 6 0x84218240213042a7a2968296)) = box35051_7_gram54_run16 := by decide +kernel

private theorem box35051_7_gram54_run : box35051_7_gram48_right.bind (run row35051Orientation.signs 22 0x84218240213042a7a29682968695a9858593a493a953a6539253534154903250a398a695a395a98585935091) = box35051_7_gram54_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x84218240213042a7a29682968695a9858593a493a953a6539253534154903250a398a695a395a98585935091 box35051_7_gram54_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x84218240213042a7a29682968695a9858593a493a953a65392535341 box35051_7_gram54_run8_eq (box35051_7_gram54_run16_eq))

def box35051_7_gram54 : Tree 11 := .close 22 0x84218240213042a7a29682968695a9858593a493a953a6539253534154903250a398a695a395a98585935091
private theorem box35051_7_gram54_checked : box35051_7_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram54_run (by decide +kernel)

def box35051_7_gram48 : Tree 11 := .split 5 0x40318193439180919031 5 9 (-76347715037000) box35051_7_gram49 box35051_7_gram54
private theorem box35051_7_gram48_checked : box35051_7_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram48_run box35051_7_gram48_left_eq box35051_7_gram48_right_eq box35051_7_gram49_checked box35051_7_gram54_checked

def box35051_7_gram46 : Tree 11 := .split 2 0xa9858593 1 9 (70842603879171) box35051_7_gram47 box35051_7_gram48
private theorem box35051_7_gram46_checked : box35051_7_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram46_run box35051_7_gram46_left_eq box35051_7_gram46_right_eq box35051_7_gram47_checked box35051_7_gram48_checked

private def box35051_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram45_right.bind (run row35051Orientation.signs 8 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a6533250a398a6958695a985a68585935091))).map Grid.toRows)
private def box35051_7_gram55_run0 : Option (Grid 11) := box35051_7_gram55_run0Rows.map Grid.ofRows
private theorem box35051_7_gram55_run0_eq : (box35051_7_gram45_right.bind (run row35051Orientation.signs 8 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a6533250a398a6958695a985a68585935091)) = box35051_7_gram55_run0 := by decide +kernel

private def box35051_7_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram55_run0.bind (run row35051Orientation.signs 8 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a653))).map Grid.toRows)
private def box35051_7_gram55_run8 : Option (Grid 11) := box35051_7_gram55_run8Rows.map Grid.ofRows
private theorem box35051_7_gram55_run8_eq : (box35051_7_gram55_run0.bind (run row35051Orientation.signs 8 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a653)) = box35051_7_gram55_run8 := by decide +kernel

private def box35051_7_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram55_run8.bind (run row35051Orientation.signs 8 0x42a7a253a4814281a3988296a195a165a98392536132a395a965))).map Grid.toRows)
private def box35051_7_gram55_run16 : Option (Grid 11) := box35051_7_gram55_run16Rows.map Grid.ofRows
private theorem box35051_7_gram55_run16_eq : (box35051_7_gram55_run8.bind (run row35051Orientation.signs 8 0x42a7a253a4814281a3988296a195a165a98392536132a395a965)) = box35051_7_gram55_run16 := by decide +kernel

private def box35051_7_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram55_run16.bind (run row35051Orientation.signs 5 0x42a7a253a4814281a398))).map Grid.toRows)
private def box35051_7_gram55_run24 : Option (Grid 11) := box35051_7_gram55_run24Rows.map Grid.ofRows
private theorem box35051_7_gram55_run24_eq : (box35051_7_gram55_run16.bind (run row35051Orientation.signs 5 0x42a7a253a4814281a398)) = box35051_7_gram55_run24 := by decide +kernel

private theorem box35051_7_gram55_run : box35051_7_gram45_right.bind (run row35051Orientation.signs 29 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a6533250a398a6958695a985a68585935091) = box35051_7_gram55_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a6533250a398a6958695a985a68585935091 box35051_7_gram55_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a653 box35051_7_gram55_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a253a4814281a3988296a195a165a98392536132a395a965 box35051_7_gram55_run16_eq (box35051_7_gram55_run24_eq)))

def box35051_7_gram55 : Tree 11 := .close 29 0x42a7a253a4814281a3988296a195a165a98392536132a395a965a65332502130a398a965a3655263a6533250a398a6958695a985a68585935091
private theorem box35051_7_gram55_checked : box35051_7_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram55_run (by decide +kernel)

def box35051_7_gram45 : Tree 11 := .split 0 0x0 5 9 (-52085927152737) box35051_7_gram46 box35051_7_gram55
private theorem box35051_7_gram45_checked : box35051_7_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram45_run box35051_7_gram45_left_eq box35051_7_gram45_right_eq box35051_7_gram46_checked box35051_7_gram55_checked

private theorem box35051_7_gram56_run : box35051_7_gram44_right.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram44_right :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram44_right

private def box35051_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram44_right 0 0 5 9 (-52085927152737) false).map Grid.toRows)
private def box35051_7_gram56_left : Option (Grid 11) := box35051_7_gram56_leftRows.map Grid.ofRows
private theorem box35051_7_gram56_left_eq : splitChild? row35051Orientation.signs box35051_7_gram44_right 0 0 5 9 (-52085927152737) false = box35051_7_gram56_left := by decide +kernel

private def box35051_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram44_right 0 0 5 9 (-52085927152737) true).map Grid.toRows)
private def box35051_7_gram56_right : Option (Grid 11) := box35051_7_gram56_rightRows.map Grid.ofRows
private theorem box35051_7_gram56_right_eq : splitChild? row35051Orientation.signs box35051_7_gram44_right 0 0 5 9 (-52085927152737) true = box35051_7_gram56_right := by decide +kernel

private theorem box35051_7_gram57_run : box35051_7_gram56_left.bind (run row35051Orientation.signs 0 0x0) = box35051_7_gram56_left :=
  run_from_zero row35051Orientation.signs 0 box35051_7_gram56_left

private def box35051_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram56_left 0 0 1 9 (151507411024213) false).map Grid.toRows)
private def box35051_7_gram57_left : Option (Grid 11) := box35051_7_gram57_leftRows.map Grid.ofRows
private theorem box35051_7_gram57_left_eq : splitChild? row35051Orientation.signs box35051_7_gram56_left 0 0 1 9 (151507411024213) false = box35051_7_gram57_left := by decide +kernel

private def box35051_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram56_left 0 0 1 9 (151507411024213) true).map Grid.toRows)
private def box35051_7_gram57_right : Option (Grid 11) := box35051_7_gram57_rightRows.map Grid.ofRows
private theorem box35051_7_gram57_right_eq : splitChild? row35051Orientation.signs box35051_7_gram56_left 0 0 1 9 (151507411024213) true = box35051_7_gram57_right := by decide +kernel

private def box35051_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram57_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031))).map Grid.toRows)
private def box35051_7_gram58_run0 : Option (Grid 11) := box35051_7_gram58_run0Rows.map Grid.ofRows
private theorem box35051_7_gram58_run0_eq : (box35051_7_gram57_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031)) = box35051_7_gram58_run0 := by decide +kernel

private theorem box35051_7_gram58_run : box35051_7_gram57_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031) = box35051_7_gram58_run0 :=
  box35051_7_gram58_run0_eq

private def box35051_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram58_run0 0 0 5 9 (-76347715037000) false).map Grid.toRows)
private def box35051_7_gram58_left : Option (Grid 11) := box35051_7_gram58_leftRows.map Grid.ofRows
private theorem box35051_7_gram58_left_eq : splitChild? row35051Orientation.signs box35051_7_gram58_run0 0 0 5 9 (-76347715037000) false = box35051_7_gram58_left := by decide +kernel

private def box35051_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram58_run0 0 0 5 9 (-76347715037000) true).map Grid.toRows)
private def box35051_7_gram58_right : Option (Grid 11) := box35051_7_gram58_rightRows.map Grid.ofRows
private theorem box35051_7_gram58_right_eq : splitChild? row35051Orientation.signs box35051_7_gram58_run0 0 0 5 9 (-76347715037000) true = box35051_7_gram58_right := by decide +kernel

private def box35051_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram58_left.bind (run row35051Orientation.signs 6 0xa051a195a985859364535491))).map Grid.toRows)
private def box35051_7_gram59_run0 : Option (Grid 11) := box35051_7_gram59_run0Rows.map Grid.ofRows
private theorem box35051_7_gram59_run0_eq : (box35051_7_gram58_left.bind (run row35051Orientation.signs 6 0xa051a195a985859364535491)) = box35051_7_gram59_run0 := by decide +kernel

private theorem box35051_7_gram59_run : box35051_7_gram58_left.bind (run row35051Orientation.signs 6 0xa051a195a985859364535491) = box35051_7_gram59_run0 :=
  box35051_7_gram59_run0_eq

private def box35051_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram59_run0 0 0 1 9 (132310682548216) false).map Grid.toRows)
private def box35051_7_gram59_left : Option (Grid 11) := box35051_7_gram59_leftRows.map Grid.ofRows
private theorem box35051_7_gram59_left_eq : splitChild? row35051Orientation.signs box35051_7_gram59_run0 0 0 1 9 (132310682548216) false = box35051_7_gram59_left := by decide +kernel

private def box35051_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_7_gram59_run0 0 0 1 9 (132310682548216) true).map Grid.toRows)
private def box35051_7_gram59_right : Option (Grid 11) := box35051_7_gram59_rightRows.map Grid.ofRows
private theorem box35051_7_gram59_right_eq : splitChild? row35051Orientation.signs box35051_7_gram59_run0 0 0 1 9 (132310682548216) true = box35051_7_gram59_right := by decide +kernel

private def box35051_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram59_left.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a09560956094849381938093425380435491439150919031))).map Grid.toRows)
private def box35051_7_gram60_run0 : Option (Grid 11) := box35051_7_gram60_run0Rows.map Grid.ofRows
private theorem box35051_7_gram60_run0_eq : (box35051_7_gram59_left.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a09560956094849381938093425380435491439150919031)) = box35051_7_gram60_run0 := by decide +kernel

private def box35051_7_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram60_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a095609560948493))).map Grid.toRows)
private def box35051_7_gram60_run8 : Option (Grid 11) := box35051_7_gram60_run8Rows.map Grid.ofRows
private theorem box35051_7_gram60_run8_eq : (box35051_7_gram60_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a095609560948493)) = box35051_7_gram60_run8 := by decide +kernel

private def box35051_7_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram60_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a48087408230a39842a7a695a095706243818031))).map Grid.toRows)
private def box35051_7_gram60_run16 : Option (Grid 11) := box35051_7_gram60_run16Rows.map Grid.ofRows
private theorem box35051_7_gram60_run16_eq : (box35051_7_gram60_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a48087408230a39842a7a695a095706243818031)) = box35051_7_gram60_run16 := by decide +kernel

private def box35051_7_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram60_run16.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a4808740))).map Grid.toRows)
private def box35051_7_gram60_run24 : Option (Grid 11) := box35051_7_gram60_run24Rows.map Grid.ofRows
private theorem box35051_7_gram60_run24_eq : (box35051_7_gram60_run16.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26340318490a4808740)) = box35051_7_gram60_run24 := by decide +kernel

private def box35051_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram60_run24.bind (run row35051Orientation.signs 1 0x8420))).map Grid.toRows)
private def box35051_7_gram60_run32 : Option (Grid 11) := box35051_7_gram60_run32Rows.map Grid.ofRows
private theorem box35051_7_gram60_run32_eq : (box35051_7_gram60_run24.bind (run row35051Orientation.signs 1 0x8420)) = box35051_7_gram60_run32 := by decide +kernel

private theorem box35051_7_gram60_run : box35051_7_gram59_left.bind (run row35051Orientation.signs 33 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a09560956094849381938093425380435491439150919031) = box35051_7_gram60_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a09560956094849381938093425380435491439150919031 box35051_7_gram60_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a095609560948493 box35051_7_gram60_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x842082a742a7a274a26340318490a48087408230a39842a7a695a095706243818031 box35051_7_gram60_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x842082a742a7a274a26340318490a4808740 box35051_7_gram60_run24_eq (box35051_7_gram60_run32_eq))))

def box35051_7_gram60 : Tree 11 := .close 33 0x842082a742a7a274a26340318490a48087408230a39842a7a695a09570624381803140318490a980a480a09560956094849381938093425380435491439150919031
private theorem box35051_7_gram60_checked : box35051_7_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box35051_7_gram60_run (by decide +kernel)

private def box35051_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram59_right.bind (run row35051Orientation.signs 8 0x42a7a2959265a274a490a9805210a095425380435491439150919031))).map Grid.toRows)
private def box35051_7_gram61_run0 : Option (Grid 11) := box35051_7_gram61_run0Rows.map Grid.ofRows
private theorem box35051_7_gram61_run0_eq : (box35051_7_gram59_right.bind (run row35051Orientation.signs 8 0x42a7a2959265a274a490a9805210a095425380435491439150919031)) = box35051_7_gram61_run0 := by decide +kernel

private def box35051_7_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram61_run0.bind (run row35051Orientation.signs 6 0x42a7a2959265a274a490a980))).map Grid.toRows)
private def box35051_7_gram61_run8 : Option (Grid 11) := box35051_7_gram61_run8Rows.map Grid.ofRows
private theorem box35051_7_gram61_run8_eq : (box35051_7_gram61_run0.bind (run row35051Orientation.signs 6 0x42a7a2959265a274a490a980)) = box35051_7_gram61_run8 := by decide +kernel

private theorem box35051_7_gram61_run : box35051_7_gram59_right.bind (run row35051Orientation.signs 14 0x42a7a2959265a274a490a9805210a095425380435491439150919031) = box35051_7_gram61_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a2959265a274a490a9805210a095425380435491439150919031 box35051_7_gram61_run0_eq (box35051_7_gram61_run8_eq)

def box35051_7_gram61 : Tree 11 := .close 14 0x42a7a2959265a274a490a9805210a095425380435491439150919031
private theorem box35051_7_gram61_checked : box35051_7_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram61_run (by decide +kernel)

def box35051_7_gram59 : Tree 11 := .split 6 0xa051a195a985859364535491 1 9 (132310682548216) box35051_7_gram60 box35051_7_gram61
private theorem box35051_7_gram59_checked : box35051_7_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram59_run box35051_7_gram59_left_eq box35051_7_gram59_right_eq box35051_7_gram60_checked box35051_7_gram61_checked

private def box35051_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram58_right.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a263a490a695a095a983a083a3988695a395a98585939253))).map Grid.toRows)
private def box35051_7_gram62_run0 : Option (Grid 11) := box35051_7_gram62_run0Rows.map Grid.ofRows
private theorem box35051_7_gram62_run0_eq : (box35051_7_gram58_right.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a263a490a695a095a983a083a3988695a395a98585939253)) = box35051_7_gram62_run0 := by decide +kernel

private def box35051_7_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram62_run0.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a263a490a695a095))).map Grid.toRows)
private def box35051_7_gram62_run8 : Option (Grid 11) := box35051_7_gram62_run8Rows.map Grid.ofRows
private theorem box35051_7_gram62_run8_eq : (box35051_7_gram62_run0.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a263a490a695a095)) = box35051_7_gram62_run8 := by decide +kernel

private def box35051_7_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram62_run8.bind (run row35051Orientation.signs 2 0x842042a7))).map Grid.toRows)
private def box35051_7_gram62_run16 : Option (Grid 11) := box35051_7_gram62_run16Rows.map Grid.ofRows
private theorem box35051_7_gram62_run16_eq : (box35051_7_gram62_run8.bind (run row35051Orientation.signs 2 0x842042a7)) = box35051_7_gram62_run16 := by decide +kernel

private theorem box35051_7_gram62_run : box35051_7_gram58_right.bind (run row35051Orientation.signs 18 0x842042a7a2968296924042a7a263a490a695a095a983a083a3988695a395a98585939253) = box35051_7_gram62_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x842042a7a2968296924042a7a263a490a695a095a983a083a3988695a395a98585939253 box35051_7_gram62_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x842042a7a2968296924042a7a263a490a695a095 box35051_7_gram62_run8_eq (box35051_7_gram62_run16_eq))

def box35051_7_gram62 : Tree 11 := .close 18 0x842042a7a2968296924042a7a263a490a695a095a983a083a3988695a395a98585939253
private theorem box35051_7_gram62_checked : box35051_7_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram62_run (by decide +kernel)

def box35051_7_gram58 : Tree 11 := .split 7 0x4031804343818193439150919031 5 9 (-76347715037000) box35051_7_gram59 box35051_7_gram62
private theorem box35051_7_gram58_checked : box35051_7_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram58_run box35051_7_gram58_left_eq box35051_7_gram58_right_eq box35051_7_gram59_checked box35051_7_gram62_checked

private def box35051_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram57_right.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a98585938193549143918091509195319031))).map Grid.toRows)
private def box35051_7_gram63_run0 : Option (Grid 11) := box35051_7_gram63_run0Rows.map Grid.ofRows
private theorem box35051_7_gram63_run0_eq : (box35051_7_gram57_right.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a98585938193549143918091509195319031)) = box35051_7_gram63_run0 := by decide +kernel

private def box35051_7_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram63_run0.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a985))).map Grid.toRows)
private def box35051_7_gram63_run8 : Option (Grid 11) := box35051_7_gram63_run8Rows.map Grid.ofRows
private theorem box35051_7_gram63_run8_eq : (box35051_7_gram63_run0.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a985)) = box35051_7_gram63_run8 := by decide +kernel

private def box35051_7_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram63_run8.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163))).map Grid.toRows)
private def box35051_7_gram63_run16 : Option (Grid 11) := box35051_7_gram63_run16Rows.map Grid.ofRows
private theorem box35051_7_gram63_run16_eq : (box35051_7_gram63_run8.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163)) = box35051_7_gram63_run16 := by decide +kernel

private def box35051_7_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram63_run16.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a985))).map Grid.toRows)
private def box35051_7_gram63_run24 : Option (Grid 11) := box35051_7_gram63_run24Rows.map Grid.ofRows
private theorem box35051_7_gram63_run24_eq : (box35051_7_gram63_run16.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a4804280321082a7a095a985)) = box35051_7_gram63_run24 := by decide +kernel

private def box35051_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram63_run24.bind (run row35051Orientation.signs 6 0x42a7a295a274526392539541))).map Grid.toRows)
private def box35051_7_gram63_run32 : Option (Grid 11) := box35051_7_gram63_run32Rows.map Grid.ofRows
private theorem box35051_7_gram63_run32_eq : (box35051_7_gram63_run24.bind (run row35051Orientation.signs 6 0x42a7a295a274526392539541)) = box35051_7_gram63_run32 := by decide +kernel

private theorem box35051_7_gram63_run : box35051_7_gram57_right.bind (run row35051Orientation.signs 38 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a98585938193549143918091509195319031) = box35051_7_gram63_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a98585938193549143918091509195319031 box35051_7_gram63_run0_eq (run_from_eq row35051Orientation.signs 8 22 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a985 box35051_7_gram63_run8_eq (run_from_eq row35051Orientation.signs 8 14 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163 box35051_7_gram63_run16_eq (run_from_eq row35051Orientation.signs 8 6 0x42a7a295a2745263925395415431a980a4804280321082a7a095a985 box35051_7_gram63_run24_eq (box35051_7_gram63_run32_eq))))

def box35051_7_gram63 : Tree 11 := .close 38 0x42a7a295a2745263925395415431a980a4804280321082a7a095a9854381a05185418490216087408230a163a6537062408180316031a3986195a98585938193549143918091509195319031
private theorem box35051_7_gram63_checked : box35051_7_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram63_run (by decide +kernel)

def box35051_7_gram57 : Tree 11 := .split 0 0x0 1 9 (151507411024213) box35051_7_gram58 box35051_7_gram63
private theorem box35051_7_gram57_checked : box35051_7_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box35051_7_gram57_run box35051_7_gram57_left_eq box35051_7_gram57_right_eq box35051_7_gram58_checked box35051_7_gram63_checked

private def box35051_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram56_right.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398a965a365a653a398a695a985a6858593))).map Grid.toRows)
private def box35051_7_gram64_run0 : Option (Grid 11) := box35051_7_gram64_run0Rows.map Grid.ofRows
private theorem box35051_7_gram64_run0_eq : (box35051_7_gram56_right.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398a965a365a653a398a695a985a6858593)) = box35051_7_gram64_run0 := by decide +kernel

private def box35051_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram64_run0.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398))).map Grid.toRows)
private def box35051_7_gram64_run8 : Option (Grid 11) := box35051_7_gram64_run8Rows.map Grid.ofRows
private theorem box35051_7_gram64_run8_eq : (box35051_7_gram64_run0.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398)) = box35051_7_gram64_run8 := by decide +kernel

private def box35051_7_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram64_run8.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083))).map Grid.toRows)
private def box35051_7_gram64_run16 : Option (Grid 11) := box35051_7_gram64_run16Rows.map Grid.ofRows
private theorem box35051_7_gram64_run16_eq : (box35051_7_gram64_run8.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083)) = box35051_7_gram64_run16 := by decide +kernel

private def box35051_7_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram64_run16.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253))).map Grid.toRows)
private def box35051_7_gram64_run24 : Option (Grid 11) := box35051_7_gram64_run24Rows.map Grid.ofRows
private theorem box35051_7_gram64_run24_eq : (box35051_7_gram64_run16.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253)) = box35051_7_gram64_run24 := by decide +kernel

private def box35051_7_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram64_run24.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a9))).map Grid.toRows)
private def box35051_7_gram64_run32 : Option (Grid 11) := box35051_7_gram64_run32Rows.map Grid.ofRows
private theorem box35051_7_gram64_run32_eq : (box35051_7_gram64_run24.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a9)) = box35051_7_gram64_run32 := by decide +kernel

private def box35051_7_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram64_run32.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a3))).map Grid.toRows)
private def box35051_7_gram64_run40 : Option (Grid 11) := box35051_7_gram64_run40Rows.map Grid.ofRows
private theorem box35051_7_gram64_run40_eq : (box35051_7_gram64_run32.bind (run row35051Orientation.signs 8 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a3)) = box35051_7_gram64_run40 := by decide +kernel

private def box35051_7_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_7_gram64_run40.bind (run row35051Orientation.signs 7 0x42a7a296a274a65392534281a490))).map Grid.toRows)
private def box35051_7_gram64_run48 : Option (Grid 11) := box35051_7_gram64_run48Rows.map Grid.ofRows
private theorem box35051_7_gram64_run48_eq : (box35051_7_gram64_run40.bind (run row35051Orientation.signs 7 0x42a7a296a274a65392534281a490)) = box35051_7_gram64_run48 := by decide +kernel

private theorem box35051_7_gram64_run : box35051_7_gram56_right.bind (run row35051Orientation.signs 55 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398a965a365a653a398a695a985a6858593) = box35051_7_gram64_run48 :=
  run_from_eq row35051Orientation.signs 8 47 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398a965a365a653a398a695a985a6858593 box35051_7_gram64_run0_eq (run_from_eq row35051Orientation.signs 8 39 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398 box35051_7_gram64_run8_eq (run_from_eq row35051Orientation.signs 8 31 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083 box35051_7_gram64_run16_eq (run_from_eq row35051Orientation.signs 8 23 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253 box35051_7_gram64_run24_eq (run_from_eq row35051Orientation.signs 8 15 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a9 box35051_7_gram64_run32_eq (run_from_eq row35051Orientation.signs 8 7 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a3 box35051_7_gram64_run40_eq (box35051_7_gram64_run48_eq))))))

def box35051_7_gram64 : Tree 11 := .close 55 0x42a7a296a274a65392534281a49021303210a39842a782968695218495a385938193a9839563a263915385a963a953a9a39842a78296a983a263a6539253a49053a9a3988695a395a095a983a083a398a395a983a398a395a965a653a398a965a365a653a398a695a985a6858593
private theorem box35051_7_gram64_checked : box35051_7_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box35051_7_gram64_run (by decide +kernel)

def box35051_7_gram56 : Tree 11 := .split 0 0x0 5 9 (-52085927152737) box35051_7_gram57 box35051_7_gram64
private theorem box35051_7_gram56_checked : box35051_7_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram56_run box35051_7_gram56_left_eq box35051_7_gram56_right_eq box35051_7_gram57_checked box35051_7_gram64_checked

def box35051_7_gram44 : Tree 11 := .split 0 0x0 1 9 (113113954072219) box35051_7_gram45 box35051_7_gram56
private theorem box35051_7_gram44_checked : box35051_7_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_7_gram44_run box35051_7_gram44_left_eq box35051_7_gram44_right_eq box35051_7_gram45_checked box35051_7_gram56_checked

def box35051_7_gram0 : Tree 11 := .split 14 0x32105263213032102130321021303210a39891849563615321303210 5 9 (-100609502921263) box35051_7_gram1 box35051_7_gram44
private theorem box35051_7_gram0_checked : box35051_7_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_7_start = true :=
  Tree.checkToFrom_split_eq box35051_7_gram0_run box35051_7_gram0_left_eq box35051_7_gram0_right_eq box35051_7_gram1_checked box35051_7_gram44_checked

def box35051_7 : CoherenceTree 11 := .box box35051_7_gram0

theorem box35051_7_checked : box35051_7.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (197226789392319, 197656654458315)) (t := box35051_7_gram0)
    box35051_7_start_eq box35051_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
