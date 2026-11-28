module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram349_run : box36647_5_gram348_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram348_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram348_left

private def box36647_5_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram348_left 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram349_left : Option (Grid 11) := box36647_5_gram349_leftRows.map Grid.ofRows
private theorem box36647_5_gram349_left_eq : splitChild? row36647Orientation.signs box36647_5_gram348_left 0 0 4 6 (-171261116067001) false = box36647_5_gram349_left := by decide +kernel

private def box36647_5_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram348_left 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram349_right : Option (Grid 11) := box36647_5_gram349_rightRows.map Grid.ofRows
private theorem box36647_5_gram349_right_eq : splitChild? row36647Orientation.signs box36647_5_gram348_left 0 0 4 6 (-171261116067001) true = box36647_5_gram349_right := by decide +kernel

private def box36647_5_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram349_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_5_gram350_run0 : Option (Grid 11) := box36647_5_gram350_run0Rows.map Grid.ofRows
private theorem box36647_5_gram350_run0_eq : (box36647_5_gram349_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_5_gram350_run0 := by decide +kernel

private theorem box36647_5_gram350_run : box36647_5_gram349_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_5_gram350_run0 :=
  box36647_5_gram350_run0_eq

private def box36647_5_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram350_run0 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram350_left : Option (Grid 11) := box36647_5_gram350_leftRows.map Grid.ofRows
private theorem box36647_5_gram350_left_eq : splitChild? row36647Orientation.signs box36647_5_gram350_run0 0 0 5 6 (69117883029706) false = box36647_5_gram350_left := by decide +kernel

private def box36647_5_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram350_run0 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram350_right : Option (Grid 11) := box36647_5_gram350_rightRows.map Grid.ofRows
private theorem box36647_5_gram350_right_eq : splitChild? row36647Orientation.signs box36647_5_gram350_run0 0 0 5 6 (69117883029706) true = box36647_5_gram350_right := by decide +kernel

private def box36647_5_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram350_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a66194a964915442a6a465a2659564))).map Grid.toRows)
private def box36647_5_gram351_run0 : Option (Grid 11) := box36647_5_gram351_run0Rows.map Grid.ofRows
private theorem box36647_5_gram351_run0_eq : (box36647_5_gram350_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a66194a964915442a6a465a2659564)) = box36647_5_gram351_run0 := by decide +kernel

private def box36647_5_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram351_run0.bind (run row36647Orientation.signs 4 0x21a6615221a66152))).map Grid.toRows)
private def box36647_5_gram351_run8 : Option (Grid 11) := box36647_5_gram351_run8Rows.map Grid.ofRows
private theorem box36647_5_gram351_run8_eq : (box36647_5_gram351_run0.bind (run row36647Orientation.signs 4 0x21a6615221a66152)) = box36647_5_gram351_run8 := by decide +kernel

private theorem box36647_5_gram351_run : box36647_5_gram350_left.bind (run row36647Orientation.signs 12 0x21a6615221a6615221a66194a964915442a6a465a2659564) = box36647_5_gram351_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x21a6615221a6615221a66194a964915442a6a465a2659564 box36647_5_gram351_run0_eq (box36647_5_gram351_run8_eq)

private def box36647_5_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram351_run8 0 0 4 5 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram351_left : Option (Grid 11) := box36647_5_gram351_leftRows.map Grid.ofRows
private theorem box36647_5_gram351_left_eq : splitChild? row36647Orientation.signs box36647_5_gram351_run8 0 0 4 5 (107421595418691) false = box36647_5_gram351_left := by decide +kernel

private def box36647_5_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram351_run8 0 0 4 5 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram351_right : Option (Grid 11) := box36647_5_gram351_rightRows.map Grid.ofRows
private theorem box36647_5_gram351_right_eq : splitChild? row36647Orientation.signs box36647_5_gram351_run8 0 0 4 5 (107421595418691) true = box36647_5_gram351_right := by decide +kernel

private def box36647_5_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram351_left.bind (run row36647Orientation.signs 8 0x92a68254a961854181a96152a96142514265615421544251))).map Grid.toRows)
private def box36647_5_gram352_run0 : Option (Grid 11) := box36647_5_gram352_run0Rows.map Grid.ofRows
private theorem box36647_5_gram352_run0_eq : (box36647_5_gram351_left.bind (run row36647Orientation.signs 8 0x92a68254a961854181a96152a96142514265615421544251)) = box36647_5_gram352_run0 := by decide +kernel

private def box36647_5_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram352_run0.bind (run row36647Orientation.signs 4 0x92a68254a9618541))).map Grid.toRows)
private def box36647_5_gram352_run8 : Option (Grid 11) := box36647_5_gram352_run8Rows.map Grid.ofRows
private theorem box36647_5_gram352_run8_eq : (box36647_5_gram352_run0.bind (run row36647Orientation.signs 4 0x92a68254a9618541)) = box36647_5_gram352_run8 := by decide +kernel

private theorem box36647_5_gram352_run : box36647_5_gram351_left.bind (run row36647Orientation.signs 12 0x92a68254a961854181a96152a96142514265615421544251) = box36647_5_gram352_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x92a68254a961854181a96152a96142514265615421544251 box36647_5_gram352_run0_eq (box36647_5_gram352_run8_eq)

private def box36647_5_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram352_run8 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram352_left : Option (Grid 11) := box36647_5_gram352_leftRows.map Grid.ofRows
private theorem box36647_5_gram352_left_eq : splitChild? row36647Orientation.signs box36647_5_gram352_run8 0 0 4 6 (-184029020196663) false = box36647_5_gram352_left := by decide +kernel

private def box36647_5_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram352_run8 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram352_right : Option (Grid 11) := box36647_5_gram352_rightRows.map Grid.ofRows
private theorem box36647_5_gram352_right_eq : splitChild? row36647Orientation.signs box36647_5_gram352_run8 0 0 4 6 (-184029020196663) true = box36647_5_gram352_right := by decide +kernel

private def box36647_5_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram352_left.bind (run row36647Orientation.signs 8 0x814040a8a084807387427042405182a981a9986491547492a05250424051502182a67495a465216595646154))).map Grid.toRows)
private def box36647_5_gram353_run0 : Option (Grid 11) := box36647_5_gram353_run0Rows.map Grid.ofRows
private theorem box36647_5_gram353_run0_eq : (box36647_5_gram352_left.bind (run row36647Orientation.signs 8 0x814040a8a084807387427042405182a981a9986491547492a05250424051502182a67495a465216595646154)) = box36647_5_gram353_run0 := by decide +kernel

private def box36647_5_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram353_run0.bind (run row36647Orientation.signs 8 0x814040a8a084807387427042405182a981a9986491547492a0525042))).map Grid.toRows)
private def box36647_5_gram353_run8 : Option (Grid 11) := box36647_5_gram353_run8Rows.map Grid.ofRows
private theorem box36647_5_gram353_run8_eq : (box36647_5_gram353_run0.bind (run row36647Orientation.signs 8 0x814040a8a084807387427042405182a981a9986491547492a0525042)) = box36647_5_gram353_run8 := by decide +kernel

private def box36647_5_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram353_run8.bind (run row36647Orientation.signs 6 0x814040a8a084807387427042))).map Grid.toRows)
private def box36647_5_gram353_run16 : Option (Grid 11) := box36647_5_gram353_run16Rows.map Grid.ofRows
private theorem box36647_5_gram353_run16_eq : (box36647_5_gram353_run8.bind (run row36647Orientation.signs 6 0x814040a8a084807387427042)) = box36647_5_gram353_run16 := by decide +kernel

private theorem box36647_5_gram353_run : box36647_5_gram352_left.bind (run row36647Orientation.signs 22 0x814040a8a084807387427042405182a981a9986491547492a05250424051502182a67495a465216595646154) = box36647_5_gram353_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x814040a8a084807387427042405182a981a9986491547492a05250424051502182a67495a465216595646154 box36647_5_gram353_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x814040a8a084807387427042405182a981a9986491547492a0525042 box36647_5_gram353_run8_eq (box36647_5_gram353_run16_eq))

def box36647_5_gram353 : Tree 11 := .close 22 0x814040a8a084807387427042405182a981a9986491547492a05250424051502182a67495a465216595646154
private theorem box36647_5_gram353_checked : box36647_5_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram352_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram353_run (by decide +kernel)

private def box36647_5_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram352_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_5_gram354_run0 : Option (Grid 11) := box36647_5_gram354_run0Rows.map Grid.ofRows
private theorem box36647_5_gram354_run0_eq : (box36647_5_gram352_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_5_gram354_run0 := by decide +kernel

private theorem box36647_5_gram354_run : box36647_5_gram352_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_5_gram354_run0 :=
  box36647_5_gram354_run0_eq

def box36647_5_gram354 : Tree 11 := .close 1 0x6541
private theorem box36647_5_gram354_checked : box36647_5_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram352_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram354_run (by decide +kernel)

def box36647_5_gram352 : Tree 11 := .split 12 0x92a68254a961854181a96152a96142514265615421544251 4 6 (-184029020196663) box36647_5_gram353 box36647_5_gram354
private theorem box36647_5_gram352_checked : box36647_5_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram351_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram352_run box36647_5_gram352_left_eq box36647_5_gram352_right_eq box36647_5_gram353_checked box36647_5_gram354_checked

private def box36647_5_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram351_right.bind (run row36647Orientation.signs 8 0x82548541312081a961546152a961425142656194915421544251))).map Grid.toRows)
private def box36647_5_gram355_run0 : Option (Grid 11) := box36647_5_gram355_run0Rows.map Grid.ofRows
private theorem box36647_5_gram355_run0_eq : (box36647_5_gram351_right.bind (run row36647Orientation.signs 8 0x82548541312081a961546152a961425142656194915421544251)) = box36647_5_gram355_run0 := by decide +kernel

private def box36647_5_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram355_run0.bind (run row36647Orientation.signs 5 0x82548541312081a96154))).map Grid.toRows)
private def box36647_5_gram355_run8 : Option (Grid 11) := box36647_5_gram355_run8Rows.map Grid.ofRows
private theorem box36647_5_gram355_run8_eq : (box36647_5_gram355_run0.bind (run row36647Orientation.signs 5 0x82548541312081a96154)) = box36647_5_gram355_run8 := by decide +kernel

private theorem box36647_5_gram355_run : box36647_5_gram351_right.bind (run row36647Orientation.signs 13 0x82548541312081a961546152a961425142656194915421544251) = box36647_5_gram355_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x82548541312081a961546152a961425142656194915421544251 box36647_5_gram355_run0_eq (box36647_5_gram355_run8_eq)

private def box36647_5_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram355_run8 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram355_left : Option (Grid 11) := box36647_5_gram355_leftRows.map Grid.ofRows
private theorem box36647_5_gram355_left_eq : splitChild? row36647Orientation.signs box36647_5_gram355_run8 0 0 4 6 (-184029020196663) false = box36647_5_gram355_left := by decide +kernel

private def box36647_5_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram355_run8 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram355_right : Option (Grid 11) := box36647_5_gram355_rightRows.map Grid.ofRows
private theorem box36647_5_gram355_right_eq : splitChild? row36647Orientation.signs box36647_5_gram355_run8 0 0 4 6 (-184029020196663) true = box36647_5_gram355_right := by decide +kernel

private def box36647_5_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram355_left.bind (run row36647Orientation.signs 8 0xa06260525042a96140515021216586946154))).map Grid.toRows)
private def box36647_5_gram356_run0 : Option (Grid 11) := box36647_5_gram356_run0Rows.map Grid.ofRows
private theorem box36647_5_gram356_run0_eq : (box36647_5_gram355_left.bind (run row36647Orientation.signs 8 0xa06260525042a96140515021216586946154)) = box36647_5_gram356_run0 := by decide +kernel

private def box36647_5_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram356_run0.bind (run row36647Orientation.signs 1 0xa062))).map Grid.toRows)
private def box36647_5_gram356_run8 : Option (Grid 11) := box36647_5_gram356_run8Rows.map Grid.ofRows
private theorem box36647_5_gram356_run8_eq : (box36647_5_gram356_run0.bind (run row36647Orientation.signs 1 0xa062)) = box36647_5_gram356_run8 := by decide +kernel

private theorem box36647_5_gram356_run : box36647_5_gram355_left.bind (run row36647Orientation.signs 9 0xa06260525042a96140515021216586946154) = box36647_5_gram356_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa06260525042a96140515021216586946154 box36647_5_gram356_run0_eq (box36647_5_gram356_run8_eq)

private def box36647_5_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram356_run8 0 0 5 6 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram356_left : Option (Grid 11) := box36647_5_gram356_leftRows.map Grid.ofRows
private theorem box36647_5_gram356_left_eq : splitChild? row36647Orientation.signs box36647_5_gram356_run8 0 0 5 6 (56349978900044) false = box36647_5_gram356_left := by decide +kernel

private def box36647_5_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram356_run8 0 0 5 6 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram356_right : Option (Grid 11) := box36647_5_gram356_rightRows.map Grid.ofRows
private theorem box36647_5_gram356_right_eq : splitChild? row36647Orientation.signs box36647_5_gram356_run8 0 0 5 6 (56349978900044) true = box36647_5_gram356_right := by decide +kernel

private def box36647_5_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram356_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a67495a465a265426598649564))).map Grid.toRows)
private def box36647_5_gram357_run0 : Option (Grid 11) := box36647_5_gram357_run0Rows.map Grid.ofRows
private theorem box36647_5_gram357_run0_eq : (box36647_5_gram356_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a67495a465a265426598649564)) = box36647_5_gram357_run0 := by decide +kernel

private def box36647_5_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram357_run0.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051))).map Grid.toRows)
private def box36647_5_gram357_run8 : Option (Grid 11) := box36647_5_gram357_run8Rows.map Grid.ofRows
private theorem box36647_5_gram357_run8_eq : (box36647_5_gram357_run0.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051)) = box36647_5_gram357_run8 := by decide +kernel

private theorem box36647_5_gram357_run : box36647_5_gram356_left.bind (run row36647Orientation.signs 15 0x40a8a08480738742a0427042405182a992a67495a465a265426598649564) = box36647_5_gram357_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742a0427042405182a992a67495a465a265426598649564 box36647_5_gram357_run0_eq (box36647_5_gram357_run8_eq)

def box36647_5_gram357 : Tree 11 := .close 15 0x40a8a08480738742a0427042405182a992a67495a465a265426598649564
private theorem box36647_5_gram357_checked : box36647_5_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram356_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram357_run (by decide +kernel)

private def box36647_5_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram356_right.bind (run row36647Orientation.signs 8 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a67495a465a26542652165986495646154))).map Grid.toRows)
private def box36647_5_gram358_run0 : Option (Grid 11) := box36647_5_gram358_run0Rows.map Grid.ofRows
private theorem box36647_5_gram358_run0_eq : (box36647_5_gram356_right.bind (run row36647Orientation.signs 8 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a67495a465a26542652165986495646154)) = box36647_5_gram358_run0 := by decide +kernel

private def box36647_5_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram358_run0.bind (run row36647Orientation.signs 8 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a6))).map Grid.toRows)
private def box36647_5_gram358_run8 : Option (Grid 11) := box36647_5_gram358_run8Rows.map Grid.ofRows
private theorem box36647_5_gram358_run8_eq : (box36647_5_gram358_run0.bind (run row36647Orientation.signs 8 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a6)) = box36647_5_gram358_run8 := by decide +kernel

private def box36647_5_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram358_run8.bind (run row36647Orientation.signs 8 0x874287323240431040a8806586a4a08480737492a452605287428542))).map Grid.toRows)
private def box36647_5_gram358_run16 : Option (Grid 11) := box36647_5_gram358_run16Rows.map Grid.ofRows
private theorem box36647_5_gram358_run16_eq : (box36647_5_gram358_run8.bind (run row36647Orientation.signs 8 0x874287323240431040a8806586a4a08480737492a452605287428542)) = box36647_5_gram358_run16 := by decide +kernel

private def box36647_5_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram358_run16.bind (run row36647Orientation.signs 6 0x874287323240431040a88065))).map Grid.toRows)
private def box36647_5_gram358_run24 : Option (Grid 11) := box36647_5_gram358_run24Rows.map Grid.ofRows
private theorem box36647_5_gram358_run24_eq : (box36647_5_gram358_run16.bind (run row36647Orientation.signs 6 0x874287323240431040a88065)) = box36647_5_gram358_run24 := by decide +kernel

private theorem box36647_5_gram358_run : box36647_5_gram356_right.bind (run row36647Orientation.signs 30 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a67495a465a26542652165986495646154) = box36647_5_gram358_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a67495a465a26542652165986495646154 box36647_5_gram358_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a6 box36647_5_gram358_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x874287323240431040a8806586a4a08480737492a452605287428542 box36647_5_gram358_run16_eq (box36647_5_gram358_run24_eq)))

def box36647_5_gram358 : Tree 11 := .close 30 0x874287323240431040a8806586a4a08480737492a452605287428542a042704250424051502182a992a682a67495a465a26542652165986495646154
private theorem box36647_5_gram358_checked : box36647_5_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram356_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram358_run (by decide +kernel)

def box36647_5_gram356 : Tree 11 := .split 9 0xa06260525042a96140515021216586946154 5 6 (56349978900044) box36647_5_gram357 box36647_5_gram358
private theorem box36647_5_gram356_checked : box36647_5_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram355_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram356_run box36647_5_gram356_left_eq box36647_5_gram356_right_eq box36647_5_gram357_checked box36647_5_gram358_checked

private def box36647_5_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram355_right.bind (run row36647Orientation.signs 2 0x65425461))).map Grid.toRows)
private def box36647_5_gram359_run0 : Option (Grid 11) := box36647_5_gram359_run0Rows.map Grid.ofRows
private theorem box36647_5_gram359_run0_eq : (box36647_5_gram355_right.bind (run row36647Orientation.signs 2 0x65425461)) = box36647_5_gram359_run0 := by decide +kernel

private theorem box36647_5_gram359_run : box36647_5_gram355_right.bind (run row36647Orientation.signs 2 0x65425461) = box36647_5_gram359_run0 :=
  box36647_5_gram359_run0_eq

def box36647_5_gram359 : Tree 11 := .close 2 0x65425461
private theorem box36647_5_gram359_checked : box36647_5_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram355_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram359_run (by decide +kernel)

def box36647_5_gram355 : Tree 11 := .split 13 0x82548541312081a961546152a961425142656194915421544251 4 6 (-184029020196663) box36647_5_gram356 box36647_5_gram359
private theorem box36647_5_gram355_checked : box36647_5_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram351_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram355_run box36647_5_gram355_left_eq box36647_5_gram355_right_eq box36647_5_gram356_checked box36647_5_gram359_checked

def box36647_5_gram351 : Tree 11 := .split 12 0x21a6615221a6615221a66194a964915442a6a465a2659564 4 5 (107421595418691) box36647_5_gram352 box36647_5_gram355
private theorem box36647_5_gram351_checked : box36647_5_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram350_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram351_run box36647_5_gram351_left_eq box36647_5_gram351_right_eq box36647_5_gram352_checked box36647_5_gram355_checked

private theorem box36647_5_gram360_run : box36647_5_gram350_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram350_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram350_right

private def box36647_5_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram350_right 0 0 5 6 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram360_left : Option (Grid 11) := box36647_5_gram360_leftRows.map Grid.ofRows
private theorem box36647_5_gram360_left_eq : splitChild? row36647Orientation.signs box36647_5_gram350_right 0 0 5 6 (81885787159368) false = box36647_5_gram360_left := by decide +kernel

private def box36647_5_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram350_right 0 0 5 6 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram360_right : Option (Grid 11) := box36647_5_gram360_rightRows.map Grid.ofRows
private theorem box36647_5_gram360_right_eq : splitChild? row36647Orientation.signs box36647_5_gram350_right 0 0 5 6 (81885787159368) true = box36647_5_gram360_right := by decide +kernel

private def box36647_5_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram360_left.bind (run row36647Orientation.signs 4 0x42a661a5a2659564))).map Grid.toRows)
private def box36647_5_gram361_run0 : Option (Grid 11) := box36647_5_gram361_run0Rows.map Grid.ofRows
private theorem box36647_5_gram361_run0_eq : (box36647_5_gram360_left.bind (run row36647Orientation.signs 4 0x42a661a5a2659564)) = box36647_5_gram361_run0 := by decide +kernel

private theorem box36647_5_gram361_run : box36647_5_gram360_left.bind (run row36647Orientation.signs 4 0x42a661a5a2659564) = box36647_5_gram361_run0 :=
  box36647_5_gram361_run0_eq

private def box36647_5_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram361_run0 0 0 4 5 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram361_left : Option (Grid 11) := box36647_5_gram361_leftRows.map Grid.ofRows
private theorem box36647_5_gram361_left_eq : splitChild? row36647Orientation.signs box36647_5_gram361_run0 0 0 4 5 (107421595418691) false = box36647_5_gram361_left := by decide +kernel

private def box36647_5_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram361_run0 0 0 4 5 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram361_right : Option (Grid 11) := box36647_5_gram361_rightRows.map Grid.ofRows
private theorem box36647_5_gram361_right_eq : splitChild? row36647Orientation.signs box36647_5_gram361_run0 0 0 4 5 (107421595418691) true = box36647_5_gram361_right := by decide +kernel

private def box36647_5_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram361_left.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265a45264526542425121a6426561949154))).map Grid.toRows)
private def box36647_5_gram362_run0 : Option (Grid 11) := box36647_5_gram362_run0Rows.map Grid.ofRows
private theorem box36647_5_gram362_run0_eq : (box36647_5_gram361_left.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265a45264526542425121a6426561949154)) = box36647_5_gram362_run0 := by decide +kernel

private def box36647_5_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram362_run0.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265))).map Grid.toRows)
private def box36647_5_gram362_run8 : Option (Grid 11) := box36647_5_gram362_run8Rows.map Grid.ofRows
private theorem box36647_5_gram362_run8_eq : (box36647_5_gram362_run0.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265)) = box36647_5_gram362_run8 := by decide +kernel

private theorem box36647_5_gram362_run : box36647_5_gram361_left.bind (run row36647Orientation.signs 16 0x5164615464526152654242a6a465a265a45264526542425121a6426561949154) = box36647_5_gram362_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x5164615464526152654242a6a465a265a45264526542425121a6426561949154 box36647_5_gram362_run0_eq (box36647_5_gram362_run8_eq)

def box36647_5_gram362 : Tree 11 := .close 16 0x5164615464526152654242a6a465a265a45264526542425121a6426561949154
private theorem box36647_5_gram362_checked : box36647_5_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram361_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram362_run (by decide +kernel)

private def box36647_5_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram361_right.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a452425121a992a6a4654265a96495649154a451))).map Grid.toRows)
private def box36647_5_gram363_run0 : Option (Grid 11) := box36647_5_gram363_run0Rows.map Grid.ofRows
private theorem box36647_5_gram363_run0_eq : (box36647_5_gram361_right.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a452425121a992a6a4654265a96495649154a451)) = box36647_5_gram363_run0 := by decide +kernel

private def box36647_5_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run0.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a4524251))).map Grid.toRows)
private def box36647_5_gram363_run8 : Option (Grid 11) := box36647_5_gram363_run8Rows.map Grid.ofRows
private theorem box36647_5_gram363_run8_eq : (box36647_5_gram363_run0.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a4524251)) = box36647_5_gram363_run8 := by decide +kernel

private def box36647_5_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run8.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a452))).map Grid.toRows)
private def box36647_5_gram363_run16 : Option (Grid 11) := box36647_5_gram363_run16Rows.map Grid.ofRows
private theorem box36647_5_gram363_run16_eq : (box36647_5_gram363_run8.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a452)) = box36647_5_gram363_run16 := by decide +kernel

private def box36647_5_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run16.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a96195617451645140518541502131203210))).map Grid.toRows)
private def box36647_5_gram363_run24 : Option (Grid 11) := box36647_5_gram363_run24Rows.map Grid.ofRows
private theorem box36647_5_gram363_run24_eq : (box36647_5_gram363_run16.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a96195617451645140518541502131203210)) = box36647_5_gram363_run24 := by decide +kernel

private def box36647_5_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run24.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a961))).map Grid.toRows)
private def box36647_5_gram363_run32 : Option (Grid 11) := box36647_5_gram363_run32Rows.map Grid.ofRows
private theorem box36647_5_gram363_run32_eq : (box36647_5_gram363_run24.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a961)) = box36647_5_gram363_run32 := by decide +kernel

private def box36647_5_gram363_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run32.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254))).map Grid.toRows)
private def box36647_5_gram363_run40 : Option (Grid 11) := box36647_5_gram363_run40Rows.map Grid.ofRows
private theorem box36647_5_gram363_run40_eq : (box36647_5_gram363_run32.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254)) = box36647_5_gram363_run40 := by decide +kernel

private def box36647_5_gram363_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run40.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a9619561645140518041))).map Grid.toRows)
private def box36647_5_gram363_run48 : Option (Grid 11) := box36647_5_gram363_run48Rows.map Grid.ofRows
private theorem box36647_5_gram363_run48_eq : (box36647_5_gram363_run40.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a9619561645140518041)) = box36647_5_gram363_run48 := by decide +kernel

private def box36647_5_gram363_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run48.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154))).map Grid.toRows)
private def box36647_5_gram363_run56 : Option (Grid 11) := box36647_5_gram363_run56Rows.map Grid.ofRows
private theorem box36647_5_gram363_run56_eq : (box36647_5_gram363_run48.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154)) = box36647_5_gram363_run56 := by decide +kernel

private def box36647_5_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run56.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791))).map Grid.toRows)
private def box36647_5_gram363_run64 : Option (Grid 11) := box36647_5_gram363_run64Rows.map Grid.ofRows
private theorem box36647_5_gram363_run64_eq : (box36647_5_gram363_run56.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791)) = box36647_5_gram363_run64 := by decide +kernel

private def box36647_5_gram363_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run64.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a765216591547154705470838073))).map Grid.toRows)
private def box36647_5_gram363_run72 : Option (Grid 11) := box36647_5_gram363_run72Rows.map Grid.ofRows
private theorem box36647_5_gram363_run72_eq : (box36647_5_gram363_run64.bind (run row36647Orientation.signs 8 0x2170213071203297319772a5a765216591547154705470838073)) = box36647_5_gram363_run72 := by decide +kernel

private def box36647_5_gram363_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram363_run72.bind (run row36647Orientation.signs 5 0x21702130712032973197))).map Grid.toRows)
private def box36647_5_gram363_run80 : Option (Grid 11) := box36647_5_gram363_run80Rows.map Grid.ofRows
private theorem box36647_5_gram363_run80_eq : (box36647_5_gram363_run72.bind (run row36647Orientation.signs 5 0x21702130712032973197)) = box36647_5_gram363_run80 := by decide +kernel

private theorem box36647_5_gram363_run : box36647_5_gram361_right.bind (run row36647Orientation.signs 85 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a452425121a992a6a4654265a96495649154a451) = box36647_5_gram363_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a452425121a992a6a4654265a96495649154a451 box36647_5_gram363_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a4524251 box36647_5_gram363_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a452 box36647_5_gram363_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a96195617451645140518541502131203210 box36647_5_gram363_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a961 box36647_5_gram363_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254 box36647_5_gram363_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a9619561645140518041 box36647_5_gram363_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154 box36647_5_gram363_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791 box36647_5_gram363_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x2170213071203297319772a5a765216591547154705470838073 box36647_5_gram363_run72_eq (box36647_5_gram363_run80_eq))))))))))

def box36647_5_gram363 : Tree 11 := .close 85 0x2170213071203297319772a5a76521659154715470547083807387927492745298428042704293a1a791a96182a992a6749672a5956491649154a79298427691a96195616451405180413120321082a981a992a682a672a58254915471546154a79276925042a791a9619561745164514051854150213120321081a9a1657165216592a471546154a4526152a9424251312091542154a452425121a992a6a4654265a96495649154a451
private theorem box36647_5_gram363_checked : box36647_5_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram361_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram363_run (by decide +kernel)

def box36647_5_gram361 : Tree 11 := .split 4 0x42a661a5a2659564 4 5 (107421595418691) box36647_5_gram362 box36647_5_gram363
private theorem box36647_5_gram361_checked : box36647_5_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram360_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram361_run box36647_5_gram361_left_eq box36647_5_gram361_right_eq box36647_5_gram362_checked box36647_5_gram363_checked

private def box36647_5_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram360_right.bind (run row36647Orientation.signs 7 0x81a9a964915442a6a465a2659564))).map Grid.toRows)
private def box36647_5_gram364_run0 : Option (Grid 11) := box36647_5_gram364_run0Rows.map Grid.ofRows
private theorem box36647_5_gram364_run0_eq : (box36647_5_gram360_right.bind (run row36647Orientation.signs 7 0x81a9a964915442a6a465a2659564)) = box36647_5_gram364_run0 := by decide +kernel

private theorem box36647_5_gram364_run : box36647_5_gram360_right.bind (run row36647Orientation.signs 7 0x81a9a964915442a6a465a2659564) = box36647_5_gram364_run0 :=
  box36647_5_gram364_run0_eq

private def box36647_5_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram364_run0 0 0 4 5 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram364_left : Option (Grid 11) := box36647_5_gram364_leftRows.map Grid.ofRows
private theorem box36647_5_gram364_left_eq : splitChild? row36647Orientation.signs box36647_5_gram364_run0 0 0 4 5 (107421595418691) false = box36647_5_gram364_left := by decide +kernel

private def box36647_5_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram364_run0 0 0 4 5 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram364_right : Option (Grid 11) := box36647_5_gram364_rightRows.map Grid.ofRows
private theorem box36647_5_gram364_right_eq : splitChild? row36647Orientation.signs box36647_5_gram364_run0 0 0 4 5 (107421595418691) true = box36647_5_gram364_right := by decide +kernel

private def box36647_5_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram364_left.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462a452425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_5_gram365_run0 : Option (Grid 11) := box36647_5_gram365_run0Rows.map Grid.ofRows
private theorem box36647_5_gram365_run0_eq : (box36647_5_gram364_left.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462a452425121a66194915442a6a4659564)) = box36647_5_gram365_run0 := by decide +kernel

private def box36647_5_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run0.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462))).map Grid.toRows)
private def box36647_5_gram365_run8 : Option (Grid 11) := box36647_5_gram365_run8Rows.map Grid.ofRows
private theorem box36647_5_gram365_run8_eq : (box36647_5_gram365_run0.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462)) = box36647_5_gram365_run8 := by decide +kernel

private def box36647_5_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run8.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a1659564915471546154))).map Grid.toRows)
private def box36647_5_gram365_run16 : Option (Grid 11) := box36647_5_gram365_run16Rows.map Grid.ofRows
private theorem box36647_5_gram365_run16_eq : (box36647_5_gram365_run8.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a1659564915471546154)) = box36647_5_gram365_run16 := by decide +kernel

private def box36647_5_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run16.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451))).map Grid.toRows)
private def box36647_5_gram365_run24 : Option (Grid 11) := box36647_5_gram365_run24Rows.map Grid.ofRows
private theorem box36647_5_gram365_run24_eq : (box36647_5_gram365_run16.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451)) = box36647_5_gram365_run24 := by decide +kernel

private def box36647_5_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run24.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a5719595649164))).map Grid.toRows)
private def box36647_5_gram365_run32 : Option (Grid 11) := box36647_5_gram365_run32Rows.map Grid.ofRows
private theorem box36647_5_gram365_run32_eq : (box36647_5_gram365_run24.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a5719595649164)) = box36647_5_gram365_run32 := by decide +kernel

private def box36647_5_gram365_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run32.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691))).map Grid.toRows)
private def box36647_5_gram365_run40 : Option (Grid 11) := box36647_5_gram365_run40Rows.map Grid.ofRows
private theorem box36647_5_gram365_run40_eq : (box36647_5_gram365_run32.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691)) = box36647_5_gram365_run40 := by decide +kernel

private def box36647_5_gram365_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run40.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a5))).map Grid.toRows)
private def box36647_5_gram365_run48 : Option (Grid 11) := box36647_5_gram365_run48Rows.map Grid.ofRows
private theorem box36647_5_gram365_run48_eq : (box36647_5_gram365_run40.bind (run row36647Orientation.signs 8 0x54313120321043a853973297319795a621a6927676a5)) = box36647_5_gram365_run48 := by decide +kernel

private def box36647_5_gram365_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram365_run48.bind (run row36647Orientation.signs 3 0x543131203210))).map Grid.toRows)
private def box36647_5_gram365_run56 : Option (Grid 11) := box36647_5_gram365_run56Rows.map Grid.ofRows
private theorem box36647_5_gram365_run56_eq : (box36647_5_gram365_run48.bind (run row36647Orientation.signs 3 0x543131203210)) = box36647_5_gram365_run56 := by decide +kernel

private theorem box36647_5_gram365_run : box36647_5_gram364_left.bind (run row36647Orientation.signs 59 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462a452425121a66194915442a6a4659564) = box36647_5_gram365_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462a452425121a66194915442a6a4659564 box36647_5_gram365_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462 box36647_5_gram365_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a1659564915471546154 box36647_5_gram365_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451 box36647_5_gram365_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a5719595649164 box36647_5_gram365_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691 box36647_5_gram365_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x54313120321043a853973297319795a621a6927676a5 box36647_5_gram365_run48_eq (box36647_5_gram365_run56_eq)))))))

def box36647_5_gram365 : Tree 11 := .close 59 0x54313120321043a853973297319795a621a6927676a572a5a4657165a392937293a1a7917691a96131203210927672a571959564916491546154a7927692a791a96195616451312032109276a16595649154715461547692956264526152312092a42154a462a452425121a66194915442a6a4659564
private theorem box36647_5_gram365_checked : box36647_5_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram364_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram365_run (by decide +kernel)

private def box36647_5_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram364_right.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542425182a621a6a4656184986495648654))).map Grid.toRows)
private def box36647_5_gram366_run0 : Option (Grid 11) := box36647_5_gram366_run0Rows.map Grid.ofRows
private theorem box36647_5_gram366_run0_eq : (box36647_5_gram364_right.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542425182a621a6a4656184986495648654)) = box36647_5_gram366_run0 := by decide +kernel

private def box36647_5_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run0.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542))).map Grid.toRows)
private def box36647_5_gram366_run8 : Option (Grid 11) := box36647_5_gram366_run8Rows.map Grid.ofRows
private theorem box36647_5_gram366_run8_eq : (box36647_5_gram366_run0.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542)) = box36647_5_gram366_run8 := by decide +kernel

private def box36647_5_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run8.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a46184865481546152))).map Grid.toRows)
private def box36647_5_gram366_run16 : Option (Grid 11) := box36647_5_gram366_run16Rows.map Grid.ofRows
private theorem box36647_5_gram366_run16_eq : (box36647_5_gram366_run8.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a46184865481546152)) = box36647_5_gram366_run16 := by decide +kernel

private def box36647_5_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run16.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a45285429561))).map Grid.toRows)
private def box36647_5_gram366_run24 : Option (Grid 11) := box36647_5_gram366_run24Rows.map Grid.ofRows
private theorem box36647_5_gram366_run24_eq : (box36647_5_gram366_run16.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a45285429561)) = box36647_5_gram366_run24 := by decide +kernel

private def box36647_5_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run24.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a47694618486548254))).map Grid.toRows)
private def box36647_5_gram366_run32 : Option (Grid 11) := box36647_5_gram366_run32Rows.map Grid.ofRows
private theorem box36647_5_gram366_run32_eq : (box36647_5_gram366_run24.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a47694618486548254)) = box36647_5_gram366_run32 := by decide +kernel

private def box36647_5_gram366_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run32.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296))).map Grid.toRows)
private def box36647_5_gram366_run40 : Option (Grid 11) := box36647_5_gram366_run40Rows.map Grid.ofRows
private theorem box36647_5_gram366_run40_eq : (box36647_5_gram366_run32.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296)) = box36647_5_gram366_run40 := by decide +kernel

private def box36647_5_gram366_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run40.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542))).map Grid.toRows)
private def box36647_5_gram366_run48 : Option (Grid 11) := box36647_5_gram366_run48Rows.map Grid.ofRows
private theorem box36647_5_gram366_run48_eq : (box36647_5_gram366_run40.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542)) = box36647_5_gram366_run48 := by decide +kernel

private def box36647_5_gram366_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run48.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a165))).map Grid.toRows)
private def box36647_5_gram366_run56 : Option (Grid 11) := box36647_5_gram366_run56Rows.map Grid.ofRows
private theorem box36647_5_gram366_run56_eq : (box36647_5_gram366_run48.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a165)) = box36647_5_gram366_run56 := by decide +kernel

private def box36647_5_gram366_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run56.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a9614051618491547154937250428691956140515021))).map Grid.toRows)
private def box36647_5_gram366_run64 : Option (Grid 11) := box36647_5_gram366_run64Rows.map Grid.ofRows
private theorem box36647_5_gram366_run64_eq : (box36647_5_gram366_run56.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a9614051618491547154937250428691956140515021)) = box36647_5_gram366_run64 := by decide +kernel

private def box36647_5_gram366_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run64.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184))).map Grid.toRows)
private def box36647_5_gram366_run72 : Option (Grid 11) := box36647_5_gram366_run72Rows.map Grid.ofRows
private theorem box36647_5_gram366_run72_eq : (box36647_5_gram366_run64.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184)) = box36647_5_gram366_run72 := by decide +kernel

private def box36647_5_gram366_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run72.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a765))).map Grid.toRows)
private def box36647_5_gram366_run80 : Option (Grid 11) := box36647_5_gram366_run80Rows.map Grid.ofRows
private theorem box36647_5_gram366_run80_eq : (box36647_5_gram366_run72.bind (run row36647Orientation.signs 8 0x749274828732324043a882a64296927676a572a5a765)) = box36647_5_gram366_run80 := by decide +kernel

private def box36647_5_gram366_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram366_run80.bind (run row36647Orientation.signs 3 0x749274828732))).map Grid.toRows)
private def box36647_5_gram366_run88 : Option (Grid 11) := box36647_5_gram366_run88Rows.map Grid.ofRows
private theorem box36647_5_gram366_run88_eq : (box36647_5_gram366_run80.bind (run row36647Orientation.signs 3 0x749274828732)) = box36647_5_gram366_run88 := by decide +kernel

private theorem box36647_5_gram366_run : box36647_5_gram364_right.bind (run row36647Orientation.signs 91 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542425182a621a6a4656184986495648654) = box36647_5_gram366_run88 :=
  run_from_eq row36647Orientation.signs 8 83 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542425182a621a6a4656184986495648654 box36647_5_gram366_run0_eq (run_from_eq row36647Orientation.signs 8 75 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542 box36647_5_gram366_run8_eq (run_from_eq row36647Orientation.signs 8 67 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a46184865481546152 box36647_5_gram366_run16_eq (run_from_eq row36647Orientation.signs 8 59 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a45285429561 box36647_5_gram366_run24_eq (run_from_eq row36647Orientation.signs 8 51 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a47694618486548254 box36647_5_gram366_run32_eq (run_from_eq row36647Orientation.signs 8 43 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296 box36647_5_gram366_run40_eq (run_from_eq row36647Orientation.signs 8 35 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542 box36647_5_gram366_run48_eq (run_from_eq row36647Orientation.signs 8 27 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a165 box36647_5_gram366_run56_eq (run_from_eq row36647Orientation.signs 8 19 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a9614051618491547154937250428691956140515021 box36647_5_gram366_run64_eq (run_from_eq row36647Orientation.signs 8 11 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184 box36647_5_gram366_run72_eq (run_from_eq row36647Orientation.signs 8 3 0x749274828732324043a882a64296927676a572a5a765 box36647_5_gram366_run80_eq (box36647_5_gram366_run88_eq)))))))))))

def box36647_5_gram366 : Tree 11 := .close 91 0x749274828732324043a882a64296927676a572a5a76592a1a79186917691a391a96140516184915471549372504286919561405150213120321074964296927686a572a5a16592a46184915421549562a45298428542a7917691a96195613120321082a64296927686a5a16592a4769461848654825491548154715421549562a4528542956174518541716592a4618486548154615242518541312081a9a964915421548542425182a621a6a4656184986495648654
private theorem box36647_5_gram366_checked : box36647_5_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram364_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram366_run (by decide +kernel)

def box36647_5_gram364 : Tree 11 := .split 7 0x81a9a964915442a6a465a2659564 4 5 (107421595418691) box36647_5_gram365 box36647_5_gram366
private theorem box36647_5_gram364_checked : box36647_5_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram360_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram364_run box36647_5_gram364_left_eq box36647_5_gram364_right_eq box36647_5_gram365_checked box36647_5_gram366_checked

def box36647_5_gram360 : Tree 11 := .split 0 0x0 5 6 (81885787159368) box36647_5_gram361 box36647_5_gram364
private theorem box36647_5_gram360_checked : box36647_5_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram350_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram360_run box36647_5_gram360_left_eq box36647_5_gram360_right_eq box36647_5_gram361_checked box36647_5_gram364_checked

def box36647_5_gram350 : Tree 11 := .split 3 0x9864a4968694 5 6 (69117883029706) box36647_5_gram351 box36647_5_gram360
private theorem box36647_5_gram350_checked : box36647_5_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram349_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram350_run box36647_5_gram350_left_eq box36647_5_gram350_right_eq box36647_5_gram351_checked box36647_5_gram360_checked

private def box36647_5_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram349_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_5_gram367_run0 : Option (Grid 11) := box36647_5_gram367_run0Rows.map Grid.ofRows
private theorem box36647_5_gram367_run0_eq : (box36647_5_gram349_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_5_gram367_run0 := by decide +kernel

private theorem box36647_5_gram367_run : box36647_5_gram349_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_5_gram367_run0 :=
  box36647_5_gram367_run0_eq

private def box36647_5_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram367_run0 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram367_left : Option (Grid 11) := box36647_5_gram367_leftRows.map Grid.ofRows
private theorem box36647_5_gram367_left_eq : splitChild? row36647Orientation.signs box36647_5_gram367_run0 0 0 5 6 (69117883029706) false = box36647_5_gram367_left := by decide +kernel

private def box36647_5_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram367_run0 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram367_right : Option (Grid 11) := box36647_5_gram367_rightRows.map Grid.ofRows
private theorem box36647_5_gram367_right_eq : splitChild? row36647Orientation.signs box36647_5_gram367_run0 0 0 5 6 (69117883029706) true = box36647_5_gram367_right := by decide +kernel

private def box36647_5_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram367_left.bind (run row36647Orientation.signs 6 0x54626542425121a642656152))).map Grid.toRows)
private def box36647_5_gram368_run0 : Option (Grid 11) := box36647_5_gram368_run0Rows.map Grid.ofRows
private theorem box36647_5_gram368_run0_eq : (box36647_5_gram367_left.bind (run row36647Orientation.signs 6 0x54626542425121a642656152)) = box36647_5_gram368_run0 := by decide +kernel

private theorem box36647_5_gram368_run : box36647_5_gram367_left.bind (run row36647Orientation.signs 6 0x54626542425121a642656152) = box36647_5_gram368_run0 :=
  box36647_5_gram368_run0_eq

def box36647_5_gram368 : Tree 11 := .close 6 0x54626542425121a642656152
private theorem box36647_5_gram368_checked : box36647_5_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram367_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram368_run (by decide +kernel)

private def box36647_5_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram367_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_5_gram369_run0 : Option (Grid 11) := box36647_5_gram369_run0Rows.map Grid.ofRows
private theorem box36647_5_gram369_run0_eq : (box36647_5_gram367_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_5_gram369_run0 := by decide +kernel

private theorem box36647_5_gram369_run : box36647_5_gram367_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_5_gram369_run0 :=
  box36647_5_gram369_run0_eq

def box36647_5_gram369 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_5_gram369_checked : box36647_5_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram367_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram369_run (by decide +kernel)

def box36647_5_gram367 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (69117883029706) box36647_5_gram368 box36647_5_gram369
private theorem box36647_5_gram367_checked : box36647_5_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram349_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram367_run box36647_5_gram367_left_eq box36647_5_gram367_right_eq box36647_5_gram368_checked box36647_5_gram369_checked

def box36647_5_gram349 : Tree 11 := .split 0 0x0 4 6 (-171261116067001) box36647_5_gram350 box36647_5_gram367
theorem box36647_5_gram349_checked : box36647_5_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram348_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram349_run box36647_5_gram349_left_eq box36647_5_gram349_right_eq box36647_5_gram350_checked box36647_5_gram367_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
