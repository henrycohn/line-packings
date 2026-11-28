module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram465_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_10_gram466_run0 : Option (Grid 11) := box36647_10_gram466_run0Rows.map Grid.ofRows
private theorem box36647_10_gram466_run0_eq : (box36647_10_gram465_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_10_gram466_run0 := by decide +kernel

private theorem box36647_10_gram466_run : box36647_10_gram465_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_10_gram466_run0 :=
  box36647_10_gram466_run0_eq

private def box36647_10_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram466_run0 0 0 4 5 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram466_left : Option (Grid 11) := box36647_10_gram466_leftRows.map Grid.ofRows
private theorem box36647_10_gram466_left_eq : splitChild? row36647Orientation.signs box36647_10_gram466_run0 0 0 4 5 (86218335450390) false = box36647_10_gram466_left := by decide +kernel

private def box36647_10_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram466_run0 0 0 4 5 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram466_right : Option (Grid 11) := box36647_10_gram466_rightRows.map Grid.ofRows
private theorem box36647_10_gram466_right_eq : splitChild? row36647Orientation.signs box36647_10_gram466_run0 0 0 4 5 (86218335450390) true = box36647_10_gram466_right := by decide +kernel

private theorem box36647_10_gram467_run : box36647_10_gram466_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram466_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram466_left

private def box36647_10_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram466_left 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram467_left : Option (Grid 11) := box36647_10_gram467_leftRows.map Grid.ofRows
private theorem box36647_10_gram467_left_eq : splitChild? row36647Orientation.signs box36647_10_gram466_left 0 0 4 6 (-186420925855644) false = box36647_10_gram467_left := by decide +kernel

private def box36647_10_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram466_left 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram467_right : Option (Grid 11) := box36647_10_gram467_rightRows.map Grid.ofRows
private theorem box36647_10_gram467_right_eq : splitChild? row36647Orientation.signs box36647_10_gram466_left 0 0 4 6 (-186420925855644) true = box36647_10_gram467_right := by decide +kernel

private def box36647_10_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram467_left.bind (run row36647Orientation.signs 8 0x6184502181a9a961618421546152425181a921a9a9649864915442a6a496a46595648654))).map Grid.toRows)
private def box36647_10_gram468_run0 : Option (Grid 11) := box36647_10_gram468_run0Rows.map Grid.ofRows
private theorem box36647_10_gram468_run0_eq : (box36647_10_gram467_left.bind (run row36647Orientation.signs 8 0x6184502181a9a961618421546152425181a921a9a9649864915442a6a496a46595648654)) = box36647_10_gram468_run0 := by decide +kernel

private def box36647_10_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram468_run0.bind (run row36647Orientation.signs 8 0x6184502181a9a961618421546152425181a921a9))).map Grid.toRows)
private def box36647_10_gram468_run8 : Option (Grid 11) := box36647_10_gram468_run8Rows.map Grid.ofRows
private theorem box36647_10_gram468_run8_eq : (box36647_10_gram468_run0.bind (run row36647Orientation.signs 8 0x6184502181a9a961618421546152425181a921a9)) = box36647_10_gram468_run8 := by decide +kernel

private def box36647_10_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram468_run8.bind (run row36647Orientation.signs 2 0x61845021))).map Grid.toRows)
private def box36647_10_gram468_run16 : Option (Grid 11) := box36647_10_gram468_run16Rows.map Grid.ofRows
private theorem box36647_10_gram468_run16_eq : (box36647_10_gram468_run8.bind (run row36647Orientation.signs 2 0x61845021)) = box36647_10_gram468_run16 := by decide +kernel

private theorem box36647_10_gram468_run : box36647_10_gram467_left.bind (run row36647Orientation.signs 18 0x6184502181a9a961618421546152425181a921a9a9649864915442a6a496a46595648654) = box36647_10_gram468_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6184502181a9a961618421546152425181a921a9a9649864915442a6a496a46595648654 box36647_10_gram468_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6184502181a9a961618421546152425181a921a9 box36647_10_gram468_run8_eq (box36647_10_gram468_run16_eq))

private def box36647_10_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram468_run16 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram468_left : Option (Grid 11) := box36647_10_gram468_leftRows.map Grid.ofRows
private theorem box36647_10_gram468_left_eq : splitChild? row36647Orientation.signs box36647_10_gram468_run16 0 0 5 6 (111268983051703) false = box36647_10_gram468_left := by decide +kernel

private def box36647_10_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram468_run16 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram468_right : Option (Grid 11) := box36647_10_gram468_rightRows.map Grid.ofRows
private theorem box36647_10_gram468_right_eq : splitChild? row36647Orientation.signs box36647_10_gram468_run16 0 0 5 6 (111268983051703) true = box36647_10_gram468_right := by decide +kernel

private def box36647_10_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram468_left.bind (run row36647Orientation.signs 8 0x6372a961312085a682a642a6a465a26571652165956461546152a052))).map Grid.toRows)
private def box36647_10_gram469_run0 : Option (Grid 11) := box36647_10_gram469_run0Rows.map Grid.ofRows
private theorem box36647_10_gram469_run0_eq : (box36647_10_gram468_left.bind (run row36647Orientation.signs 8 0x6372a961312085a682a642a6a465a26571652165956461546152a052)) = box36647_10_gram469_run0 := by decide +kernel

private def box36647_10_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram469_run0.bind (run row36647Orientation.signs 6 0x6372a961312085a682a642a6))).map Grid.toRows)
private def box36647_10_gram469_run8 : Option (Grid 11) := box36647_10_gram469_run8Rows.map Grid.ofRows
private theorem box36647_10_gram469_run8_eq : (box36647_10_gram469_run0.bind (run row36647Orientation.signs 6 0x6372a961312085a682a642a6)) = box36647_10_gram469_run8 := by decide +kernel

private theorem box36647_10_gram469_run : box36647_10_gram468_left.bind (run row36647Orientation.signs 14 0x6372a961312085a682a642a6a465a26571652165956461546152a052) = box36647_10_gram469_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x6372a961312085a682a642a6a465a26571652165956461546152a052 box36647_10_gram469_run0_eq (box36647_10_gram469_run8_eq)

private def box36647_10_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram469_run8 0 0 4 5 (79955673550061) false).map Grid.toRows)
private def box36647_10_gram469_left : Option (Grid 11) := box36647_10_gram469_leftRows.map Grid.ofRows
private theorem box36647_10_gram469_left_eq : splitChild? row36647Orientation.signs box36647_10_gram469_run8 0 0 4 5 (79955673550061) false = box36647_10_gram469_left := by decide +kernel

private def box36647_10_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram469_run8 0 0 4 5 (79955673550061) true).map Grid.toRows)
private def box36647_10_gram469_right : Option (Grid 11) := box36647_10_gram469_rightRows.map Grid.ofRows
private theorem box36647_10_gram469_right_eq : splitChild? row36647Orientation.signs box36647_10_gram469_run8 0 0 4 5 (79955673550061) true = box36647_10_gram469_right := by decide +kernel

private def box36647_10_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram469_left.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195a465a165216595648254915461544251))).map Grid.toRows)
private def box36647_10_gram470_run0 : Option (Grid 11) := box36647_10_gram470_run0Rows.map Grid.ofRows
private theorem box36647_10_gram470_run0_eq : (box36647_10_gram469_left.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195a465a165216595648254915461544251)) = box36647_10_gram470_run0 := by decide +kernel

private def box36647_10_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram470_run0.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195))).map Grid.toRows)
private def box36647_10_gram470_run8 : Option (Grid 11) := box36647_10_gram470_run8Rows.map Grid.ofRows
private theorem box36647_10_gram470_run8_eq : (box36647_10_gram470_run0.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195)) = box36647_10_gram470_run8 := by decide +kernel

private def box36647_10_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram470_run8.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791))).map Grid.toRows)
private def box36647_10_gram470_run16 : Option (Grid 11) := box36647_10_gram470_run16Rows.map Grid.ofRows
private theorem box36647_10_gram470_run16_eq : (box36647_10_gram470_run8.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791)) = box36647_10_gram470_run16 := by decide +kernel

private def box36647_10_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram470_run16.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5))).map Grid.toRows)
private def box36647_10_gram470_run24 : Option (Grid 11) := box36647_10_gram470_run24Rows.map Grid.ofRows
private theorem box36647_10_gram470_run24_eq : (box36647_10_gram470_run16.bind (run row36647Orientation.signs 8 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5)) = box36647_10_gram470_run24 := by decide +kernel

private def box36647_10_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram470_run24.bind (run row36647Orientation.signs 8 0x742040a872a5a765a0847083807374928742))).map Grid.toRows)
private def box36647_10_gram470_run32 : Option (Grid 11) := box36647_10_gram470_run32Rows.map Grid.ofRows
private theorem box36647_10_gram470_run32_eq : (box36647_10_gram470_run24.bind (run row36647Orientation.signs 8 0x742040a872a5a765a0847083807374928742)) = box36647_10_gram470_run32 := by decide +kernel

private def box36647_10_gram470_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram470_run32.bind (run row36647Orientation.signs 1 0x7420))).map Grid.toRows)
private def box36647_10_gram470_run40 : Option (Grid 11) := box36647_10_gram470_run40Rows.map Grid.ofRows
private theorem box36647_10_gram470_run40_eq : (box36647_10_gram470_run32.bind (run row36647Orientation.signs 1 0x7420)) = box36647_10_gram470_run40 := by decide +kernel

private theorem box36647_10_gram470_run : box36647_10_gram469_left.bind (run row36647Orientation.signs 41 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195a465a165216595648254915461544251) = box36647_10_gram470_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195a465a165216595648254915461544251 box36647_10_gram470_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195 box36647_10_gram470_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791 box36647_10_gram470_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5 box36647_10_gram470_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x742040a872a5a765a0847083807374928742 box36647_10_gram470_run32_eq (box36647_10_gram470_run40_eq)))))

def box36647_10_gram470 : Tree 11 := .close 41 0x742040a872a5a765a08470838073749287427691706140518041a02181a9927672a5a765985491547154215460525042a791769176514051502185a942a674957195a465a165216595648254915461544251
private theorem box36647_10_gram470_checked : box36647_10_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram469_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram470_run (by decide +kernel)

private def box36647_10_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram469_right.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a16595646354825491546154215474514251))).map Grid.toRows)
private def box36647_10_gram471_run0 : Option (Grid 11) := box36647_10_gram471_run0Rows.map Grid.ofRows
private theorem box36647_10_gram471_run0_eq : (box36647_10_gram469_right.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a16595646354825491546154215474514251)) = box36647_10_gram471_run0 := by decide +kernel

private def box36647_10_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram471_run0.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a165))).map Grid.toRows)
private def box36647_10_gram471_run8 : Option (Grid 11) := box36647_10_gram471_run8Rows.map Grid.ofRows
private theorem box36647_10_gram471_run8_eq : (box36647_10_gram471_run0.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a165)) = box36647_10_gram471_run8 := by decide +kernel

private def box36647_10_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram471_run8.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a361))).map Grid.toRows)
private def box36647_10_gram471_run16 : Option (Grid 11) := box36647_10_gram471_run16Rows.map Grid.ofRows
private theorem box36647_10_gram471_run16_eq : (box36647_10_gram471_run8.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a361)) = box36647_10_gram471_run16 := by decide +kernel

private def box36647_10_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram471_run16.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a765))).map Grid.toRows)
private def box36647_10_gram471_run24 : Option (Grid 11) := box36647_10_gram471_run24Rows.map Grid.ofRows
private theorem box36647_10_gram471_run24_eq : (box36647_10_gram471_run16.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a765)) = box36647_10_gram471_run24 := by decide +kernel

private def box36647_10_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram471_run24.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051))).map Grid.toRows)
private def box36647_10_gram471_run32 : Option (Grid 11) := box36647_10_gram471_run32Rows.map Grid.ofRows
private theorem box36647_10_gram471_run32_eq : (box36647_10_gram471_run24.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051)) = box36647_10_gram471_run32 := by decide +kernel

private def box36647_10_gram471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram471_run32.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a76598547154))).map Grid.toRows)
private def box36647_10_gram471_run40 : Option (Grid 11) := box36647_10_gram471_run40Rows.map Grid.ofRows
private theorem box36647_10_gram471_run40_eq : (box36647_10_gram471_run32.bind (run row36647Orientation.signs 8 0x80738072874287327061324082a943a872a5a76598547154)) = box36647_10_gram471_run40 := by decide +kernel

private def box36647_10_gram471_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram471_run40.bind (run row36647Orientation.signs 4 0x8073807287428732))).map Grid.toRows)
private def box36647_10_gram471_run48 : Option (Grid 11) := box36647_10_gram471_run48Rows.map Grid.ofRows
private theorem box36647_10_gram471_run48_eq : (box36647_10_gram471_run40.bind (run row36647Orientation.signs 4 0x8073807287428732)) = box36647_10_gram471_run48 := by decide +kernel

private theorem box36647_10_gram471_run : box36647_10_gram469_right.bind (run row36647Orientation.signs 52 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a16595646354825491546154215474514251) = box36647_10_gram471_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a16595646354825491546154215474514251 box36647_10_gram471_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a165 box36647_10_gram471_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a361 box36647_10_gram471_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a765 box36647_10_gram471_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051 box36647_10_gram471_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x80738072874287327061324082a943a872a5a76598547154 box36647_10_gram471_run40_eq (box36647_10_gram471_run48_eq))))))

def box36647_10_gram471 : Tree 11 := .close 52 0x80738072874287327061324082a943a872a5a765985471547083749260528742a3427691a9614051804185a981a943a87496927672a5a7659854915471545042a7917691a961a36176514051502185a974957195a465a16595646354825491546154215474514251
private theorem box36647_10_gram471_checked : box36647_10_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram469_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram471_run (by decide +kernel)

def box36647_10_gram469 : Tree 11 := .split 14 0x6372a961312085a682a642a6a465a26571652165956461546152a052 4 5 (79955673550061) box36647_10_gram470 box36647_10_gram471
private theorem box36647_10_gram469_checked : box36647_10_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram468_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram469_run box36647_10_gram469_left_eq box36647_10_gram469_right_eq box36647_10_gram470_checked box36647_10_gram471_checked

private def box36647_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram468_right.bind (run row36647Orientation.signs 8 0x6372429692a131209154215485a682a67465a265426571656184956486546152))).map Grid.toRows)
private def box36647_10_gram472_run0 : Option (Grid 11) := box36647_10_gram472_run0Rows.map Grid.ofRows
private theorem box36647_10_gram472_run0_eq : (box36647_10_gram468_right.bind (run row36647Orientation.signs 8 0x6372429692a131209154215485a682a67465a265426571656184956486546152)) = box36647_10_gram472_run0 := by decide +kernel

private def box36647_10_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram472_run0.bind (run row36647Orientation.signs 8 0x6372429692a131209154215485a682a6))).map Grid.toRows)
private def box36647_10_gram472_run8 : Option (Grid 11) := box36647_10_gram472_run8Rows.map Grid.ofRows
private theorem box36647_10_gram472_run8_eq : (box36647_10_gram472_run0.bind (run row36647Orientation.signs 8 0x6372429692a131209154215485a682a6)) = box36647_10_gram472_run8 := by decide +kernel

private theorem box36647_10_gram472_run : box36647_10_gram468_right.bind (run row36647Orientation.signs 16 0x6372429692a131209154215485a682a67465a265426571656184956486546152) = box36647_10_gram472_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6372429692a131209154215485a682a67465a265426571656184956486546152 box36647_10_gram472_run0_eq (box36647_10_gram472_run8_eq)

private def box36647_10_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram472_run8 0 0 4 5 (79955673550061) false).map Grid.toRows)
private def box36647_10_gram472_left : Option (Grid 11) := box36647_10_gram472_leftRows.map Grid.ofRows
private theorem box36647_10_gram472_left_eq : splitChild? row36647Orientation.signs box36647_10_gram472_run8 0 0 4 5 (79955673550061) false = box36647_10_gram472_left := by decide +kernel

private def box36647_10_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram472_run8 0 0 4 5 (79955673550061) true).map Grid.toRows)
private def box36647_10_gram472_right : Option (Grid 11) := box36647_10_gram472_rightRows.map Grid.ofRows
private theorem box36647_10_gram472_right_eq : splitChild? row36647Orientation.signs box36647_10_gram472_run8 0 0 4 5 (79955673550061) true = box36647_10_gram472_right := by decide +kernel

private def box36647_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram472_left.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165956463548254915461547692a9614251))).map Grid.toRows)
private def box36647_10_gram473_run0 : Option (Grid 11) := box36647_10_gram473_run0Rows.map Grid.ofRows
private theorem box36647_10_gram473_run0_eq : (box36647_10_gram472_left.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165956463548254915461547692a9614251)) = box36647_10_gram473_run0 := by decide +kernel

private def box36647_10_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram473_run0.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165))).map Grid.toRows)
private def box36647_10_gram473_run8 : Option (Grid 11) := box36647_10_gram473_run8Rows.map Grid.ofRows
private theorem box36647_10_gram473_run8_eq : (box36647_10_gram473_run0.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165)) = box36647_10_gram473_run8 := by decide +kernel

private def box36647_10_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram473_run8.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a8429674957195985491549562))).map Grid.toRows)
private def box36647_10_gram473_run16 : Option (Grid 11) := box36647_10_gram473_run16Rows.map Grid.ofRows
private theorem box36647_10_gram473_run16_eq : (box36647_10_gram473_run8.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a8429674957195985491549562)) = box36647_10_gram473_run16 := by decide +kernel

private def box36647_10_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram473_run16.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a9))).map Grid.toRows)
private def box36647_10_gram473_run24 : Option (Grid 11) := box36647_10_gram473_run24Rows.map Grid.ofRows
private theorem box36647_10_gram473_run24_eq : (box36647_10_gram473_run16.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a9)) = box36647_10_gram473_run24 := by decide +kernel

private def box36647_10_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram473_run24.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a53184))).map Grid.toRows)
private def box36647_10_gram473_run32 : Option (Grid 11) := box36647_10_gram473_run32Rows.map Grid.ofRows
private theorem box36647_10_gram473_run32_eq : (box36647_10_gram473_run24.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a53184)) = box36647_10_gram473_run32 := by decide +kernel

private def box36647_10_gram473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram473_run32.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a76576949854875474927482))).map Grid.toRows)
private def box36647_10_gram473_run40 : Option (Grid 11) := box36647_10_gram473_run40Rows.map Grid.ofRows
private theorem box36647_10_gram473_run40_eq : (box36647_10_gram473_run32.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a76576949854875474927482)) = box36647_10_gram473_run40 := by decide +kernel

private def box36647_10_gram473_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram473_run40.bind (run row36647Orientation.signs 3 0x329793879276))).map Grid.toRows)
private def box36647_10_gram473_run48 : Option (Grid 11) := box36647_10_gram473_run48Rows.map Grid.ofRows
private theorem box36647_10_gram473_run48_eq : (box36647_10_gram473_run40.bind (run row36647Orientation.signs 3 0x329793879276)) = box36647_10_gram473_run48 := by decide +kernel

private theorem box36647_10_gram473_run : box36647_10_gram472_left.bind (run row36647Orientation.signs 51 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165956463548254915461547692a9614251) = box36647_10_gram473_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165956463548254915461547692a9614251 box36647_10_gram473_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165 box36647_10_gram473_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a8429674957195985491549562 box36647_10_gram473_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a9 box36647_10_gram473_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a53184 box36647_10_gram473_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x32979387927672a5a785a76576949854875474927482 box36647_10_gram473_run40_eq (box36647_10_gram473_run48_eq))))))

def box36647_10_gram473 : Tree 11 := .close 51 0x32979387927672a5a785a7657694985487547492748293728732321085a993a8927672a531849854815443828742a342a791769185a982a943a842967495719598549154956292a1a961a36185a99276a465a1652165956463548254915461547692a9614251
private theorem box36647_10_gram473_checked : box36647_10_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram472_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram473_run (by decide +kernel)

private def box36647_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram472_right.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254915421544372a45292a1a96174514251))).map Grid.toRows)
private def box36647_10_gram474_run0 : Option (Grid 11) := box36647_10_gram474_run0Rows.map Grid.ofRows
private theorem box36647_10_gram474_run0_eq : (box36647_10_gram472_right.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254915421544372a45292a1a96174514251)) = box36647_10_gram474_run0 := by decide +kernel

private def box36647_10_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram474_run0.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254))).map Grid.toRows)
private def box36647_10_gram474_run8 : Option (Grid 11) := box36647_10_gram474_run8Rows.map Grid.ofRows
private theorem box36647_10_gram474_run8_eq : (box36647_10_gram474_run0.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254)) = box36647_10_gram474_run8 := by decide +kernel

private def box36647_10_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram474_run8.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1))).map Grid.toRows)
private def box36647_10_gram474_run16 : Option (Grid 11) := box36647_10_gram474_run16Rows.map Grid.ofRows
private theorem box36647_10_gram474_run16_eq : (box36647_10_gram474_run8.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1)) = box36647_10_gram474_run16 := by decide +kernel

private def box36647_10_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram474_run16.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195))).map Grid.toRows)
private def box36647_10_gram474_run24 : Option (Grid 11) := box36647_10_gram474_run24Rows.map Grid.ofRows
private theorem box36647_10_gram474_run24_eq : (box36647_10_gram474_run16.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195)) = box36647_10_gram474_run24 := by decide +kernel

private def box36647_10_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram474_run24.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1))).map Grid.toRows)
private def box36647_10_gram474_run32 : Option (Grid 11) := box36647_10_gram474_run32Rows.map Grid.ofRows
private theorem box36647_10_gram474_run32_eq : (box36647_10_gram474_run24.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1)) = box36647_10_gram474_run32 := by decide +kernel

private def box36647_10_gram474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram474_run32.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a498549154))).map Grid.toRows)
private def box36647_10_gram474_run40 : Option (Grid 11) := box36647_10_gram474_run40Rows.map Grid.ofRows
private theorem box36647_10_gram474_run40_eq : (box36647_10_gram474_run32.bind (run row36647Orientation.signs 8 0x32103297319772a5a765715474927691312093a8927672a532a498549154)) = box36647_10_gram474_run40 := by decide +kernel

private def box36647_10_gram474_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram474_run40.bind (run row36647Orientation.signs 7 0x32103297319772a5a76571547492))).map Grid.toRows)
private def box36647_10_gram474_run48 : Option (Grid 11) := box36647_10_gram474_run48Rows.map Grid.ofRows
private theorem box36647_10_gram474_run48_eq : (box36647_10_gram474_run40.bind (run row36647Orientation.signs 7 0x32103297319772a5a76571547492)) = box36647_10_gram474_run48 := by decide +kernel

private theorem box36647_10_gram474_run : box36647_10_gram472_right.bind (run row36647Orientation.signs 55 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254915421544372a45292a1a96174514251) = box36647_10_gram474_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254915421544372a45292a1a96174514251 box36647_10_gram474_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254 box36647_10_gram474_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1 box36647_10_gram474_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195 box36647_10_gram474_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1 box36647_10_gram474_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x32103297319772a5a765715474927691312093a8927672a532a498549154 box36647_10_gram474_run40_eq (box36647_10_gram474_run48_eq))))))

def box36647_10_gram474 : Tree 11 := .close 55 0x32103297319772a5a765715474927691312093a8927672a532a49854915471542154749243829562a452a34292a1a7917691a96185a943a8429674957195a165985491549562a4526152a34292a1a96185a982a942969276769495648254915421544372a45292a1a96174514251
private theorem box36647_10_gram474_checked : box36647_10_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram472_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram474_run (by decide +kernel)

def box36647_10_gram472 : Tree 11 := .split 16 0x6372429692a131209154215485a682a67465a265426571656184956486546152 4 5 (79955673550061) box36647_10_gram473 box36647_10_gram474
private theorem box36647_10_gram472_checked : box36647_10_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram468_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram472_run box36647_10_gram472_left_eq box36647_10_gram472_right_eq box36647_10_gram473_checked box36647_10_gram474_checked

def box36647_10_gram468 : Tree 11 := .split 18 0x6184502181a9a961618421546152425181a921a9a9649864915442a6a496a46595648654 5 6 (111268983051703) box36647_10_gram469 box36647_10_gram472
private theorem box36647_10_gram468_checked : box36647_10_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram467_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram468_run box36647_10_gram468_left_eq box36647_10_gram468_right_eq box36647_10_gram469_checked box36647_10_gram472_checked

private def box36647_10_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram467_right.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a45261526542425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_10_gram475_run0 : Option (Grid 11) := box36647_10_gram475_run0Rows.map Grid.ofRows
private theorem box36647_10_gram475_run0_eq : (box36647_10_gram467_right.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a45261526542425121a66194915442a6a4659564)) = box36647_10_gram475_run0 := by decide +kernel

private def box36647_10_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run0.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a4526152))).map Grid.toRows)
private def box36647_10_gram475_run8 : Option (Grid 11) := box36647_10_gram475_run8Rows.map Grid.ofRows
private theorem box36647_10_gram475_run8_eq : (box36647_10_gram475_run0.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a4526152)) = box36647_10_gram475_run8 := by decide +kernel

private def box36647_10_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run8.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a495646154))).map Grid.toRows)
private def box36647_10_gram475_run16 : Option (Grid 11) := box36647_10_gram475_run16Rows.map Grid.ofRows
private theorem box36647_10_gram475_run16_eq : (box36647_10_gram475_run8.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a495646154)) = box36647_10_gram475_run16 := by decide +kernel

private def box36647_10_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run16.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a9617651405150213120))).map Grid.toRows)
private def box36647_10_gram475_run24 : Option (Grid 11) := box36647_10_gram475_run24Rows.map Grid.ofRows
private theorem box36647_10_gram475_run24_eq : (box36647_10_gram475_run16.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a9617651405150213120)) = box36647_10_gram475_run24 := by decide +kernel

private def box36647_10_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run24.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164))).map Grid.toRows)
private def box36647_10_gram475_run32 : Option (Grid 11) := box36647_10_gram475_run32Rows.map Grid.ofRows
private theorem box36647_10_gram475_run32_eq : (box36647_10_gram475_run24.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164)) = box36647_10_gram475_run32 := by decide +kernel

private def box36647_10_gram475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run32.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a96195618541804131203210))).map Grid.toRows)
private def box36647_10_gram475_run40 : Option (Grid 11) := box36647_10_gram475_run40Rows.map Grid.ofRows
private theorem box36647_10_gram475_run40_eq : (box36647_10_gram475_run32.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a96195618541804131203210)) = box36647_10_gram475_run40 := by decide +kernel

private def box36647_10_gram475_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run40.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a1))).map Grid.toRows)
private def box36647_10_gram475_run48 : Option (Grid 11) := box36647_10_gram475_run48Rows.map Grid.ofRows
private theorem box36647_10_gram475_run48_eq : (box36647_10_gram475_run40.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a1)) = box36647_10_gram475_run48 := by decide +kernel

private def box36647_10_gram475_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run48.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264))).map Grid.toRows)
private def box36647_10_gram475_run56 : Option (Grid 11) := box36647_10_gram475_run56Rows.map Grid.ofRows
private theorem box36647_10_gram475_run56_eq : (box36647_10_gram475_run48.bind (run row36647Orientation.signs 8 0x874287328210321082a981a9319782a6429672a5a795749571959264)) = box36647_10_gram475_run56 := by decide +kernel

private def box36647_10_gram475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram475_run56.bind (run row36647Orientation.signs 6 0x874287328210321082a981a9))).map Grid.toRows)
private def box36647_10_gram475_run64 : Option (Grid 11) := box36647_10_gram475_run64Rows.map Grid.ofRows
private theorem box36647_10_gram475_run64_eq : (box36647_10_gram475_run56.bind (run row36647Orientation.signs 6 0x874287328210321082a981a9)) = box36647_10_gram475_run64 := by decide +kernel

private theorem box36647_10_gram475_run : box36647_10_gram467_right.bind (run row36647Orientation.signs 70 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a45261526542425121a66194915442a6a4659564) = box36647_10_gram475_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a45261526542425121a66194915442a6a4659564 box36647_10_gram475_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a4526152 box36647_10_gram475_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a495646154 box36647_10_gram475_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a9617651405150213120 box36647_10_gram475_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164 box36647_10_gram475_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a96195618541804131203210 box36647_10_gram475_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a1 box36647_10_gram475_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x874287328210321082a981a9319782a6429672a5a795749571959264 box36647_10_gram475_run56_eq (box36647_10_gram475_run64_eq))))))))

def box36647_10_gram475 : Tree 11 := .close 70 0x874287328210321082a981a9319782a6429672a5a795749571959264916498549154615495626152654293a192a1a791a9619561854180413120321081a942a692767195a465a265a1659164915461526542a961765140515021312042a6a465a265a165716598a49564615421546542a96142a6a465a462a45261526542425121a66194915442a6a4659564
private theorem box36647_10_gram475_checked : box36647_10_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram467_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram475_run (by decide +kernel)

def box36647_10_gram467 : Tree 11 := .split 0 0x0 4 6 (-186420925855644) box36647_10_gram468 box36647_10_gram475
private theorem box36647_10_gram467_checked : box36647_10_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram466_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram467_run box36647_10_gram467_left_eq box36647_10_gram467_right_eq box36647_10_gram468_checked box36647_10_gram475_checked

private def box36647_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram466_right.bind (run row36647Orientation.signs 4 0x9154a46595648654))).map Grid.toRows)
private def box36647_10_gram476_run0 : Option (Grid 11) := box36647_10_gram476_run0Rows.map Grid.ofRows
private theorem box36647_10_gram476_run0_eq : (box36647_10_gram466_right.bind (run row36647Orientation.signs 4 0x9154a46595648654)) = box36647_10_gram476_run0 := by decide +kernel

private theorem box36647_10_gram476_run : box36647_10_gram466_right.bind (run row36647Orientation.signs 4 0x9154a46595648654) = box36647_10_gram476_run0 :=
  box36647_10_gram476_run0_eq

private def box36647_10_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram476_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram476_left : Option (Grid 11) := box36647_10_gram476_leftRows.map Grid.ofRows
private theorem box36647_10_gram476_left_eq : splitChild? row36647Orientation.signs box36647_10_gram476_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram476_left := by decide +kernel

private def box36647_10_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram476_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram476_right : Option (Grid 11) := box36647_10_gram476_rightRows.map Grid.ofRows
private theorem box36647_10_gram476_right_eq : splitChild? row36647Orientation.signs box36647_10_gram476_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram476_right := by decide +kernel

private def box36647_10_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram476_left.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a96491542154425121a942a6a4967465a964986495648654))).map Grid.toRows)
private def box36647_10_gram477_run0 : Option (Grid 11) := box36647_10_gram477_run0Rows.map Grid.ofRows
private theorem box36647_10_gram477_run0_eq : (box36647_10_gram476_left.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a96491542154425121a942a6a4967465a964986495648654)) = box36647_10_gram477_run0 := by decide +kernel

private def box36647_10_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram477_run0.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a964915421544251))).map Grid.toRows)
private def box36647_10_gram477_run8 : Option (Grid 11) := box36647_10_gram477_run8Rows.map Grid.ofRows
private theorem box36647_10_gram477_run8_eq : (box36647_10_gram477_run0.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a964915421544251)) = box36647_10_gram477_run8 := by decide +kernel

private def box36647_10_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram477_run8.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1))).map Grid.toRows)
private def box36647_10_gram477_run16 : Option (Grid 11) := box36647_10_gram477_run16Rows.map Grid.ofRows
private theorem box36647_10_gram477_run16_eq : (box36647_10_gram477_run8.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1)) = box36647_10_gram477_run16 := by decide +kernel

private def box36647_10_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram477_run16.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a99864))).map Grid.toRows)
private def box36647_10_gram477_run24 : Option (Grid 11) := box36647_10_gram477_run24Rows.map Grid.ofRows
private theorem box36647_10_gram477_run24_eq : (box36647_10_gram477_run16.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a99864)) = box36647_10_gram477_run24 := by decide +kernel

private def box36647_10_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram477_run24.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184))).map Grid.toRows)
private def box36647_10_gram477_run32 : Option (Grid 11) := box36647_10_gram477_run32Rows.map Grid.ofRows
private theorem box36647_10_gram477_run32_eq : (box36647_10_gram477_run24.bind (run row36647Orientation.signs 8 0x86a9618498642154a96186a942966184)) = box36647_10_gram477_run32 := by decide +kernel

private theorem box36647_10_gram477_run : box36647_10_gram476_left.bind (run row36647Orientation.signs 40 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a96491542154425121a942a6a4967465a964986495648654) = box36647_10_gram477_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a96491542154425121a942a6a4967465a964986495648654 box36647_10_gram477_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a964915421544251 box36647_10_gram477_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1 box36647_10_gram477_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a99864 box36647_10_gram477_run24_eq (box36647_10_gram477_run32_eq))))

private def box36647_10_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram477_run32 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram477_left : Option (Grid 11) := box36647_10_gram477_leftRows.map Grid.ofRows
private theorem box36647_10_gram477_left_eq : splitChild? row36647Orientation.signs box36647_10_gram477_run32 0 0 5 6 (111268983051703) false = box36647_10_gram477_left := by decide +kernel

private def box36647_10_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram477_run32 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram477_right : Option (Grid 11) := box36647_10_gram477_rightRows.map Grid.ofRows
private theorem box36647_10_gram477_right_eq : splitChild? row36647Orientation.signs box36647_10_gram477_run32 0 0 5 6 (111268983051703) true = box36647_10_gram477_right := by decide +kernel

private def box36647_10_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram477_left.bind (run row36647Orientation.signs 8 0x3120321082a642a6a265a1657165637261523120))).map Grid.toRows)
private def box36647_10_gram478_run0 : Option (Grid 11) := box36647_10_gram478_run0Rows.map Grid.ofRows
private theorem box36647_10_gram478_run0_eq : (box36647_10_gram477_left.bind (run row36647Orientation.signs 8 0x3120321082a642a6a265a1657165637261523120)) = box36647_10_gram478_run0 := by decide +kernel

private def box36647_10_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram478_run0.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_10_gram478_run8 : Option (Grid 11) := box36647_10_gram478_run8Rows.map Grid.ofRows
private theorem box36647_10_gram478_run8_eq : (box36647_10_gram478_run0.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_10_gram478_run8 := by decide +kernel

private theorem box36647_10_gram478_run : box36647_10_gram477_left.bind (run row36647Orientation.signs 10 0x3120321082a642a6a265a1657165637261523120) = box36647_10_gram478_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x3120321082a642a6a265a1657165637261523120 box36647_10_gram478_run0_eq (box36647_10_gram478_run8_eq)

private def box36647_10_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram478_run8 0 0 4 5 (92480997350718) false).map Grid.toRows)
private def box36647_10_gram478_left : Option (Grid 11) := box36647_10_gram478_leftRows.map Grid.ofRows
private theorem box36647_10_gram478_left_eq : splitChild? row36647Orientation.signs box36647_10_gram478_run8 0 0 4 5 (92480997350718) false = box36647_10_gram478_left := by decide +kernel

private def box36647_10_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram478_run8 0 0 4 5 (92480997350718) true).map Grid.toRows)
private def box36647_10_gram478_right : Option (Grid 11) := box36647_10_gram478_rightRows.map Grid.ofRows
private theorem box36647_10_gram478_right_eq : splitChild? row36647Orientation.signs box36647_10_gram478_run8 0 0 4 5 (92480997350718) true = box36647_10_gram478_right := by decide +kernel

private def box36647_10_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram478_left.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465a1652165956463548254915461544251))).map Grid.toRows)
private def box36647_10_gram479_run0 : Option (Grid 11) := box36647_10_gram479_run0Rows.map Grid.ofRows
private theorem box36647_10_gram479_run0_eq : (box36647_10_gram478_left.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465a1652165956463548254915461544251)) = box36647_10_gram479_run0 := by decide +kernel

private def box36647_10_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run0.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465))).map Grid.toRows)
private def box36647_10_gram479_run8 : Option (Grid 11) := box36647_10_gram479_run8Rows.map Grid.ofRows
private theorem box36647_10_gram479_run8_eq : (box36647_10_gram479_run0.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465)) = box36647_10_gram479_run8 := by decide +kernel

private def box36647_10_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run8.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691))).map Grid.toRows)
private def box36647_10_gram479_run16 : Option (Grid 11) := box36647_10_gram479_run16Rows.map Grid.ofRows
private theorem box36647_10_gram479_run16_eq : (box36647_10_gram479_run8.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691)) = box36647_10_gram479_run16 := by decide +kernel

private def box36647_10_gram479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run16.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a9))).map Grid.toRows)
private def box36647_10_gram479_run24 : Option (Grid 11) := box36647_10_gram479_run24Rows.map Grid.ofRows
private theorem box36647_10_gram479_run24_eq : (box36647_10_gram479_run16.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a9)) = box36647_10_gram479_run24 := by decide +kernel

private def box36647_10_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run24.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a342))).map Grid.toRows)
private def box36647_10_gram479_run32 : Option (Grid 11) := box36647_10_gram479_run32Rows.map Grid.ofRows
private theorem box36647_10_gram479_run32_eq : (box36647_10_gram479_run24.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a342)) = box36647_10_gram479_run32 := by decide +kernel

private def box36647_10_gram479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run32.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a8))).map Grid.toRows)
private def box36647_10_gram479_run40 : Option (Grid 11) := box36647_10_gram479_run40Rows.map Grid.ofRows
private theorem box36647_10_gram479_run40_eq : (box36647_10_gram479_run32.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a8)) = box36647_10_gram479_run40 := by decide +kernel

private def box36647_10_gram479_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run40.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694875493549154715474927482438295628732))).map Grid.toRows)
private def box36647_10_gram479_run48 : Option (Grid 11) := box36647_10_gram479_run48Rows.map Grid.ofRows
private theorem box36647_10_gram479_run48_eq : (box36647_10_gram479_run40.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694875493549154715474927482438295628732)) = box36647_10_gram479_run48 := by decide +kernel

private def box36647_10_gram479_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram479_run48.bind (run row36647Orientation.signs 7 0x32103197328772a5a76576948754))).map Grid.toRows)
private def box36647_10_gram479_run56 : Option (Grid 11) := box36647_10_gram479_run56Rows.map Grid.ofRows
private theorem box36647_10_gram479_run56_eq : (box36647_10_gram479_run48.bind (run row36647Orientation.signs 7 0x32103197328772a5a76576948754)) = box36647_10_gram479_run56 := by decide +kernel

private theorem box36647_10_gram479_run : box36647_10_gram478_left.bind (run row36647Orientation.signs 63 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465a1652165956463548254915461544251) = box36647_10_gram479_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465a1652165956463548254915461544251 box36647_10_gram479_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465 box36647_10_gram479_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691 box36647_10_gram479_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a9 box36647_10_gram479_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a342 box36647_10_gram479_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a8 box36647_10_gram479_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x32103197328772a5a7657694875493549154715474927482438295628732 box36647_10_gram479_run48_eq (box36647_10_gram479_run56_eq)))))))

def box36647_10_gram479 : Tree 11 := .close 63 0x32103197328772a5a765769487549354915471547492748243829562873292a1956132403120321085a982a943a85397927672a53184985491548742a34293a1a7917691a9619561405185a981a943a8749671959154a452854250427691a961a36176514051502142a67195a465a1652165956463548254915461544251
private theorem box36647_10_gram479_checked : box36647_10_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram478_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram479_run (by decide +kernel)

private def box36647_10_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram478_right.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254915461544372a452954292a174514251))).map Grid.toRows)
private def box36647_10_gram480_run0 : Option (Grid 11) := box36647_10_gram480_run0Rows.map Grid.ofRows
private theorem box36647_10_gram480_run0_eq : (box36647_10_gram478_right.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254915461544372a452954292a174514251)) = box36647_10_gram480_run0 := by decide +kernel

private def box36647_10_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram480_run0.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254))).map Grid.toRows)
private def box36647_10_gram480_run8 : Option (Grid 11) := box36647_10_gram480_run8Rows.map Grid.ofRows
private theorem box36647_10_gram480_run8_eq : (box36647_10_gram480_run0.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254)) = box36647_10_gram480_run8 := by decide +kernel

private def box36647_10_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram480_run8.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a3614051502174964296))).map Grid.toRows)
private def box36647_10_gram480_run16 : Option (Grid 11) := box36647_10_gram480_run16Rows.map Grid.ofRows
private theorem box36647_10_gram480_run16_eq : (box36647_10_gram480_run8.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a3614051502174964296)) = box36647_10_gram480_run16 := by decide +kernel

private def box36647_10_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram480_run16.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542))).map Grid.toRows)
private def box36647_10_gram480_run24 : Option (Grid 11) := box36647_10_gram480_run24Rows.map Grid.ofRows
private theorem box36647_10_gram480_run24_eq : (box36647_10_gram480_run16.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542)) = box36647_10_gram480_run24 := by decide +kernel

private def box36647_10_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram480_run24.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691))).map Grid.toRows)
private def box36647_10_gram480_run32 : Option (Grid 11) := box36647_10_gram480_run32Rows.map Grid.ofRows
private theorem box36647_10_gram480_run32_eq : (box36647_10_gram480_run24.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691)) = box36647_10_gram480_run32 := by decide +kernel

private def box36647_10_gram480_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram480_run32.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296))).map Grid.toRows)
private def box36647_10_gram480_run40 : Option (Grid 11) := box36647_10_gram480_run40Rows.map Grid.ofRows
private theorem box36647_10_gram480_run40_eq : (box36647_10_gram480_run32.bind (run row36647Orientation.signs 8 0x85748754749274828732324085a982a94296)) = box36647_10_gram480_run40 := by decide +kernel

private def box36647_10_gram480_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram480_run40.bind (run row36647Orientation.signs 1 0x8574))).map Grid.toRows)
private def box36647_10_gram480_run48 : Option (Grid 11) := box36647_10_gram480_run48Rows.map Grid.ofRows
private theorem box36647_10_gram480_run48_eq : (box36647_10_gram480_run40.bind (run row36647Orientation.signs 1 0x8574)) = box36647_10_gram480_run48 := by decide +kernel

private theorem box36647_10_gram480_run : box36647_10_gram478_right.bind (run row36647Orientation.signs 49 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254915461544372a452954292a174514251) = box36647_10_gram480_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254915461544372a452954292a174514251 box36647_10_gram480_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254 box36647_10_gram480_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a3614051502174964296 box36647_10_gram480_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542 box36647_10_gram480_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691 box36647_10_gram480_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x85748754749274828732324085a982a94296 box36647_10_gram480_run40_eq (box36647_10_gram480_run48_eq))))))

def box36647_10_gram480 : Tree 11 := .close 49 0x85748754749274828732324085a982a94296927672a598544382956292a1a7917691a9619561405185a943a8915471548542a3425042a961a361405150217496429692767465a16521657694956463548254915461544372a452954292a174514251
private theorem box36647_10_gram480_checked : box36647_10_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram478_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram480_run (by decide +kernel)

def box36647_10_gram478 : Tree 11 := .split 10 0x3120321082a642a6a265a1657165637261523120 4 5 (92480997350718) box36647_10_gram479 box36647_10_gram480
private theorem box36647_10_gram478_checked : box36647_10_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram477_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram478_run box36647_10_gram478_left_eq box36647_10_gram478_right_eq box36647_10_gram479_checked box36647_10_gram480_checked

private def box36647_10_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram477_right.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a165716561849864956486547654915461529542a96195613120))).map Grid.toRows)
private def box36647_10_gram481_run0 : Option (Grid 11) := box36647_10_gram481_run0Rows.map Grid.ofRows
private theorem box36647_10_gram481_run0_eq : (box36647_10_gram477_right.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a165716561849864956486547654915461529542a96195613120)) = box36647_10_gram481_run0 := by decide +kernel

private def box36647_10_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run0.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a1657165618498649564))).map Grid.toRows)
private def box36647_10_gram481_run8 : Option (Grid 11) := box36647_10_gram481_run8Rows.map Grid.ofRows
private theorem box36647_10_gram481_run8_eq : (box36647_10_gram481_run0.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a1657165618498649564)) = box36647_10_gram481_run8 := by decide +kernel

private def box36647_10_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run8.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a67496))).map Grid.toRows)
private def box36647_10_gram481_run16 : Option (Grid 11) := box36647_10_gram481_run16Rows.map Grid.ofRows
private theorem box36647_10_gram481_run16_eq : (box36647_10_gram481_run8.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a67496)) = box36647_10_gram481_run16 := by decide +kernel

private def box36647_10_gram481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run16.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1))).map Grid.toRows)
private def box36647_10_gram481_run24 : Option (Grid 11) := box36647_10_gram481_run24Rows.map Grid.ofRows
private theorem box36647_10_gram481_run24_eq : (box36647_10_gram481_run16.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1)) = box36647_10_gram481_run24 := by decide +kernel

private def box36647_10_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run24.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a9749642969276))).map Grid.toRows)
private def box36647_10_gram481_run32 : Option (Grid 11) := box36647_10_gram481_run32Rows.map Grid.ofRows
private theorem box36647_10_gram481_run32_eq : (box36647_10_gram481_run24.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a9749642969276)) = box36647_10_gram481_run32 := by decide +kernel

private def box36647_10_gram481_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run32.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120))).map Grid.toRows)
private def box36647_10_gram481_run40 : Option (Grid 11) := box36647_10_gram481_run40Rows.map Grid.ofRows
private theorem box36647_10_gram481_run40_eq : (box36647_10_gram481_run32.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120)) = box36647_10_gram481_run40 := by decide +kernel

private def box36647_10_gram481_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run40.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a476946184985474924382))).map Grid.toRows)
private def box36647_10_gram481_run48 : Option (Grid 11) := box36647_10_gram481_run48Rows.map Grid.ofRows
private theorem box36647_10_gram481_run48_eq : (box36647_10_gram481_run40.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a476946184985474924382)) = box36647_10_gram481_run48 := by decide +kernel

private def box36647_10_gram481_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run48.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a942969276))).map Grid.toRows)
private def box36647_10_gram481_run56 : Option (Grid 11) := box36647_10_gram481_run56Rows.map Grid.ofRows
private theorem box36647_10_gram481_run56_eq : (box36647_10_gram481_run48.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a942969276)) = box36647_10_gram481_run56 := by decide +kernel

private def box36647_10_gram481_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run56.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a1))).map Grid.toRows)
private def box36647_10_gram481_run64 : Option (Grid 11) := box36647_10_gram481_run64Rows.map Grid.ofRows
private theorem box36647_10_gram481_run64_eq : (box36647_10_gram481_run56.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a1)) = box36647_10_gram481_run64 := by decide +kernel

private def box36647_10_gram481_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run64.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694))).map Grid.toRows)
private def box36647_10_gram481_run72 : Option (Grid 11) := box36647_10_gram481_run72Rows.map Grid.ofRows
private theorem box36647_10_gram481_run72_eq : (box36647_10_gram481_run64.bind (run row36647Orientation.signs 8 0x743243513120321053973197429672a5a76532a47694)) = box36647_10_gram481_run72 := by decide +kernel

private def box36647_10_gram481_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram481_run72.bind (run row36647Orientation.signs 3 0x743243513120))).map Grid.toRows)
private def box36647_10_gram481_run80 : Option (Grid 11) := box36647_10_gram481_run80Rows.map Grid.ofRows
private theorem box36647_10_gram481_run80_eq : (box36647_10_gram481_run72.bind (run row36647Orientation.signs 3 0x743243513120)) = box36647_10_gram481_run80 := by decide +kernel

private theorem box36647_10_gram481_run : box36647_10_gram477_right.bind (run row36647Orientation.signs 83 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a165716561849864956486547654915461529542a96195613120) = box36647_10_gram481_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a165716561849864956486547654915461529542a96195613120 box36647_10_gram481_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a1657165618498649564 box36647_10_gram481_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a67496 box36647_10_gram481_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1 box36647_10_gram481_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a9749642969276 box36647_10_gram481_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120 box36647_10_gram481_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a476946184985474924382 box36647_10_gram481_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a942969276 box36647_10_gram481_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a1 box36647_10_gram481_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x743243513120321053973197429672a5a76532a47694 box36647_10_gram481_run72_eq (box36647_10_gram481_run80_eq))))))))))

def box36647_10_gram481 : Tree 11 := .close 83 0x743243513120321053973197429672a5a76532a47694915471542154749243829562a45293a192a1a96132403120321082a94296927672a5a16532a47694618498547492438243729562a45292a1a791a96140513120321086a985a982a921a97496429692767195a1657694618498649154956292a1a96150613120321086a985a682a6749692767465a265a165716561849864956486547654915461529542a96195613120
private theorem box36647_10_gram481_checked : box36647_10_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram477_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram481_run (by decide +kernel)

def box36647_10_gram477 : Tree 11 := .split 40 0x86a9618498642154a96186a942966184986486a992a1a9616184986486a9986486a9a9616184825491549562615292a1425181a992767694a96491542154425121a942a6a4967465a964986495648654 5 6 (111268983051703) box36647_10_gram478 box36647_10_gram481
private theorem box36647_10_gram477_checked : box36647_10_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram476_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram477_run box36647_10_gram477_left_eq box36647_10_gram477_right_eq box36647_10_gram478_checked box36647_10_gram481_checked

private def box36647_10_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram476_right.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a96491542154a452425121a942a6a96498649564))).map Grid.toRows)
private def box36647_10_gram482_run0 : Option (Grid 11) := box36647_10_gram482_run0Rows.map Grid.ofRows
private theorem box36647_10_gram482_run0_eq : (box36647_10_gram476_right.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a96491542154a452425121a942a6a96498649564)) = box36647_10_gram482_run0 := by decide +kernel

private def box36647_10_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram482_run0.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a9649154))).map Grid.toRows)
private def box36647_10_gram482_run8 : Option (Grid 11) := box36647_10_gram482_run8Rows.map Grid.ofRows
private theorem box36647_10_gram482_run8_eq : (box36647_10_gram482_run0.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a9649154)) = box36647_10_gram482_run8 := by decide +kernel

private def box36647_10_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram482_run8.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152))).map Grid.toRows)
private def box36647_10_gram482_run16 : Option (Grid 11) := box36647_10_gram482_run16Rows.map Grid.ofRows
private theorem box36647_10_gram482_run16_eq : (box36647_10_gram482_run8.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152)) = box36647_10_gram482_run16 := by decide +kernel

private def box36647_10_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram482_run16.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a961))).map Grid.toRows)
private def box36647_10_gram482_run24 : Option (Grid 11) := box36647_10_gram482_run24Rows.map Grid.ofRows
private theorem box36647_10_gram482_run24_eq : (box36647_10_gram482_run16.bind (run row36647Orientation.signs 8 0x3210312032102154954242969276769292a19164a961)) = box36647_10_gram482_run24 := by decide +kernel

private def box36647_10_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram482_run24.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_10_gram482_run32 : Option (Grid 11) := box36647_10_gram482_run32Rows.map Grid.ofRows
private theorem box36647_10_gram482_run32_eq : (box36647_10_gram482_run24.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_10_gram482_run32 := by decide +kernel

private theorem box36647_10_gram482_run : box36647_10_gram476_right.bind (run row36647Orientation.signs 35 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a96491542154a452425121a942a6a96498649564) = box36647_10_gram482_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a96491542154a452425121a942a6a96498649564 box36647_10_gram482_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a9649154 box36647_10_gram482_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152 box36647_10_gram482_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x3210312032102154954242969276769292a19164a961 box36647_10_gram482_run24_eq (box36647_10_gram482_run32_eq))))

private def box36647_10_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram482_run32 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram482_left : Option (Grid 11) := box36647_10_gram482_leftRows.map Grid.ofRows
private theorem box36647_10_gram482_left_eq : splitChild? row36647Orientation.signs box36647_10_gram482_run32 0 0 5 6 (111268983051703) false = box36647_10_gram482_left := by decide +kernel

private def box36647_10_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram482_run32 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram482_right : Option (Grid 11) := box36647_10_gram482_rightRows.map Grid.ofRows
private theorem box36647_10_gram482_right_eq : splitChild? row36647Orientation.signs box36647_10_gram482_run32 0 0 5 6 (111268983051703) true = box36647_10_gram482_right := by decide +kernel

private def box36647_10_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram482_left.bind (run row36647Orientation.signs 8 0x5164615464526542546142a6a465a26561546152))).map Grid.toRows)
private def box36647_10_gram483_run0 : Option (Grid 11) := box36647_10_gram483_run0Rows.map Grid.ofRows
private theorem box36647_10_gram483_run0_eq : (box36647_10_gram482_left.bind (run row36647Orientation.signs 8 0x5164615464526542546142a6a465a26561546152)) = box36647_10_gram483_run0 := by decide +kernel

private def box36647_10_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram483_run0.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_10_gram483_run8 : Option (Grid 11) := box36647_10_gram483_run8Rows.map Grid.ofRows
private theorem box36647_10_gram483_run8_eq : (box36647_10_gram483_run0.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_10_gram483_run8 := by decide +kernel

private theorem box36647_10_gram483_run : box36647_10_gram482_left.bind (run row36647Orientation.signs 10 0x5164615464526542546142a6a465a26561546152) = box36647_10_gram483_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x5164615464526542546142a6a465a26561546152 box36647_10_gram483_run0_eq (box36647_10_gram483_run8_eq)

def box36647_10_gram483 : Tree 11 := .close 10 0x5164615464526542546142a6a465a26561546152
private theorem box36647_10_gram483_checked : box36647_10_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram482_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram483_run (by decide +kernel)

private def box36647_10_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram482_right.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265a1657165216591649254615461529561))).map Grid.toRows)
private def box36647_10_gram484_run0 : Option (Grid 11) := box36647_10_gram484_run0Rows.map Grid.ofRows
private theorem box36647_10_gram484_run0_eq : (box36647_10_gram482_right.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265a1657165216591649254615461529561)) = box36647_10_gram484_run0 := by decide +kernel

private def box36647_10_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram484_run0.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265))).map Grid.toRows)
private def box36647_10_gram484_run8 : Option (Grid 11) := box36647_10_gram484_run8Rows.map Grid.ofRows
private theorem box36647_10_gram484_run8_eq : (box36647_10_gram484_run0.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265)) = box36647_10_gram484_run8 := by decide +kernel

private def box36647_10_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram484_run8.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791))).map Grid.toRows)
private def box36647_10_gram484_run16 : Option (Grid 11) := box36647_10_gram484_run16Rows.map Grid.ofRows
private theorem box36647_10_gram484_run16_eq : (box36647_10_gram484_run8.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791)) = box36647_10_gram484_run16 := by decide +kernel

private def box36647_10_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram484_run16.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a4))).map Grid.toRows)
private def box36647_10_gram484_run24 : Option (Grid 11) := box36647_10_gram484_run24Rows.map Grid.ofRows
private theorem box36647_10_gram484_run24_eq : (box36647_10_gram484_run16.bind (run row36647Orientation.signs 8 0x743232714351312032105397319772a5a7957495719532a4)) = box36647_10_gram484_run24 := by decide +kernel

private def box36647_10_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram484_run24.bind (run row36647Orientation.signs 4 0x7432327143513120))).map Grid.toRows)
private def box36647_10_gram484_run32 : Option (Grid 11) := box36647_10_gram484_run32Rows.map Grid.ofRows
private theorem box36647_10_gram484_run32_eq : (box36647_10_gram484_run24.bind (run row36647Orientation.signs 4 0x7432327143513120)) = box36647_10_gram484_run32 := by decide +kernel

private theorem box36647_10_gram484_run : box36647_10_gram482_right.bind (run row36647Orientation.signs 36 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265a1657165216591649254615461529561) = box36647_10_gram484_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265a1657165216591649254615461529561 box36647_10_gram484_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265 box36647_10_gram484_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791 box36647_10_gram484_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x743232714351312032105397319772a5a7957495719532a4 box36647_10_gram484_run24_eq (box36647_10_gram484_run32_eq))))

def box36647_10_gram484 : Tree 11 := .close 36 0x743232714351312032105397319772a5a7957495719532a49154438243729562a46293a192a1a791a9619561745182a982a642967195a265a1657165216591649254615461529561
private theorem box36647_10_gram484_checked : box36647_10_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram482_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram484_run (by decide +kernel)

def box36647_10_gram482 : Tree 11 := .split 35 0x3210312032102154954242969276769292a19164a96161849864869191649154618482546152954292a14251312081a94265a96491542154a452425121a942a6a96498649564 5 6 (111268983051703) box36647_10_gram483 box36647_10_gram484
private theorem box36647_10_gram482_checked : box36647_10_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram476_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram482_run box36647_10_gram482_left_eq box36647_10_gram482_right_eq box36647_10_gram483_checked box36647_10_gram484_checked

def box36647_10_gram476 : Tree 11 := .split 4 0x9154a46595648654 4 6 (-186420925855644) box36647_10_gram477 box36647_10_gram482
private theorem box36647_10_gram476_checked : box36647_10_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram466_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram476_run box36647_10_gram476_left_eq box36647_10_gram476_right_eq box36647_10_gram477_checked box36647_10_gram482_checked

def box36647_10_gram466 : Tree 11 := .split 1 0xa265 4 5 (86218335450390) box36647_10_gram467 box36647_10_gram476
theorem box36647_10_gram466_checked : box36647_10_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram465_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram466_run box36647_10_gram466_left_eq box36647_10_gram466_right_eq box36647_10_gram467_checked box36647_10_gram476_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
