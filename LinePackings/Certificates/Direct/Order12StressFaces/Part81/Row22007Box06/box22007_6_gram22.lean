module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box06.Bounds

/-! # Gram checks for row 22007 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram4_right.bind (run row22007Orientation.signs 13 0x5021213074203210542121306320321065425432432121303210))).map Grid.toRows)
private def box22007_6_gram22_run0 : Option (Grid 12) := box22007_6_gram22_run0Rows.map Grid.ofRows
private theorem box22007_6_gram22_run0_eq : (box22007_6_gram4_right.bind (run row22007Orientation.signs 13 0x5021213074203210542121306320321065425432432121303210)) = box22007_6_gram22_run0 := by decide +kernel

private theorem box22007_6_gram22_run : box22007_6_gram4_right.bind (run row22007Orientation.signs 13 0x5021213074203210542121306320321065425432432121303210) = box22007_6_gram22_run0 :=
  box22007_6_gram22_run0_eq

private def box22007_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram22_run0 0 0 0 7 (178078080278683) false).map Grid.toRows)
private def box22007_6_gram22_left : Option (Grid 12) := box22007_6_gram22_leftRows.map Grid.ofRows
private theorem box22007_6_gram22_left_eq : splitChild? row22007Orientation.signs box22007_6_gram22_run0 0 0 0 7 (178078080278683) false = box22007_6_gram22_left := by decide +kernel

private def box22007_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram22_run0 0 0 0 7 (178078080278683) true).map Grid.toRows)
private def box22007_6_gram22_right : Option (Grid 12) := box22007_6_gram22_rightRows.map Grid.ofRows
private theorem box22007_6_gram22_right_eq : splitChild? row22007Orientation.signs box22007_6_gram22_run0 0 0 0 7 (178078080278683) true = box22007_6_gram22_right := by decide +kernel

private def box22007_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram22_left.bind (run row22007Orientation.signs 3 0x867282717120))).map Grid.toRows)
private def box22007_6_gram23_run0 : Option (Grid 12) := box22007_6_gram23_run0Rows.map Grid.ofRows
private theorem box22007_6_gram23_run0_eq : (box22007_6_gram22_left.bind (run row22007Orientation.signs 3 0x867282717120)) = box22007_6_gram23_run0 := by decide +kernel

private theorem box22007_6_gram23_run : box22007_6_gram22_left.bind (run row22007Orientation.signs 3 0x867282717120) = box22007_6_gram23_run0 :=
  box22007_6_gram23_run0_eq

private def box22007_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram23_run0 0 0 0 7 (163930153174503) false).map Grid.toRows)
private def box22007_6_gram23_left : Option (Grid 12) := box22007_6_gram23_leftRows.map Grid.ofRows
private theorem box22007_6_gram23_left_eq : splitChild? row22007Orientation.signs box22007_6_gram23_run0 0 0 0 7 (163930153174503) false = box22007_6_gram23_left := by decide +kernel

private def box22007_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram23_run0 0 0 0 7 (163930153174503) true).map Grid.toRows)
private def box22007_6_gram23_right : Option (Grid 12) := box22007_6_gram23_rightRows.map Grid.ofRows
private theorem box22007_6_gram23_right_eq : splitChild? row22007Orientation.signs box22007_6_gram23_run0 0 0 0 7 (163930153174503) true = box22007_6_gram23_right := by decide +kernel

private def box22007_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram23_left.bind (run row22007Orientation.signs 9 0x421040624051542142604076607240515421))).map Grid.toRows)
private def box22007_6_gram24_run0 : Option (Grid 12) := box22007_6_gram24_run0Rows.map Grid.ofRows
private theorem box22007_6_gram24_run0_eq : (box22007_6_gram23_left.bind (run row22007Orientation.signs 9 0x421040624051542142604076607240515421)) = box22007_6_gram24_run0 := by decide +kernel

private theorem box22007_6_gram24_run : box22007_6_gram23_left.bind (run row22007Orientation.signs 9 0x421040624051542142604076607240515421) = box22007_6_gram24_run0 :=
  box22007_6_gram24_run0_eq

def box22007_6_gram24 : Tree 12 := .close 9 0x421040624051542142604076607240515421
private theorem box22007_6_gram24_checked : box22007_6_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram24_run (by decide +kernel)

private def box22007_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram23_right.bind (run row22007Orientation.signs 14 0x4276a674a76494607460405154214276904343219460746060724051))).map Grid.toRows)
private def box22007_6_gram25_run0 : Option (Grid 12) := box22007_6_gram25_run0Rows.map Grid.ofRows
private theorem box22007_6_gram25_run0_eq : (box22007_6_gram23_right.bind (run row22007Orientation.signs 14 0x4276a674a76494607460405154214276904343219460746060724051)) = box22007_6_gram25_run0 := by decide +kernel

private theorem box22007_6_gram25_run : box22007_6_gram23_right.bind (run row22007Orientation.signs 14 0x4276a674a76494607460405154214276904343219460746060724051) = box22007_6_gram25_run0 :=
  box22007_6_gram25_run0_eq

private def box22007_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram25_run0 0 0 1 2 (91402475629949) false).map Grid.toRows)
private def box22007_6_gram25_left : Option (Grid 12) := box22007_6_gram25_leftRows.map Grid.ofRows
private theorem box22007_6_gram25_left_eq : splitChild? row22007Orientation.signs box22007_6_gram25_run0 0 0 1 2 (91402475629949) false = box22007_6_gram25_left := by decide +kernel

private def box22007_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram25_run0 0 0 1 2 (91402475629949) true).map Grid.toRows)
private def box22007_6_gram25_right : Option (Grid 12) := box22007_6_gram25_rightRows.map Grid.ofRows
private theorem box22007_6_gram25_right_eq : splitChild? row22007Orientation.signs box22007_6_gram25_run0 0 0 1 2 (91402475629949) true = box22007_6_gram25_right := by decide +kernel

private def box22007_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram25_left.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541a56095609460a940a640a086a674a76491439043813280328671827140515421432194607460426065207164a064904340515421532143215021712061203210))).map Grid.toRows)
private def box22007_6_gram26_run0 : Option (Grid 12) := box22007_6_gram26_run0Rows.map Grid.ofRows
private theorem box22007_6_gram26_run0_eq : (box22007_6_gram25_left.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541a56095609460a940a640a086a674a76491439043813280328671827140515421432194607460426065207164a064904340515421532143215021712061203210)) = box22007_6_gram26_run0 := by decide +kernel

private def box22007_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram26_run0.bind (run row22007Orientation.signs 13 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541))).map Grid.toRows)
private def box22007_6_gram26_run32 : Option (Grid 12) := box22007_6_gram26_run32Rows.map Grid.ofRows
private theorem box22007_6_gram26_run32_eq : (box22007_6_gram26_run0.bind (run row22007Orientation.signs 13 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541)) = box22007_6_gram26_run32 := by decide +kernel

private theorem box22007_6_gram26_run : box22007_6_gram25_left.bind (run row22007Orientation.signs 45 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541a56095609460a940a640a086a674a76491439043813280328671827140515421432194607460426065207164a064904340515421532143215021712061203210) = box22007_6_gram26_run32 :=
  run_from_eq row22007Orientation.signs 32 13 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541a56095609460a940a640a086a674a76491439043813280328671827140515421432194607460426065207164a064904340515421532143215021712061203210 box22007_6_gram26_run0_eq (box22007_6_gram26_run32_eq)

def box22007_6_gram26 : Tree 12 := .close 45 0xa9b5a560a940a64095baa5b9a586a086a0658532867182719541a56095609460a940a640a086a674a76491439043813280328671827140515421432194607460426065207164a064904340515421532143215021712061203210
private theorem box22007_6_gram26_checked : box22007_6_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram26_run (by decide +kernel)

private def box22007_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram25_right.bind (run row22007Orientation.signs 32 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321432150219760a56094604260a940a640954021306520712061203210a086a0648073904375328132867140515421732153214321502121307320712061203210))).map Grid.toRows)
private def box22007_6_gram27_run0 : Option (Grid 12) := box22007_6_gram27_run0Rows.map Grid.ofRows
private theorem box22007_6_gram27_run0_eq : (box22007_6_gram25_right.bind (run row22007Orientation.signs 32 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321432150219760a56094604260a940a640954021306520712061203210a086a0648073904375328132867140515421732153214321502121307320712061203210)) = box22007_6_gram27_run0 := by decide +kernel

private def box22007_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram27_run0.bind (run row22007Orientation.signs 22 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321))).map Grid.toRows)
private def box22007_6_gram27_run32 : Option (Grid 12) := box22007_6_gram27_run32Rows.map Grid.ofRows
private theorem box22007_6_gram27_run32_eq : (box22007_6_gram27_run0.bind (run row22007Orientation.signs 22 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321)) = box22007_6_gram27_run32 := by decide +kernel

private theorem box22007_6_gram27_run : box22007_6_gram25_right.bind (run row22007Orientation.signs 54 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321432150219760a56094604260a940a640954021306520712061203210a086a0648073904375328132867140515421732153214321502121307320712061203210) = box22007_6_gram27_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321432150219760a56094604260a940a640954021306520712061203210a086a0648073904375328132867140515421732153214321502121307320712061203210 box22007_6_gram27_run0_eq (box22007_6_gram27_run32_eq)

def box22007_6_gram27 : Tree 12 := .close 54 0xa9b595739760a560a940a640654095baa5b9a586a086a9b5a065957380739043753286718571542173215321432150219760a56094604260a940a640954021306520712061203210a086a0648073904375328132867140515421732153214321502121307320712061203210
private theorem box22007_6_gram27_checked : box22007_6_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box22007_6_gram27_run (by decide +kernel)

def box22007_6_gram25 : Tree 12 := .split 14 0x4276a674a76494607460405154214276904343219460746060724051 1 2 (91402475629949) box22007_6_gram26 box22007_6_gram27
private theorem box22007_6_gram25_checked : box22007_6_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram25_run box22007_6_gram25_left_eq box22007_6_gram25_right_eq box22007_6_gram26_checked box22007_6_gram27_checked

def box22007_6_gram23 : Tree 12 := .split 3 0x867282717120 0 7 (163930153174503) box22007_6_gram24 box22007_6_gram25
private theorem box22007_6_gram23_checked : box22007_6_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box22007_6_gram23_run box22007_6_gram23_left_eq box22007_6_gram23_right_eq box22007_6_gram24_checked box22007_6_gram25_checked

private def box22007_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_6_gram28_run0 : Option (Grid 12) := box22007_6_gram28_run0Rows.map Grid.ofRows
private theorem box22007_6_gram28_run0_eq : (box22007_6_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_6_gram28_run0 := by decide +kernel

private theorem box22007_6_gram28_run : box22007_6_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_6_gram28_run0 :=
  box22007_6_gram28_run0_eq

private def box22007_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram28_run0 0 0 0 7 (192226007382863) false).map Grid.toRows)
private def box22007_6_gram28_left : Option (Grid 12) := box22007_6_gram28_leftRows.map Grid.ofRows
private theorem box22007_6_gram28_left_eq : splitChild? row22007Orientation.signs box22007_6_gram28_run0 0 0 0 7 (192226007382863) false = box22007_6_gram28_left := by decide +kernel

private def box22007_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram28_run0 0 0 0 7 (192226007382863) true).map Grid.toRows)
private def box22007_6_gram28_right : Option (Grid 12) := box22007_6_gram28_rightRows.map Grid.ofRows
private theorem box22007_6_gram28_right_eq : splitChild? row22007Orientation.signs box22007_6_gram28_run0 0 0 0 7 (192226007382863) true = box22007_6_gram28_right := by decide +kernel

private def box22007_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram28_left.bind (run row22007Orientation.signs 21 0x427690439460746090434051542143214276946074609043405154214321427694607460405160727320))).map Grid.toRows)
private def box22007_6_gram29_run0 : Option (Grid 12) := box22007_6_gram29_run0Rows.map Grid.ofRows
private theorem box22007_6_gram29_run0_eq : (box22007_6_gram28_left.bind (run row22007Orientation.signs 21 0x427690439460746090434051542143214276946074609043405154214321427694607460405160727320)) = box22007_6_gram29_run0 := by decide +kernel

private theorem box22007_6_gram29_run : box22007_6_gram28_left.bind (run row22007Orientation.signs 21 0x427690439460746090434051542143214276946074609043405154214321427694607460405160727320) = box22007_6_gram29_run0 :=
  box22007_6_gram29_run0_eq

private def box22007_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram29_run0 0 0 1 2 (91402475629949) false).map Grid.toRows)
private def box22007_6_gram29_left : Option (Grid 12) := box22007_6_gram29_leftRows.map Grid.ofRows
private theorem box22007_6_gram29_left_eq : splitChild? row22007Orientation.signs box22007_6_gram29_run0 0 0 1 2 (91402475629949) false = box22007_6_gram29_left := by decide +kernel

private def box22007_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram29_run0 0 0 1 2 (91402475629949) true).map Grid.toRows)
private def box22007_6_gram29_right : Option (Grid 12) := box22007_6_gram29_rightRows.map Grid.ofRows
private theorem box22007_6_gram29_right_eq : splitChild? row22007Orientation.signs box22007_6_gram29_run0 0 0 1 2 (91402475629949) true = box22007_6_gram29_right := by decide +kernel

private def box22007_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram29_left.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a06484328671827140515421432180214276a68490438532843281328032867182719460746042606520904361728132827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_6_gram30_run0 : Option (Grid 12) := box22007_6_gram30_run0Rows.map Grid.ofRows
private theorem box22007_6_gram30_run0_eq : (box22007_6_gram29_left.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a06484328671827140515421432180214276a68490438532843281328032867182719460746042606520904361728132827140515421532143215021712061203210)) = box22007_6_gram30_run0 := by decide +kernel

private def box22007_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram30_run0.bind (run row22007Orientation.signs 20 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a064))).map Grid.toRows)
private def box22007_6_gram30_run32 : Option (Grid 12) := box22007_6_gram30_run32Rows.map Grid.ofRows
private theorem box22007_6_gram30_run32_eq : (box22007_6_gram30_run0.bind (run row22007Orientation.signs 20 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a064)) = box22007_6_gram30_run32 := by decide +kernel

private theorem box22007_6_gram30_run : box22007_6_gram29_left.bind (run row22007Orientation.signs 52 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a06484328671827140515421432180214276a68490438532843281328032867182719460746042606520904361728132827140515421532143215021712061203210) = box22007_6_gram30_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a06484328671827140515421432180214276a68490438532843281328032867182719460746042606520904361728132827140515421532143215021712061203210 box22007_6_gram30_run0_eq (box22007_6_gram30_run32_eq)

def box22007_6_gram30 : Tree 12 := .close 52 0x40a9a096a9b5a64095baa5b9a586a086a9b5a065a940a640a586a08695609460a640a086a684a06484328671827140515421432180214276a68490438532843281328032867182719460746042606520904361728132827140515421532143215021712061203210
private theorem box22007_6_gram30_checked : box22007_6_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram30_run (by decide +kernel)

private def box22007_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram29_right.bind (run row22007Orientation.signs 32 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a064849390436372617265328432813298718671827140515421732153214321802150219460746042602130712061203210a684914390436372617284328132867182714051542173214321502194602130712061203210))).map Grid.toRows)
private def box22007_6_gram31_run0 : Option (Grid 12) := box22007_6_gram31_run0Rows.map Grid.ofRows
private theorem box22007_6_gram31_run0_eq : (box22007_6_gram29_right.bind (run row22007Orientation.signs 32 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a064849390436372617265328432813298718671827140515421732153214321802150219460746042602130712061203210a684914390436372617284328132867182714051542173214321502194602130712061203210)) = box22007_6_gram31_run0 := by decide +kernel

private def box22007_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram31_run0.bind (run row22007Orientation.signs 32 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a06484939043637261726532843281329871867182714051))).map Grid.toRows)
private def box22007_6_gram31_run32 : Option (Grid 12) := box22007_6_gram31_run32Rows.map Grid.ofRows
private theorem box22007_6_gram31_run32_eq : (box22007_6_gram31_run0.bind (run row22007Orientation.signs 32 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a06484939043637261726532843281329871867182714051)) = box22007_6_gram31_run32 := by decide +kernel

private def box22007_6_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram31_run32.bind (run row22007Orientation.signs 16 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a0659043853265328671))).map Grid.toRows)
private def box22007_6_gram31_run64 : Option (Grid 12) := box22007_6_gram31_run64Rows.map Grid.ofRows
private theorem box22007_6_gram31_run64_eq : (box22007_6_gram31_run32.bind (run row22007Orientation.signs 16 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a0659043853265328671)) = box22007_6_gram31_run64 := by decide +kernel

private theorem box22007_6_gram31_run : box22007_6_gram29_right.bind (run row22007Orientation.signs 80 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a064849390436372617265328432813298718671827140515421732153214321802150219460746042602130712061203210a684914390436372617284328132867182714051542173214321502194602130712061203210) = box22007_6_gram31_run64 :=
  run_from_eq row22007Orientation.signs 32 48 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a064849390436372617265328432813298718671827140515421732153214321802150219460746042602130712061203210a684914390436372617284328132867182714051542173214321502194602130712061203210 box22007_6_gram31_run0_eq (run_from_eq row22007Orientation.signs 32 16 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a06484939043637261726532843281329871867182714051 box22007_6_gram31_run32_eq (box22007_6_gram31_run64_eq))

def box22007_6_gram31 : Tree 12 := .close 80 0xa9b5a5609560a940a640652095baa5b9a586a086a9b5a06590438532653286718271405154215321432180215021a56095609460a940a64095402130652071203210a0864276a684a064849390436372617265328432813298718671827140515421732153214321802150219460746042602130712061203210a684914390436372617284328132867182714051542173214321502194602130712061203210
private theorem box22007_6_gram31_checked : box22007_6_gram31.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box22007_6_gram31_run (by decide +kernel)

def box22007_6_gram29 : Tree 12 := .split 21 0x427690439460746090434051542143214276946074609043405154214321427694607460405160727320 1 2 (91402475629949) box22007_6_gram30 box22007_6_gram31
private theorem box22007_6_gram29_checked : box22007_6_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box22007_6_gram29_run box22007_6_gram29_left_eq box22007_6_gram29_right_eq box22007_6_gram30_checked box22007_6_gram31_checked

private def box22007_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram28_right.bind (run row22007Orientation.signs 6 0x427674604051637260727320))).map Grid.toRows)
private def box22007_6_gram32_run0 : Option (Grid 12) := box22007_6_gram32_run0Rows.map Grid.ofRows
private theorem box22007_6_gram32_run0_eq : (box22007_6_gram28_right.bind (run row22007Orientation.signs 6 0x427674604051637260727320)) = box22007_6_gram32_run0 := by decide +kernel

private theorem box22007_6_gram32_run : box22007_6_gram28_right.bind (run row22007Orientation.signs 6 0x427674604051637260727320) = box22007_6_gram32_run0 :=
  box22007_6_gram32_run0_eq

private def box22007_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram32_run0 0 0 1 2 (91402475629949) false).map Grid.toRows)
private def box22007_6_gram32_left : Option (Grid 12) := box22007_6_gram32_leftRows.map Grid.ofRows
private theorem box22007_6_gram32_left_eq : splitChild? row22007Orientation.signs box22007_6_gram32_run0 0 0 1 2 (91402475629949) false = box22007_6_gram32_left := by decide +kernel

private def box22007_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram32_run0 0 0 1 2 (91402475629949) true).map Grid.toRows)
private def box22007_6_gram32_right : Option (Grid 12) := box22007_6_gram32_rightRows.map Grid.ofRows
private theorem box22007_6_gram32_right_eq : splitChild? row22007Orientation.signs box22007_6_gram32_run0 0 0 1 2 (91402475629949) true = box22007_6_gram32_right := by decide +kernel

private def box22007_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram32_left.bind (run row22007Orientation.signs 32 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021946074604276a6849043813286718271405143219460746065205476427690436172753265328432813282717451405154215321432150219460632071203210))).map Grid.toRows)
private def box22007_6_gram33_run0 : Option (Grid 12) := box22007_6_gram33_run0Rows.map Grid.ofRows
private theorem box22007_6_gram33_run0_eq : (box22007_6_gram32_left.bind (run row22007Orientation.signs 32 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021946074604276a6849043813286718271405143219460746065205476427690436172753265328432813282717451405154215321432150219460632071203210)) = box22007_6_gram33_run0 := by decide +kernel

private def box22007_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram33_run0.bind (run row22007Orientation.signs 32 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021))).map Grid.toRows)
private def box22007_6_gram33_run32 : Option (Grid 12) := box22007_6_gram33_run32Rows.map Grid.ofRows
private theorem box22007_6_gram33_run32_eq : (box22007_6_gram33_run0.bind (run row22007Orientation.signs 32 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021)) = box22007_6_gram33_run32 := by decide +kernel

private def box22007_6_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram33_run32.bind (run row22007Orientation.signs 30 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940))).map Grid.toRows)
private def box22007_6_gram33_run64 : Option (Grid 12) := box22007_6_gram33_run64Rows.map Grid.ofRows
private theorem box22007_6_gram33_run64_eq : (box22007_6_gram33_run32.bind (run row22007Orientation.signs 30 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940)) = box22007_6_gram33_run64 := by decide +kernel

private theorem box22007_6_gram33_run : box22007_6_gram32_left.bind (run row22007Orientation.signs 94 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021946074604276a6849043813286718271405143219460746065205476427690436172753265328432813282717451405154215321432150219460632071203210) = box22007_6_gram33_run64 :=
  run_from_eq row22007Orientation.signs 32 62 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021946074604276a6849043813286718271405143219460746065205476427690436172753265328432813282717451405154215321432150219460632071203210 box22007_6_gram33_run0_eq (run_from_eq row22007Orientation.signs 32 30 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021 box22007_6_gram33_run32_eq (box22007_6_gram33_run64_eq))

def box22007_6_gram33 : Tree 12 := .close 94 0xa382a352a251a5b9a586a286a186a9b59560a940a64095ba85a6a586a086a9b5a065a15490438532813280328671827140515421432195609460a940a640a586a0864276a264904385328132803286718271405154214321802194607460a640a0864276a684a0649043843281328032867182714051542143218021946074604276a6849043813286718271405143219460746065205476427690436172753265328432813282717451405154215321432150219460632071203210
private theorem box22007_6_gram33_checked : box22007_6_gram33.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram33_run (by decide +kernel)

private def box22007_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram32_right.bind (run row22007Orientation.signs 32 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b0526532843280328671827140515421532143218021502194602130712032104276b265a68490436372617265328432813286718571827174517521542173215321432121306320712061203210))).map Grid.toRows)
private def box22007_6_gram34_run0 : Option (Grid 12) := box22007_6_gram34_run0Rows.map Grid.ofRows
private theorem box22007_6_gram34_run0_eq : (box22007_6_gram32_right.bind (run row22007Orientation.signs 32 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b0526532843280328671827140515421532143218021502194602130712032104276b265a68490436372617265328432813286718571827174517521542173215321432121306320712061203210)) = box22007_6_gram34_run0 := by decide +kernel

private def box22007_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram34_run0.bind (run row22007Orientation.signs 29 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b052653284328032867182714051))).map Grid.toRows)
private def box22007_6_gram34_run32 : Option (Grid 12) := box22007_6_gram34_run32Rows.map Grid.ofRows
private theorem box22007_6_gram34_run32_eq : (box22007_6_gram34_run0.bind (run row22007Orientation.signs 29 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b052653284328032867182714051)) = box22007_6_gram34_run32 := by decide +kernel

private theorem box22007_6_gram34_run : box22007_6_gram32_right.bind (run row22007Orientation.signs 61 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b0526532843280328671827140515421532143218021502194602130712032104276b265a68490436372617265328432813286718571827174517521542173215321432121306320712061203210) = box22007_6_gram34_run32 :=
  run_from_eq row22007Orientation.signs 32 29 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b0526532843280328671827140515421532143218021502194602130712032104276b265a68490436372617265328432813286718571827174517521542173215321432121306320712061203210 box22007_6_gram34_run0_eq (box22007_6_gram34_run32_eq)

def box22007_6_gram34 : Tree 12 := .close 61 0xa0b9a086b0659043b6909460a940a640a086b065a065b6939043b3529460a640a586a086b265a684a0649043b0526532843280328671827140515421532143218021502194602130712032104276b265a68490436372617265328432813286718571827174517521542173215321432121306320712061203210
private theorem box22007_6_gram34_checked : box22007_6_gram34.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box22007_6_gram34_run (by decide +kernel)

def box22007_6_gram32 : Tree 12 := .split 6 0x427674604051637260727320 1 2 (91402475629949) box22007_6_gram33 box22007_6_gram34
private theorem box22007_6_gram32_checked : box22007_6_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram32_run box22007_6_gram32_left_eq box22007_6_gram32_right_eq box22007_6_gram33_checked box22007_6_gram34_checked

def box22007_6_gram28 : Tree 12 := .split 3 0x863282717120 0 7 (192226007382863) box22007_6_gram29 box22007_6_gram32
private theorem box22007_6_gram28_checked : box22007_6_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram28_run box22007_6_gram28_left_eq box22007_6_gram28_right_eq box22007_6_gram29_checked box22007_6_gram32_checked

def box22007_6_gram22 : Tree 12 := .split 13 0x5021213074203210542121306320321065425432432121303210 0 7 (178078080278683) box22007_6_gram23 box22007_6_gram28
theorem box22007_6_gram22_checked : box22007_6_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram22_run box22007_6_gram22_left_eq box22007_6_gram22_right_eq box22007_6_gram23_checked box22007_6_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
