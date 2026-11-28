module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram17_right.bind (run row36647Orientation.signs 5 0x615242a621a6a2656152))).map Grid.toRows)
private def box36647_9_gram43_run0 : Option (Grid 11) := box36647_9_gram43_run0Rows.map Grid.ofRows
private theorem box36647_9_gram43_run0_eq : (box36647_9_gram17_right.bind (run row36647Orientation.signs 5 0x615242a621a6a2656152)) = box36647_9_gram43_run0 := by decide +kernel

private theorem box36647_9_gram43_run : box36647_9_gram17_right.bind (run row36647Orientation.signs 5 0x615242a621a6a2656152) = box36647_9_gram43_run0 :=
  box36647_9_gram43_run0_eq

private def box36647_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram43_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram43_left : Option (Grid 11) := box36647_9_gram43_leftRows.map Grid.ofRows
private theorem box36647_9_gram43_left_eq : splitChild? row36647Orientation.signs box36647_9_gram43_run0 0 0 4 5 (22478031068008) false = box36647_9_gram43_left := by decide +kernel

private def box36647_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram43_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram43_right : Option (Grid 11) := box36647_9_gram43_rightRows.map Grid.ofRows
private theorem box36647_9_gram43_right_eq : splitChild? row36647Orientation.signs box36647_9_gram43_run0 0 0 4 5 (22478031068008) true = box36647_9_gram43_right := by decide +kernel

private def box36647_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram43_left.bind (run row36647Orientation.signs 5 0x43a8a4659154a4524265))).map Grid.toRows)
private def box36647_9_gram44_run0 : Option (Grid 11) := box36647_9_gram44_run0Rows.map Grid.ofRows
private theorem box36647_9_gram44_run0_eq : (box36647_9_gram43_left.bind (run row36647Orientation.signs 5 0x43a8a4659154a4524265)) = box36647_9_gram44_run0 := by decide +kernel

private theorem box36647_9_gram44_run : box36647_9_gram43_left.bind (run row36647Orientation.signs 5 0x43a8a4659154a4524265) = box36647_9_gram44_run0 :=
  box36647_9_gram44_run0_eq

private def box36647_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram44_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram44_left : Option (Grid 11) := box36647_9_gram44_leftRows.map Grid.ofRows
private theorem box36647_9_gram44_left_eq : splitChild? row36647Orientation.signs box36647_9_gram44_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram44_left := by decide +kernel

private def box36647_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram44_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram44_right : Option (Grid 11) := box36647_9_gram44_rightRows.map Grid.ofRows
private theorem box36647_9_gram44_right_eq : splitChild? row36647Orientation.signs box36647_9_gram44_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram44_right := by decide +kernel

private def box36647_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram44_left.bind (run row36647Orientation.signs 6 0x85a6865485a686a486946194))).map Grid.toRows)
private def box36647_9_gram45_run0 : Option (Grid 11) := box36647_9_gram45_run0Rows.map Grid.ofRows
private theorem box36647_9_gram45_run0_eq : (box36647_9_gram44_left.bind (run row36647Orientation.signs 6 0x85a6865485a686a486946194)) = box36647_9_gram45_run0 := by decide +kernel

private theorem box36647_9_gram45_run : box36647_9_gram44_left.bind (run row36647Orientation.signs 6 0x85a6865485a686a486946194) = box36647_9_gram45_run0 :=
  box36647_9_gram45_run0_eq

private def box36647_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram45_run0 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram45_left : Option (Grid 11) := box36647_9_gram45_leftRows.map Grid.ofRows
private theorem box36647_9_gram45_left_eq : splitChild? row36647Orientation.signs box36647_9_gram45_run0 0 0 5 6 (85348871611685) false = box36647_9_gram45_left := by decide +kernel

private def box36647_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram45_run0 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram45_right : Option (Grid 11) := box36647_9_gram45_rightRows.map Grid.ofRows
private theorem box36647_9_gram45_right_eq : splitChild? row36647Orientation.signs box36647_9_gram45_run0 0 0 5 6 (85348871611685) true = box36647_9_gram45_right := by decide +kernel

private def box36647_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram45_left.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021312085a6a465a2654265216595648654))).map Grid.toRows)
private def box36647_9_gram46_run0 : Option (Grid 11) := box36647_9_gram46_run0Rows.map Grid.ofRows
private theorem box36647_9_gram46_run0_eq : (box36647_9_gram45_left.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021312085a6a465a2654265216595648654)) = box36647_9_gram46_run0 := by decide +kernel

private def box36647_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram46_run0.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021))).map Grid.toRows)
private def box36647_9_gram46_run8 : Option (Grid 11) := box36647_9_gram46_run8Rows.map Grid.ofRows
private theorem box36647_9_gram46_run8_eq : (box36647_9_gram46_run0.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021)) = box36647_9_gram46_run8 := by decide +kernel

private def box36647_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram46_run8.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297725474928092938290413120321092a6))).map Grid.toRows)
private def box36647_9_gram46_run16 : Option (Grid 11) := box36647_9_gram46_run16Rows.map Grid.ofRows
private theorem box36647_9_gram46_run16_eq : (box36647_9_gram46_run8.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297725474928092938290413120321092a6)) = box36647_9_gram46_run16 := by decide +kernel

private def box36647_9_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram46_run16.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297))).map Grid.toRows)
private def box36647_9_gram46_run24 : Option (Grid 11) := box36647_9_gram46_run24Rows.map Grid.ofRows
private theorem box36647_9_gram46_run24_eq : (box36647_9_gram46_run16.bind (run row36647Orientation.signs 8 0x9143938243829372437298428230312032103297)) = box36647_9_gram46_run24 := by decide +kernel

private def box36647_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram46_run24.bind (run row36647Orientation.signs 2 0x91439382))).map Grid.toRows)
private def box36647_9_gram46_run32 : Option (Grid 11) := box36647_9_gram46_run32Rows.map Grid.ofRows
private theorem box36647_9_gram46_run32_eq : (box36647_9_gram46_run24.bind (run row36647Orientation.signs 2 0x91439382)) = box36647_9_gram46_run32 := by decide +kernel

private theorem box36647_9_gram46_run : box36647_9_gram45_left.bind (run row36647Orientation.signs 34 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021312085a6a465a2654265216595648654) = box36647_9_gram46_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021312085a6a465a2654265216595648654 box36647_9_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021 box36647_9_gram46_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x9143938243829372437298428230312032103297725474928092938290413120321092a6 box36647_9_gram46_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x9143938243829372437298428230312032103297 box36647_9_gram46_run24_eq (box36647_9_gram46_run32_eq))))

def box36647_9_gram46 : Tree 11 := .close 34 0x9143938243829372437298428230312032103297725474928092938290413120321092a682a6a984a96498648654915440515021312085a6a465a2654265216595648654
private theorem box36647_9_gram46_checked : box36647_9_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram46_run (by decide +kernel)

private def box36647_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram45_right.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a9849864865460525021312085a642a6a465a2654265216586546152))).map Grid.toRows)
private def box36647_9_gram47_run0 : Option (Grid 11) := box36647_9_gram47_run0Rows.map Grid.ofRows
private theorem box36647_9_gram47_run0_eq : (box36647_9_gram45_right.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a9849864865460525021312085a642a6a465a2654265216586546152)) = box36647_9_gram47_run0 := by decide +kernel

private def box36647_9_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram47_run0.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a98498648654605250213120))).map Grid.toRows)
private def box36647_9_gram47_run8 : Option (Grid 11) := box36647_9_gram47_run8Rows.map Grid.ofRows
private theorem box36647_9_gram47_run8_eq : (box36647_9_gram47_run0.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a98498648654605250213120)) = box36647_9_gram47_run8 := by decide +kernel

private def box36647_9_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram47_run8.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a6))).map Grid.toRows)
private def box36647_9_gram47_run16 : Option (Grid 11) := box36647_9_gram47_run16Rows.map Grid.ofRows
private theorem box36647_9_gram47_run16_eq : (box36647_9_gram47_run8.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a6)) = box36647_9_gram47_run16 := by decide +kernel

private def box36647_9_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram47_run16.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864))).map Grid.toRows)
private def box36647_9_gram47_run24 : Option (Grid 11) := box36647_9_gram47_run24Rows.map Grid.ofRows
private theorem box36647_9_gram47_run24_eq : (box36647_9_gram47_run16.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864)) = box36647_9_gram47_run24 := by decide +kernel

private def box36647_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram47_run24.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254))).map Grid.toRows)
private def box36647_9_gram47_run32 : Option (Grid 11) := box36647_9_gram47_run32Rows.map Grid.ofRows
private theorem box36647_9_gram47_run32_eq : (box36647_9_gram47_run24.bind (run row36647Orientation.signs 8 0x827387538743749243728742534274328230321082a6438586547254)) = box36647_9_gram47_run32 := by decide +kernel

private def box36647_9_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram47_run32.bind (run row36647Orientation.signs 6 0x827387538743749243728742))).map Grid.toRows)
private def box36647_9_gram47_run40 : Option (Grid 11) := box36647_9_gram47_run40Rows.map Grid.ofRows
private theorem box36647_9_gram47_run40_eq : (box36647_9_gram47_run32.bind (run row36647Orientation.signs 6 0x827387538743749243728742)) = box36647_9_gram47_run40 := by decide +kernel

private theorem box36647_9_gram47_run : box36647_9_gram45_right.bind (run row36647Orientation.signs 46 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a9849864865460525021312085a642a6a465a2654265216586546152) = box36647_9_gram47_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a9849864865460525021312085a642a6a465a2654265216586546152 box36647_9_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a98498648654605250213120 box36647_9_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a6 box36647_9_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864 box36647_9_gram47_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x827387538743749243728742534274328230321082a6438586547254 box36647_9_gram47_run32_eq (box36647_9_gram47_run40_eq)))))

def box36647_9_gram47 : Tree 11 := .close 46 0x827387538743749243728742534274328230321082a6438586547254325474923120539785a6958680659864865472547492938260525061321085a692a682a6a9849864865460525021312085a642a6a465a2654265216586546152
private theorem box36647_9_gram47_checked : box36647_9_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram47_run (by decide +kernel)

def box36647_9_gram45 : Tree 11 := .split 6 0x85a6865485a686a486946194 5 6 (85348871611685) box36647_9_gram46 box36647_9_gram47
private theorem box36647_9_gram45_checked : box36647_9_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram45_run box36647_9_gram45_left_eq box36647_9_gram45_right_eq box36647_9_gram46_checked box36647_9_gram47_checked

private theorem box36647_9_gram48_run : box36647_9_gram44_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram44_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram44_right

private def box36647_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram44_right 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram48_left : Option (Grid 11) := box36647_9_gram48_leftRows.map Grid.ofRows
private theorem box36647_9_gram48_left_eq : splitChild? row36647Orientation.signs box36647_9_gram44_right 0 0 4 6 (-160793880264100) false = box36647_9_gram48_left := by decide +kernel

private def box36647_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram44_right 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram48_right : Option (Grid 11) := box36647_9_gram48_rightRows.map Grid.ofRows
private theorem box36647_9_gram48_right_eq : splitChild? row36647Orientation.signs box36647_9_gram44_right 0 0 4 6 (-160793880264100) true = box36647_9_gram48_right := by decide +kernel

private def box36647_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram48_left.bind (run row36647Orientation.signs 8 0x85a686a4a984a96440515021a46521658694619485649164))).map Grid.toRows)
private def box36647_9_gram49_run0 : Option (Grid 11) := box36647_9_gram49_run0Rows.map Grid.ofRows
private theorem box36647_9_gram49_run0_eq : (box36647_9_gram48_left.bind (run row36647Orientation.signs 8 0x85a686a4a984a96440515021a46521658694619485649164)) = box36647_9_gram49_run0 := by decide +kernel

private def box36647_9_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram49_run0.bind (run row36647Orientation.signs 4 0x85a686a4a984a964))).map Grid.toRows)
private def box36647_9_gram49_run8 : Option (Grid 11) := box36647_9_gram49_run8Rows.map Grid.ofRows
private theorem box36647_9_gram49_run8_eq : (box36647_9_gram49_run0.bind (run row36647Orientation.signs 4 0x85a686a4a984a964)) = box36647_9_gram49_run8 := by decide +kernel

private theorem box36647_9_gram49_run : box36647_9_gram48_left.bind (run row36647Orientation.signs 12 0x85a686a4a984a96440515021a46521658694619485649164) = box36647_9_gram49_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a686a4a984a96440515021a46521658694619485649164 box36647_9_gram49_run0_eq (box36647_9_gram49_run8_eq)

private def box36647_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram49_run8 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram49_left : Option (Grid 11) := box36647_9_gram49_leftRows.map Grid.ofRows
private theorem box36647_9_gram49_left_eq : splitChild? row36647Orientation.signs box36647_9_gram49_run8 0 0 5 6 (85348871611685) false = box36647_9_gram49_left := by decide +kernel

private def box36647_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram49_run8 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram49_right : Option (Grid 11) := box36647_9_gram49_rightRows.map Grid.ofRows
private theorem box36647_9_gram49_right_eq : splitChild? row36647Orientation.signs box36647_9_gram49_run8 0 0 5 6 (85348871611685) true = box36647_9_gram49_right := by decide +kernel

private def box36647_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram49_left.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a26542652165986495648564916486546152))).map Grid.toRows)
private def box36647_9_gram50_run0 : Option (Grid 11) := box36647_9_gram50_run0Rows.map Grid.ofRows
private theorem box36647_9_gram50_run0_eq : (box36647_9_gram49_left.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a26542652165986495648564916486546152)) = box36647_9_gram50_run0 := by decide +kernel

private def box36647_9_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram50_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a265))).map Grid.toRows)
private def box36647_9_gram50_run8 : Option (Grid 11) := box36647_9_gram50_run8Rows.map Grid.ofRows
private theorem box36647_9_gram50_run8_eq : (box36647_9_gram50_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a265)) = box36647_9_gram50_run8 := by decide +kernel

private def box36647_9_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram50_run8.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041))).map Grid.toRows)
private def box36647_9_gram50_run16 : Option (Grid 11) := box36647_9_gram50_run16Rows.map Grid.ofRows
private theorem box36647_9_gram50_run16_eq : (box36647_9_gram50_run8.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041)) = box36647_9_gram50_run16 := by decide +kernel

private def box36647_9_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram50_run16.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194))).map Grid.toRows)
private def box36647_9_gram50_run24 : Option (Grid 11) := box36647_9_gram50_run24Rows.map Grid.ofRows
private theorem box36647_9_gram50_run24_eq : (box36647_9_gram50_run16.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092984290418290821082a992a681658194)) = box36647_9_gram50_run24 := by decide +kernel

private def box36647_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram50_run24.bind (run row36647Orientation.signs 7 0x9075507470838073879274928092))).map Grid.toRows)
private def box36647_9_gram50_run32 : Option (Grid 11) := box36647_9_gram50_run32Rows.map Grid.ofRows
private theorem box36647_9_gram50_run32_eq : (box36647_9_gram50_run24.bind (run row36647Orientation.signs 7 0x9075507470838073879274928092)) = box36647_9_gram50_run32 := by decide +kernel

private theorem box36647_9_gram50_run : box36647_9_gram49_left.bind (run row36647Orientation.signs 39 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a26542652165986495648564916486546152) = box36647_9_gram50_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a26542652165986495648564916486546152 box36647_9_gram50_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a265 box36647_9_gram50_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041 box36647_9_gram50_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x9075507470838073879274928092984290418290821082a992a681658194 box36647_9_gram50_run24_eq (box36647_9_gram50_run32_eq))))

def box36647_9_gram50 : Tree 11 := .close 39 0x9075507470838073879274928092984290418290821082a992a681658194a9849864865472547492809240519041502185a692a642a686a582a5a465a26542652165986495648564916486546152
private theorem box36647_9_gram50_checked : box36647_9_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram50_run (by decide +kernel)

private def box36647_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram49_right.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265a1652165956491646152a05260525061))).map Grid.toRows)
private def box36647_9_gram51_run0 : Option (Grid 11) := box36647_9_gram51_run0Rows.map Grid.ofRows
private theorem box36647_9_gram51_run0_eq : (box36647_9_gram49_right.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265a1652165956491646152a05260525061)) = box36647_9_gram51_run0 := by decide +kernel

private def box36647_9_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram51_run0.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265))).map Grid.toRows)
private def box36647_9_gram51_run8 : Option (Grid 11) := box36647_9_gram51_run8Rows.map Grid.ofRows
private theorem box36647_9_gram51_run8_eq : (box36647_9_gram51_run0.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265)) = box36647_9_gram51_run8 := by decide +kernel

private def box36647_9_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram51_run8.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1))).map Grid.toRows)
private def box36647_9_gram51_run16 : Option (Grid 11) := box36647_9_gram51_run16Rows.map Grid.ofRows
private theorem box36647_9_gram51_run16_eq : (box36647_9_gram51_run8.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1)) = box36647_9_gram51_run16 := by decide +kernel

private def box36647_9_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram51_run16.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a6))).map Grid.toRows)
private def box36647_9_gram51_run24 : Option (Grid 11) := box36647_9_gram51_run24Rows.map Grid.ofRows
private theorem box36647_9_gram51_run24_eq : (box36647_9_gram51_run16.bind (run row36647Orientation.signs 8 0x52105097708380738792809290418290821092a682a6)) = box36647_9_gram51_run24 := by decide +kernel

private def box36647_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram51_run24.bind (run row36647Orientation.signs 3 0x521050977083))).map Grid.toRows)
private def box36647_9_gram51_run32 : Option (Grid 11) := box36647_9_gram51_run32Rows.map Grid.ofRows
private theorem box36647_9_gram51_run32_eq : (box36647_9_gram51_run24.bind (run row36647Orientation.signs 3 0x521050977083)) = box36647_9_gram51_run32 := by decide +kernel

private theorem box36647_9_gram51_run : box36647_9_gram49_right.bind (run row36647Orientation.signs 35 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265a1652165956491646152a05260525061) = box36647_9_gram51_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265a1652165956491646152a05260525061 box36647_9_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265 box36647_9_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1 box36647_9_gram51_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x52105097708380738792809290418290821092a682a6 box36647_9_gram51_run24_eq (box36647_9_gram51_run32_eq))))

def box36647_9_gram51 : Tree 11 := .close 35 0x52105097708380738792809290418290821092a682a681a680658194a98498648654605290a1506140519041a021502185a6a465a265a1652165956491646152a05260525061
private theorem box36647_9_gram51_checked : box36647_9_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram51_run (by decide +kernel)

def box36647_9_gram49 : Tree 11 := .split 12 0x85a686a4a984a96440515021a46521658694619485649164 5 6 (85348871611685) box36647_9_gram50 box36647_9_gram51
private theorem box36647_9_gram49_checked : box36647_9_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram49_run box36647_9_gram49_left_eq box36647_9_gram49_right_eq box36647_9_gram50_checked box36647_9_gram51_checked

private def box36647_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram48_right.bind (run row36647Orientation.signs 8 0x86a185a68194986486a18194a9649864605240515021a465216586a4619485649164))).map Grid.toRows)
private def box36647_9_gram52_run0 : Option (Grid 11) := box36647_9_gram52_run0Rows.map Grid.ofRows
private theorem box36647_9_gram52_run0_eq : (box36647_9_gram48_right.bind (run row36647Orientation.signs 8 0x86a185a68194986486a18194a9649864605240515021a465216586a4619485649164)) = box36647_9_gram52_run0 := by decide +kernel

private def box36647_9_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram52_run0.bind (run row36647Orientation.signs 8 0x86a185a68194986486a18194a96498646052))).map Grid.toRows)
private def box36647_9_gram52_run8 : Option (Grid 11) := box36647_9_gram52_run8Rows.map Grid.ofRows
private theorem box36647_9_gram52_run8_eq : (box36647_9_gram52_run0.bind (run row36647Orientation.signs 8 0x86a185a68194986486a18194a96498646052)) = box36647_9_gram52_run8 := by decide +kernel

private def box36647_9_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram52_run8.bind (run row36647Orientation.signs 1 0x86a1))).map Grid.toRows)
private def box36647_9_gram52_run16 : Option (Grid 11) := box36647_9_gram52_run16Rows.map Grid.ofRows
private theorem box36647_9_gram52_run16_eq : (box36647_9_gram52_run8.bind (run row36647Orientation.signs 1 0x86a1)) = box36647_9_gram52_run16 := by decide +kernel

private theorem box36647_9_gram52_run : box36647_9_gram48_right.bind (run row36647Orientation.signs 17 0x86a185a68194986486a18194a9649864605240515021a465216586a4619485649164) = box36647_9_gram52_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x86a185a68194986486a18194a9649864605240515021a465216586a4619485649164 box36647_9_gram52_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x86a185a68194986486a18194a96498646052 box36647_9_gram52_run8_eq (box36647_9_gram52_run16_eq))

private def box36647_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram52_run16 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram52_left : Option (Grid 11) := box36647_9_gram52_leftRows.map Grid.ofRows
private theorem box36647_9_gram52_left_eq : splitChild? row36647Orientation.signs box36647_9_gram52_run16 0 0 5 6 (85348871611685) false = box36647_9_gram52_left := by decide +kernel

private def box36647_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram52_run16 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram52_right : Option (Grid 11) := box36647_9_gram52_rightRows.map Grid.ofRows
private theorem box36647_9_gram52_right_eq : splitChild? row36647Orientation.signs box36647_9_gram52_run16 0 0 5 6 (85348871611685) true = box36647_9_gram52_right := by decide +kernel

private def box36647_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram52_left.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a992a682a57495a26542659564856491646152))).map Grid.toRows)
private def box36647_9_gram53_run0 : Option (Grid 11) := box36647_9_gram53_run0Rows.map Grid.ofRows
private theorem box36647_9_gram53_run0_eq : (box36647_9_gram52_left.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a992a682a57495a26542659564856491646152)) = box36647_9_gram53_run0 := by decide +kernel

private def box36647_9_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram53_run0.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a992a6))).map Grid.toRows)
private def box36647_9_gram53_run8 : Option (Grid 11) := box36647_9_gram53_run8Rows.map Grid.ofRows
private theorem box36647_9_gram53_run8_eq : (box36647_9_gram53_run0.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a992a6)) = box36647_9_gram53_run8 := by decide +kernel

private def box36647_9_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram53_run8.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_9_gram53_run16 : Option (Grid 11) := box36647_9_gram53_run16Rows.map Grid.ofRows
private theorem box36647_9_gram53_run16_eq : (box36647_9_gram53_run8.bind (run row36647Orientation.signs 1 0x6052)) = box36647_9_gram53_run16 := by decide +kernel

private theorem box36647_9_gram53_run : box36647_9_gram52_left.bind (run row36647Orientation.signs 17 0x605260515097708380928742904182a992a682a57495a26542659564856491646152) = box36647_9_gram53_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x605260515097708380928742904182a992a682a57495a26542659564856491646152 box36647_9_gram53_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x605260515097708380928742904182a992a6 box36647_9_gram53_run8_eq (box36647_9_gram53_run16_eq))

def box36647_9_gram53 : Tree 11 := .close 17 0x605260515097708380928742904182a992a682a57495a26542659564856491646152
private theorem box36647_9_gram53_checked : box36647_9_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram53_run (by decide +kernel)

private def box36647_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram52_right.bind (run row36647Orientation.signs 8 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a165216580658194956491646152a05260525061))).map Grid.toRows)
private def box36647_9_gram54_run0 : Option (Grid 11) := box36647_9_gram54_run0Rows.map Grid.ofRows
private theorem box36647_9_gram54_run0_eq : (box36647_9_gram52_right.bind (run row36647Orientation.signs 8 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a165216580658194956491646152a05260525061)) = box36647_9_gram54_run0 := by decide +kernel

private def box36647_9_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram54_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a1652165))).map Grid.toRows)
private def box36647_9_gram54_run8 : Option (Grid 11) := box36647_9_gram54_run8Rows.map Grid.ofRows
private theorem box36647_9_gram54_run8_eq : (box36647_9_gram54_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a1652165)) = box36647_9_gram54_run8 := by decide +kernel

private def box36647_9_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram54_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928290821080a992a6a9649864816486a1a061))).map Grid.toRows)
private def box36647_9_gram54_run16 : Option (Grid 11) := box36647_9_gram54_run16Rows.map Grid.ofRows
private theorem box36647_9_gram54_run16_eq : (box36647_9_gram54_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928290821080a992a6a9649864816486a1a061)) = box36647_9_gram54_run16 := by decide +kernel

private def box36647_9_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram54_run16.bind (run row36647Orientation.signs 6 0x521050977083807387928290))).map Grid.toRows)
private def box36647_9_gram54_run24 : Option (Grid 11) := box36647_9_gram54_run24Rows.map Grid.ofRows
private theorem box36647_9_gram54_run24_eq : (box36647_9_gram54_run16.bind (run row36647Orientation.signs 6 0x521050977083807387928290)) = box36647_9_gram54_run24 := by decide +kernel

private theorem box36647_9_gram54_run : box36647_9_gram52_right.bind (run row36647Orientation.signs 30 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a165216580658194956491646152a05260525061) = box36647_9_gram54_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a165216580658194956491646152a05260525061 box36647_9_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a1652165 box36647_9_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x521050977083807387928290821080a992a6a9649864816486a1a061 box36647_9_gram54_run16_eq (box36647_9_gram54_run24_eq)))

def box36647_9_gram54 : Tree 11 := .close 30 0x521050977083807387928290821080a992a6a9649864816486a1a06180619041a02182a5a465a265a165216580658194956491646152a05260525061
private theorem box36647_9_gram54_checked : box36647_9_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram54_run (by decide +kernel)

def box36647_9_gram52 : Tree 11 := .split 17 0x86a185a68194986486a18194a9649864605240515021a465216586a4619485649164 5 6 (85348871611685) box36647_9_gram53 box36647_9_gram54
private theorem box36647_9_gram52_checked : box36647_9_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram52_run box36647_9_gram52_left_eq box36647_9_gram52_right_eq box36647_9_gram53_checked box36647_9_gram54_checked

def box36647_9_gram48 : Tree 11 := .split 0 0x0 4 6 (-160793880264100) box36647_9_gram49 box36647_9_gram52
private theorem box36647_9_gram48_checked : box36647_9_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram48_run box36647_9_gram48_left_eq box36647_9_gram48_right_eq box36647_9_gram49_checked box36647_9_gram52_checked

def box36647_9_gram44 : Tree 11 := .split 5 0x43a8a4659154a4524265 4 6 (-173368048372835) box36647_9_gram45 box36647_9_gram48
private theorem box36647_9_gram44_checked : box36647_9_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram44_run box36647_9_gram44_left_eq box36647_9_gram44_right_eq box36647_9_gram45_checked box36647_9_gram48_checked

private def box36647_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram43_right.bind (run row36647Orientation.signs 8 0xa452426542a6a452615242a6216561949154a4524251))).map Grid.toRows)
private def box36647_9_gram55_run0 : Option (Grid 11) := box36647_9_gram55_run0Rows.map Grid.ofRows
private theorem box36647_9_gram55_run0_eq : (box36647_9_gram43_right.bind (run row36647Orientation.signs 8 0xa452426542a6a452615242a6216561949154a4524251)) = box36647_9_gram55_run0 := by decide +kernel

private def box36647_9_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram55_run0.bind (run row36647Orientation.signs 3 0xa452426542a6))).map Grid.toRows)
private def box36647_9_gram55_run8 : Option (Grid 11) := box36647_9_gram55_run8Rows.map Grid.ofRows
private theorem box36647_9_gram55_run8_eq : (box36647_9_gram55_run0.bind (run row36647Orientation.signs 3 0xa452426542a6)) = box36647_9_gram55_run8 := by decide +kernel

private theorem box36647_9_gram55_run : box36647_9_gram43_right.bind (run row36647Orientation.signs 11 0xa452426542a6a452615242a6216561949154a4524251) = box36647_9_gram55_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa452426542a6a452615242a6216561949154a4524251 box36647_9_gram55_run0_eq (box36647_9_gram55_run8_eq)

private def box36647_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram55_run8 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram55_left : Option (Grid 11) := box36647_9_gram55_leftRows.map Grid.ofRows
private theorem box36647_9_gram55_left_eq : splitChild? row36647Orientation.signs box36647_9_gram55_run8 0 0 4 6 (-173368048372835) false = box36647_9_gram55_left := by decide +kernel

private def box36647_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram55_run8 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram55_right : Option (Grid 11) := box36647_9_gram55_rightRows.map Grid.ofRows
private theorem box36647_9_gram55_right_eq : splitChild? row36647Orientation.signs box36647_9_gram55_run8 0 0 4 6 (-173368048372835) true = box36647_9_gram55_right := by decide +kernel

private def box36647_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram55_left.bind (run row36647Orientation.signs 3 0x43a886946194))).map Grid.toRows)
private def box36647_9_gram56_run0 : Option (Grid 11) := box36647_9_gram56_run0Rows.map Grid.ofRows
private theorem box36647_9_gram56_run0_eq : (box36647_9_gram55_left.bind (run row36647Orientation.signs 3 0x43a886946194)) = box36647_9_gram56_run0 := by decide +kernel

private theorem box36647_9_gram56_run : box36647_9_gram55_left.bind (run row36647Orientation.signs 3 0x43a886946194) = box36647_9_gram56_run0 :=
  box36647_9_gram56_run0_eq

private def box36647_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram56_run0 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram56_left : Option (Grid 11) := box36647_9_gram56_leftRows.map Grid.ofRows
private theorem box36647_9_gram56_left_eq : splitChild? row36647Orientation.signs box36647_9_gram56_run0 0 0 4 5 (35052199176743) false = box36647_9_gram56_left := by decide +kernel

private def box36647_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram56_run0 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram56_right : Option (Grid 11) := box36647_9_gram56_rightRows.map Grid.ofRows
private theorem box36647_9_gram56_right_eq : splitChild? row36647Orientation.signs box36647_9_gram56_run0 0 0 4 5 (35052199176743) true = box36647_9_gram56_right := by decide +kernel

private def box36647_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram56_left.bind (run row36647Orientation.signs 8 0x321086a43120a4652165915461544251))).map Grid.toRows)
private def box36647_9_gram57_run0 : Option (Grid 11) := box36647_9_gram57_run0Rows.map Grid.ofRows
private theorem box36647_9_gram57_run0_eq : (box36647_9_gram56_left.bind (run row36647Orientation.signs 8 0x321086a43120a4652165915461544251)) = box36647_9_gram57_run0 := by decide +kernel

private theorem box36647_9_gram57_run : box36647_9_gram56_left.bind (run row36647Orientation.signs 8 0x321086a43120a4652165915461544251) = box36647_9_gram57_run0 :=
  box36647_9_gram57_run0_eq

private def box36647_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram57_run0 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram57_left : Option (Grid 11) := box36647_9_gram57_leftRows.map Grid.ofRows
private theorem box36647_9_gram57_left_eq : splitChild? row36647Orientation.signs box36647_9_gram57_run0 0 0 5 6 (85348871611685) false = box36647_9_gram57_left := by decide +kernel

private def box36647_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram57_run0 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram57_right : Option (Grid 11) := box36647_9_gram57_rightRows.map Grid.ofRows
private theorem box36647_9_gram57_right_eq : splitChild? row36647Orientation.signs box36647_9_gram57_run0 0 0 5 6 (85348871611685) true = box36647_9_gram57_right := by decide +kernel

private def box36647_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram57_left.bind (run row36647Orientation.signs 8 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a682a6a984a964865485a6a465a2654265))).map Grid.toRows)
private def box36647_9_gram58_run0 : Option (Grid 11) := box36647_9_gram58_run0Rows.map Grid.ofRows
private theorem box36647_9_gram58_run0_eq : (box36647_9_gram57_left.bind (run row36647Orientation.signs 8 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a682a6a984a964865485a6a465a2654265)) = box36647_9_gram58_run0 := by decide +kernel

private def box36647_9_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram58_run0.bind (run row36647Orientation.signs 8 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a6))).map Grid.toRows)
private def box36647_9_gram58_run8 : Option (Grid 11) := box36647_9_gram58_run8Rows.map Grid.ofRows
private theorem box36647_9_gram58_run8_eq : (box36647_9_gram58_run0.bind (run row36647Orientation.signs 8 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a6)) = box36647_9_gram58_run8 := by decide +kernel

private def box36647_9_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram58_run8.bind (run row36647Orientation.signs 8 0x321032a5a3843184537474924382437243a882a68165865472548273))).map Grid.toRows)
private def box36647_9_gram58_run16 : Option (Grid 11) := box36647_9_gram58_run16Rows.map Grid.ofRows
private theorem box36647_9_gram58_run16_eq : (box36647_9_gram58_run8.bind (run row36647Orientation.signs 8 0x321032a5a3843184537474924382437243a882a68165865472548273)) = box36647_9_gram58_run16 := by decide +kernel

private def box36647_9_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram58_run16.bind (run row36647Orientation.signs 6 0x321032a5a384318453747492))).map Grid.toRows)
private def box36647_9_gram58_run24 : Option (Grid 11) := box36647_9_gram58_run24Rows.map Grid.ofRows
private theorem box36647_9_gram58_run24_eq : (box36647_9_gram58_run16.bind (run row36647Orientation.signs 6 0x321032a5a384318453747492)) = box36647_9_gram58_run24 := by decide +kernel

private theorem box36647_9_gram58_run : box36647_9_gram57_left.bind (run row36647Orientation.signs 30 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a682a6a984a964865485a6a465a2654265) = box36647_9_gram58_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a682a6a984a964865485a6a465a2654265 box36647_9_gram58_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a6 box36647_9_gram58_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x321032a5a3843184537474924382437243a882a68165865472548273 box36647_9_gram58_run16_eq (box36647_9_gram58_run24_eq)))

def box36647_9_gram58 : Tree 11 := .close 30 0x321032a5a3843184537474924382437243a882a681658654725482737492874285a686547254749285a692a682a6a984a964865485a6a465a2654265
private theorem box36647_9_gram58_checked : box36647_9_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram58_run (by decide +kernel)

private def box36647_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram57_right.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052502185a6a265216561546152))).map Grid.toRows)
private def box36647_9_gram59_run0 : Option (Grid 11) := box36647_9_gram59_run0Rows.map Grid.ofRows
private theorem box36647_9_gram59_run0_eq : (box36647_9_gram57_right.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052502185a6a265216561546152)) = box36647_9_gram59_run0 := by decide +kernel

private def box36647_9_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram59_run0.bind (run row36647Orientation.signs 5 0x85a686546052506185a6))).map Grid.toRows)
private def box36647_9_gram59_run8 : Option (Grid 11) := box36647_9_gram59_run8Rows.map Grid.ofRows
private theorem box36647_9_gram59_run8_eq : (box36647_9_gram59_run0.bind (run row36647Orientation.signs 5 0x85a686546052506185a6)) = box36647_9_gram59_run8 := by decide +kernel

private theorem box36647_9_gram59_run : box36647_9_gram57_right.bind (run row36647Orientation.signs 13 0x85a686546052506185a686546052502185a6a265216561546152) = box36647_9_gram59_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a686546052506185a686546052502185a6a265216561546152 box36647_9_gram59_run0_eq (box36647_9_gram59_run8_eq)

private def box36647_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram59_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram59_left : Option (Grid 11) := box36647_9_gram59_leftRows.map Grid.ofRows
private theorem box36647_9_gram59_left_eq : splitChild? row36647Orientation.signs box36647_9_gram59_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram59_left := by decide +kernel

private def box36647_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram59_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram59_right : Option (Grid 11) := box36647_9_gram59_rightRows.map Grid.ofRows
private theorem box36647_9_gram59_right_eq : splitChild? row36647Orientation.signs box36647_9_gram59_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram59_right := by decide +kernel

private def box36647_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram59_left.bind (run row36647Orientation.signs 8 0x807387427042408180218120821082a642a6a486216580658194619491848564865472549154815485a642a681a67495a165869495648654))).map Grid.toRows)
private def box36647_9_gram60_run0 : Option (Grid 11) := box36647_9_gram60_run0Rows.map Grid.ofRows
private theorem box36647_9_gram60_run0_eq : (box36647_9_gram59_left.bind (run row36647Orientation.signs 8 0x807387427042408180218120821082a642a6a486216580658194619491848564865472549154815485a642a681a67495a165869495648654)) = box36647_9_gram60_run0 := by decide +kernel

private def box36647_9_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram60_run0.bind (run row36647Orientation.signs 8 0x807387427042408180218120821082a642a6a4862165806581946194918485648654725491548154))).map Grid.toRows)
private def box36647_9_gram60_run8 : Option (Grid 11) := box36647_9_gram60_run8Rows.map Grid.ofRows
private theorem box36647_9_gram60_run8_eq : (box36647_9_gram60_run0.bind (run row36647Orientation.signs 8 0x807387427042408180218120821082a642a6a4862165806581946194918485648654725491548154)) = box36647_9_gram60_run8 := by decide +kernel

private def box36647_9_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram60_run8.bind (run row36647Orientation.signs 8 0x807387427042408180218120821082a642a6a48621658065))).map Grid.toRows)
private def box36647_9_gram60_run16 : Option (Grid 11) := box36647_9_gram60_run16Rows.map Grid.ofRows
private theorem box36647_9_gram60_run16_eq : (box36647_9_gram60_run8.bind (run row36647Orientation.signs 8 0x807387427042408180218120821082a642a6a48621658065)) = box36647_9_gram60_run16 := by decide +kernel

private def box36647_9_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram60_run16.bind (run row36647Orientation.signs 4 0x8073874270424081))).map Grid.toRows)
private def box36647_9_gram60_run24 : Option (Grid 11) := box36647_9_gram60_run24Rows.map Grid.ofRows
private theorem box36647_9_gram60_run24_eq : (box36647_9_gram60_run16.bind (run row36647Orientation.signs 4 0x8073874270424081)) = box36647_9_gram60_run24 := by decide +kernel

private theorem box36647_9_gram60_run : box36647_9_gram59_left.bind (run row36647Orientation.signs 28 0x807387427042408180218120821082a642a6a486216580658194619491848564865472549154815485a642a681a67495a165869495648654) = box36647_9_gram60_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x807387427042408180218120821082a642a6a486216580658194619491848564865472549154815485a642a681a67495a165869495648654 box36647_9_gram60_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x807387427042408180218120821082a642a6a4862165806581946194918485648654725491548154 box36647_9_gram60_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x807387427042408180218120821082a642a6a48621658065 box36647_9_gram60_run16_eq (box36647_9_gram60_run24_eq)))

def box36647_9_gram60 : Tree 11 := .close 28 0x807387427042408180218120821082a642a6a486216580658194619491848564865472549154815485a642a681a67495a165869495648654
private theorem box36647_9_gram60_checked : box36647_9_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram60_run (by decide +kernel)

private def box36647_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram59_right.bind (run row36647Orientation.signs 8 0x823082a63274865472544382821085a682a681a67495426580658194986495648564916486546154))).map Grid.toRows)
private def box36647_9_gram61_run0 : Option (Grid 11) := box36647_9_gram61_run0Rows.map Grid.ofRows
private theorem box36647_9_gram61_run0_eq : (box36647_9_gram59_right.bind (run row36647Orientation.signs 8 0x823082a63274865472544382821085a682a681a67495426580658194986495648564916486546154)) = box36647_9_gram61_run0 := by decide +kernel

private def box36647_9_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram61_run0.bind (run row36647Orientation.signs 8 0x823082a63274865472544382821085a682a681a674954265))).map Grid.toRows)
private def box36647_9_gram61_run8 : Option (Grid 11) := box36647_9_gram61_run8Rows.map Grid.ofRows
private theorem box36647_9_gram61_run8_eq : (box36647_9_gram61_run0.bind (run row36647Orientation.signs 8 0x823082a63274865472544382821085a682a681a674954265)) = box36647_9_gram61_run8 := by decide +kernel

private def box36647_9_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram61_run8.bind (run row36647Orientation.signs 4 0x823082a632748654))).map Grid.toRows)
private def box36647_9_gram61_run16 : Option (Grid 11) := box36647_9_gram61_run16Rows.map Grid.ofRows
private theorem box36647_9_gram61_run16_eq : (box36647_9_gram61_run8.bind (run row36647Orientation.signs 4 0x823082a632748654)) = box36647_9_gram61_run16 := by decide +kernel

private theorem box36647_9_gram61_run : box36647_9_gram59_right.bind (run row36647Orientation.signs 20 0x823082a63274865472544382821085a682a681a67495426580658194986495648564916486546154) = box36647_9_gram61_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x823082a63274865472544382821085a682a681a67495426580658194986495648564916486546154 box36647_9_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x823082a63274865472544382821085a682a681a674954265 box36647_9_gram61_run8_eq (box36647_9_gram61_run16_eq))

def box36647_9_gram61 : Tree 11 := .close 20 0x823082a63274865472544382821085a682a681a67495426580658194986495648564916486546154
private theorem box36647_9_gram61_checked : box36647_9_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram61_run (by decide +kernel)

def box36647_9_gram59 : Tree 11 := .split 13 0x85a686546052506185a686546052502185a6a265216561546152 4 6 (-185942216481570) box36647_9_gram60 box36647_9_gram61
private theorem box36647_9_gram59_checked : box36647_9_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram59_run box36647_9_gram59_left_eq box36647_9_gram59_right_eq box36647_9_gram60_checked box36647_9_gram61_checked

def box36647_9_gram57 : Tree 11 := .split 8 0x321086a43120a4652165915461544251 5 6 (85348871611685) box36647_9_gram58 box36647_9_gram59
private theorem box36647_9_gram57_checked : box36647_9_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram57_run box36647_9_gram57_left_eq box36647_9_gram57_right_eq box36647_9_gram58_checked box36647_9_gram59_checked

private def box36647_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram56_right.bind (run row36647Orientation.signs 3 0x915495644251))).map Grid.toRows)
private def box36647_9_gram62_run0 : Option (Grid 11) := box36647_9_gram62_run0Rows.map Grid.ofRows
private theorem box36647_9_gram62_run0_eq : (box36647_9_gram56_right.bind (run row36647Orientation.signs 3 0x915495644251)) = box36647_9_gram62_run0 := by decide +kernel

private theorem box36647_9_gram62_run : box36647_9_gram56_right.bind (run row36647Orientation.signs 3 0x915495644251) = box36647_9_gram62_run0 :=
  box36647_9_gram62_run0_eq

private def box36647_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram62_run0 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram62_left : Option (Grid 11) := box36647_9_gram62_leftRows.map Grid.ofRows
private theorem box36647_9_gram62_left_eq : splitChild? row36647Orientation.signs box36647_9_gram62_run0 0 0 5 6 (85348871611685) false = box36647_9_gram62_left := by decide +kernel

private def box36647_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram62_run0 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram62_right : Option (Grid 11) := box36647_9_gram62_rightRows.map Grid.ofRows
private theorem box36647_9_gram62_right_eq : splitChild? row36647Orientation.signs box36647_9_gram62_run0 0 0 5 6 (85348871611685) true = box36647_9_gram62_right := by decide +kernel

private def box36647_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram62_left.bind (run row36647Orientation.signs 8 0x86a48194915440515021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_9_gram63_run0 : Option (Grid 11) := box36647_9_gram63_run0Rows.map Grid.ofRows
private theorem box36647_9_gram63_run0_eq : (box36647_9_gram62_left.bind (run row36647Orientation.signs 8 0x86a48194915440515021a465a26542652165956461546152)) = box36647_9_gram63_run0 := by decide +kernel

private def box36647_9_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram63_run0.bind (run row36647Orientation.signs 4 0x86a4819491544051))).map Grid.toRows)
private def box36647_9_gram63_run8 : Option (Grid 11) := box36647_9_gram63_run8Rows.map Grid.ofRows
private theorem box36647_9_gram63_run8_eq : (box36647_9_gram63_run0.bind (run row36647Orientation.signs 4 0x86a4819491544051)) = box36647_9_gram63_run8 := by decide +kernel

private theorem box36647_9_gram63_run : box36647_9_gram62_left.bind (run row36647Orientation.signs 12 0x86a48194915440515021a465a26542652165956461546152) = box36647_9_gram63_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x86a48194915440515021a465a26542652165956461546152 box36647_9_gram63_run0_eq (box36647_9_gram63_run8_eq)

private def box36647_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram63_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram63_left : Option (Grid 11) := box36647_9_gram63_leftRows.map Grid.ofRows
private theorem box36647_9_gram63_left_eq : splitChild? row36647Orientation.signs box36647_9_gram63_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram63_left := by decide +kernel

private def box36647_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram63_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram63_right : Option (Grid 11) := box36647_9_gram63_rightRows.map Grid.ofRows
private theorem box36647_9_gram63_right_eq : splitChild? row36647Orientation.signs box36647_9_gram63_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram63_right := by decide +kernel

private def box36647_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram63_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a681a67495a165869495646154))).map Grid.toRows)
private def box36647_9_gram64_run0 : Option (Grid 11) := box36647_9_gram64_run0Rows.map Grid.ofRows
private theorem box36647_9_gram64_run0_eq : (box36647_9_gram63_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a681a67495a165869495646154)) = box36647_9_gram64_run0 := by decide +kernel

private def box36647_9_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram64_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742))).map Grid.toRows)
private def box36647_9_gram64_run8 : Option (Grid 11) := box36647_9_gram64_run8Rows.map Grid.ofRows
private theorem box36647_9_gram64_run8_eq : (box36647_9_gram64_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742)) = box36647_9_gram64_run8 := by decide +kernel

private theorem box36647_9_gram64_run : box36647_9_gram63_left.bind (run row36647Orientation.signs 16 0x95747492745171209254725470838742804182a681a67495a165869495646154) = box36647_9_gram64_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x95747492745171209254725470838742804182a681a67495a165869495646154 box36647_9_gram64_run0_eq (box36647_9_gram64_run8_eq)

def box36647_9_gram64 : Tree 11 := .close 16 0x95747492745171209254725470838742804182a681a67495a165869495646154
private theorem box36647_9_gram64_checked : box36647_9_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram64_run (by decide +kernel)

private def box36647_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram63_right.bind (run row36647Orientation.signs 8 0x7492745171209254725470838742804182a681a674954265a16595646154))).map Grid.toRows)
private def box36647_9_gram65_run0 : Option (Grid 11) := box36647_9_gram65_run0Rows.map Grid.ofRows
private theorem box36647_9_gram65_run0_eq : (box36647_9_gram63_right.bind (run row36647Orientation.signs 8 0x7492745171209254725470838742804182a681a674954265a16595646154)) = box36647_9_gram65_run0 := by decide +kernel

private def box36647_9_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram65_run0.bind (run row36647Orientation.signs 7 0x7492745171209254725470838742))).map Grid.toRows)
private def box36647_9_gram65_run8 : Option (Grid 11) := box36647_9_gram65_run8Rows.map Grid.ofRows
private theorem box36647_9_gram65_run8_eq : (box36647_9_gram65_run0.bind (run row36647Orientation.signs 7 0x7492745171209254725470838742)) = box36647_9_gram65_run8 := by decide +kernel

private theorem box36647_9_gram65_run : box36647_9_gram63_right.bind (run row36647Orientation.signs 15 0x7492745171209254725470838742804182a681a674954265a16595646154) = box36647_9_gram65_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x7492745171209254725470838742804182a681a674954265a16595646154 box36647_9_gram65_run0_eq (box36647_9_gram65_run8_eq)

def box36647_9_gram65 : Tree 11 := .close 15 0x7492745171209254725470838742804182a681a674954265a16595646154
private theorem box36647_9_gram65_checked : box36647_9_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram65_run (by decide +kernel)

def box36647_9_gram63 : Tree 11 := .split 12 0x86a48194915440515021a465a26542652165956461546152 4 6 (-185942216481570) box36647_9_gram64 box36647_9_gram65
private theorem box36647_9_gram63_checked : box36647_9_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram63_run box36647_9_gram63_left_eq box36647_9_gram63_right_eq box36647_9_gram64_checked box36647_9_gram65_checked

private def box36647_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram62_right.bind (run row36647Orientation.signs 8 0x81a6405185a6865485a686a4a4525021a465a2654265a165216561546152))).map Grid.toRows)
private def box36647_9_gram66_run0 : Option (Grid 11) := box36647_9_gram66_run0Rows.map Grid.ofRows
private theorem box36647_9_gram66_run0_eq : (box36647_9_gram62_right.bind (run row36647Orientation.signs 8 0x81a6405185a6865485a686a4a4525021a465a2654265a165216561546152)) = box36647_9_gram66_run0 := by decide +kernel

private def box36647_9_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram66_run0.bind (run row36647Orientation.signs 7 0x81a6405185a6865485a686a4a452))).map Grid.toRows)
private def box36647_9_gram66_run8 : Option (Grid 11) := box36647_9_gram66_run8Rows.map Grid.ofRows
private theorem box36647_9_gram66_run8_eq : (box36647_9_gram66_run0.bind (run row36647Orientation.signs 7 0x81a6405185a6865485a686a4a452)) = box36647_9_gram66_run8 := by decide +kernel

private theorem box36647_9_gram66_run : box36647_9_gram62_right.bind (run row36647Orientation.signs 15 0x81a6405185a6865485a686a4a4525021a465a2654265a165216561546152) = box36647_9_gram66_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x81a6405185a6865485a686a4a4525021a465a2654265a165216561546152 box36647_9_gram66_run0_eq (box36647_9_gram66_run8_eq)

private def box36647_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram66_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram66_left : Option (Grid 11) := box36647_9_gram66_leftRows.map Grid.ofRows
private theorem box36647_9_gram66_left_eq : splitChild? row36647Orientation.signs box36647_9_gram66_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram66_left := by decide +kernel

private def box36647_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram66_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram66_right : Option (Grid 11) := box36647_9_gram66_rightRows.map Grid.ofRows
private theorem box36647_9_gram66_right_eq : splitChild? row36647Orientation.signs box36647_9_gram66_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram66_right := by decide +kernel

private def box36647_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram66_left.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a681a67495a16521658694956486546154))).map Grid.toRows)
private def box36647_9_gram67_run0 : Option (Grid 11) := box36647_9_gram67_run0Rows.map Grid.ofRows
private theorem box36647_9_gram67_run0_eq : (box36647_9_gram66_left.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a681a67495a16521658694956486546154)) = box36647_9_gram67_run0 := by decide +kernel

private def box36647_9_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram67_run0.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a6))).map Grid.toRows)
private def box36647_9_gram67_run8 : Option (Grid 11) := box36647_9_gram67_run8Rows.map Grid.ofRows
private theorem box36647_9_gram67_run8_eq : (box36647_9_gram67_run0.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a6)) = box36647_9_gram67_run8 := by decide +kernel

private def box36647_9_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram67_run8.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041712082a6819486549254725491548154))).map Grid.toRows)
private def box36647_9_gram67_run16 : Option (Grid 11) := box36647_9_gram67_run16Rows.map Grid.ofRows
private theorem box36647_9_gram67_run16_eq : (box36647_9_gram67_run8.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041712082a6819486549254725491548154)) = box36647_9_gram67_run16 := by decide +kernel

private def box36647_9_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram67_run16.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041))).map Grid.toRows)
private def box36647_9_gram67_run24 : Option (Grid 11) := box36647_9_gram67_run24Rows.map Grid.ofRows
private theorem box36647_9_gram67_run24_eq : (box36647_9_gram67_run16.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083749260528742506174518041)) = box36647_9_gram67_run24 := by decide +kernel

private def box36647_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram67_run24.bind (run row36647Orientation.signs 5 0x10766075716570657694))).map Grid.toRows)
private def box36647_9_gram67_run32 : Option (Grid 11) := box36647_9_gram67_run32Rows.map Grid.ofRows
private theorem box36647_9_gram67_run32_eq : (box36647_9_gram67_run24.bind (run row36647Orientation.signs 5 0x10766075716570657694)) = box36647_9_gram67_run32 := by decide +kernel

private theorem box36647_9_gram67_run : box36647_9_gram66_left.bind (run row36647Orientation.signs 37 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a681a67495a16521658694956486546154) = box36647_9_gram67_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a681a67495a16521658694956486546154 box36647_9_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a6 box36647_9_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x1076607571657065769476547083749260528742506174518041712082a6819486549254725491548154 box36647_9_gram67_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x1076607571657065769476547083749260528742506174518041 box36647_9_gram67_run24_eq (box36647_9_gram67_run32_eq))))

def box36647_9_gram67 : Tree 11 := .close 37 0x1076607571657065769476547083749260528742506174518041712082a681948654925472549154815470836052874240518041502185a682a681a67495a16521658694956486546154
private theorem box36647_9_gram67_checked : box36647_9_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram67_run (by decide +kernel)

private def box36647_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram66_right.bind (run row36647Orientation.signs 8 0x907550749054705470838742408140519541904180215021821082a681a621a674954265a165819498649564916461548041))).map Grid.toRows)
private def box36647_9_gram68_run0 : Option (Grid 11) := box36647_9_gram68_run0Rows.map Grid.ofRows
private theorem box36647_9_gram68_run0_eq : (box36647_9_gram66_right.bind (run row36647Orientation.signs 8 0x907550749054705470838742408140519541904180215021821082a681a621a674954265a165819498649564916461548041)) = box36647_9_gram68_run0 := by decide +kernel

private def box36647_9_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram68_run0.bind (run row36647Orientation.signs 8 0x907550749054705470838742408140519541904180215021821082a681a621a67495))).map Grid.toRows)
private def box36647_9_gram68_run8 : Option (Grid 11) := box36647_9_gram68_run8Rows.map Grid.ofRows
private theorem box36647_9_gram68_run8_eq : (box36647_9_gram68_run0.bind (run row36647Orientation.signs 8 0x907550749054705470838742408140519541904180215021821082a681a621a67495)) = box36647_9_gram68_run8 := by decide +kernel

private def box36647_9_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram68_run8.bind (run row36647Orientation.signs 8 0x907550749054705470838742408140519541))).map Grid.toRows)
private def box36647_9_gram68_run16 : Option (Grid 11) := box36647_9_gram68_run16Rows.map Grid.ofRows
private theorem box36647_9_gram68_run16_eq : (box36647_9_gram68_run8.bind (run row36647Orientation.signs 8 0x907550749054705470838742408140519541)) = box36647_9_gram68_run16 := by decide +kernel

private def box36647_9_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram68_run16.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_9_gram68_run24 : Option (Grid 11) := box36647_9_gram68_run24Rows.map Grid.ofRows
private theorem box36647_9_gram68_run24_eq : (box36647_9_gram68_run16.bind (run row36647Orientation.signs 1 0x9075)) = box36647_9_gram68_run24 := by decide +kernel

private theorem box36647_9_gram68_run : box36647_9_gram66_right.bind (run row36647Orientation.signs 25 0x907550749054705470838742408140519541904180215021821082a681a621a674954265a165819498649564916461548041) = box36647_9_gram68_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x907550749054705470838742408140519541904180215021821082a681a621a674954265a165819498649564916461548041 box36647_9_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x907550749054705470838742408140519541904180215021821082a681a621a67495 box36647_9_gram68_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x907550749054705470838742408140519541 box36647_9_gram68_run16_eq (box36647_9_gram68_run24_eq)))

def box36647_9_gram68 : Tree 11 := .close 25 0x907550749054705470838742408140519541904180215021821082a681a621a674954265a165819498649564916461548041
private theorem box36647_9_gram68_checked : box36647_9_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram68_run (by decide +kernel)

def box36647_9_gram66 : Tree 11 := .split 15 0x81a6405185a6865485a686a4a4525021a465a2654265a165216561546152 4 6 (-185942216481570) box36647_9_gram67 box36647_9_gram68
private theorem box36647_9_gram66_checked : box36647_9_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram66_run box36647_9_gram66_left_eq box36647_9_gram66_right_eq box36647_9_gram67_checked box36647_9_gram68_checked

def box36647_9_gram62 : Tree 11 := .split 3 0x915495644251 5 6 (85348871611685) box36647_9_gram63 box36647_9_gram66
private theorem box36647_9_gram62_checked : box36647_9_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram62_run box36647_9_gram62_left_eq box36647_9_gram62_right_eq box36647_9_gram63_checked box36647_9_gram66_checked

def box36647_9_gram56 : Tree 11 := .split 3 0x43a886946194 4 5 (35052199176743) box36647_9_gram57 box36647_9_gram62
private theorem box36647_9_gram56_checked : box36647_9_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram56_run box36647_9_gram56_left_eq box36647_9_gram56_right_eq box36647_9_gram57_checked box36647_9_gram62_checked

private def box36647_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram55_right.bind (run row36647Orientation.signs 8 0x321031203210312032109541312091649154215443a8a4654265216561949564))).map Grid.toRows)
private def box36647_9_gram69_run0 : Option (Grid 11) := box36647_9_gram69_run0Rows.map Grid.ofRows
private theorem box36647_9_gram69_run0_eq : (box36647_9_gram55_right.bind (run row36647Orientation.signs 8 0x321031203210312032109541312091649154215443a8a4654265216561949564)) = box36647_9_gram69_run0 := by decide +kernel

private def box36647_9_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram69_run0.bind (run row36647Orientation.signs 8 0x32103120321031203210954131209164))).map Grid.toRows)
private def box36647_9_gram69_run8 : Option (Grid 11) := box36647_9_gram69_run8Rows.map Grid.ofRows
private theorem box36647_9_gram69_run8_eq : (box36647_9_gram69_run0.bind (run row36647Orientation.signs 8 0x32103120321031203210954131209164)) = box36647_9_gram69_run8 := by decide +kernel

private theorem box36647_9_gram69_run : box36647_9_gram55_right.bind (run row36647Orientation.signs 16 0x321031203210312032109541312091649154215443a8a4654265216561949564) = box36647_9_gram69_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x321031203210312032109541312091649154215443a8a4654265216561949564 box36647_9_gram69_run0_eq (box36647_9_gram69_run8_eq)

private def box36647_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram69_run8 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram69_left : Option (Grid 11) := box36647_9_gram69_leftRows.map Grid.ofRows
private theorem box36647_9_gram69_left_eq : splitChild? row36647Orientation.signs box36647_9_gram69_run8 0 0 4 5 (35052199176743) false = box36647_9_gram69_left := by decide +kernel

private def box36647_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram69_run8 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram69_right : Option (Grid 11) := box36647_9_gram69_rightRows.map Grid.ofRows
private theorem box36647_9_gram69_right_eq : splitChild? row36647Orientation.signs box36647_9_gram69_run8 0 0 4 5 (35052199176743) true = box36647_9_gram69_right := by decide +kernel

private def box36647_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram69_left.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a4526452426586a486949564925464524251))).map Grid.toRows)
private def box36647_9_gram70_run0 : Option (Grid 11) := box36647_9_gram70_run0Rows.map Grid.ofRows
private theorem box36647_9_gram70_run0_eq : (box36647_9_gram69_left.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a4526452426586a486949564925464524251)) = box36647_9_gram70_run0 := by decide +kernel

private def box36647_9_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram70_run0.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a452))).map Grid.toRows)
private def box36647_9_gram70_run8 : Option (Grid 11) := box36647_9_gram70_run8Rows.map Grid.ofRows
private theorem box36647_9_gram70_run8_eq : (box36647_9_gram70_run0.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a452)) = box36647_9_gram70_run8 := by decide +kernel

private def box36647_9_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram70_run8.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a9649864))).map Grid.toRows)
private def box36647_9_gram70_run16 : Option (Grid 11) := box36647_9_gram70_run16Rows.map Grid.ofRows
private theorem box36647_9_gram70_run16_eq : (box36647_9_gram70_run8.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a9649864)) = box36647_9_gram70_run16 := by decide +kernel

private def box36647_9_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram70_run16.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a6986492548254))).map Grid.toRows)
private def box36647_9_gram70_run24 : Option (Grid 11) := box36647_9_gram70_run24Rows.map Grid.ofRows
private theorem box36647_9_gram70_run24_eq : (box36647_9_gram70_run16.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a6986492548254)) = box36647_9_gram70_run24 := by decide +kernel

private def box36647_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram70_run24.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a384328472548273))).map Grid.toRows)
private def box36647_9_gram70_run32 : Option (Grid 11) := box36647_9_gram70_run32Rows.map Grid.ofRows
private theorem box36647_9_gram70_run32_eq : (box36647_9_gram70_run24.bind (run row36647Orientation.signs 8 0x82a686a586548573827387425341312043a8a384328472548273)) = box36647_9_gram70_run32 := by decide +kernel

private def box36647_9_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram70_run32.bind (run row36647Orientation.signs 5 0x82a686a5865485738273))).map Grid.toRows)
private def box36647_9_gram70_run40 : Option (Grid 11) := box36647_9_gram70_run40Rows.map Grid.ofRows
private theorem box36647_9_gram70_run40_eq : (box36647_9_gram70_run32.bind (run row36647Orientation.signs 5 0x82a686a5865485738273)) = box36647_9_gram70_run40 := by decide +kernel

private theorem box36647_9_gram70_run : box36647_9_gram69_left.bind (run row36647Orientation.signs 45 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a4526452426586a486949564925464524251) = box36647_9_gram70_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a4526452426586a486949564925464524251 box36647_9_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a452 box36647_9_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a9649864 box36647_9_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a6986492548254 box36647_9_gram70_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x82a686a586548573827387425341312043a8a384328472548273 box36647_9_gram70_run32_eq (box36647_9_gram70_run40_eq)))))

def box36647_9_gram70 : Tree 11 := .close 45 0x82a686a586548573827387425341312043a8a38432847254827374924372874282a985a69864925482547254749286a182a686948194a96498649564856491649254725461547492a4526452426586a486949564925464524251
private theorem box36647_9_gram70_checked : box36647_9_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram70_run (by decide +kernel)

private def box36647_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram69_right.bind (run row36647Orientation.signs 6 0x615454626452615265424251))).map Grid.toRows)
private def box36647_9_gram71_run0 : Option (Grid 11) := box36647_9_gram71_run0Rows.map Grid.ofRows
private theorem box36647_9_gram71_run0_eq : (box36647_9_gram69_right.bind (run row36647Orientation.signs 6 0x615454626452615265424251)) = box36647_9_gram71_run0 := by decide +kernel

private theorem box36647_9_gram71_run : box36647_9_gram69_right.bind (run row36647Orientation.signs 6 0x615454626452615265424251) = box36647_9_gram71_run0 :=
  box36647_9_gram71_run0_eq

def box36647_9_gram71 : Tree 11 := .close 6 0x615454626452615265424251
private theorem box36647_9_gram71_checked : box36647_9_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram71_run (by decide +kernel)

def box36647_9_gram69 : Tree 11 := .split 16 0x321031203210312032109541312091649154215443a8a4654265216561949564 4 5 (35052199176743) box36647_9_gram70 box36647_9_gram71
private theorem box36647_9_gram69_checked : box36647_9_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram69_run box36647_9_gram69_left_eq box36647_9_gram69_right_eq box36647_9_gram70_checked box36647_9_gram71_checked

def box36647_9_gram55 : Tree 11 := .split 11 0xa452426542a6a452615242a6216561949154a4524251 4 6 (-173368048372835) box36647_9_gram56 box36647_9_gram69
private theorem box36647_9_gram55_checked : box36647_9_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram55_run box36647_9_gram55_left_eq box36647_9_gram55_right_eq box36647_9_gram56_checked box36647_9_gram69_checked

def box36647_9_gram43 : Tree 11 := .split 5 0x615242a621a6a2656152 4 5 (22478031068008) box36647_9_gram44 box36647_9_gram55
theorem box36647_9_gram43_checked : box36647_9_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram43_run box36647_9_gram43_left_eq box36647_9_gram43_right_eq box36647_9_gram44_checked box36647_9_gram55_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
