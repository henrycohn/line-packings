module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram472_left.bind (run row36647Orientation.signs 7 0x6194915443a821a6a465a2659564))).map Grid.toRows)
private def box36647_15_gram473_run0 : Option (Grid 11) := box36647_15_gram473_run0Rows.map Grid.ofRows
private theorem box36647_15_gram473_run0_eq : (box36647_15_gram472_left.bind (run row36647Orientation.signs 7 0x6194915443a821a6a465a2659564)) = box36647_15_gram473_run0 := by decide +kernel

private theorem box36647_15_gram473_run : box36647_15_gram472_left.bind (run row36647Orientation.signs 7 0x6194915443a821a6a465a2659564) = box36647_15_gram473_run0 :=
  box36647_15_gram473_run0_eq

private def box36647_15_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram473_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram473_left : Option (Grid 11) := box36647_15_gram473_leftRows.map Grid.ofRows
private theorem box36647_15_gram473_left_eq : splitChild? row36647Orientation.signs box36647_15_gram473_run0 0 0 4 5 (16915968338578) false = box36647_15_gram473_left := by decide +kernel

private def box36647_15_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram473_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram473_right : Option (Grid 11) := box36647_15_gram473_rightRows.map Grid.ofRows
private theorem box36647_15_gram473_right_eq : splitChild? row36647Orientation.signs box36647_15_gram473_run0 0 0 4 5 (16915968338578) true = box36647_15_gram473_right := by decide +kernel

private def box36647_15_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram473_left.bind (run row36647Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36647_15_gram474_run0 : Option (Grid 11) := box36647_15_gram474_run0Rows.map Grid.ofRows
private theorem box36647_15_gram474_run0_eq : (box36647_15_gram473_left.bind (run row36647Orientation.signs 1 0x5041)) = box36647_15_gram474_run0 := by decide +kernel

private theorem box36647_15_gram474_run : box36647_15_gram473_left.bind (run row36647Orientation.signs 1 0x5041) = box36647_15_gram474_run0 :=
  box36647_15_gram474_run0_eq

private def box36647_15_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram474_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram474_left : Option (Grid 11) := box36647_15_gram474_leftRows.map Grid.ofRows
private theorem box36647_15_gram474_left_eq : splitChild? row36647Orientation.signs box36647_15_gram474_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram474_left := by decide +kernel

private def box36647_15_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram474_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram474_right : Option (Grid 11) := box36647_15_gram474_rightRows.map Grid.ofRows
private theorem box36647_15_gram474_right_eq : splitChild? row36647Orientation.signs box36647_15_gram474_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram474_right := by decide +kernel

private def box36647_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram474_left.bind (run row36647Orientation.signs 3 0x86a486946194))).map Grid.toRows)
private def box36647_15_gram475_run0 : Option (Grid 11) := box36647_15_gram475_run0Rows.map Grid.ofRows
private theorem box36647_15_gram475_run0_eq : (box36647_15_gram474_left.bind (run row36647Orientation.signs 3 0x86a486946194)) = box36647_15_gram475_run0 := by decide +kernel

private theorem box36647_15_gram475_run : box36647_15_gram474_left.bind (run row36647Orientation.signs 3 0x86a486946194) = box36647_15_gram475_run0 :=
  box36647_15_gram475_run0_eq

private def box36647_15_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram475_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram475_left : Option (Grid 11) := box36647_15_gram475_leftRows.map Grid.ofRows
private theorem box36647_15_gram475_left_eq : splitChild? row36647Orientation.signs box36647_15_gram475_run0 0 0 5 6 (115145091884018) false = box36647_15_gram475_left := by decide +kernel

private def box36647_15_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram475_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram475_right : Option (Grid 11) := box36647_15_gram475_rightRows.map Grid.ofRows
private theorem box36647_15_gram475_right_eq : splitChild? row36647Orientation.signs box36647_15_gram475_run0 0 0 5 6 (115145091884018) true = box36647_15_gram475_right := by decide +kernel

private def box36647_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram475_left.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a682a67495a465a2654265216595648564))).map Grid.toRows)
private def box36647_15_gram476_run0 : Option (Grid 11) := box36647_15_gram476_run0Rows.map Grid.ofRows
private theorem box36647_15_gram476_run0_eq : (box36647_15_gram475_left.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a682a67495a465a2654265216595648564)) = box36647_15_gram476_run0 := by decide +kernel

private def box36647_15_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram476_run0.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a6))).map Grid.toRows)
private def box36647_15_gram476_run8 : Option (Grid 11) := box36647_15_gram476_run8Rows.map Grid.ofRows
private theorem box36647_15_gram476_run8_eq : (box36647_15_gram476_run0.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a6)) = box36647_15_gram476_run8 := by decide +kernel

private def box36647_15_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram476_run8.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984))).map Grid.toRows)
private def box36647_15_gram476_run16 : Option (Grid 11) := box36647_15_gram476_run16Rows.map Grid.ofRows
private theorem box36647_15_gram476_run16_eq : (box36647_15_gram476_run8.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984)) = box36647_15_gram476_run16 := by decide +kernel

private def box36647_15_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram476_run16.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a687548654))).map Grid.toRows)
private def box36647_15_gram476_run24 : Option (Grid 11) := box36647_15_gram476_run24Rows.map Grid.ofRows
private theorem box36647_15_gram476_run24_eq : (box36647_15_gram476_run16.bind (run row36647Orientation.signs 8 0x82a985a6986486548273327085a68654708385a687548654)) = box36647_15_gram476_run24 := by decide +kernel

private def box36647_15_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram476_run24.bind (run row36647Orientation.signs 4 0x82a985a698648654))).map Grid.toRows)
private def box36647_15_gram476_run32 : Option (Grid 11) := box36647_15_gram476_run32Rows.map Grid.ofRows
private theorem box36647_15_gram476_run32_eq : (box36647_15_gram476_run24.bind (run row36647Orientation.signs 4 0x82a985a698648654)) = box36647_15_gram476_run32 := by decide +kernel

private theorem box36647_15_gram476_run : box36647_15_gram475_left.bind (run row36647Orientation.signs 36 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a682a67495a465a2654265216595648564) = box36647_15_gram476_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a682a67495a465a2654265216595648564 box36647_15_gram476_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a6 box36647_15_gram476_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984 box36647_15_gram476_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x82a985a6986486548273327085a68654708385a687548654 box36647_15_gram476_run24_eq (box36647_15_gram476_run32_eq))))

private def box36647_15_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram476_run32 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram476_left : Option (Grid 11) := box36647_15_gram476_leftRows.map Grid.ofRows
private theorem box36647_15_gram476_left_eq : splitChild? row36647Orientation.signs box36647_15_gram476_run32 0 0 4 5 (10776648116988) false = box36647_15_gram476_left := by decide +kernel

private def box36647_15_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram476_run32 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram476_right : Option (Grid 11) := box36647_15_gram476_rightRows.map Grid.ofRows
private theorem box36647_15_gram476_right_eq : splitChild? row36647Orientation.signs box36647_15_gram476_run32 0 0 4 5 (10776648116988) true = box36647_15_gram476_right := by decide +kernel

private def box36647_15_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram476_left.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a165806581949864956485648164865472549154615470838092938260525041))).map Grid.toRows)
private def box36647_15_gram477_run0 : Option (Grid 11) := box36647_15_gram477_run0Rows.map Grid.ofRows
private theorem box36647_15_gram477_run0_eq : (box36647_15_gram476_left.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a165806581949864956485648164865472549154615470838092938260525041)) = box36647_15_gram477_run0 := by decide +kernel

private def box36647_15_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram477_run0.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a1658065819498649564856481648654))).map Grid.toRows)
private def box36647_15_gram477_run8 : Option (Grid 11) := box36647_15_gram477_run8Rows.map Grid.ofRows
private theorem box36647_15_gram477_run8_eq : (box36647_15_gram477_run0.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a1658065819498649564856481648654)) = box36647_15_gram477_run8 := by decide +kernel

private def box36647_15_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram477_run8.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265))).map Grid.toRows)
private def box36647_15_gram477_run16 : Option (Grid 11) := box36647_15_gram477_run16Rows.map Grid.ofRows
private theorem box36647_15_gram477_run16_eq : (box36647_15_gram477_run8.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265)) = box36647_15_gram477_run16 := by decide +kernel

private def box36647_15_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram477_run16.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a964438243723270))).map Grid.toRows)
private def box36647_15_gram477_run24 : Option (Grid 11) := box36647_15_gram477_run24Rows.map Grid.ofRows
private theorem box36647_15_gram477_run24_eq : (box36647_15_gram477_run16.bind (run row36647Orientation.signs 8 0xa5828542823082a992a632a5a984a38453845374a964438243723270)) = box36647_15_gram477_run24 := by decide +kernel

private def box36647_15_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram477_run24.bind (run row36647Orientation.signs 6 0xa5828542823082a992a632a5))).map Grid.toRows)
private def box36647_15_gram477_run32 : Option (Grid 11) := box36647_15_gram477_run32Rows.map Grid.ofRows
private theorem box36647_15_gram477_run32_eq : (box36647_15_gram477_run24.bind (run row36647Orientation.signs 6 0xa5828542823082a992a632a5)) = box36647_15_gram477_run32 := by decide +kernel

private theorem box36647_15_gram477_run : box36647_15_gram476_left.bind (run row36647Orientation.signs 38 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a165806581949864956485648164865472549154615470838092938260525041) = box36647_15_gram477_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a165806581949864956485648164865472549154615470838092938260525041 box36647_15_gram477_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a1658065819498649564856481648654 box36647_15_gram477_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265 box36647_15_gram477_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa5828542823082a992a632a5a984a38453845374a964438243723270 box36647_15_gram477_run24_eq (box36647_15_gram477_run32_eq))))

def box36647_15_gram477 : Tree 11 := .close 38 0xa5828542823082a992a632a5a984a38453845374a9644382437232708210539785a682a621a67495a4654265a165806581949864956485648164865472549154615470838092938260525041
private theorem box36647_15_gram477_checked : box36647_15_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram476_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram477_run (by decide +kernel)

private def box36647_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram476_right.bind (run row36647Orientation.signs 8 0xa8528542823032a5a384538453748073a3928092938243829372437287429254725482737492874232708210749542658194956481647254615470838092))).map Grid.toRows)
private def box36647_15_gram478_run0 : Option (Grid 11) := box36647_15_gram478_run0Rows.map Grid.ofRows
private theorem box36647_15_gram478_run0_eq : (box36647_15_gram476_right.bind (run row36647Orientation.signs 8 0xa8528542823032a5a384538453748073a3928092938243829372437287429254725482737492874232708210749542658194956481647254615470838092)) = box36647_15_gram478_run0 := by decide +kernel

private def box36647_15_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram478_run0.bind (run row36647Orientation.signs 8 0xa8528542823032a5a384538453748073a39280929382438293724372874292547254827374928742327082107495))).map Grid.toRows)
private def box36647_15_gram478_run8 : Option (Grid 11) := box36647_15_gram478_run8Rows.map Grid.ofRows
private theorem box36647_15_gram478_run8_eq : (box36647_15_gram478_run0.bind (run row36647Orientation.signs 8 0xa8528542823032a5a384538453748073a39280929382438293724372874292547254827374928742327082107495)) = box36647_15_gram478_run8 := by decide +kernel

private def box36647_15_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram478_run8.bind (run row36647Orientation.signs 8 0xa8528542823032a5a384538453748073a392809293824382937243728742))).map Grid.toRows)
private def box36647_15_gram478_run16 : Option (Grid 11) := box36647_15_gram478_run16Rows.map Grid.ofRows
private theorem box36647_15_gram478_run16_eq : (box36647_15_gram478_run8.bind (run row36647Orientation.signs 8 0xa8528542823032a5a384538453748073a392809293824382937243728742)) = box36647_15_gram478_run16 := by decide +kernel

private def box36647_15_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram478_run16.bind (run row36647Orientation.signs 7 0xa8528542823032a5a38453845374))).map Grid.toRows)
private def box36647_15_gram478_run24 : Option (Grid 11) := box36647_15_gram478_run24Rows.map Grid.ofRows
private theorem box36647_15_gram478_run24_eq : (box36647_15_gram478_run16.bind (run row36647Orientation.signs 7 0xa8528542823032a5a38453845374)) = box36647_15_gram478_run24 := by decide +kernel

private theorem box36647_15_gram478_run : box36647_15_gram476_right.bind (run row36647Orientation.signs 31 0xa8528542823032a5a384538453748073a3928092938243829372437287429254725482737492874232708210749542658194956481647254615470838092) = box36647_15_gram478_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa8528542823032a5a384538453748073a3928092938243829372437287429254725482737492874232708210749542658194956481647254615470838092 box36647_15_gram478_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa8528542823032a5a384538453748073a39280929382438293724372874292547254827374928742327082107495 box36647_15_gram478_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa8528542823032a5a384538453748073a392809293824382937243728742 box36647_15_gram478_run16_eq (box36647_15_gram478_run24_eq)))

def box36647_15_gram478 : Tree 11 := .close 31 0xa8528542823032a5a384538453748073a3928092938243829372437287429254725482737492874232708210749542658194956481647254615470838092
private theorem box36647_15_gram478_checked : box36647_15_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram476_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram478_run (by decide +kernel)

def box36647_15_gram476 : Tree 11 := .split 36 0x82a985a6986486548273327085a68654708385a68754865485a68654904185a692a6806586a4a984a96472549154605240528742502185a682a67495a465a2654265216595648564 4 5 (10776648116988) box36647_15_gram477 box36647_15_gram478
private theorem box36647_15_gram476_checked : box36647_15_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram475_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram476_run box36647_15_gram476_left_eq box36647_15_gram476_right_eq box36647_15_gram477_checked box36647_15_gram478_checked

private def box36647_15_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram475_right.bind (run row36647Orientation.signs 8 0x85a682a686a4a465a265426521659564))).map Grid.toRows)
private def box36647_15_gram479_run0 : Option (Grid 11) := box36647_15_gram479_run0Rows.map Grid.ofRows
private theorem box36647_15_gram479_run0_eq : (box36647_15_gram475_right.bind (run row36647Orientation.signs 8 0x85a682a686a4a465a265426521659564)) = box36647_15_gram479_run0 := by decide +kernel

private theorem box36647_15_gram479_run : box36647_15_gram475_right.bind (run row36647Orientation.signs 8 0x85a682a686a4a465a265426521659564) = box36647_15_gram479_run0 :=
  box36647_15_gram479_run0_eq

private def box36647_15_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram479_run0 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram479_left : Option (Grid 11) := box36647_15_gram479_leftRows.map Grid.ofRows
private theorem box36647_15_gram479_left_eq : splitChild? row36647Orientation.signs box36647_15_gram479_run0 0 0 4 5 (10776648116988) false = box36647_15_gram479_left := by decide +kernel

private def box36647_15_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram479_run0 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram479_right : Option (Grid 11) := box36647_15_gram479_rightRows.map Grid.ofRows
private theorem box36647_15_gram479_right_eq : splitChild? row36647Orientation.signs box36647_15_gram479_run0 0 0 4 5 (10776648116988) true = box36647_15_gram479_right := by decide +kernel

private def box36647_15_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram479_left.bind (run row36647Orientation.signs 8 0xa251a120a210a09890868065a96498648654a154a0525061904185a6a46586549154605240525041))).map Grid.toRows)
private def box36647_15_gram480_run0 : Option (Grid 11) := box36647_15_gram480_run0Rows.map Grid.ofRows
private theorem box36647_15_gram480_run0_eq : (box36647_15_gram479_left.bind (run row36647Orientation.signs 8 0xa251a120a210a09890868065a96498648654a154a0525061904185a6a46586549154605240525041)) = box36647_15_gram480_run0 := by decide +kernel

private def box36647_15_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram480_run0.bind (run row36647Orientation.signs 8 0xa251a120a210a09890868065a96498648654a154a0525061))).map Grid.toRows)
private def box36647_15_gram480_run8 : Option (Grid 11) := box36647_15_gram480_run8Rows.map Grid.ofRows
private theorem box36647_15_gram480_run8_eq : (box36647_15_gram480_run0.bind (run row36647Orientation.signs 8 0xa251a120a210a09890868065a96498648654a154a0525061)) = box36647_15_gram480_run8 := by decide +kernel

private def box36647_15_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram480_run8.bind (run row36647Orientation.signs 4 0xa251a120a210a098))).map Grid.toRows)
private def box36647_15_gram480_run16 : Option (Grid 11) := box36647_15_gram480_run16Rows.map Grid.ofRows
private theorem box36647_15_gram480_run16_eq : (box36647_15_gram480_run8.bind (run row36647Orientation.signs 4 0xa251a120a210a098)) = box36647_15_gram480_run16 := by decide +kernel

private theorem box36647_15_gram480_run : box36647_15_gram479_left.bind (run row36647Orientation.signs 20 0xa251a120a210a09890868065a96498648654a154a0525061904185a6a46586549154605240525041) = box36647_15_gram480_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa251a120a210a09890868065a96498648654a154a0525061904185a6a46586549154605240525041 box36647_15_gram480_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa251a120a210a09890868065a96498648654a154a0525061 box36647_15_gram480_run8_eq (box36647_15_gram480_run16_eq))

def box36647_15_gram480 : Tree 11 := .close 20 0xa251a120a210a09890868065a96498648654a154a0525061904185a6a46586549154605240525041
private theorem box36647_15_gram480_checked : box36647_15_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram479_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram480_run (by decide +kernel)

private def box36647_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram479_right.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a16580658194986495649154615460525041))).map Grid.toRows)
private def box36647_15_gram481_run0 : Option (Grid 11) := box36647_15_gram481_run0Rows.map Grid.ofRows
private theorem box36647_15_gram481_run0_eq : (box36647_15_gram479_right.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a16580658194986495649154615460525041)) = box36647_15_gram481_run0 := by decide +kernel

private def box36647_15_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram481_run0.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a165))).map Grid.toRows)
private def box36647_15_gram481_run8 : Option (Grid 11) := box36647_15_gram481_run8Rows.map Grid.ofRows
private theorem box36647_15_gram481_run8_eq : (box36647_15_gram481_run0.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a165)) = box36647_15_gram481_run8 := by decide +kernel

private def box36647_15_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram481_run8.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194a984a964865492547254915470837492))).map Grid.toRows)
private def box36647_15_gram481_run16 : Option (Grid 11) := box36647_15_gram481_run16Rows.map Grid.ofRows
private theorem box36647_15_gram481_run16_eq : (box36647_15_gram481_run8.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194a984a964865492547254915470837492)) = box36647_15_gram481_run16 := by decide +kernel

private def box36647_15_gram481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram481_run16.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194))).map Grid.toRows)
private def box36647_15_gram481_run24 : Option (Grid 11) := box36647_15_gram481_run24Rows.map Grid.ofRows
private theorem box36647_15_gram481_run24_eq : (box36647_15_gram481_run16.bind (run row36647Orientation.signs 8 0xa582854282303284327482734382437287423270821082a985a692a68194)) = box36647_15_gram481_run24 := by decide +kernel

private def box36647_15_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram481_run24.bind (run row36647Orientation.signs 7 0xa582854282303284327482734382))).map Grid.toRows)
private def box36647_15_gram481_run32 : Option (Grid 11) := box36647_15_gram481_run32Rows.map Grid.ofRows
private theorem box36647_15_gram481_run32_eq : (box36647_15_gram481_run24.bind (run row36647Orientation.signs 7 0xa582854282303284327482734382)) = box36647_15_gram481_run32 := by decide +kernel

private theorem box36647_15_gram481_run : box36647_15_gram479_right.bind (run row36647Orientation.signs 39 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a16580658194986495649154615460525041) = box36647_15_gram481_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a16580658194986495649154615460525041 box36647_15_gram481_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a165 box36647_15_gram481_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa582854282303284327482734382437287423270821082a985a692a68194a984a964865492547254915470837492 box36647_15_gram481_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa582854282303284327482734382437287423270821082a985a692a68194 box36647_15_gram481_run24_eq (box36647_15_gram481_run32_eq))))

def box36647_15_gram481 : Tree 11 := .close 39 0xa582854282303284327482734382437287423270821082a985a692a68194a984a96486549254725491547083749287428061821081a67495a4654265a16580658194986495649154615460525041
private theorem box36647_15_gram481_checked : box36647_15_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram479_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram481_run (by decide +kernel)

def box36647_15_gram479 : Tree 11 := .split 8 0x85a682a686a4a465a265426521659564 4 5 (10776648116988) box36647_15_gram480 box36647_15_gram481
private theorem box36647_15_gram479_checked : box36647_15_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram475_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram479_run box36647_15_gram479_left_eq box36647_15_gram479_right_eq box36647_15_gram480_checked box36647_15_gram481_checked

def box36647_15_gram475 : Tree 11 := .split 3 0x86a486946194 5 6 (115145091884018) box36647_15_gram476 box36647_15_gram479
private theorem box36647_15_gram475_checked : box36647_15_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram474_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram475_run box36647_15_gram475_left_eq box36647_15_gram475_right_eq box36647_15_gram476_checked box36647_15_gram479_checked

private def box36647_15_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram474_right.bind (run row36647Orientation.signs 5 0x986486a482a6a4656194))).map Grid.toRows)
private def box36647_15_gram482_run0 : Option (Grid 11) := box36647_15_gram482_run0Rows.map Grid.ofRows
private theorem box36647_15_gram482_run0_eq : (box36647_15_gram474_right.bind (run row36647Orientation.signs 5 0x986486a482a6a4656194)) = box36647_15_gram482_run0 := by decide +kernel

private theorem box36647_15_gram482_run : box36647_15_gram474_right.bind (run row36647Orientation.signs 5 0x986486a482a6a4656194) = box36647_15_gram482_run0 :=
  box36647_15_gram482_run0_eq

private def box36647_15_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram482_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram482_left : Option (Grid 11) := box36647_15_gram482_leftRows.map Grid.ofRows
private theorem box36647_15_gram482_left_eq : splitChild? row36647Orientation.signs box36647_15_gram482_run0 0 0 5 6 (115145091884018) false = box36647_15_gram482_left := by decide +kernel

private def box36647_15_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram482_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram482_right : Option (Grid 11) := box36647_15_gram482_rightRows.map Grid.ofRows
private theorem box36647_15_gram482_right_eq : splitChild? row36647Orientation.signs box36647_15_gram482_run0 0 0 5 6 (115145091884018) true = box36647_15_gram482_right := by decide +kernel

private def box36647_15_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram482_left.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495a465a265426521659564856491646152))).map Grid.toRows)
private def box36647_15_gram483_run0 : Option (Grid 11) := box36647_15_gram483_run0Rows.map Grid.ofRows
private theorem box36647_15_gram483_run0_eq : (box36647_15_gram482_left.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495a465a265426521659564856491646152)) = box36647_15_gram483_run0 := by decide +kernel

private def box36647_15_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run0.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495))).map Grid.toRows)
private def box36647_15_gram483_run8 : Option (Grid 11) := box36647_15_gram483_run8Rows.map Grid.ofRows
private theorem box36647_15_gram483_run8_eq : (box36647_15_gram483_run0.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495)) = box36647_15_gram483_run8 := by decide +kernel

private def box36647_15_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run8.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a4))).map Grid.toRows)
private def box36647_15_gram483_run16 : Option (Grid 11) := box36647_15_gram483_run16Rows.map Grid.ofRows
private theorem box36647_15_gram483_run16_eq : (box36647_15_gram483_run8.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a4)) = box36647_15_gram483_run16 := by decide +kernel

private def box36647_15_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run16.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492))).map Grid.toRows)
private def box36647_15_gram483_run24 : Option (Grid 11) := box36647_15_gram483_run24Rows.map Grid.ofRows
private theorem box36647_15_gram483_run24_eq : (box36647_15_gram483_run16.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492)) = box36647_15_gram483_run24 := by decide +kernel

private def box36647_15_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run24.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041))).map Grid.toRows)
private def box36647_15_gram483_run32 : Option (Grid 11) := box36647_15_gram483_run32Rows.map Grid.ofRows
private theorem box36647_15_gram483_run32_eq : (box36647_15_gram483_run24.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041)) = box36647_15_gram483_run32 := by decide +kernel

private def box36647_15_gram483_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run32.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a3847083827380929382437290728742327070838273874232707083827380928742327070838273809287423270708382738092874232707083))).map Grid.toRows)
private def box36647_15_gram483_run40 : Option (Grid 11) := box36647_15_gram483_run40Rows.map Grid.ofRows
private theorem box36647_15_gram483_run40_eq : (box36647_15_gram483_run32.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a3847083827380929382437290728742327070838273874232707083827380928742327070838273809287423270708382738092874232707083)) = box36647_15_gram483_run40 := by decide +kernel

private def box36647_15_gram483_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run40.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a38470838273809293824372907287423270708382738742327070838273809287423270708382738092))).map Grid.toRows)
private def box36647_15_gram483_run48 : Option (Grid 11) := box36647_15_gram483_run48Rows.map Grid.ofRows
private theorem box36647_15_gram483_run48_eq : (box36647_15_gram483_run40.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a38470838273809293824372907287423270708382738742327070838273809287423270708382738092)) = box36647_15_gram483_run48 := by decide +kernel

private def box36647_15_gram483_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run48.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270))).map Grid.toRows)
private def box36647_15_gram483_run56 : Option (Grid 11) := box36647_15_gram483_run56Rows.map Grid.ofRows
private theorem box36647_15_gram483_run56_eq : (box36647_15_gram483_run48.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270)) = box36647_15_gram483_run56 := by decide +kernel

private def box36647_15_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run56.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a3847083827380929382))).map Grid.toRows)
private def box36647_15_gram483_run64 : Option (Grid 11) := box36647_15_gram483_run64Rows.map Grid.ofRows
private theorem box36647_15_gram483_run64_eq : (box36647_15_gram483_run56.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a3847083827380929382)) = box36647_15_gram483_run64 := by decide +kernel

private def box36647_15_gram483_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run64.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290))).map Grid.toRows)
private def box36647_15_gram483_run72 : Option (Grid 11) := box36647_15_gram483_run72Rows.map Grid.ofRows
private theorem box36647_15_gram483_run72_eq : (box36647_15_gram483_run64.bind (run row36647Orientation.signs 8 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290)) = box36647_15_gram483_run72 := by decide +kernel

private def box36647_15_gram483_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run72.bind (run row36647Orientation.signs 8 0x82a95397928686a5935432547083807380924382874285425342))).map Grid.toRows)
private def box36647_15_gram483_run80 : Option (Grid 11) := box36647_15_gram483_run80Rows.map Grid.ofRows
private theorem box36647_15_gram483_run80_eq : (box36647_15_gram483_run72.bind (run row36647Orientation.signs 8 0x82a95397928686a5935432547083807380924382874285425342)) = box36647_15_gram483_run80 := by decide +kernel

private def box36647_15_gram483_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_run80.bind (run row36647Orientation.signs 5 0x82a95397928686a59354))).map Grid.toRows)
private def box36647_15_gram483_run88 : Option (Grid 11) := box36647_15_gram483_run88Rows.map Grid.ofRows
private theorem box36647_15_gram483_run88_eq : (box36647_15_gram483_run80.bind (run row36647Orientation.signs 5 0x82a95397928686a59354)) = box36647_15_gram483_run88 := by decide +kernel

private theorem box36647_15_gram483_run : box36647_15_gram482_left.bind (run row36647Orientation.signs 93 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495a465a265426521659564856491646152) = box36647_15_gram483_run88 :=
  run_from_eq row36647Orientation.signs 8 85 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495a465a265426521659564856491646152 box36647_15_gram483_run0_eq (run_from_eq row36647Orientation.signs 8 77 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495 box36647_15_gram483_run8_eq (run_from_eq row36647Orientation.signs 8 69 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a4 box36647_15_gram483_run16_eq (run_from_eq row36647Orientation.signs 8 61 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492 box36647_15_gram483_run24_eq (run_from_eq row36647Orientation.signs 8 53 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041 box36647_15_gram483_run32_eq (run_from_eq row36647Orientation.signs 8 45 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a3847083827380929382437290728742327070838273874232707083827380928742327070838273809287423270708382738092874232707083 box36647_15_gram483_run40_eq (run_from_eq row36647Orientation.signs 8 37 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a38470838273809293824372907287423270708382738742327070838273809287423270708382738092 box36647_15_gram483_run48_eq (run_from_eq row36647Orientation.signs 8 29 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270 box36647_15_gram483_run56_eq (run_from_eq row36647Orientation.signs 8 21 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a3847083827380929382 box36647_15_gram483_run64_eq (run_from_eq row36647Orientation.signs 8 13 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290 box36647_15_gram483_run72_eq (run_from_eq row36647Orientation.signs 8 5 0x82a95397928686a5935432547083807380924382874285425342 box36647_15_gram483_run80_eq (box36647_15_gram483_run88_eq)))))))))))

private def box36647_15_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram483_run88 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram483_left : Option (Grid 11) := box36647_15_gram483_leftRows.map Grid.ofRows
private theorem box36647_15_gram483_left_eq : splitChild? row36647Orientation.signs box36647_15_gram483_run88 0 0 4 5 (10776648116988) false = box36647_15_gram483_left := by decide +kernel

private def box36647_15_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram483_run88 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram483_right : Option (Grid 11) := box36647_15_gram483_rightRows.map Grid.ofRows
private theorem box36647_15_gram483_right_eq : splitChild? row36647Orientation.signs box36647_15_gram483_run88 0 0 4 5 (10776648116988) true = box36647_15_gram483_right := by decide +kernel

private def box36647_15_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_left.bind (run row36647Orientation.signs 8 0x30828072874287323251823031203210))).map Grid.toRows)
private def box36647_15_gram484_run0 : Option (Grid 11) := box36647_15_gram484_run0Rows.map Grid.ofRows
private theorem box36647_15_gram484_run0_eq : (box36647_15_gram483_left.bind (run row36647Orientation.signs 8 0x30828072874287323251823031203210)) = box36647_15_gram484_run0 := by decide +kernel

private theorem box36647_15_gram484_run : box36647_15_gram483_left.bind (run row36647Orientation.signs 8 0x30828072874287323251823031203210) = box36647_15_gram484_run0 :=
  box36647_15_gram484_run0_eq

def box36647_15_gram484 : Tree 11 := .close 8 0x30828072874287323251823031203210
private theorem box36647_15_gram484_checked : box36647_15_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram483_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram484_run (by decide +kernel)

private def box36647_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram483_right.bind (run row36647Orientation.signs 8 0x30828072874287323251823031203210))).map Grid.toRows)
private def box36647_15_gram485_run0 : Option (Grid 11) := box36647_15_gram485_run0Rows.map Grid.ofRows
private theorem box36647_15_gram485_run0_eq : (box36647_15_gram483_right.bind (run row36647Orientation.signs 8 0x30828072874287323251823031203210)) = box36647_15_gram485_run0 := by decide +kernel

private theorem box36647_15_gram485_run : box36647_15_gram483_right.bind (run row36647Orientation.signs 8 0x30828072874287323251823031203210) = box36647_15_gram485_run0 :=
  box36647_15_gram485_run0_eq

def box36647_15_gram485 : Tree 11 := .close 8 0x30828072874287323251823031203210
private theorem box36647_15_gram485_checked : box36647_15_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram483_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram485_run (by decide +kernel)

def box36647_15_gram483 : Tree 11 := .split 93 0x82a95397928686a593543254708380738092438287428542534282303120539793543254438253428290327043a85397a384708382738092938243729072874232707083827387423270708382738092874232707083827380928742327070838273809287423270708382738092874232708210708380929041821082a9986487648164765472547492809280614061904182a985a692a686a48194a964925460524052502182a57495a465a265426521659564856491646152 4 5 (10776648116988) box36647_15_gram484 box36647_15_gram485
private theorem box36647_15_gram483_checked : box36647_15_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram482_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram483_run box36647_15_gram483_left_eq box36647_15_gram483_right_eq box36647_15_gram484_checked box36647_15_gram485_checked

private def box36647_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram482_right.bind (run row36647Orientation.signs 8 0x82108061816486a4a9647495a465a26542652165406581949564916461526052))).map Grid.toRows)
private def box36647_15_gram486_run0 : Option (Grid 11) := box36647_15_gram486_run0Rows.map Grid.ofRows
private theorem box36647_15_gram486_run0_eq : (box36647_15_gram482_right.bind (run row36647Orientation.signs 8 0x82108061816486a4a9647495a465a26542652165406581949564916461526052)) = box36647_15_gram486_run0 := by decide +kernel

private def box36647_15_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram486_run0.bind (run row36647Orientation.signs 8 0x82108061816486a4a9647495a465a265))).map Grid.toRows)
private def box36647_15_gram486_run8 : Option (Grid 11) := box36647_15_gram486_run8Rows.map Grid.ofRows
private theorem box36647_15_gram486_run8_eq : (box36647_15_gram486_run0.bind (run row36647Orientation.signs 8 0x82108061816486a4a9647495a465a265)) = box36647_15_gram486_run8 := by decide +kernel

private theorem box36647_15_gram486_run : box36647_15_gram482_right.bind (run row36647Orientation.signs 16 0x82108061816486a4a9647495a465a26542652165406581949564916461526052) = box36647_15_gram486_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x82108061816486a4a9647495a465a26542652165406581949564916461526052 box36647_15_gram486_run0_eq (box36647_15_gram486_run8_eq)

private def box36647_15_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram486_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram486_left : Option (Grid 11) := box36647_15_gram486_leftRows.map Grid.ofRows
private theorem box36647_15_gram486_left_eq : splitChild? row36647Orientation.signs box36647_15_gram486_run8 0 0 4 5 (10776648116988) false = box36647_15_gram486_left := by decide +kernel

private def box36647_15_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram486_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram486_right : Option (Grid 11) := box36647_15_gram486_rightRows.map Grid.ofRows
private theorem box36647_15_gram486_right_eq : splitChild? row36647Orientation.signs box36647_15_gram486_run8 0 0 4 5 (10776648116988) true = box36647_15_gram486_right := by decide +kernel

private def box36647_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram486_left.bind (run row36647Orientation.signs 8 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a052506190417495a465426595649154605240525041))).map Grid.toRows)
private def box36647_15_gram487_run0 : Option (Grid 11) := box36647_15_gram487_run0Rows.map Grid.ofRows
private theorem box36647_15_gram487_run0_eq : (box36647_15_gram486_left.bind (run row36647Orientation.signs 8 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a052506190417495a465426595649154605240525041)) = box36647_15_gram487_run0 := by decide +kernel

private def box36647_15_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram487_run0.bind (run row36647Orientation.signs 8 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a05250619041))).map Grid.toRows)
private def box36647_15_gram487_run8 : Option (Grid 11) := box36647_15_gram487_run8Rows.map Grid.ofRows
private theorem box36647_15_gram487_run8_eq : (box36647_15_gram487_run0.bind (run row36647Orientation.signs 8 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a05250619041)) = box36647_15_gram487_run8 := by decide +kernel

private def box36647_15_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram487_run8.bind (run row36647Orientation.signs 8 0xa120a09890869864807387428290821082a980a9a098809686a48194a984))).map Grid.toRows)
private def box36647_15_gram487_run16 : Option (Grid 11) := box36647_15_gram487_run16Rows.map Grid.ofRows
private theorem box36647_15_gram487_run16_eq : (box36647_15_gram487_run8.bind (run row36647Orientation.signs 8 0xa120a09890869864807387428290821082a980a9a098809686a48194a984)) = box36647_15_gram487_run16 := by decide +kernel

private def box36647_15_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram487_run16.bind (run row36647Orientation.signs 7 0xa120a09890869864807387428290))).map Grid.toRows)
private def box36647_15_gram487_run24 : Option (Grid 11) := box36647_15_gram487_run24Rows.map Grid.ofRows
private theorem box36647_15_gram487_run24_eq : (box36647_15_gram487_run16.bind (run row36647Orientation.signs 7 0xa120a09890869864807387428290)) = box36647_15_gram487_run24 := by decide +kernel

private theorem box36647_15_gram487_run : box36647_15_gram486_left.bind (run row36647Orientation.signs 31 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a052506190417495a465426595649154605240525041) = box36647_15_gram487_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a052506190417495a465426595649154605240525041 box36647_15_gram487_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a05250619041 box36647_15_gram487_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a09890869864807387428290821082a980a9a098809686a48194a984 box36647_15_gram487_run16_eq (box36647_15_gram487_run24_eq)))

def box36647_15_gram487 : Tree 11 := .close 31 0xa120a09890869864807387428290821082a980a9a098809686a48194a984a084a96492547254a154a052506190417495a465426595649154605240525041
private theorem box36647_15_gram487_checked : box36647_15_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram486_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram487_run (by decide +kernel)

private def box36647_15_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram486_right.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254725461547083a0526052874242515041))).map Grid.toRows)
private def box36647_15_gram488_run0 : Option (Grid 11) := box36647_15_gram488_run0Rows.map Grid.ofRows
private theorem box36647_15_gram488_run0_eq : (box36647_15_gram486_right.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254725461547083a0526052874242515041)) = box36647_15_gram488_run0 := by decide +kernel

private def box36647_15_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram488_run0.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254))).map Grid.toRows)
private def box36647_15_gram488_run8 : Option (Grid 11) := box36647_15_gram488_run8Rows.map Grid.ofRows
private theorem box36647_15_gram488_run8_eq : (box36647_15_gram488_run0.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254)) = box36647_15_gram488_run8 := by decide +kernel

private def box36647_15_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram488_run8.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a9))).map Grid.toRows)
private def box36647_15_gram488_run16 : Option (Grid 11) := box36647_15_gram488_run16Rows.map Grid.ofRows
private theorem box36647_15_gram488_run16_eq : (box36647_15_gram488_run8.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a9)) = box36647_15_gram488_run16 := by decide +kernel

private def box36647_15_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram488_run16.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154))).map Grid.toRows)
private def box36647_15_gram488_run24 : Option (Grid 11) := box36647_15_gram488_run24Rows.map Grid.ofRows
private theorem box36647_15_gram488_run24_eq : (box36647_15_gram488_run16.bind (run row36647Orientation.signs 8 0xa120a0989864807390728742904186a4a964725491542154)) = box36647_15_gram488_run24 := by decide +kernel

private def box36647_15_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram488_run24.bind (run row36647Orientation.signs 4 0xa120a09898648073))).map Grid.toRows)
private def box36647_15_gram488_run32 : Option (Grid 11) := box36647_15_gram488_run32Rows.map Grid.ofRows
private theorem box36647_15_gram488_run32_eq : (box36647_15_gram488_run24.bind (run row36647Orientation.signs 4 0xa120a09898648073)) = box36647_15_gram488_run32 := by decide +kernel

private theorem box36647_15_gram488_run : box36647_15_gram486_right.bind (run row36647Orientation.signs 36 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254725461547083a0526052874242515041) = box36647_15_gram488_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254725461547083a0526052874242515041 box36647_15_gram488_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254 box36647_15_gram488_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a9 box36647_15_gram488_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a0989864807390728742904186a4a964725491542154 box36647_15_gram488_run24_eq (box36647_15_gram488_run32_eq))))

def box36647_15_gram488 : Tree 11 := .close 36 0xa120a0989864807390728742904186a4a964725491542154708382738742a06180613270821082a97495a4654265a1652165956481649254725461547083a0526052874242515041
private theorem box36647_15_gram488_checked : box36647_15_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram486_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram488_run (by decide +kernel)

def box36647_15_gram486 : Tree 11 := .split 16 0x82108061816486a4a9647495a465a26542652165406581949564916461526052 4 5 (10776648116988) box36647_15_gram487 box36647_15_gram488
private theorem box36647_15_gram486_checked : box36647_15_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram482_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram486_run box36647_15_gram486_left_eq box36647_15_gram486_right_eq box36647_15_gram487_checked box36647_15_gram488_checked

def box36647_15_gram482 : Tree 11 := .split 5 0x986486a482a6a4656194 5 6 (115145091884018) box36647_15_gram483 box36647_15_gram486
private theorem box36647_15_gram482_checked : box36647_15_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram474_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram482_run box36647_15_gram482_left_eq box36647_15_gram482_right_eq box36647_15_gram483_checked box36647_15_gram486_checked

def box36647_15_gram474 : Tree 11 := .split 1 0x5041 4 6 (-164259653656738) box36647_15_gram475 box36647_15_gram482
private theorem box36647_15_gram474_checked : box36647_15_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram473_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram474_run box36647_15_gram474_left_eq box36647_15_gram474_right_eq box36647_15_gram475_checked box36647_15_gram482_checked

private def box36647_15_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram473_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram489_run0 : Option (Grid 11) := box36647_15_gram489_run0Rows.map Grid.ofRows
private theorem box36647_15_gram489_run0_eq : (box36647_15_gram473_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram489_run0 := by decide +kernel

private theorem box36647_15_gram489_run : box36647_15_gram473_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram489_run0 :=
  box36647_15_gram489_run0_eq

private def box36647_15_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram489_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram489_left : Option (Grid 11) := box36647_15_gram489_leftRows.map Grid.ofRows
private theorem box36647_15_gram489_left_eq : splitChild? row36647Orientation.signs box36647_15_gram489_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram489_left := by decide +kernel

private def box36647_15_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram489_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram489_right : Option (Grid 11) := box36647_15_gram489_rightRows.map Grid.ofRows
private theorem box36647_15_gram489_right_eq : splitChild? row36647Orientation.signs box36647_15_gram489_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram489_right := by decide +kernel

private def box36647_15_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram489_left.bind (run row36647Orientation.signs 6 0xa05250212165869498646154))).map Grid.toRows)
private def box36647_15_gram490_run0 : Option (Grid 11) := box36647_15_gram490_run0Rows.map Grid.ofRows
private theorem box36647_15_gram490_run0_eq : (box36647_15_gram489_left.bind (run row36647Orientation.signs 6 0xa05250212165869498646154)) = box36647_15_gram490_run0 := by decide +kernel

private theorem box36647_15_gram490_run : box36647_15_gram489_left.bind (run row36647Orientation.signs 6 0xa05250212165869498646154) = box36647_15_gram490_run0 :=
  box36647_15_gram490_run0_eq

private def box36647_15_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram490_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram490_left : Option (Grid 11) := box36647_15_gram490_leftRows.map Grid.ofRows
private theorem box36647_15_gram490_left_eq : splitChild? row36647Orientation.signs box36647_15_gram490_run0 0 0 5 6 (115145091884018) false = box36647_15_gram490_left := by decide +kernel

private def box36647_15_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram490_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram490_right : Option (Grid 11) := box36647_15_gram490_rightRows.map Grid.ofRows
private theorem box36647_15_gram490_right_eq : splitChild? row36647Orientation.signs box36647_15_gram490_run0 0 0 5 6 (115145091884018) true = box36647_15_gram490_right := by decide +kernel

private def box36647_15_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram490_left.bind (run row36647Orientation.signs 8 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265a1652165819495648564916461546152))).map Grid.toRows)
private def box36647_15_gram491_run0 : Option (Grid 11) := box36647_15_gram491_run0Rows.map Grid.ofRows
private theorem box36647_15_gram491_run0_eq : (box36647_15_gram490_left.bind (run row36647Orientation.signs 8 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265a1652165819495648564916461546152)) = box36647_15_gram491_run0 := by decide +kernel

private def box36647_15_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram491_run0.bind (run row36647Orientation.signs 8 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265))).map Grid.toRows)
private def box36647_15_gram491_run8 : Option (Grid 11) := box36647_15_gram491_run8Rows.map Grid.ofRows
private theorem box36647_15_gram491_run8_eq : (box36647_15_gram491_run0.bind (run row36647Orientation.signs 8 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265)) = box36647_15_gram491_run8 := by decide +kernel

private def box36647_15_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram491_run8.bind (run row36647Orientation.signs 8 0x82108065986472546052506185a682a6))).map Grid.toRows)
private def box36647_15_gram491_run16 : Option (Grid 11) := box36647_15_gram491_run16Rows.map Grid.ofRows
private theorem box36647_15_gram491_run16_eq : (box36647_15_gram491_run8.bind (run row36647Orientation.signs 8 0x82108065986472546052506185a682a6)) = box36647_15_gram491_run16 := by decide +kernel

private theorem box36647_15_gram491_run : box36647_15_gram490_left.bind (run row36647Orientation.signs 24 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265a1652165819495648564916461546152) = box36647_15_gram491_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265a1652165819495648564916461546152 box36647_15_gram491_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265 box36647_15_gram491_run8_eq (box36647_15_gram491_run16_eq))

private def box36647_15_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram491_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram491_left : Option (Grid 11) := box36647_15_gram491_leftRows.map Grid.ofRows
private theorem box36647_15_gram491_left_eq : splitChild? row36647Orientation.signs box36647_15_gram491_run16 0 0 4 5 (23055288560168) false = box36647_15_gram491_left := by decide +kernel

private def box36647_15_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram491_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram491_right : Option (Grid 11) := box36647_15_gram491_rightRows.map Grid.ofRows
private theorem box36647_15_gram491_right_eq : splitChild? row36647Orientation.signs box36647_15_gram491_run16 0 0 4 5 (23055288560168) true = box36647_15_gram491_right := by decide +kernel

private def box36647_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram491_left.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a16580658194956485647254915461547083874242514051))).map Grid.toRows)
private def box36647_15_gram492_run0 : Option (Grid 11) := box36647_15_gram492_run0Rows.map Grid.ofRows
private theorem box36647_15_gram492_run0_eq : (box36647_15_gram491_left.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a16580658194956485647254915461547083874242514051)) = box36647_15_gram492_run0 := by decide +kernel

private def box36647_15_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram492_run0.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a165806581949564))).map Grid.toRows)
private def box36647_15_gram492_run8 : Option (Grid 11) := box36647_15_gram492_run8Rows.map Grid.ofRows
private theorem box36647_15_gram492_run8_eq : (box36647_15_gram492_run0.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a165806581949564)) = box36647_15_gram492_run8 := by decide +kernel

private def box36647_15_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram492_run8.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a96492547254915421547083827387423270))).map Grid.toRows)
private def box36647_15_gram492_run16 : Option (Grid 11) := box36647_15_gram492_run16Rows.map Grid.ofRows
private theorem box36647_15_gram492_run16_eq : (box36647_15_gram492_run8.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a96492547254915421547083827387423270)) = box36647_15_gram492_run16 := by decide +kernel

private def box36647_15_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram492_run16.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a964))).map Grid.toRows)
private def box36647_15_gram492_run24 : Option (Grid 11) := box36647_15_gram492_run24Rows.map Grid.ofRows
private theorem box36647_15_gram492_run24_eq : (box36647_15_gram492_run16.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a964)) = box36647_15_gram492_run24 := by decide +kernel

private def box36647_15_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram492_run24.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a084805470838073))).map Grid.toRows)
private def box36647_15_gram492_run32 : Option (Grid 11) := box36647_15_gram492_run32Rows.map Grid.ofRows
private theorem box36647_15_gram492_run32_eq : (box36647_15_gram492_run24.bind (run row36647Orientation.signs 8 0xa062605260a1a120a210a09850979075a084805470838073)) = box36647_15_gram492_run32 := by decide +kernel

private def box36647_15_gram492_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram492_run32.bind (run row36647Orientation.signs 4 0xa062605260a1a120))).map Grid.toRows)
private def box36647_15_gram492_run40 : Option (Grid 11) := box36647_15_gram492_run40Rows.map Grid.ofRows
private theorem box36647_15_gram492_run40_eq : (box36647_15_gram492_run32.bind (run row36647Orientation.signs 4 0xa062605260a1a120)) = box36647_15_gram492_run40 := by decide +kernel

private theorem box36647_15_gram492_run : box36647_15_gram491_left.bind (run row36647Orientation.signs 44 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a16580658194956485647254915461547083874242514051) = box36647_15_gram492_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a16580658194956485647254915461547083874242514051 box36647_15_gram492_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a165806581949564 box36647_15_gram492_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a96492547254915421547083827387423270 box36647_15_gram492_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a964 box36647_15_gram492_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa062605260a1a120a210a09850979075a084805470838073 box36647_15_gram492_run32_eq (box36647_15_gram492_run40_eq)))))

def box36647_15_gram492 : Tree 11 := .close 44 0xa062605260a1a120a210a09850979075a08480547083807380929072407287429041a0215021a9649254725491542154708382738742327082107495a4654265a16580658194956485647254915461547083874242514051
private theorem box36647_15_gram492_checked : box36647_15_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram491_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram492_run (by decide +kernel)

private def box36647_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram491_right.bind (run row36647Orientation.signs 8 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a964956492548254725461547083a45287424251))).map Grid.toRows)
private def box36647_15_gram493_run0 : Option (Grid 11) := box36647_15_gram493_run0Rows.map Grid.ofRows
private theorem box36647_15_gram493_run0_eq : (box36647_15_gram491_right.bind (run row36647Orientation.signs 8 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a964956492548254725461547083a45287424251)) = box36647_15_gram493_run0 := by decide +kernel

private def box36647_15_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram493_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a9649564))).map Grid.toRows)
private def box36647_15_gram493_run8 : Option (Grid 11) := box36647_15_gram493_run8Rows.map Grid.ofRows
private theorem box36647_15_gram493_run8_eq : (box36647_15_gram493_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a9649564)) = box36647_15_gram493_run8 := by decide +kernel

private def box36647_15_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram493_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517120925472547154215470838273874280613270))).map Grid.toRows)
private def box36647_15_gram493_run16 : Option (Grid 11) := box36647_15_gram493_run16Rows.map Grid.ofRows
private theorem box36647_15_gram493_run16_eq : (box36647_15_gram493_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517120925472547154215470838273874280613270)) = box36647_15_gram493_run16 := by decide +kernel

private def box36647_15_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram493_run16.bind (run row36647Orientation.signs 8 0x7210715470838073749280728742745171209254))).map Grid.toRows)
private def box36647_15_gram493_run24 : Option (Grid 11) := box36647_15_gram493_run24Rows.map Grid.ofRows
private theorem box36647_15_gram493_run24_eq : (box36647_15_gram493_run16.bind (run row36647Orientation.signs 8 0x7210715470838073749280728742745171209254)) = box36647_15_gram493_run24 := by decide +kernel

private def box36647_15_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram493_run24.bind (run row36647Orientation.signs 2 0x72107154))).map Grid.toRows)
private def box36647_15_gram493_run32 : Option (Grid 11) := box36647_15_gram493_run32Rows.map Grid.ofRows
private theorem box36647_15_gram493_run32_eq : (box36647_15_gram493_run24.bind (run row36647Orientation.signs 2 0x72107154)) = box36647_15_gram493_run32 := by decide +kernel

private theorem box36647_15_gram493_run : box36647_15_gram491_right.bind (run row36647Orientation.signs 34 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a964956492548254725461547083a45287424251) = box36647_15_gram493_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a964956492548254725461547083a45287424251 box36647_15_gram493_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a9649564 box36647_15_gram493_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x721071547083807374928072874274517120925472547154215470838273874280613270 box36647_15_gram493_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x7210715470838073749280728742745171209254 box36647_15_gram493_run24_eq (box36647_15_gram493_run32_eq))))

def box36647_15_gram493 : Tree 11 := .close 34 0x72107154708380737492807287427451712092547254715421547083827387428061327082a981a674954265a16586a4a964956492548254725461547083a45287424251
private theorem box36647_15_gram493_checked : box36647_15_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram491_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram493_run (by decide +kernel)

def box36647_15_gram491 : Tree 11 := .split 24 0x82108065986472546052506185a682a681a686a4605250217495a465a2654265a1652165819495648564916461546152 4 5 (23055288560168) box36647_15_gram492 box36647_15_gram493
private theorem box36647_15_gram491_checked : box36647_15_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram490_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram491_run box36647_15_gram491_left_eq box36647_15_gram491_right_eq box36647_15_gram492_checked box36647_15_gram493_checked

private def box36647_15_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram490_right.bind (run row36647Orientation.signs 8 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a2654265a165216581949564916461546152))).map Grid.toRows)
private def box36647_15_gram494_run0 : Option (Grid 11) := box36647_15_gram494_run0Rows.map Grid.ofRows
private theorem box36647_15_gram494_run0_eq : (box36647_15_gram490_right.bind (run row36647Orientation.signs 8 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a2654265a165216581949564916461546152)) = box36647_15_gram494_run0 := by decide +kernel

private def box36647_15_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram494_run0.bind (run row36647Orientation.signs 8 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a265))).map Grid.toRows)
private def box36647_15_gram494_run8 : Option (Grid 11) := box36647_15_gram494_run8Rows.map Grid.ofRows
private theorem box36647_15_gram494_run8_eq : (box36647_15_gram494_run0.bind (run row36647Orientation.signs 8 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a265)) = box36647_15_gram494_run8 := by decide +kernel

private def box36647_15_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram494_run8.bind (run row36647Orientation.signs 8 0x8210806198646052506185a682a681a6806586a4a984))).map Grid.toRows)
private def box36647_15_gram494_run16 : Option (Grid 11) := box36647_15_gram494_run16Rows.map Grid.ofRows
private theorem box36647_15_gram494_run16_eq : (box36647_15_gram494_run8.bind (run row36647Orientation.signs 8 0x8210806198646052506185a682a681a6806586a4a984)) = box36647_15_gram494_run16 := by decide +kernel

private def box36647_15_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram494_run16.bind (run row36647Orientation.signs 3 0x821080619864))).map Grid.toRows)
private def box36647_15_gram494_run24 : Option (Grid 11) := box36647_15_gram494_run24Rows.map Grid.ofRows
private theorem box36647_15_gram494_run24_eq : (box36647_15_gram494_run16.bind (run row36647Orientation.signs 3 0x821080619864)) = box36647_15_gram494_run24 := by decide +kernel

private theorem box36647_15_gram494_run : box36647_15_gram490_right.bind (run row36647Orientation.signs 27 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a2654265a165216581949564916461546152) = box36647_15_gram494_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a2654265a165216581949564916461546152 box36647_15_gram494_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a265 box36647_15_gram494_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x8210806198646052506185a682a681a6806586a4a984 box36647_15_gram494_run16_eq (box36647_15_gram494_run24_eq)))

private def box36647_15_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram494_run24 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram494_left : Option (Grid 11) := box36647_15_gram494_leftRows.map Grid.ofRows
private theorem box36647_15_gram494_left_eq : splitChild? row36647Orientation.signs box36647_15_gram494_run24 0 0 4 5 (23055288560168) false = box36647_15_gram494_left := by decide +kernel

private def box36647_15_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram494_run24 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram494_right : Option (Grid 11) := box36647_15_gram494_rightRows.map Grid.ofRows
private theorem box36647_15_gram494_right_eq : splitChild? row36647Orientation.signs box36647_15_gram494_run24 0 0 4 5 (23055288560168) true = box36647_15_gram494_right := by decide +kernel

private def box36647_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram494_left.bind (run row36647Orientation.signs 8 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a46542658194956492547254915480547083874242514051))).map Grid.toRows)
private def box36647_15_gram495_run0 : Option (Grid 11) := box36647_15_gram495_run0Rows.map Grid.ofRows
private theorem box36647_15_gram495_run0_eq : (box36647_15_gram494_left.bind (run row36647Orientation.signs 8 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a46542658194956492547254915480547083874242514051)) = box36647_15_gram495_run0 := by decide +kernel

private def box36647_15_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram495_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a465426581949564))).map Grid.toRows)
private def box36647_15_gram495_run8 : Option (Grid 11) := box36647_15_gram495_run8Rows.map Grid.ofRows
private theorem box36647_15_gram495_run8_eq : (box36647_15_gram495_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a465426581949564)) = box36647_15_gram495_run8 := by decide +kernel

private def box36647_15_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram495_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a9a9843274a964985492547254438243728542))).map Grid.toRows)
private def box36647_15_gram495_run16 : Option (Grid 11) := box36647_15_gram495_run16Rows.map Grid.ofRows
private theorem box36647_15_gram495_run16_eq : (box36647_15_gram495_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a9a9843274a964985492547254438243728542)) = box36647_15_gram495_run16 := by decide +kernel

private def box36647_15_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram495_run16.bind (run row36647Orientation.signs 5 0x84a2a482823082a9a984))).map Grid.toRows)
private def box36647_15_gram495_run24 : Option (Grid 11) := box36647_15_gram495_run24Rows.map Grid.ofRows
private theorem box36647_15_gram495_run24_eq : (box36647_15_gram495_run16.bind (run row36647Orientation.signs 5 0x84a2a482823082a9a984)) = box36647_15_gram495_run24 := by decide +kernel

private theorem box36647_15_gram495_run : box36647_15_gram494_left.bind (run row36647Orientation.signs 29 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a46542658194956492547254915480547083874242514051) = box36647_15_gram495_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a46542658194956492547254915480547083874242514051 box36647_15_gram495_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a465426581949564 box36647_15_gram495_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x84a2a482823082a9a9843274a964985492547254438243728542 box36647_15_gram495_run16_eq (box36647_15_gram495_run24_eq)))

def box36647_15_gram495 : Tree 11 := .close 29 0x84a2a482823082a9a9843274a9649854925472544382437285423270821082a97495a46542658194956492547254915480547083874242514051
private theorem box36647_15_gram495_checked : box36647_15_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram494_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram495_run (by decide +kernel)

private def box36647_15_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram494_right.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a46542659564725461542154708387424251))).map Grid.toRows)
private def box36647_15_gram496_run0 : Option (Grid 11) := box36647_15_gram496_run0Rows.map Grid.ofRows
private theorem box36647_15_gram496_run0_eq : (box36647_15_gram494_right.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a46542659564725461542154708387424251)) = box36647_15_gram496_run0 := by decide +kernel

private def box36647_15_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram496_run0.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a465))).map Grid.toRows)
private def box36647_15_gram496_run8 : Option (Grid 11) := box36647_15_gram496_run8Rows.map Grid.ofRows
private theorem box36647_15_gram496_run8_eq : (box36647_15_gram496_run0.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a465)) = box36647_15_gram496_run8 := by decide +kernel

private def box36647_15_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram496_run8.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a452))).map Grid.toRows)
private def box36647_15_gram496_run16 : Option (Grid 11) := box36647_15_gram496_run16Rows.map Grid.ofRows
private theorem box36647_15_gram496_run16_eq : (box36647_15_gram496_run8.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a452)) = box36647_15_gram496_run16 := by decide +kernel

private def box36647_15_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram496_run16.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a476549254))).map Grid.toRows)
private def box36647_15_gram496_run24 : Option (Grid 11) := box36647_15_gram496_run24Rows.map Grid.ofRows
private theorem box36647_15_gram496_run24_eq : (box36647_15_gram496_run16.bind (run row36647Orientation.signs 8 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a476549254)) = box36647_15_gram496_run24 := by decide +kernel

private def box36647_15_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram496_run24.bind (run row36647Orientation.signs 8 0x90859075957450749854708380738072407287428542706176517451))).map Grid.toRows)
private def box36647_15_gram496_run32 : Option (Grid 11) := box36647_15_gram496_run32Rows.map Grid.ofRows
private theorem box36647_15_gram496_run32_eq : (box36647_15_gram496_run24.bind (run row36647Orientation.signs 8 0x90859075957450749854708380738072407287428542706176517451)) = box36647_15_gram496_run32 := by decide +kernel

private def box36647_15_gram496_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram496_run32.bind (run row36647Orientation.signs 6 0x908590759574507498547083))).map Grid.toRows)
private def box36647_15_gram496_run40 : Option (Grid 11) := box36647_15_gram496_run40Rows.map Grid.ofRows
private theorem box36647_15_gram496_run40_eq : (box36647_15_gram496_run32.bind (run row36647Orientation.signs 6 0x908590759574507498547083)) = box36647_15_gram496_run40 := by decide +kernel

private theorem box36647_15_gram496_run : box36647_15_gram494_right.bind (run row36647Orientation.signs 46 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a46542659564725461542154708387424251) = box36647_15_gram496_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a46542659564725461542154708387424251 box36647_15_gram496_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a465 box36647_15_gram496_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a452 box36647_15_gram496_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a476549254 box36647_15_gram496_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x90859075957450749854708380738072407287428542706176517451 box36647_15_gram496_run32_eq (box36647_15_gram496_run40_eq)))))

def box36647_15_gram496 : Tree 11 := .close 46 0x9085907595745074985470838073807240728742854270617651745190415021712082a985a686a4765492547254715421547083827374924072a4526052874280615021327081a67495a46542659564725461542154708387424251
private theorem box36647_15_gram496_checked : box36647_15_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram494_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram496_run (by decide +kernel)

def box36647_15_gram494 : Tree 11 := .split 27 0x8210806198646052506185a682a681a6806586a4a984a96460525061502185a67495a465a2654265a165216581949564916461546152 4 5 (23055288560168) box36647_15_gram495 box36647_15_gram496
private theorem box36647_15_gram494_checked : box36647_15_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram490_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram494_run box36647_15_gram494_left_eq box36647_15_gram494_right_eq box36647_15_gram495_checked box36647_15_gram496_checked

def box36647_15_gram490 : Tree 11 := .split 6 0xa05250212165869498646154 5 6 (115145091884018) box36647_15_gram491 box36647_15_gram494
private theorem box36647_15_gram490_checked : box36647_15_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram489_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram490_run box36647_15_gram490_left_eq box36647_15_gram490_right_eq box36647_15_gram491_checked box36647_15_gram494_checked

private def box36647_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram489_right.bind (run row36647Orientation.signs 8 0x4051502191542154a052502182a64265216586a4619498649564))).map Grid.toRows)
private def box36647_15_gram497_run0 : Option (Grid 11) := box36647_15_gram497_run0Rows.map Grid.ofRows
private theorem box36647_15_gram497_run0_eq : (box36647_15_gram489_right.bind (run row36647Orientation.signs 8 0x4051502191542154a052502182a64265216586a4619498649564)) = box36647_15_gram497_run0 := by decide +kernel

private def box36647_15_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram497_run0.bind (run row36647Orientation.signs 5 0x4051502191542154a052))).map Grid.toRows)
private def box36647_15_gram497_run8 : Option (Grid 11) := box36647_15_gram497_run8Rows.map Grid.ofRows
private theorem box36647_15_gram497_run8_eq : (box36647_15_gram497_run0.bind (run row36647Orientation.signs 5 0x4051502191542154a052)) = box36647_15_gram497_run8 := by decide +kernel

private theorem box36647_15_gram497_run : box36647_15_gram489_right.bind (run row36647Orientation.signs 13 0x4051502191542154a052502182a64265216586a4619498649564) = box36647_15_gram497_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4051502191542154a052502182a64265216586a4619498649564 box36647_15_gram497_run0_eq (box36647_15_gram497_run8_eq)

private def box36647_15_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram497_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram497_left : Option (Grid 11) := box36647_15_gram497_leftRows.map Grid.ofRows
private theorem box36647_15_gram497_left_eq : splitChild? row36647Orientation.signs box36647_15_gram497_run8 0 0 5 6 (115145091884018) false = box36647_15_gram497_left := by decide +kernel

private def box36647_15_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram497_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram497_right : Option (Grid 11) := box36647_15_gram497_rightRows.map Grid.ofRows
private theorem box36647_15_gram497_right_eq : splitChild? row36647Orientation.signs box36647_15_gram497_run8 0 0 5 6 (115145091884018) true = box36647_15_gram497_right := by decide +kernel

private def box36647_15_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram497_left.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265a1652165819495649164615461526052))).map Grid.toRows)
private def box36647_15_gram498_run0 : Option (Grid 11) := box36647_15_gram498_run0Rows.map Grid.ofRows
private theorem box36647_15_gram498_run0_eq : (box36647_15_gram497_left.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265a1652165819495649164615461526052)) = box36647_15_gram498_run0 := by decide +kernel

private def box36647_15_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run0.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265))).map Grid.toRows)
private def box36647_15_gram498_run8 : Option (Grid 11) := box36647_15_gram498_run8Rows.map Grid.ofRows
private theorem box36647_15_gram498_run8_eq : (box36647_15_gram498_run0.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265)) = box36647_15_gram498_run8 := by decide +kernel

private def box36647_15_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run8.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a0615061))).map Grid.toRows)
private def box36647_15_gram498_run16 : Option (Grid 11) := box36647_15_gram498_run16Rows.map Grid.ofRows
private theorem box36647_15_gram498_run16_eq : (box36647_15_gram498_run8.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a0615061)) = box36647_15_gram498_run16 := by decide +kernel

private def box36647_15_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run16.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a964))).map Grid.toRows)
private def box36647_15_gram498_run24 : Option (Grid 11) := box36647_15_gram498_run24Rows.map Grid.ofRows
private theorem box36647_15_gram498_run24_eq : (box36647_15_gram498_run16.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a964)) = box36647_15_gram498_run24 := by decide +kernel

private def box36647_15_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run24.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083))).map Grid.toRows)
private def box36647_15_gram498_run32 : Option (Grid 11) := box36647_15_gram498_run32Rows.map Grid.ofRows
private theorem box36647_15_gram498_run32_eq : (box36647_15_gram498_run24.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083)) = box36647_15_gram498_run32 := by decide +kernel

private def box36647_15_gram498_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run32.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a09890753274708380738092))).map Grid.toRows)
private def box36647_15_gram498_run40 : Option (Grid 11) := box36647_15_gram498_run40Rows.map Grid.ofRows
private theorem box36647_15_gram498_run40_eq : (box36647_15_gram498_run32.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a1745182307120a09890753274708380738092)) = box36647_15_gram498_run40 := by decide +kernel

private def box36647_15_gram498_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run40.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a17451))).map Grid.toRows)
private def box36647_15_gram498_run48 : Option (Grid 11) := box36647_15_gram498_run48Rows.map Grid.ofRows
private theorem box36647_15_gram498_run48_eq : (box36647_15_gram498_run40.bind (run row36647Orientation.signs 8 0x6075706576947083807380725062874260a17451)) = box36647_15_gram498_run48 := by decide +kernel

private def box36647_15_gram498_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram498_run48.bind (run row36647Orientation.signs 2 0x60757065))).map Grid.toRows)
private def box36647_15_gram498_run56 : Option (Grid 11) := box36647_15_gram498_run56Rows.map Grid.ofRows
private theorem box36647_15_gram498_run56_eq : (box36647_15_gram498_run48.bind (run row36647Orientation.signs 2 0x60757065)) = box36647_15_gram498_run56 := by decide +kernel

private theorem box36647_15_gram498_run : box36647_15_gram497_left.bind (run row36647Orientation.signs 58 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265a1652165819495649164615461526052) = box36647_15_gram498_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265a1652165819495649164615461526052 box36647_15_gram498_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265 box36647_15_gram498_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a0615061 box36647_15_gram498_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a964 box36647_15_gram498_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083 box36647_15_gram498_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x6075706576947083807380725062874260a1745182307120a09890753274708380738092 box36647_15_gram498_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x6075706576947083807380725062874260a17451 box36647_15_gram498_run48_eq (box36647_15_gram498_run56_eq)))))))

def box36647_15_gram498 : Tree 11 := .close 58 0x6075706576947083807380725062874260a1745182307120a0989075327470838073809243828742745182907120907571547083827387428061821082a980a98065a9649864816492547254605286a1a06150619041a021502140217495a465a2654265a1652165819495649164615461526052
private theorem box36647_15_gram498_checked : box36647_15_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram497_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram498_run (by decide +kernel)

private def box36647_15_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram497_right.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a2654265a165216581949564916461546152))).map Grid.toRows)
private def box36647_15_gram499_run0 : Option (Grid 11) := box36647_15_gram499_run0Rows.map Grid.ofRows
private theorem box36647_15_gram499_run0_eq : (box36647_15_gram497_right.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a2654265a165216581949564916461546152)) = box36647_15_gram499_run0 := by decide +kernel

private def box36647_15_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram499_run0.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a265))).map Grid.toRows)
private def box36647_15_gram499_run8 : Option (Grid 11) := box36647_15_gram499_run8Rows.map Grid.ofRows
private theorem box36647_15_gram499_run8_eq : (box36647_15_gram499_run0.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a265)) = box36647_15_gram499_run8 := by decide +kernel

private def box36647_15_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram499_run8.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154))).map Grid.toRows)
private def box36647_15_gram499_run16 : Option (Grid 11) := box36647_15_gram499_run16Rows.map Grid.ofRows
private theorem box36647_15_gram499_run16_eq : (box36647_15_gram499_run8.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154)) = box36647_15_gram499_run16 := by decide +kernel

private def box36647_15_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram499_run16.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a0618061506190418210))).map Grid.toRows)
private def box36647_15_gram499_run24 : Option (Grid 11) := box36647_15_gram499_run24Rows.map Grid.ofRows
private theorem box36647_15_gram499_run24_eq : (box36647_15_gram499_run16.bind (run row36647Orientation.signs 8 0xa120a0989075a06570835062874260a1a098a0618061506190418210)) = box36647_15_gram499_run24 := by decide +kernel

private def box36647_15_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram499_run24.bind (run row36647Orientation.signs 6 0xa120a0989075a06570835062))).map Grid.toRows)
private def box36647_15_gram499_run32 : Option (Grid 11) := box36647_15_gram499_run32Rows.map Grid.ofRows
private theorem box36647_15_gram499_run32_eq : (box36647_15_gram499_run24.bind (run row36647Orientation.signs 6 0xa120a0989075a06570835062)) = box36647_15_gram499_run32 := by decide +kernel

private theorem box36647_15_gram499_run : box36647_15_gram497_right.bind (run row36647Orientation.signs 38 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a2654265a165216581949564916461546152) = box36647_15_gram499_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a2654265a165216581949564916461546152 box36647_15_gram499_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a265 box36647_15_gram499_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154 box36647_15_gram499_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a0989075a06570835062874260a1a098a0618061506190418210 box36647_15_gram499_run24_eq (box36647_15_gram499_run32_eq))))

def box36647_15_gram499 : Tree 11 := .close 38 0xa120a0989075a06570835062874260a1a098a061806150619041821082a98065a96498648564816472549154605286a15061502140217495a465a2654265a165216581949564916461546152
private theorem box36647_15_gram499_checked : box36647_15_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram497_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram499_run (by decide +kernel)

def box36647_15_gram497 : Tree 11 := .split 13 0x4051502191542154a052502182a64265216586a4619498649564 5 6 (115145091884018) box36647_15_gram498 box36647_15_gram499
private theorem box36647_15_gram497_checked : box36647_15_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram489_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram497_run box36647_15_gram497_left_eq box36647_15_gram497_right_eq box36647_15_gram498_checked box36647_15_gram499_checked

def box36647_15_gram489 : Tree 11 := .split 1 0x4251 4 6 (-164259653656738) box36647_15_gram490 box36647_15_gram497
private theorem box36647_15_gram489_checked : box36647_15_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram473_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram489_run box36647_15_gram489_left_eq box36647_15_gram489_right_eq box36647_15_gram490_checked box36647_15_gram497_checked

def box36647_15_gram473 : Tree 11 := .split 7 0x6194915443a821a6a465a2659564 4 5 (16915968338578) box36647_15_gram474 box36647_15_gram489
theorem box36647_15_gram473_checked : box36647_15_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram472_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram473_run box36647_15_gram473_left_eq box36647_15_gram473_right_eq box36647_15_gram474_checked box36647_15_gram489_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
