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
private def box36647_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram51_left.bind (run row36647Orientation.signs 6 0x43a8a4659154a45242659564))).map Grid.toRows)
private def box36647_10_gram52_run0 : Option (Grid 11) := box36647_10_gram52_run0Rows.map Grid.ofRows
private theorem box36647_10_gram52_run0_eq : (box36647_10_gram51_left.bind (run row36647Orientation.signs 6 0x43a8a4659154a45242659564)) = box36647_10_gram52_run0 := by decide +kernel

private theorem box36647_10_gram52_run : box36647_10_gram51_left.bind (run row36647Orientation.signs 6 0x43a8a4659154a45242659564) = box36647_10_gram52_run0 :=
  box36647_10_gram52_run0_eq

private def box36647_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram52_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram52_left : Option (Grid 11) := box36647_10_gram52_leftRows.map Grid.ofRows
private theorem box36647_10_gram52_left_eq : splitChild? row36647Orientation.signs box36647_10_gram52_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram52_left := by decide +kernel

private def box36647_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram52_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram52_right : Option (Grid 11) := box36647_10_gram52_rightRows.map Grid.ofRows
private theorem box36647_10_gram52_right_eq : splitChild? row36647Orientation.signs box36647_10_gram52_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram52_right := by decide +kernel

private def box36647_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram52_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68564216586a486946194))).map Grid.toRows)
private def box36647_10_gram53_run0 : Option (Grid 11) := box36647_10_gram53_run0Rows.map Grid.ofRows
private theorem box36647_10_gram53_run0_eq : (box36647_10_gram52_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68564216586a486946194)) = box36647_10_gram53_run0 := by decide +kernel

private def box36647_10_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram53_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_10_gram53_run8 : Option (Grid 11) := box36647_10_gram53_run8Rows.map Grid.ofRows
private theorem box36647_10_gram53_run8_eq : (box36647_10_gram53_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_10_gram53_run8 := by decide +kernel

private theorem box36647_10_gram53_run : box36647_10_gram52_left.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a68564216586a486946194) = box36647_10_gram53_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a68564216586a486946194 box36647_10_gram53_run0_eq (box36647_10_gram53_run8_eq)

private def box36647_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram53_run8 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram53_left : Option (Grid 11) := box36647_10_gram53_leftRows.map Grid.ofRows
private theorem box36647_10_gram53_left_eq : splitChild? row36647Orientation.signs box36647_10_gram53_run8 0 0 5 6 (86218335450390) false = box36647_10_gram53_left := by decide +kernel

private def box36647_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram53_run8 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram53_right : Option (Grid 11) := box36647_10_gram53_rightRows.map Grid.ofRows
private theorem box36647_10_gram53_right_eq : splitChild? row36647Orientation.signs box36647_10_gram53_run8 0 0 5 6 (86218335450390) true = box36647_10_gram53_right := by decide +kernel

private def box36647_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram53_left.bind (run row36647Orientation.signs 8 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021312085a6a465a2654265216595648654))).map Grid.toRows)
private def box36647_10_gram54_run0 : Option (Grid 11) := box36647_10_gram54_run0Rows.map Grid.ofRows
private theorem box36647_10_gram54_run0_eq : (box36647_10_gram53_left.bind (run row36647Orientation.signs 8 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021312085a6a465a2654265216595648654)) = box36647_10_gram54_run0 := by decide +kernel

private def box36647_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram54_run0.bind (run row36647Orientation.signs 8 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021))).map Grid.toRows)
private def box36647_10_gram54_run8 : Option (Grid 11) := box36647_10_gram54_run8Rows.map Grid.ofRows
private theorem box36647_10_gram54_run8_eq : (box36647_10_gram54_run0.bind (run row36647Orientation.signs 8 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021)) = box36647_10_gram54_run8 := by decide +kernel

private def box36647_10_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram54_run8.bind (run row36647Orientation.signs 8 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a6))).map Grid.toRows)
private def box36647_10_gram54_run16 : Option (Grid 11) := box36647_10_gram54_run16Rows.map Grid.ofRows
private theorem box36647_10_gram54_run16_eq : (box36647_10_gram54_run8.bind (run row36647Orientation.signs 8 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a6)) = box36647_10_gram54_run16 := by decide +kernel

private def box36647_10_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram54_run16.bind (run row36647Orientation.signs 8 0x874287328230329872548273749293728742823032977254))).map Grid.toRows)
private def box36647_10_gram54_run24 : Option (Grid 11) := box36647_10_gram54_run24Rows.map Grid.ofRows
private theorem box36647_10_gram54_run24_eq : (box36647_10_gram54_run16.bind (run row36647Orientation.signs 8 0x874287328230329872548273749293728742823032977254)) = box36647_10_gram54_run24 := by decide +kernel

private def box36647_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram54_run24.bind (run row36647Orientation.signs 4 0x8742873282303298))).map Grid.toRows)
private def box36647_10_gram54_run32 : Option (Grid 11) := box36647_10_gram54_run32Rows.map Grid.ofRows
private theorem box36647_10_gram54_run32_eq : (box36647_10_gram54_run24.bind (run row36647Orientation.signs 4 0x8742873282303298)) = box36647_10_gram54_run32 := by decide +kernel

private theorem box36647_10_gram54_run : box36647_10_gram53_left.bind (run row36647Orientation.signs 36 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021312085a6a465a2654265216595648654) = box36647_10_gram54_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021312085a6a465a2654265216595648654 box36647_10_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021 box36647_10_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a6 box36647_10_gram54_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x874287328230329872548273749293728742823032977254 box36647_10_gram54_run24_eq (box36647_10_gram54_run32_eq))))

def box36647_10_gram54 : Tree 11 := .close 36 0x87428732823032987254827374929372874282303297725474928092938290418041321092a682a68165a984a96498648654915440515021312085a6a465a2654265216595648654
private theorem box36647_10_gram54_checked : box36647_10_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram54_run (by decide +kernel)

private def box36647_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram53_right.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021312085a642a6a465a265216586546152))).map Grid.toRows)
private def box36647_10_gram55_run0 : Option (Grid 11) := box36647_10_gram55_run0Rows.map Grid.ofRows
private theorem box36647_10_gram55_run0_eq : (box36647_10_gram53_right.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021312085a642a6a465a265216586546152)) = box36647_10_gram55_run0 := by decide +kernel

private def box36647_10_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram55_run0.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021))).map Grid.toRows)
private def box36647_10_gram55_run8 : Option (Grid 11) := box36647_10_gram55_run8Rows.map Grid.ofRows
private theorem box36647_10_gram55_run8_eq : (box36647_10_gram55_run0.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021)) = box36647_10_gram55_run8 := by decide +kernel

private def box36647_10_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram55_run8.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a698648654725474926052))).map Grid.toRows)
private def box36647_10_gram55_run16 : Option (Grid 11) := box36647_10_gram55_run16Rows.map Grid.ofRows
private theorem box36647_10_gram55_run16_eq : (box36647_10_gram55_run8.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a698648654725474926052)) = box36647_10_gram55_run16 := by decide +kernel

private def box36647_10_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram55_run16.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492))).map Grid.toRows)
private def box36647_10_gram55_run24 : Option (Grid 11) := box36647_10_gram55_run24Rows.map Grid.ofRows
private theorem box36647_10_gram55_run24_eq : (box36647_10_gram55_run16.bind (run row36647Orientation.signs 8 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492)) = box36647_10_gram55_run24 := by decide +kernel

private def box36647_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram55_run24.bind (run row36647Orientation.signs 8 0x95849574985498739573857387537453937243728742534293418230312043858065537432747492534243857254))).map Grid.toRows)
private def box36647_10_gram55_run32 : Option (Grid 11) := box36647_10_gram55_run32Rows.map Grid.ofRows
private theorem box36647_10_gram55_run32_eq : (box36647_10_gram55_run24.bind (run row36647Orientation.signs 8 0x95849574985498739573857387537453937243728742534293418230312043858065537432747492534243857254)) = box36647_10_gram55_run32 := by decide +kernel

private def box36647_10_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram55_run32.bind (run row36647Orientation.signs 8 0x958495749854987395738573875374539372437287425342934182303120))).map Grid.toRows)
private def box36647_10_gram55_run40 : Option (Grid 11) := box36647_10_gram55_run40Rows.map Grid.ofRows
private theorem box36647_10_gram55_run40_eq : (box36647_10_gram55_run32.bind (run row36647Orientation.signs 8 0x958495749854987395738573875374539372437287425342934182303120)) = box36647_10_gram55_run40 := by decide +kernel

private def box36647_10_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram55_run40.bind (run row36647Orientation.signs 7 0x9584957498549873957385738753))).map Grid.toRows)
private def box36647_10_gram55_run48 : Option (Grid 11) := box36647_10_gram55_run48Rows.map Grid.ofRows
private theorem box36647_10_gram55_run48_eq : (box36647_10_gram55_run40.bind (run row36647Orientation.signs 7 0x9584957498549873957385738753)) = box36647_10_gram55_run48 := by decide +kernel

private theorem box36647_10_gram55_run : box36647_10_gram53_right.bind (run row36647Orientation.signs 55 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021312085a642a6a465a265216586546152) = box36647_10_gram55_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021312085a642a6a465a265216586546152 box36647_10_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021 box36647_10_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a698648654725474926052 box36647_10_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492 box36647_10_gram55_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x95849574985498739573857387537453937243728742534293418230312043858065537432747492534243857254 box36647_10_gram55_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x958495749854987395738573875374539372437287425342934182303120 box36647_10_gram55_run40_eq (box36647_10_gram55_run48_eq))))))

def box36647_10_gram55 : Tree 11 := .close 55 0x9584957498549873957385738753745393724372874253429341823031204385806553743274749253424385725491547492539785a69586865472547492938285a682a6986486547254749260525061321085a692a6a984865460525021312085a642a6a465a265216586546152
private theorem box36647_10_gram55_checked : box36647_10_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram55_run (by decide +kernel)

def box36647_10_gram53 : Tree 11 := .split 10 0x85a6865485a6865485a68564216586a486946194 5 6 (86218335450390) box36647_10_gram54 box36647_10_gram55
private theorem box36647_10_gram53_checked : box36647_10_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram53_run box36647_10_gram53_left_eq box36647_10_gram53_right_eq box36647_10_gram54_checked box36647_10_gram55_checked

private def box36647_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram52_right.bind (run row36647Orientation.signs 7 0x3210312032103120216561949864))).map Grid.toRows)
private def box36647_10_gram56_run0 : Option (Grid 11) := box36647_10_gram56_run0Rows.map Grid.ofRows
private theorem box36647_10_gram56_run0_eq : (box36647_10_gram52_right.bind (run row36647Orientation.signs 7 0x3210312032103120216561949864)) = box36647_10_gram56_run0 := by decide +kernel

private theorem box36647_10_gram56_run : box36647_10_gram52_right.bind (run row36647Orientation.signs 7 0x3210312032103120216561949864) = box36647_10_gram56_run0 :=
  box36647_10_gram56_run0_eq

private def box36647_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram56_run0 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram56_left : Option (Grid 11) := box36647_10_gram56_leftRows.map Grid.ofRows
private theorem box36647_10_gram56_left_eq : splitChild? row36647Orientation.signs box36647_10_gram56_run0 0 0 5 6 (86218335450390) false = box36647_10_gram56_left := by decide +kernel

private def box36647_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram56_run0 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram56_right : Option (Grid 11) := box36647_10_gram56_rightRows.map Grid.ofRows
private theorem box36647_10_gram56_right_eq : splitChild? row36647Orientation.signs box36647_10_gram56_run0 0 0 5 6 (86218335450390) true = box36647_10_gram56_right := by decide +kernel

private def box36647_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram56_left.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021a465a265426521659564856491646152))).map Grid.toRows)
private def box36647_10_gram57_run0 : Option (Grid 11) := box36647_10_gram57_run0Rows.map Grid.ofRows
private theorem box36647_10_gram57_run0_eq : (box36647_10_gram56_left.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021a465a265426521659564856491646152)) = box36647_10_gram57_run0 := by decide +kernel

private def box36647_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run0.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021))).map Grid.toRows)
private def box36647_10_gram57_run8 : Option (Grid 11) := box36647_10_gram57_run8Rows.map Grid.ofRows
private theorem box36647_10_gram57_run8_eq : (box36647_10_gram57_run0.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021)) = box36647_10_gram57_run8 := by decide +kernel

private def box36647_10_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run8.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492))).map Grid.toRows)
private def box36647_10_gram57_run16 : Option (Grid 11) := box36647_10_gram57_run16Rows.map Grid.ofRows
private theorem box36647_10_gram57_run16_eq : (box36647_10_gram57_run8.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492)) = box36647_10_gram57_run16 := by decide +kernel

private def box36647_10_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run16.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a0526052874260519041957050977083827380929072407287427083827380928742725482737492874282738742725482737492874272548273749287427254))).map Grid.toRows)
private def box36647_10_gram57_run24 : Option (Grid 11) := box36647_10_gram57_run24Rows.map Grid.ofRows
private theorem box36647_10_gram57_run24_eq : (box36647_10_gram57_run16.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a0526052874260519041957050977083827380929072407287427083827380928742725482737492874282738742725482737492874272548273749287427254)) = box36647_10_gram57_run24 := by decide +kernel

private def box36647_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run24.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a05260528742605190419570509770838273809290724072874270838273809287427254827374928742827387427254))).map Grid.toRows)
private def box36647_10_gram57_run32 : Option (Grid 11) := box36647_10_gram57_run32Rows.map Grid.ofRows
private theorem box36647_10_gram57_run32_eq : (box36647_10_gram57_run24.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a05260528742605190419570509770838273809290724072874270838273809287427254827374928742827387427254)) = box36647_10_gram57_run32 := by decide +kernel

private def box36647_10_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run32.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092))).map Grid.toRows)
private def box36647_10_gram57_run40 : Option (Grid 11) := box36647_10_gram57_run40Rows.map Grid.ofRows
private theorem box36647_10_gram57_run40_eq : (box36647_10_gram57_run32.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092)) = box36647_10_gram57_run40 := by decide +kernel

private def box36647_10_gram57_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run40.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a0526052874260519041957050977083))).map Grid.toRows)
private def box36647_10_gram57_run48 : Option (Grid 11) := box36647_10_gram57_run48Rows.map Grid.ofRows
private theorem box36647_10_gram57_run48_eq : (box36647_10_gram57_run40.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062a0526052874260519041957050977083)) = box36647_10_gram57_run48 := by decide +kernel

private def box36647_10_gram57_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run48.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062))).map Grid.toRows)
private def box36647_10_gram57_run56 : Option (Grid 11) := box36647_10_gram57_run56Rows.map Grid.ofRows
private theorem box36647_10_gram57_run56_eq : (box36647_10_gram57_run48.bind (run row36647Orientation.signs 8 0x80a9a098509774959075708382738073809290725062)) = box36647_10_gram57_run56 := by decide +kernel

private def box36647_10_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_run56.bind (run row36647Orientation.signs 3 0x80a9a0985097))).map Grid.toRows)
private def box36647_10_gram57_run64 : Option (Grid 11) := box36647_10_gram57_run64Rows.map Grid.ofRows
private theorem box36647_10_gram57_run64_eq : (box36647_10_gram57_run56.bind (run row36647Orientation.signs 3 0x80a9a0985097)) = box36647_10_gram57_run64 := by decide +kernel

private theorem box36647_10_gram57_run : box36647_10_gram56_left.bind (run row36647Orientation.signs 67 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021a465a265426521659564856491646152) = box36647_10_gram57_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021a465a265426521659564856491646152 box36647_10_gram57_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021 box36647_10_gram57_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492 box36647_10_gram57_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x80a9a098509774959075708382738073809290725062a0526052874260519041957050977083827380929072407287427083827380928742725482737492874282738742725482737492874272548273749287427254 box36647_10_gram57_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x80a9a098509774959075708382738073809290725062a05260528742605190419570509770838273809290724072874270838273809287427254827374928742827387427254 box36647_10_gram57_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092 box36647_10_gram57_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x80a9a098509774959075708382738073809290725062a0526052874260519041957050977083 box36647_10_gram57_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x80a9a098509774959075708382738073809290725062 box36647_10_gram57_run56_eq (box36647_10_gram57_run64_eq))))))))

private def box36647_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram57_run64 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram57_left : Option (Grid 11) := box36647_10_gram57_leftRows.map Grid.ofRows
private theorem box36647_10_gram57_left_eq : splitChild? row36647Orientation.signs box36647_10_gram57_run64 0 0 4 5 (11066392646450) false = box36647_10_gram57_left := by decide +kernel

private def box36647_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram57_run64 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram57_right : Option (Grid 11) := box36647_10_gram57_rightRows.map Grid.ofRows
private theorem box36647_10_gram57_right_eq : splitChild? row36647Orientation.signs box36647_10_gram57_run64 0 0 4 5 (11066392646450) true = box36647_10_gram57_right := by decide +kernel

private def box36647_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_left.bind (run row36647Orientation.signs 7 0x7065708380737062506260517690))).map Grid.toRows)
private def box36647_10_gram58_run0 : Option (Grid 11) := box36647_10_gram58_run0Rows.map Grid.ofRows
private theorem box36647_10_gram58_run0_eq : (box36647_10_gram57_left.bind (run row36647Orientation.signs 7 0x7065708380737062506260517690)) = box36647_10_gram58_run0 := by decide +kernel

private theorem box36647_10_gram58_run : box36647_10_gram57_left.bind (run row36647Orientation.signs 7 0x7065708380737062506260517690) = box36647_10_gram58_run0 :=
  box36647_10_gram58_run0_eq

def box36647_10_gram58 : Tree 11 := .close 7 0x7065708380737062506260517690
private theorem box36647_10_gram58_checked : box36647_10_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram58_run (by decide +kernel)

private def box36647_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram57_right.bind (run row36647Orientation.signs 8 0x80738742704274514251405121507120))).map Grid.toRows)
private def box36647_10_gram59_run0 : Option (Grid 11) := box36647_10_gram59_run0Rows.map Grid.ofRows
private theorem box36647_10_gram59_run0_eq : (box36647_10_gram57_right.bind (run row36647Orientation.signs 8 0x80738742704274514251405121507120)) = box36647_10_gram59_run0 := by decide +kernel

private theorem box36647_10_gram59_run : box36647_10_gram57_right.bind (run row36647Orientation.signs 8 0x80738742704274514251405121507120) = box36647_10_gram59_run0 :=
  box36647_10_gram59_run0_eq

def box36647_10_gram59 : Tree 11 := .close 8 0x80738742704274514251405121507120
private theorem box36647_10_gram59_checked : box36647_10_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram59_run (by decide +kernel)

def box36647_10_gram57 : Tree 11 := .split 67 0x80a9a098509774959075708382738073809290725062a052605287426051904195705097708382738092907240728742708382738092874272548273749287428273874272548273749287427254827374928742725474927254749282a982a5986472547492904185a692a686a4a984a96440515021a465a265426521659564856491646152 4 5 (11066392646450) box36647_10_gram58 box36647_10_gram59
private theorem box36647_10_gram57_checked : box36647_10_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram57_run box36647_10_gram57_left_eq box36647_10_gram57_right_eq box36647_10_gram58_checked box36647_10_gram59_checked

private def box36647_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram56_right.bind (run row36647Orientation.signs 8 0x605285a692a682a686a4a9845021a465a26542652165819491646152))).map Grid.toRows)
private def box36647_10_gram60_run0 : Option (Grid 11) := box36647_10_gram60_run0Rows.map Grid.ofRows
private theorem box36647_10_gram60_run0_eq : (box36647_10_gram56_right.bind (run row36647Orientation.signs 8 0x605285a692a682a686a4a9845021a465a26542652165819491646152)) = box36647_10_gram60_run0 := by decide +kernel

private def box36647_10_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram60_run0.bind (run row36647Orientation.signs 6 0x605285a692a682a686a4a984))).map Grid.toRows)
private def box36647_10_gram60_run8 : Option (Grid 11) := box36647_10_gram60_run8Rows.map Grid.ofRows
private theorem box36647_10_gram60_run8_eq : (box36647_10_gram60_run0.bind (run row36647Orientation.signs 6 0x605285a692a682a686a4a984)) = box36647_10_gram60_run8 := by decide +kernel

private theorem box36647_10_gram60_run : box36647_10_gram56_right.bind (run row36647Orientation.signs 14 0x605285a692a682a686a4a9845021a465a26542652165819491646152) = box36647_10_gram60_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x605285a692a682a686a4a9845021a465a26542652165819491646152 box36647_10_gram60_run0_eq (box36647_10_gram60_run8_eq)

private def box36647_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram60_run8 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram60_left : Option (Grid 11) := box36647_10_gram60_leftRows.map Grid.ofRows
private theorem box36647_10_gram60_left_eq : splitChild? row36647Orientation.signs box36647_10_gram60_run8 0 0 4 5 (11066392646450) false = box36647_10_gram60_left := by decide +kernel

private def box36647_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram60_run8 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram60_right : Option (Grid 11) := box36647_10_gram60_rightRows.map Grid.ofRows
private theorem box36647_10_gram60_right_eq : splitChild? row36647Orientation.signs box36647_10_gram60_run8 0 0 4 5 (11066392646450) true = box36647_10_gram60_right := by decide +kernel

private def box36647_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram60_left.bind (run row36647Orientation.signs 8 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4a984a964a46542658065605240515041))).map Grid.toRows)
private def box36647_10_gram61_run0 : Option (Grid 11) := box36647_10_gram61_run0Rows.map Grid.ofRows
private theorem box36647_10_gram61_run0_eq : (box36647_10_gram60_left.bind (run row36647Orientation.signs 8 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4a984a964a46542658065605240515041)) = box36647_10_gram61_run0 := by decide +kernel

private def box36647_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram61_run0.bind (run row36647Orientation.signs 8 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4))).map Grid.toRows)
private def box36647_10_gram61_run8 : Option (Grid 11) := box36647_10_gram61_run8Rows.map Grid.ofRows
private theorem box36647_10_gram61_run8_eq : (box36647_10_gram61_run0.bind (run row36647Orientation.signs 8 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4)) = box36647_10_gram61_run8 := by decide +kernel

private def box36647_10_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram61_run8.bind (run row36647Orientation.signs 8 0x8742873282303284725482737492809243728742))).map Grid.toRows)
private def box36647_10_gram61_run16 : Option (Grid 11) := box36647_10_gram61_run16Rows.map Grid.ofRows
private theorem box36647_10_gram61_run16_eq : (box36647_10_gram61_run8.bind (run row36647Orientation.signs 8 0x8742873282303284725482737492809243728742)) = box36647_10_gram61_run16 := by decide +kernel

private def box36647_10_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram61_run16.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_10_gram61_run24 : Option (Grid 11) := box36647_10_gram61_run24Rows.map Grid.ofRows
private theorem box36647_10_gram61_run24_eq : (box36647_10_gram61_run16.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_10_gram61_run24 := by decide +kernel

private theorem box36647_10_gram61_run : box36647_10_gram60_left.bind (run row36647Orientation.signs 26 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4a984a964a46542658065605240515041) = box36647_10_gram61_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4a984a964a46542658065605240515041 box36647_10_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4 box36647_10_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8742873282303284725482737492809243728742 box36647_10_gram61_run16_eq (box36647_10_gram61_run24_eq)))

def box36647_10_gram61 : Tree 11 := .close 26 0x874287328230328472548273749280924372874282a99864725474928061904192a686a4a984a964a46542658065605240515041
private theorem box36647_10_gram61_checked : box36647_10_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram61_run (by decide +kernel)

private def box36647_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram60_right.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230a4654265a16521657254615474924251))).map Grid.toRows)
private def box36647_10_gram62_run0 : Option (Grid 11) := box36647_10_gram62_run0Rows.map Grid.ofRows
private theorem box36647_10_gram62_run0_eq : (box36647_10_gram60_right.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230a4654265a16521657254615474924251)) = box36647_10_gram62_run0 := by decide +kernel

private def box36647_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram62_run0.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230))).map Grid.toRows)
private def box36647_10_gram62_run8 : Option (Grid 11) := box36647_10_gram62_run8Rows.map Grid.ofRows
private theorem box36647_10_gram62_run8_eq : (box36647_10_gram62_run0.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230)) = box36647_10_gram62_run8 := by decide +kernel

private def box36647_10_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram62_run8.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a964986472548273))).map Grid.toRows)
private def box36647_10_gram62_run16 : Option (Grid 11) := box36647_10_gram62_run16Rows.map Grid.ofRows
private theorem box36647_10_gram62_run16_eq : (box36647_10_gram62_run8.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a964986472548273)) = box36647_10_gram62_run16 := by decide +kernel

private def box36647_10_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram62_run16.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092438243729072407298428742312032847254708382737492809243729842874280619041))).map Grid.toRows)
private def box36647_10_gram62_run24 : Option (Grid 11) := box36647_10_gram62_run24Rows.map Grid.ofRows
private theorem box36647_10_gram62_run24_eq : (box36647_10_gram62_run16.bind (run row36647Orientation.signs 8 0x107550747154718370838073814374928092438243729072407298428742312032847254708382737492809243729842874280619041)) = box36647_10_gram62_run24 := by decide +kernel

private def box36647_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram62_run24.bind (run row36647Orientation.signs 8 0x1075507471547183708380738143749280924382437290724072984287423120328472547083))).map Grid.toRows)
private def box36647_10_gram62_run32 : Option (Grid 11) := box36647_10_gram62_run32Rows.map Grid.ofRows
private theorem box36647_10_gram62_run32_eq : (box36647_10_gram62_run24.bind (run row36647Orientation.signs 8 0x1075507471547183708380738143749280924382437290724072984287423120328472547083)) = box36647_10_gram62_run32 := by decide +kernel

private def box36647_10_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram62_run32.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372))).map Grid.toRows)
private def box36647_10_gram62_run40 : Option (Grid 11) := box36647_10_gram62_run40Rows.map Grid.ofRows
private theorem box36647_10_gram62_run40_eq : (box36647_10_gram62_run32.bind (run row36647Orientation.signs 8 0x10755074715471837083807381437492809243824372)) = box36647_10_gram62_run40 := by decide +kernel

private def box36647_10_gram62_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram62_run40.bind (run row36647Orientation.signs 3 0x107550747154))).map Grid.toRows)
private def box36647_10_gram62_run48 : Option (Grid 11) := box36647_10_gram62_run48Rows.map Grid.ofRows
private theorem box36647_10_gram62_run48_eq : (box36647_10_gram62_run40.bind (run row36647Orientation.signs 3 0x107550747154)) = box36647_10_gram62_run48 := by decide +kernel

private theorem box36647_10_gram62_run : box36647_10_gram60_right.bind (run row36647Orientation.signs 51 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230a4654265a16521657254615474924251) = box36647_10_gram62_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230a4654265a16521657254615474924251 box36647_10_gram62_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230 box36647_10_gram62_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a964986472548273 box36647_10_gram62_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x107550747154718370838073814374928092438243729072407298428742312032847254708382737492809243729842874280619041 box36647_10_gram62_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x1075507471547183708380738143749280924382437290724072984287423120328472547083 box36647_10_gram62_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x10755074715471837083807381437492809243824372 box36647_10_gram62_run40_eq (box36647_10_gram62_run48_eq))))))

def box36647_10_gram62 : Tree 11 := .close 51 0x10755074715471837083807381437492809243824372907240729842874231203284725470838273749280924372984287428061904182a992a68065a984a96498647254827374926052874286a15061405150218230a4654265a16521657254615474924251
private theorem box36647_10_gram62_checked : box36647_10_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram62_run (by decide +kernel)

def box36647_10_gram60 : Tree 11 := .split 14 0x605285a692a682a686a4a9845021a465a26542652165819491646152 4 5 (11066392646450) box36647_10_gram61 box36647_10_gram62
private theorem box36647_10_gram60_checked : box36647_10_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram60_run box36647_10_gram60_left_eq box36647_10_gram60_right_eq box36647_10_gram61_checked box36647_10_gram62_checked

def box36647_10_gram56 : Tree 11 := .split 7 0x3210312032103120216561949864 5 6 (86218335450390) box36647_10_gram57 box36647_10_gram60
private theorem box36647_10_gram56_checked : box36647_10_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram56_run box36647_10_gram56_left_eq box36647_10_gram56_right_eq box36647_10_gram57_checked box36647_10_gram60_checked

def box36647_10_gram52 : Tree 11 := .split 6 0x43a8a4659154a45242659564 4 6 (-173895602054987) box36647_10_gram53 box36647_10_gram56
theorem box36647_10_gram52_checked : box36647_10_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram52_run box36647_10_gram52_left_eq box36647_10_gram52_right_eq box36647_10_gram53_checked box36647_10_gram56_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
