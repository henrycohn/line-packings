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
private def box36647_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram5_left.bind (run row36647Orientation.signs 8 0xa452a265426565a242a6a26565a2a4524251a2654265216565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_9_gram6_run0 : Option (Grid 11) := box36647_9_gram6_run0Rows.map Grid.ofRows
private theorem box36647_9_gram6_run0_eq : (box36647_9_gram5_left.bind (run row36647Orientation.signs 8 0xa452a265426565a242a6a26565a2a4524251a2654265216565a221a6a2656194915465a261a5a2659564)) = box36647_9_gram6_run0 := by decide +kernel

private def box36647_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram6_run0.bind (run row36647Orientation.signs 8 0xa452a265426565a242a6a26565a2a4524251a2654265216565a2))).map Grid.toRows)
private def box36647_9_gram6_run8 : Option (Grid 11) := box36647_9_gram6_run8Rows.map Grid.ofRows
private theorem box36647_9_gram6_run8_eq : (box36647_9_gram6_run0.bind (run row36647Orientation.signs 8 0xa452a265426565a242a6a26565a2a4524251a2654265216565a2)) = box36647_9_gram6_run8 := by decide +kernel

private def box36647_9_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram6_run8.bind (run row36647Orientation.signs 5 0xa452a265426565a242a6))).map Grid.toRows)
private def box36647_9_gram6_run16 : Option (Grid 11) := box36647_9_gram6_run16Rows.map Grid.ofRows
private theorem box36647_9_gram6_run16_eq : (box36647_9_gram6_run8.bind (run row36647Orientation.signs 5 0xa452a265426565a242a6)) = box36647_9_gram6_run16 := by decide +kernel

private theorem box36647_9_gram6_run : box36647_9_gram5_left.bind (run row36647Orientation.signs 21 0xa452a265426565a242a6a26565a2a4524251a2654265216565a221a6a2656194915465a261a5a2659564) = box36647_9_gram6_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa452a265426565a242a6a26565a2a4524251a2654265216565a221a6a2656194915465a261a5a2659564 box36647_9_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa452a265426565a242a6a26565a2a4524251a2654265216565a2 box36647_9_gram6_run8_eq (box36647_9_gram6_run16_eq))

private def box36647_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram6_run16 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram6_left : Option (Grid 11) := box36647_9_gram6_leftRows.map Grid.ofRows
private theorem box36647_9_gram6_left_eq : splitChild? row36647Orientation.signs box36647_9_gram6_run16 0 0 4 5 (22478031068008) false = box36647_9_gram6_left := by decide +kernel

private def box36647_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram6_run16 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram6_right : Option (Grid 11) := box36647_9_gram6_rightRows.map Grid.ofRows
private theorem box36647_9_gram6_right_eq : splitChild? row36647Orientation.signs box36647_9_gram6_run16 0 0 4 5 (22478031068008) true = box36647_9_gram6_right := by decide +kernel

private def box36647_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram6_left.bind (run row36647Orientation.signs 4 0xa465915465a29541))).map Grid.toRows)
private def box36647_9_gram7_run0 : Option (Grid 11) := box36647_9_gram7_run0Rows.map Grid.ofRows
private theorem box36647_9_gram7_run0_eq : (box36647_9_gram6_left.bind (run row36647Orientation.signs 4 0xa465915465a29541)) = box36647_9_gram7_run0 := by decide +kernel

private theorem box36647_9_gram7_run : box36647_9_gram6_left.bind (run row36647Orientation.signs 4 0xa465915465a29541) = box36647_9_gram7_run0 :=
  box36647_9_gram7_run0_eq

private def box36647_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram7_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram7_left : Option (Grid 11) := box36647_9_gram7_leftRows.map Grid.ofRows
private theorem box36647_9_gram7_left_eq : splitChild? row36647Orientation.signs box36647_9_gram7_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram7_left := by decide +kernel

private def box36647_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram7_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram7_right : Option (Grid 11) := box36647_9_gram7_rightRows.map Grid.ofRows
private theorem box36647_9_gram7_right_eq : splitChild? row36647Orientation.signs box36647_9_gram7_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram7_right := by decide +kernel

private def box36647_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram7_left.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a48694619495646154))).map Grid.toRows)
private def box36647_9_gram8_run0 : Option (Grid 11) := box36647_9_gram8_run0Rows.map Grid.ofRows
private theorem box36647_9_gram8_run0_eq : (box36647_9_gram7_left.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a48694619495646154)) = box36647_9_gram8_run0 := by decide +kernel

private def box36647_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram8_run0.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495))).map Grid.toRows)
private def box36647_9_gram8_run8 : Option (Grid 11) := box36647_9_gram8_run8Rows.map Grid.ofRows
private theorem box36647_9_gram8_run8_eq : (box36647_9_gram8_run0.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495)) = box36647_9_gram8_run8 := by decide +kernel

private def box36647_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram8_run8.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a682a6a984a964))).map Grid.toRows)
private def box36647_9_gram8_run16 : Option (Grid 11) := box36647_9_gram8_run16Rows.map Grid.ofRows
private theorem box36647_9_gram8_run16_eq : (box36647_9_gram8_run8.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a682a6a984a964)) = box36647_9_gram8_run16 := by decide +kernel

private def box36647_9_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram8_run16.bind (run row36647Orientation.signs 5 0x52105097708380738792))).map Grid.toRows)
private def box36647_9_gram8_run24 : Option (Grid 11) := box36647_9_gram8_run24Rows.map Grid.ofRows
private theorem box36647_9_gram8_run24_eq : (box36647_9_gram8_run16.bind (run row36647Orientation.signs 5 0x52105097708380738792)) = box36647_9_gram8_run24 := by decide +kernel

private theorem box36647_9_gram8_run : box36647_9_gram7_left.bind (run row36647Orientation.signs 29 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a48694619495646154) = box36647_9_gram8_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a48694619495646154 box36647_9_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495 box36647_9_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5210509770838073879280929842904182a992a682a6a984a964 box36647_9_gram8_run16_eq (box36647_9_gram8_run24_eq)))

def box36647_9_gram8 : Tree 11 := .close 29 0x5210509770838073879280929842904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a48694619495646154
private theorem box36647_9_gram8_checked : box36647_9_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram8_run (by decide +kernel)

private def box36647_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram7_right.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a9647254915460524051502182a57495a46542652165619495648564))).map Grid.toRows)
private def box36647_9_gram9_run0 : Option (Grid 11) := box36647_9_gram9_run0Rows.map Grid.ofRows
private theorem box36647_9_gram9_run0_eq : (box36647_9_gram7_right.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a9647254915460524051502182a57495a46542652165619495648564)) = box36647_9_gram9_run0 := by decide +kernel

private def box36647_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram9_run0.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a96472549154605240515021))).map Grid.toRows)
private def box36647_9_gram9_run8 : Option (Grid 11) := box36647_9_gram9_run8Rows.map Grid.ofRows
private theorem box36647_9_gram9_run8_eq : (box36647_9_gram9_run0.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a96472549154605240515021)) = box36647_9_gram9_run8 := by decide +kernel

private def box36647_9_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram9_run8.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a6))).map Grid.toRows)
private def box36647_9_gram9_run16 : Option (Grid 11) := box36647_9_gram9_run16Rows.map Grid.ofRows
private theorem box36647_9_gram9_run16_eq : (box36647_9_gram9_run8.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a6)) = box36647_9_gram9_run16 := by decide +kernel

private def box36647_9_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram9_run16.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a97496))).map Grid.toRows)
private def box36647_9_gram9_run24 : Option (Grid 11) := box36647_9_gram9_run24Rows.map Grid.ofRows
private theorem box36647_9_gram9_run24_eq : (box36647_9_gram9_run16.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a974969276765472547083827376927492874280a97496)) = box36647_9_gram9_run24 := by decide +kernel

private def box36647_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram9_run24.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a9749692767654))).map Grid.toRows)
private def box36647_9_gram9_run32 : Option (Grid 11) := box36647_9_gram9_run32Rows.map Grid.ofRows
private theorem box36647_9_gram9_run32_eq : (box36647_9_gram9_run24.bind (run row36647Orientation.signs 8 0x605260515097708380738072874282a9749692767654)) = box36647_9_gram9_run32 := by decide +kernel

private def box36647_9_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram9_run32.bind (run row36647Orientation.signs 3 0x605260515097))).map Grid.toRows)
private def box36647_9_gram9_run40 : Option (Grid 11) := box36647_9_gram9_run40Rows.map Grid.ofRows
private theorem box36647_9_gram9_run40_eq : (box36647_9_gram9_run32.bind (run row36647Orientation.signs 3 0x605260515097)) = box36647_9_gram9_run40 := by decide +kernel

private theorem box36647_9_gram9_run : box36647_9_gram7_right.bind (run row36647Orientation.signs 43 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a9647254915460524051502182a57495a46542652165619495648564) = box36647_9_gram9_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a9647254915460524051502182a57495a46542652165619495648564 box36647_9_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a96472549154605240515021 box36647_9_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a6 box36647_9_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x605260515097708380738072874282a974969276765472547083827376927492874280a97496 box36647_9_gram9_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x605260515097708380738072874282a9749692767654 box36647_9_gram9_run32_eq (box36647_9_gram9_run40_eq)))))

def box36647_9_gram9 : Tree 11 := .close 43 0x605260515097708380738072874282a974969276765472547083827376927492874280a9749698647654725476927492a062904192a686a4a984a9647254915460524051502182a57495a46542652165619495648564
private theorem box36647_9_gram9_checked : box36647_9_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram9_run (by decide +kernel)

def box36647_9_gram7 : Tree 11 := .split 4 0xa465915465a29541 4 6 (-173368048372835) box36647_9_gram8 box36647_9_gram9
private theorem box36647_9_gram7_checked : box36647_9_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram7_run box36647_9_gram7_left_eq box36647_9_gram7_right_eq box36647_9_gram8_checked box36647_9_gram9_checked

private def box36647_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram6_right.bind (run row36647Orientation.signs 5 0x9154a465956465a24251))).map Grid.toRows)
private def box36647_9_gram10_run0 : Option (Grid 11) := box36647_9_gram10_run0Rows.map Grid.ofRows
private theorem box36647_9_gram10_run0_eq : (box36647_9_gram6_right.bind (run row36647Orientation.signs 5 0x9154a465956465a24251)) = box36647_9_gram10_run0 := by decide +kernel

private theorem box36647_9_gram10_run : box36647_9_gram6_right.bind (run row36647Orientation.signs 5 0x9154a465956465a24251) = box36647_9_gram10_run0 :=
  box36647_9_gram10_run0_eq

private def box36647_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram10_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram10_left : Option (Grid 11) := box36647_9_gram10_leftRows.map Grid.ofRows
private theorem box36647_9_gram10_left_eq : splitChild? row36647Orientation.signs box36647_9_gram10_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram10_left := by decide +kernel

private def box36647_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram10_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram10_right : Option (Grid 11) := box36647_9_gram10_rightRows.map Grid.ofRows
private theorem box36647_9_gram10_right_eq : splitChild? row36647Orientation.signs box36647_9_gram10_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram10_right := by decide +kernel

private def box36647_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram10_left.bind (run row36647Orientation.signs 8 0x32103120749286a4925450217495a46542652165869461949564))).map Grid.toRows)
private def box36647_9_gram11_run0 : Option (Grid 11) := box36647_9_gram11_run0Rows.map Grid.ofRows
private theorem box36647_9_gram11_run0_eq : (box36647_9_gram10_left.bind (run row36647Orientation.signs 8 0x32103120749286a4925450217495a46542652165869461949564)) = box36647_9_gram11_run0 := by decide +kernel

private def box36647_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram11_run0.bind (run row36647Orientation.signs 5 0x32103120749286a49254))).map Grid.toRows)
private def box36647_9_gram11_run8 : Option (Grid 11) := box36647_9_gram11_run8Rows.map Grid.ofRows
private theorem box36647_9_gram11_run8_eq : (box36647_9_gram11_run0.bind (run row36647Orientation.signs 5 0x32103120749286a49254)) = box36647_9_gram11_run8 := by decide +kernel

private theorem box36647_9_gram11_run : box36647_9_gram10_left.bind (run row36647Orientation.signs 13 0x32103120749286a4925450217495a46542652165869461949564) = box36647_9_gram11_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x32103120749286a4925450217495a46542652165869461949564 box36647_9_gram11_run0_eq (box36647_9_gram11_run8_eq)

private def box36647_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram11_run8 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram11_left : Option (Grid 11) := box36647_9_gram11_leftRows.map Grid.ofRows
private theorem box36647_9_gram11_left_eq : splitChild? row36647Orientation.signs box36647_9_gram11_run8 0 0 4 5 (35052199176743) false = box36647_9_gram11_left := by decide +kernel

private def box36647_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram11_run8 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram11_right : Option (Grid 11) := box36647_9_gram11_rightRows.map Grid.ofRows
private theorem box36647_9_gram11_right_eq : splitChild? row36647Orientation.signs box36647_9_gram11_run8 0 0 4 5 (35052199176743) true = box36647_9_gram11_right := by decide +kernel

private def box36647_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram11_left.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154749285a6a46542659564925472544051))).map Grid.toRows)
private def box36647_9_gram12_run0 : Option (Grid 11) := box36647_9_gram12_run0Rows.map Grid.ofRows
private theorem box36647_9_gram12_run0_eq : (box36647_9_gram11_left.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154749285a6a46542659564925472544051)) = box36647_9_gram12_run0 := by decide +kernel

private def box36647_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram12_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154))).map Grid.toRows)
private def box36647_9_gram12_run8 : Option (Grid 11) := box36647_9_gram12_run8Rows.map Grid.ofRows
private theorem box36647_9_gram12_run8_eq : (box36647_9_gram12_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154)) = box36647_9_gram12_run8 := by decide +kernel

private def box36647_9_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram12_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a6927676948654765472548273749287429041))).map Grid.toRows)
private def box36647_9_gram12_run16 : Option (Grid 11) := box36647_9_gram12_run16Rows.map Grid.ofRows
private theorem box36647_9_gram12_run16_eq : (box36647_9_gram12_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a6927676948654765472548273749287429041)) = box36647_9_gram12_run16 := by decide +kernel

private def box36647_9_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram12_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a69276))).map Grid.toRows)
private def box36647_9_gram12_run24 : Option (Grid 11) := box36647_9_gram12_run24Rows.map Grid.ofRows
private theorem box36647_9_gram12_run24_eq : (box36647_9_gram12_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929842874282a69276)) = box36647_9_gram12_run24 := by decide +kernel

private def box36647_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram12_run24.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_9_gram12_run32 : Option (Grid 11) := box36647_9_gram12_run32Rows.map Grid.ofRows
private theorem box36647_9_gram12_run32_eq : (box36647_9_gram12_run24.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_9_gram12_run32 := by decide +kernel

private theorem box36647_9_gram12_run : box36647_9_gram11_left.bind (run row36647Orientation.signs 35 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154749285a6a46542659564925472544051) = box36647_9_gram12_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154749285a6a46542659564925472544051 box36647_9_gram12_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154 box36647_9_gram12_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x72107254715470838073749280929842874282a6927676948654765472548273749287429041 box36647_9_gram12_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x72107254715470838073749280929842874282a69276 box36647_9_gram12_run24_eq (box36647_9_gram12_run32_eq))))

def box36647_9_gram12 : Tree 11 := .close 35 0x72107254715470838073749280929842874282a692767694865476547254827374928742904185a692a682a6a984a964865472549154749285a6a46542659564925472544051
private theorem box36647_9_gram12_checked : box36647_9_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram12_run (by decide +kernel)

private def box36647_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram11_right.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a062605240515021a4654265a1652165956492546154))).map Grid.toRows)
private def box36647_9_gram13_run0 : Option (Grid 11) := box36647_9_gram13_run0Rows.map Grid.ofRows
private theorem box36647_9_gram13_run0_eq : (box36647_9_gram11_right.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a062605240515021a4654265a1652165956492546154)) = box36647_9_gram13_run0 := by decide +kernel

private def box36647_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run0.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a06260524051))).map Grid.toRows)
private def box36647_9_gram13_run8 : Option (Grid 11) := box36647_9_gram13_run8Rows.map Grid.ofRows
private theorem box36647_9_gram13_run8_eq : (box36647_9_gram13_run0.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a06260524051)) = box36647_9_gram13_run8 := by decide +kernel

private def box36647_9_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run8.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4))).map Grid.toRows)
private def box36647_9_gram13_run16 : Option (Grid 11) := box36647_9_gram13_run16Rows.map Grid.ofRows
private theorem box36647_9_gram13_run16_eq : (box36647_9_gram13_run8.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4)) = box36647_9_gram13_run16 := by decide +kernel

private def box36647_9_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run16.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a9))).map Grid.toRows)
private def box36647_9_gram13_run24 : Option (Grid 11) := box36647_9_gram13_run24Rows.map Grid.ofRows
private theorem box36647_9_gram13_run24_eq : (box36647_9_gram13_run16.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a9)) = box36647_9_gram13_run24 := by decide +kernel

private def box36647_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run24.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a765765472547154708382737492))).map Grid.toRows)
private def box36647_9_gram13_run32 : Option (Grid 11) := box36647_9_gram13_run32Rows.map Grid.ofRows
private theorem box36647_9_gram13_run32_eq : (box36647_9_gram13_run24.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a765765472547154708382737492)) = box36647_9_gram13_run32 := by decide +kernel

private def box36647_9_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run32.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a751))).map Grid.toRows)
private def box36647_9_gram13_run40 : Option (Grid 11) := box36647_9_gram13_run40Rows.map Grid.ofRows
private theorem box36647_9_gram13_run40_eq : (box36647_9_gram13_run32.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a751)) = box36647_9_gram13_run40 := by decide +kernel

private def box36647_9_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run40.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a098725471547083))).map Grid.toRows)
private def box36647_9_gram13_run48 : Option (Grid 11) := box36647_9_gram13_run48Rows.map Grid.ofRows
private theorem box36647_9_gram13_run48_eq : (box36647_9_gram13_run40.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a098725471547083)) = box36647_9_gram13_run48 := by decide +kernel

private def box36647_9_gram13_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run48.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a1))).map Grid.toRows)
private def box36647_9_gram13_run56 : Option (Grid 11) := box36647_9_gram13_run56Rows.map Grid.ofRows
private theorem box36647_9_gram13_run56_eq : (box36647_9_gram13_run48.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a1)) = box36647_9_gram13_run56 := by decide +kernel

private def box36647_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run56.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098))).map Grid.toRows)
private def box36647_9_gram13_run64 : Option (Grid 11) := box36647_9_gram13_run64Rows.map Grid.ofRows
private theorem box36647_9_gram13_run64_eq : (box36647_9_gram13_run56.bind (run row36647Orientation.signs 8 0x8073874270a1804181a0827080a940a8a098)) = box36647_9_gram13_run64 := by decide +kernel

private def box36647_9_gram13_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram13_run64.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_9_gram13_run72 : Option (Grid 11) := box36647_9_gram13_run72Rows.map Grid.ofRows
private theorem box36647_9_gram13_run72_eq : (box36647_9_gram13_run64.bind (run row36647Orientation.signs 1 0x8073)) = box36647_9_gram13_run72 := by decide +kernel

private theorem box36647_9_gram13_run : box36647_9_gram11_right.bind (run row36647Orientation.signs 73 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a062605240515021a4654265a1652165956492546154) = box36647_9_gram13_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a062605240515021a4654265a1652165956492546154 box36647_9_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a06260524051 box36647_9_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4 box36647_9_gram13_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a9 box36647_9_gram13_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a765765472547154708382737492 box36647_9_gram13_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a751 box36647_9_gram13_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a098725471547083 box36647_9_gram13_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a1 box36647_9_gram13_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x8073874270a1804181a0827080a940a8a098 box36647_9_gram13_run64_eq (box36647_9_gram13_run72_eq)))))))))

def box36647_9_gram13 : Tree 11 := .close 73 0x8073874270a1804181a0827080a940a8a098708380739072a06260529842874290a170a160a150a180a9a09872547154708382738073749290729842874270a1a75180a9a76576547254715470838273749298428742725482737492874282a980a998647254749290a1904182a681a686a4a9649254725491547492a062605240515021a4654265a1652165956492546154
private theorem box36647_9_gram13_checked : box36647_9_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram13_run (by decide +kernel)

def box36647_9_gram11 : Tree 11 := .split 13 0x32103120749286a4925450217495a46542652165869461949564 4 5 (35052199176743) box36647_9_gram12 box36647_9_gram13
private theorem box36647_9_gram11_checked : box36647_9_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram11_run box36647_9_gram11_left_eq box36647_9_gram11_right_eq box36647_9_gram12_checked box36647_9_gram13_checked

private def box36647_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram10_right.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a4654265216586a481946194986495649164))).map Grid.toRows)
private def box36647_9_gram14_run0 : Option (Grid 11) := box36647_9_gram14_run0Rows.map Grid.ofRows
private theorem box36647_9_gram14_run0_eq : (box36647_9_gram10_right.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a4654265216586a481946194986495649164)) = box36647_9_gram14_run0 := by decide +kernel

private def box36647_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_run0.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a465))).map Grid.toRows)
private def box36647_9_gram14_run8 : Option (Grid 11) := box36647_9_gram14_run8Rows.map Grid.ofRows
private theorem box36647_9_gram14_run8_eq : (box36647_9_gram14_run0.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a465)) = box36647_9_gram14_run8 := by decide +kernel

private def box36647_9_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_run8.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254))).map Grid.toRows)
private def box36647_9_gram14_run16 : Option (Grid 11) := box36647_9_gram14_run16Rows.map Grid.ofRows
private theorem box36647_9_gram14_run16_eq : (box36647_9_gram14_run8.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254)) = box36647_9_gram14_run16 := by decide +kernel

private def box36647_9_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_run16.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a3847654725476924372749676547254769287423120321074967654725476927492))).map Grid.toRows)
private def box36647_9_gram14_run24 : Option (Grid 11) := box36647_9_gram14_run24Rows.map Grid.ofRows
private theorem box36647_9_gram14_run24_eq : (box36647_9_gram14_run16.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a3847654725476924372749676547254769287423120321074967654725476927492)) = box36647_9_gram14_run24 := by decide +kernel

private def box36647_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_run24.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a38476547254769243727496765472547692))).map Grid.toRows)
private def box36647_9_gram14_run32 : Option (Grid 11) := box36647_9_gram14_run32Rows.map Grid.ofRows
private theorem box36647_9_gram14_run32_eq : (box36647_9_gram14_run24.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a38476547254769243727496765472547692)) = box36647_9_gram14_run32 := by decide +kernel

private def box36647_9_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_run32.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384))).map Grid.toRows)
private def box36647_9_gram14_run40 : Option (Grid 11) := box36647_9_gram14_run40Rows.map Grid.ofRows
private theorem box36647_9_gram14_run40_eq : (box36647_9_gram14_run32.bind (run row36647Orientation.signs 8 0x80a974967654725482737692a0623210749676547254769243a87496a384)) = box36647_9_gram14_run40 := by decide +kernel

private def box36647_9_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_run40.bind (run row36647Orientation.signs 7 0x80a974967654725482737692a062))).map Grid.toRows)
private def box36647_9_gram14_run48 : Option (Grid 11) := box36647_9_gram14_run48Rows.map Grid.ofRows
private theorem box36647_9_gram14_run48_eq : (box36647_9_gram14_run40.bind (run row36647Orientation.signs 7 0x80a974967654725482737692a062)) = box36647_9_gram14_run48 := by decide +kernel

private theorem box36647_9_gram14_run : box36647_9_gram10_right.bind (run row36647Orientation.signs 55 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a4654265216586a481946194986495649164) = box36647_9_gram14_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a4654265216586a481946194986495649164 box36647_9_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a465 box36647_9_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254 box36647_9_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x80a974967654725482737692a0623210749676547254769243a87496a3847654725476924372749676547254769287423120321074967654725476927492 box36647_9_gram14_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x80a974967654725482737692a0623210749676547254769243a87496a38476547254769243727496765472547692 box36647_9_gram14_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x80a974967654725482737692a0623210749676547254769243a87496a384 box36647_9_gram14_run40_eq (box36647_9_gram14_run48_eq))))))

private def box36647_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram14_run48 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram14_left : Option (Grid 11) := box36647_9_gram14_leftRows.map Grid.ofRows
private theorem box36647_9_gram14_left_eq : splitChild? row36647Orientation.signs box36647_9_gram14_run48 0 0 4 5 (35052199176743) false = box36647_9_gram14_left := by decide +kernel

private def box36647_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram14_run48 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram14_right : Option (Grid 11) := box36647_9_gram14_rightRows.map Grid.ofRows
private theorem box36647_9_gram14_right_eq : splitChild? row36647Orientation.signs box36647_9_gram14_run48 0 0 4 5 (35052199176743) true = box36647_9_gram14_right := by decide +kernel

private def box36647_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_left.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a964956476549254725471546154827376924372a45287424251))).map Grid.toRows)
private def box36647_9_gram15_run0 : Option (Grid 11) := box36647_9_gram15_run0Rows.map Grid.ofRows
private theorem box36647_9_gram15_run0_eq : (box36647_9_gram14_left.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a964956476549254725471546154827376924372a45287424251)) = box36647_9_gram15_run0 := by decide +kernel

private def box36647_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram15_run0.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a9649564765492547254))).map Grid.toRows)
private def box36647_9_gram15_run8 : Option (Grid 11) := box36647_9_gram15_run8Rows.map Grid.ofRows
private theorem box36647_9_gram15_run8_eq : (box36647_9_gram15_run0.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a9649564765492547254)) = box36647_9_gram15_run8 := by decide +kernel

private def box36647_9_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram15_run8.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a465))).map Grid.toRows)
private def box36647_9_gram15_run16 : Option (Grid 11) := box36647_9_gram15_run16Rows.map Grid.ofRows
private theorem box36647_9_gram15_run16_eq : (box36647_9_gram15_run8.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a465)) = box36647_9_gram15_run16 := by decide +kernel

private def box36647_9_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram15_run16.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a964986476549254725471547492))).map Grid.toRows)
private def box36647_9_gram15_run24 : Option (Grid 11) := box36647_9_gram15_run24Rows.map Grid.ofRows
private theorem box36647_9_gram15_run24_eq : (box36647_9_gram15_run16.bind (run row36647Orientation.signs 8 0x8732321082a931a7a765a384a964986476549254725471547492)) = box36647_9_gram15_run24 := by decide +kernel

private def box36647_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram15_run24.bind (run row36647Orientation.signs 5 0x8732321082a931a7a765))).map Grid.toRows)
private def box36647_9_gram15_run32 : Option (Grid 11) := box36647_9_gram15_run32Rows.map Grid.ofRows
private theorem box36647_9_gram15_run32_eq : (box36647_9_gram15_run24.bind (run row36647Orientation.signs 5 0x8732321082a931a7a765)) = box36647_9_gram15_run32 := by decide +kernel

private theorem box36647_9_gram15_run : box36647_9_gram14_left.bind (run row36647Orientation.signs 37 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a964956476549254725471546154827376924372a45287424251) = box36647_9_gram15_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a964956476549254725471546154827376924372a45287424251 box36647_9_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a9649564765492547254 box36647_9_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a465 box36647_9_gram15_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x8732321082a931a7a765a384a964986476549254725471547492 box36647_9_gram15_run24_eq (box36647_9_gram15_run32_eq))))

def box36647_9_gram15 : Tree 11 := .close 37 0x8732321082a931a7a765a384a9649864765492547254715474924372874286a1a75182a943a87496a4654265a165a384a964956476549254725471546154827376924372a45287424251
private theorem box36647_9_gram15_checked : box36647_9_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram15_run (by decide +kernel)

private def box36647_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram14_right.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a964926476549254725471546154708382737492a45287424251))).map Grid.toRows)
private def box36647_9_gram16_run0 : Option (Grid 11) := box36647_9_gram16_run0Rows.map Grid.ofRows
private theorem box36647_9_gram16_run0_eq : (box36647_9_gram14_right.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a964926476549254725471546154708382737492a45287424251)) = box36647_9_gram16_run0 := by decide +kernel

private def box36647_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram16_run0.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a9649264765492547254))).map Grid.toRows)
private def box36647_9_gram16_run8 : Option (Grid 11) := box36647_9_gram16_run8Rows.map Grid.ofRows
private theorem box36647_9_gram16_run8_eq : (box36647_9_gram16_run0.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a9649264765492547254)) = box36647_9_gram16_run8 := by decide +kernel

private def box36647_9_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram16_run8.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a465))).map Grid.toRows)
private def box36647_9_gram16_run16 : Option (Grid 11) := box36647_9_gram16_run16Rows.map Grid.ofRows
private theorem box36647_9_gram16_run16_eq : (box36647_9_gram16_run8.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a465)) = box36647_9_gram16_run16 := by decide +kernel

private def box36647_9_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram16_run16.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a4526052984287428542))).map Grid.toRows)
private def box36647_9_gram16_run24 : Option (Grid 11) := box36647_9_gram16_run24Rows.map Grid.ofRows
private theorem box36647_9_gram16_run24_eq : (box36647_9_gram16_run16.bind (run row36647Orientation.signs 8 0x50a8a098a964807380929072a062a4526052984287428542)) = box36647_9_gram16_run24 := by decide +kernel

private def box36647_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram16_run24.bind (run row36647Orientation.signs 4 0x50a8a098a9648073))).map Grid.toRows)
private def box36647_9_gram16_run32 : Option (Grid 11) := box36647_9_gram16_run32Rows.map Grid.ofRows
private theorem box36647_9_gram16_run32_eq : (box36647_9_gram16_run24.bind (run row36647Orientation.signs 4 0x50a8a098a9648073)) = box36647_9_gram16_run32 := by decide +kernel

private theorem box36647_9_gram16_run : box36647_9_gram14_right.bind (run row36647Orientation.signs 36 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a964926476549254725471546154708382737492a45287424251) = box36647_9_gram16_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a964926476549254725471546154708382737492a45287424251 box36647_9_gram16_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a9649264765492547254 box36647_9_gram16_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a465 box36647_9_gram16_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x50a8a098a964807380929072a062a4526052984287428542 box36647_9_gram16_run24_eq (box36647_9_gram16_run32_eq))))

def box36647_9_gram16 : Tree 11 := .close 36 0x50a8a098a964807380929072a062a452605298428742854270a16051a021502182a971a5a765a4654265a1652165a964926476549254725471546154708382737492a45287424251
private theorem box36647_9_gram16_checked : box36647_9_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram16_run (by decide +kernel)

def box36647_9_gram14 : Tree 11 := .split 55 0x80a974967654725482737692a0623210749676547254769243a87496a384765472547692437274967654725476928742312032107496765472547692749290413120321082a982a6a96498649254605286a1605140515021312043a8a4654265216586a481946194986495649164 4 5 (35052199176743) box36647_9_gram15 box36647_9_gram16
private theorem box36647_9_gram14_checked : box36647_9_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram14_run box36647_9_gram14_left_eq box36647_9_gram14_right_eq box36647_9_gram15_checked box36647_9_gram16_checked

def box36647_9_gram10 : Tree 11 := .split 5 0x9154a465956465a24251 4 6 (-173368048372835) box36647_9_gram11 box36647_9_gram14
private theorem box36647_9_gram10_checked : box36647_9_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram10_run box36647_9_gram10_left_eq box36647_9_gram10_right_eq box36647_9_gram11_checked box36647_9_gram14_checked

def box36647_9_gram6 : Tree 11 := .split 21 0xa452a265426565a242a6a26565a2a4524251a2654265216565a221a6a2656194915465a261a5a2659564 4 5 (22478031068008) box36647_9_gram7 box36647_9_gram10
theorem box36647_9_gram6_checked : box36647_9_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram6_run box36647_9_gram6_left_eq box36647_9_gram6_right_eq box36647_9_gram7_checked box36647_9_gram10_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
