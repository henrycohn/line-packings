module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram385_run : box36647_7_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram1_right

private def box36647_7_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram1_right 0 0 5 6 (96285739566504) false).map Grid.toRows)
private def box36647_7_gram385_left : Option (Grid 11) := box36647_7_gram385_leftRows.map Grid.ofRows
private theorem box36647_7_gram385_left_eq : splitChild? row36647Orientation.signs box36647_7_gram1_right 0 0 5 6 (96285739566504) false = box36647_7_gram385_left := by decide +kernel

private def box36647_7_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram1_right 0 0 5 6 (96285739566504) true).map Grid.toRows)
private def box36647_7_gram385_right : Option (Grid 11) := box36647_7_gram385_rightRows.map Grid.ofRows
private theorem box36647_7_gram385_right_eq : splitChild? row36647Orientation.signs box36647_7_gram1_right 0 0 5 6 (96285739566504) true = box36647_7_gram385_right := by decide +kernel

private def box36647_7_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram385_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_7_gram386_run0 : Option (Grid 11) := box36647_7_gram386_run0Rows.map Grid.ofRows
private theorem box36647_7_gram386_run0_eq : (box36647_7_gram385_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_7_gram386_run0 := by decide +kernel

private theorem box36647_7_gram386_run : box36647_7_gram385_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_7_gram386_run0 :=
  box36647_7_gram386_run0_eq

private def box36647_7_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram386_run0 0 0 4 6 (-45600282120600) false).map Grid.toRows)
private def box36647_7_gram386_left : Option (Grid 11) := box36647_7_gram386_leftRows.map Grid.ofRows
private theorem box36647_7_gram386_left_eq : splitChild? row36647Orientation.signs box36647_7_gram386_run0 0 0 4 6 (-45600282120600) false = box36647_7_gram386_left := by decide +kernel

private def box36647_7_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram386_run0 0 0 4 6 (-45600282120600) true).map Grid.toRows)
private def box36647_7_gram386_right : Option (Grid 11) := box36647_7_gram386_rightRows.map Grid.ofRows
private theorem box36647_7_gram386_right_eq : splitChild? row36647Orientation.signs box36647_7_gram386_run0 0 0 4 6 (-45600282120600) true = box36647_7_gram386_right := by decide +kernel

private theorem box36647_7_gram387_run : box36647_7_gram386_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram386_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram386_left

private def box36647_7_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram386_left 0 0 4 5 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram387_left : Option (Grid 11) := box36647_7_gram387_leftRows.map Grid.ofRows
private theorem box36647_7_gram387_left_eq : splitChild? row36647Orientation.signs box36647_7_gram386_left 0 0 4 5 (45600282120599) false = box36647_7_gram387_left := by decide +kernel

private def box36647_7_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram386_left 0 0 4 5 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram387_right : Option (Grid 11) := box36647_7_gram387_rightRows.map Grid.ofRows
private theorem box36647_7_gram387_right_eq : splitChild? row36647Orientation.signs box36647_7_gram386_left 0 0 4 5 (45600282120599) true = box36647_7_gram387_right := by decide +kernel

private def box36647_7_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram387_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_7_gram388_run0 : Option (Grid 11) := box36647_7_gram388_run0Rows.map Grid.ofRows
private theorem box36647_7_gram388_run0_eq : (box36647_7_gram387_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_7_gram388_run0 := by decide +kernel

private theorem box36647_7_gram388_run : box36647_7_gram387_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_7_gram388_run0 :=
  box36647_7_gram388_run0_eq

private def box36647_7_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram388_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram388_left : Option (Grid 11) := box36647_7_gram388_leftRows.map Grid.ofRows
private theorem box36647_7_gram388_left_eq : splitChild? row36647Orientation.signs box36647_7_gram388_run0 0 0 5 6 (45600282120599) false = box36647_7_gram388_left := by decide +kernel

private def box36647_7_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram388_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram388_right : Option (Grid 11) := box36647_7_gram388_rightRows.map Grid.ofRows
private theorem box36647_7_gram388_right_eq : splitChild? row36647Orientation.signs box36647_7_gram388_run0 0 0 5 6 (45600282120599) true = box36647_7_gram388_right := by decide +kernel

private def box36647_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram388_left.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564915465a2a461546161a5a465a2659564))).map Grid.toRows)
private def box36647_7_gram389_run0 : Option (Grid 11) := box36647_7_gram389_run0Rows.map Grid.ofRows
private theorem box36647_7_gram389_run0_eq : (box36647_7_gram388_left.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564915465a2a461546161a5a465a2659564)) = box36647_7_gram389_run0 := by decide +kernel

private def box36647_7_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run0.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564))).map Grid.toRows)
private def box36647_7_gram389_run8 : Option (Grid 11) := box36647_7_gram389_run8Rows.map Grid.ofRows
private theorem box36647_7_gram389_run8_eq : (box36647_7_gram389_run0.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564)) = box36647_7_gram389_run8 := by decide +kernel

private def box36647_7_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run8.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a6))).map Grid.toRows)
private def box36647_7_gram389_run16 : Option (Grid 11) := box36647_7_gram389_run16Rows.map Grid.ofRows
private theorem box36647_7_gram389_run16_eq : (box36647_7_gram389_run8.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a6)) = box36647_7_gram389_run16 := by decide +kernel

private def box36647_7_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run16.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a96485649164))).map Grid.toRows)
private def box36647_7_gram389_run24 : Option (Grid 11) := box36647_7_gram389_run24Rows.map Grid.ofRows
private theorem box36647_7_gram389_run24_eq : (box36647_7_gram389_run16.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a96485649164)) = box36647_7_gram389_run24 := by decide +kernel

private def box36647_7_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run24.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5))).map Grid.toRows)
private def box36647_7_gram389_run32 : Option (Grid 11) := box36647_7_gram389_run32Rows.map Grid.ofRows
private theorem box36647_7_gram389_run32_eq : (box36647_7_gram389_run24.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5)) = box36647_7_gram389_run32 := by decide +kernel

private def box36647_7_gram389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run32.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a452))).map Grid.toRows)
private def box36647_7_gram389_run40 : Option (Grid 11) := box36647_7_gram389_run40Rows.map Grid.ofRows
private theorem box36647_7_gram389_run40_eq : (box36647_7_gram389_run32.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a452)) = box36647_7_gram389_run40 := by decide +kernel

private def box36647_7_gram389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run40.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a5))).map Grid.toRows)
private def box36647_7_gram389_run48 : Option (Grid 11) := box36647_7_gram389_run48Rows.map Grid.ofRows
private theorem box36647_7_gram389_run48_eq : (box36647_7_gram389_run40.bind (run row36647Orientation.signs 8 0x906260529041927050977296765460547083879274928062506298424021421092a686a5)) = box36647_7_gram389_run48 := by decide +kernel

private def box36647_7_gram389_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run48.bind (run row36647Orientation.signs 8 0x9062605290419270509772967654605470838792))).map Grid.toRows)
private def box36647_7_gram389_run56 : Option (Grid 11) := box36647_7_gram389_run56Rows.map Grid.ofRows
private theorem box36647_7_gram389_run56_eq : (box36647_7_gram389_run48.bind (run row36647Orientation.signs 8 0x9062605290419270509772967654605470838792)) = box36647_7_gram389_run56 := by decide +kernel

private def box36647_7_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram389_run56.bind (run row36647Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box36647_7_gram389_run64 : Option (Grid 11) := box36647_7_gram389_run64Rows.map Grid.ofRows
private theorem box36647_7_gram389_run64_eq : (box36647_7_gram389_run56.bind (run row36647Orientation.signs 2 0x90626052)) = box36647_7_gram389_run64 := by decide +kernel

private theorem box36647_7_gram389_run : box36647_7_gram388_left.bind (run row36647Orientation.signs 66 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564915465a2a461546161a5a465a2659564) = box36647_7_gram389_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564915465a2a461546161a5a465a2659564 box36647_7_gram389_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564 box36647_7_gram389_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a6 box36647_7_gram389_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a96485649164 box36647_7_gram389_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5 box36647_7_gram389_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a452 box36647_7_gram389_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x906260529041927050977296765460547083879274928062506298424021421092a686a5 box36647_7_gram389_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x9062605290419270509772967654605470838792 box36647_7_gram389_run56_eq (box36647_7_gram389_run64_eq))))))))

def box36647_7_gram389 : Tree 11 := .close 66 0x906260529041927050977296765460547083879274928062506298424021421092a686a582a54065a96485646054a9625062a45260525461506190416041421092a686a5a465a265426540656194a964856491649154605465a2a962a4615461502192a686a5a465a26521656194a96495648564915465a2a461546161a5a465a2659564
private theorem box36647_7_gram389_checked : box36647_7_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram388_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram389_run (by decide +kernel)

private def box36647_7_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram388_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_7_gram390_run0 : Option (Grid 11) := box36647_7_gram390_run0Rows.map Grid.ofRows
private theorem box36647_7_gram390_run0_eq : (box36647_7_gram388_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_7_gram390_run0 := by decide +kernel

private theorem box36647_7_gram390_run : box36647_7_gram388_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_7_gram390_run0 :=
  box36647_7_gram390_run0_eq

private def box36647_7_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram390_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram390_left : Option (Grid 11) := box36647_7_gram390_leftRows.map Grid.ofRows
private theorem box36647_7_gram390_left_eq : splitChild? row36647Orientation.signs box36647_7_gram390_run0 0 0 4 5 (20257553397646) false = box36647_7_gram390_left := by decide +kernel

private def box36647_7_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram390_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram390_right : Option (Grid 11) := box36647_7_gram390_rightRows.map Grid.ofRows
private theorem box36647_7_gram390_right_eq : splitChild? row36647Orientation.signs box36647_7_gram390_run0 0 0 4 5 (20257553397646) true = box36647_7_gram390_right := by decide +kernel

private def box36647_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram390_left.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051502192a621a686a56194956485649154))).map Grid.toRows)
private def box36647_7_gram391_run0 : Option (Grid 11) := box36647_7_gram391_run0Rows.map Grid.ofRows
private theorem box36647_7_gram391_run0_eq : (box36647_7_gram390_left.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051502192a621a686a56194956485649154)) = box36647_7_gram391_run0 := by decide +kernel

private def box36647_7_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run0.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051))).map Grid.toRows)
private def box36647_7_gram391_run8 : Option (Grid 11) := box36647_7_gram391_run8Rows.map Grid.ofRows
private theorem box36647_7_gram391_run8_eq : (box36647_7_gram391_run0.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051)) = box36647_7_gram391_run8 := by decide +kernel

private def box36647_7_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run8.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a585646054))).map Grid.toRows)
private def box36647_7_gram391_run16 : Option (Grid 11) := box36647_7_gram391_run16Rows.map Grid.ofRows
private theorem box36647_7_gram391_run16_eq : (box36647_7_gram391_run8.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a585646054)) = box36647_7_gram391_run16 := by decide +kernel

private def box36647_7_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run16.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a15061))).map Grid.toRows)
private def box36647_7_gram391_run24 : Option (Grid 11) := box36647_7_gram391_run24Rows.map Grid.ofRows
private theorem box36647_7_gram391_run24_eq : (box36647_7_gram391_run16.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a15061)) = box36647_7_gram391_run24 := by decide +kernel

private def box36647_7_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run24.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a1506192869186))).map Grid.toRows)
private def box36647_7_gram391_run32 : Option (Grid 11) := box36647_7_gram391_run32Rows.map Grid.ofRows
private theorem box36647_7_gram391_run32_eq : (box36647_7_gram391_run24.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a1506192869186)) = box36647_7_gram391_run32 := by decide +kernel

private def box36647_7_gram391_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run32.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083))).map Grid.toRows)
private def box36647_7_gram391_run40 : Option (Grid 11) := box36647_7_gram391_run40Rows.map Grid.ofRows
private theorem box36647_7_gram391_run40_eq : (box36647_7_gram391_run32.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083)) = box36647_7_gram391_run40 := by decide +kernel

private def box36647_7_gram391_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a1506190414210))).map Grid.toRows)
private def box36647_7_gram391_run48 : Option (Grid 11) := box36647_7_gram391_run48Rows.map Grid.ofRows
private theorem box36647_7_gram391_run48_eq : (box36647_7_gram391_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a1506190414210)) = box36647_7_gram391_run48 := by decide +kernel

private def box36647_7_gram391_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run48.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062))).map Grid.toRows)
private def box36647_7_gram391_run56 : Option (Grid 11) := box36647_7_gram391_run56Rows.map Grid.ofRows
private theorem box36647_7_gram391_run56_eq : (box36647_7_gram391_run48.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062)) = box36647_7_gram391_run56 := by decide +kernel

private def box36647_7_gram391_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run56.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a26561949864856481647254))).map Grid.toRows)
private def box36647_7_gram391_run64 : Option (Grid 11) := box36647_7_gram391_run64Rows.map Grid.ofRows
private theorem box36647_7_gram391_run64_eq : (box36647_7_gram391_run56.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a1506182904210928682a54075a26561949864856481647254)) = box36647_7_gram391_run64 := by decide +kernel

private def box36647_7_gram391_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run64.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a15061829042109286))).map Grid.toRows)
private def box36647_7_gram391_run72 : Option (Grid 11) := box36647_7_gram391_run72Rows.map Grid.ofRows
private theorem box36647_7_gram391_run72_eq : (box36647_7_gram391_run64.bind (run row36647Orientation.signs 8 0x7054708380738792749280625062605286a15061829042109286)) = box36647_7_gram391_run72 := by decide +kernel

private def box36647_7_gram391_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram391_run72.bind (run row36647Orientation.signs 5 0x70547083807387927492))).map Grid.toRows)
private def box36647_7_gram391_run80 : Option (Grid 11) := box36647_7_gram391_run80Rows.map Grid.ofRows
private theorem box36647_7_gram391_run80_eq : (box36647_7_gram391_run72.bind (run row36647Orientation.signs 5 0x70547083807387927492)) = box36647_7_gram391_run80 := by decide +kernel

private theorem box36647_7_gram391_run : box36647_7_gram390_left.bind (run row36647Orientation.signs 85 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051502192a621a686a56194956485649154) = box36647_7_gram391_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051502192a621a686a56194956485649154 box36647_7_gram391_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051 box36647_7_gram391_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a585646054 box36647_7_gram391_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a15061 box36647_7_gram391_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a1506192869186 box36647_7_gram391_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083 box36647_7_gram391_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a1506190414210 box36647_7_gram391_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062 box36647_7_gram391_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x7054708380738792749280625062605286a1506182904210928682a54075a26561949864856481647254 box36647_7_gram391_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x7054708380738792749280625062605286a15061829042109286 box36647_7_gram391_run72_eq (box36647_7_gram391_run80_eq))))))))))

def box36647_7_gram391 : Tree 11 := .close 85 0x7054708380738792749280625062605286a1506182904210928682a54075a2656194986485648164725470546054708387927492907280625062645261526052654286a150619041421082969286918640656194986460547083879280625062605286a150619286918682a59864856481646054506286a150618164815460545062506186a5856460545062604186a561948564915460544051502192a621a686a56194956485649154
private theorem box36647_7_gram391_checked : box36647_7_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram390_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram391_run (by decide +kernel)

private def box36647_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram390_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_7_gram392_run0 : Option (Grid 11) := box36647_7_gram392_run0Rows.map Grid.ofRows
private theorem box36647_7_gram392_run0_eq : (box36647_7_gram390_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_7_gram392_run0 := by decide +kernel

private theorem box36647_7_gram392_run : box36647_7_gram390_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_7_gram392_run0 :=
  box36647_7_gram392_run0_eq

def box36647_7_gram392 : Tree 11 := .close 2 0x65424251
private theorem box36647_7_gram392_checked : box36647_7_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram390_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram392_run (by decide +kernel)

def box36647_7_gram390 : Tree 11 := .split 2 0xa2656152 4 5 (20257553397646) box36647_7_gram391 box36647_7_gram392
private theorem box36647_7_gram390_checked : box36647_7_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram388_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram390_run box36647_7_gram390_left_eq box36647_7_gram390_right_eq box36647_7_gram391_checked box36647_7_gram392_checked

def box36647_7_gram388 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (45600282120599) box36647_7_gram389 box36647_7_gram390
private theorem box36647_7_gram388_checked : box36647_7_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram387_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram388_run box36647_7_gram388_left_eq box36647_7_gram388_right_eq box36647_7_gram389_checked box36647_7_gram390_checked

private theorem box36647_7_gram393_run : box36647_7_gram387_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram387_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram387_right

private def box36647_7_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram387_right 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram393_left : Option (Grid 11) := box36647_7_gram393_leftRows.map Grid.ofRows
private theorem box36647_7_gram393_left_eq : splitChild? row36647Orientation.signs box36647_7_gram387_right 0 0 5 6 (45600282120599) false = box36647_7_gram393_left := by decide +kernel

private def box36647_7_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram387_right 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram393_right : Option (Grid 11) := box36647_7_gram393_rightRows.map Grid.ofRows
private theorem box36647_7_gram393_right_eq : splitChild? row36647Orientation.signs box36647_7_gram387_right 0 0 5 6 (45600282120599) true = box36647_7_gram393_right := by decide +kernel

private def box36647_7_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram393_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564))).map Grid.toRows)
private def box36647_7_gram394_run0 : Option (Grid 11) := box36647_7_gram394_run0Rows.map Grid.ofRows
private theorem box36647_7_gram394_run0_eq : (box36647_7_gram393_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564)) = box36647_7_gram394_run0 := by decide +kernel

private theorem box36647_7_gram394_run : box36647_7_gram393_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564) = box36647_7_gram394_run0 :=
  box36647_7_gram394_run0_eq

def box36647_7_gram394 : Tree 11 := .close 5 0x65416194915461a59564
private theorem box36647_7_gram394_checked : box36647_7_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram393_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram394_run (by decide +kernel)

private def box36647_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram393_right.bind (run row36647Orientation.signs 2 0x42a6a465))).map Grid.toRows)
private def box36647_7_gram395_run0 : Option (Grid 11) := box36647_7_gram395_run0Rows.map Grid.ofRows
private theorem box36647_7_gram395_run0_eq : (box36647_7_gram393_right.bind (run row36647Orientation.signs 2 0x42a6a465)) = box36647_7_gram395_run0 := by decide +kernel

private theorem box36647_7_gram395_run : box36647_7_gram393_right.bind (run row36647Orientation.signs 2 0x42a6a465) = box36647_7_gram395_run0 :=
  box36647_7_gram395_run0_eq

private def box36647_7_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram395_run0 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram395_left : Option (Grid 11) := box36647_7_gram395_leftRows.map Grid.ofRows
private theorem box36647_7_gram395_left_eq : splitChild? row36647Orientation.signs box36647_7_gram395_run0 0 0 4 5 (70943010843551) false = box36647_7_gram395_left := by decide +kernel

private def box36647_7_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram395_run0 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram395_right : Option (Grid 11) := box36647_7_gram395_rightRows.map Grid.ofRows
private theorem box36647_7_gram395_right_eq : splitChild? row36647Orientation.signs box36647_7_gram395_run0 0 0 4 5 (70943010843551) true = box36647_7_gram395_right := by decide +kernel

private def box36647_7_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram395_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251))).map Grid.toRows)
private def box36647_7_gram396_run0 : Option (Grid 11) := box36647_7_gram396_run0Rows.map Grid.ofRows
private theorem box36647_7_gram396_run0_eq : (box36647_7_gram395_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251)) = box36647_7_gram396_run0 := by decide +kernel

private theorem box36647_7_gram396_run : box36647_7_gram395_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251) = box36647_7_gram396_run0 :=
  box36647_7_gram396_run0_eq

def box36647_7_gram396 : Tree 11 := .close 7 0x425121a642656194915465424251
private theorem box36647_7_gram396_checked : box36647_7_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram395_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram396_run (by decide +kernel)

private def box36647_7_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram395_right.bind (run row36647Orientation.signs 8 0x425121a6426561949154645265424251))).map Grid.toRows)
private def box36647_7_gram397_run0 : Option (Grid 11) := box36647_7_gram397_run0Rows.map Grid.ofRows
private theorem box36647_7_gram397_run0_eq : (box36647_7_gram395_right.bind (run row36647Orientation.signs 8 0x425121a6426561949154645265424251)) = box36647_7_gram397_run0 := by decide +kernel

private theorem box36647_7_gram397_run : box36647_7_gram395_right.bind (run row36647Orientation.signs 8 0x425121a6426561949154645265424251) = box36647_7_gram397_run0 :=
  box36647_7_gram397_run0_eq

def box36647_7_gram397 : Tree 11 := .close 8 0x425121a6426561949154645265424251
private theorem box36647_7_gram397_checked : box36647_7_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram395_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram397_run (by decide +kernel)

def box36647_7_gram395 : Tree 11 := .split 2 0x42a6a465 4 5 (70943010843551) box36647_7_gram396 box36647_7_gram397
private theorem box36647_7_gram395_checked : box36647_7_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram393_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram395_run box36647_7_gram395_left_eq box36647_7_gram395_right_eq box36647_7_gram396_checked box36647_7_gram397_checked

def box36647_7_gram393 : Tree 11 := .split 0 0x0 5 6 (45600282120599) box36647_7_gram394 box36647_7_gram395
private theorem box36647_7_gram393_checked : box36647_7_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram387_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram393_run box36647_7_gram393_left_eq box36647_7_gram393_right_eq box36647_7_gram394_checked box36647_7_gram395_checked

def box36647_7_gram387 : Tree 11 := .split 0 0x0 4 5 (45600282120599) box36647_7_gram388 box36647_7_gram393
private theorem box36647_7_gram387_checked : box36647_7_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram386_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram387_run box36647_7_gram387_left_eq box36647_7_gram387_right_eq box36647_7_gram388_checked box36647_7_gram393_checked

private def box36647_7_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram386_right.bind (run row36647Orientation.signs 8 0x429692a6a964a462429692a621a66184a9649864))).map Grid.toRows)
private def box36647_7_gram398_run0 : Option (Grid 11) := box36647_7_gram398_run0Rows.map Grid.ofRows
private theorem box36647_7_gram398_run0_eq : (box36647_7_gram386_right.bind (run row36647Orientation.signs 8 0x429692a6a964a462429692a621a66184a9649864)) = box36647_7_gram398_run0 := by decide +kernel

private def box36647_7_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram398_run0.bind (run row36647Orientation.signs 2 0x429692a6))).map Grid.toRows)
private def box36647_7_gram398_run8 : Option (Grid 11) := box36647_7_gram398_run8Rows.map Grid.ofRows
private theorem box36647_7_gram398_run8_eq : (box36647_7_gram398_run0.bind (run row36647Orientation.signs 2 0x429692a6)) = box36647_7_gram398_run8 := by decide +kernel

private theorem box36647_7_gram398_run : box36647_7_gram386_right.bind (run row36647Orientation.signs 10 0x429692a6a964a462429692a621a66184a9649864) = box36647_7_gram398_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692a6a964a462429692a621a66184a9649864 box36647_7_gram398_run0_eq (box36647_7_gram398_run8_eq)

private def box36647_7_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram398_run8 0 0 4 5 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram398_left : Option (Grid 11) := box36647_7_gram398_leftRows.map Grid.ofRows
private theorem box36647_7_gram398_left_eq : splitChild? row36647Orientation.signs box36647_7_gram398_run8 0 0 4 5 (45600282120599) false = box36647_7_gram398_left := by decide +kernel

private def box36647_7_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram398_run8 0 0 4 5 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram398_right : Option (Grid 11) := box36647_7_gram398_rightRows.map Grid.ofRows
private theorem box36647_7_gram398_right_eq : splitChild? row36647Orientation.signs box36647_7_gram398_run8 0 0 4 5 (45600282120599) true = box36647_7_gram398_right := by decide +kernel

private def box36647_7_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram398_left.bind (run row36647Orientation.signs 8 0x42104296406550425021219492a691a642966184a96292a661a5a2658194a96491549562a45265424251))).map Grid.toRows)
private def box36647_7_gram399_run0 : Option (Grid 11) := box36647_7_gram399_run0Rows.map Grid.ofRows
private theorem box36647_7_gram399_run0_eq : (box36647_7_gram398_left.bind (run row36647Orientation.signs 8 0x42104296406550425021219492a691a642966184a96292a661a5a2658194a96491549562a45265424251)) = box36647_7_gram399_run0 := by decide +kernel

private def box36647_7_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram399_run0.bind (run row36647Orientation.signs 8 0x42104296406550425021219492a691a642966184a96292a661a5))).map Grid.toRows)
private def box36647_7_gram399_run8 : Option (Grid 11) := box36647_7_gram399_run8Rows.map Grid.ofRows
private theorem box36647_7_gram399_run8_eq : (box36647_7_gram399_run0.bind (run row36647Orientation.signs 8 0x42104296406550425021219492a691a642966184a96292a661a5)) = box36647_7_gram399_run8 := by decide +kernel

private def box36647_7_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram399_run8.bind (run row36647Orientation.signs 5 0x42104296406550425021))).map Grid.toRows)
private def box36647_7_gram399_run16 : Option (Grid 11) := box36647_7_gram399_run16Rows.map Grid.ofRows
private theorem box36647_7_gram399_run16_eq : (box36647_7_gram399_run8.bind (run row36647Orientation.signs 5 0x42104296406550425021)) = box36647_7_gram399_run16 := by decide +kernel

private theorem box36647_7_gram399_run : box36647_7_gram398_left.bind (run row36647Orientation.signs 21 0x42104296406550425021219492a691a642966184a96292a661a5a2658194a96491549562a45265424251) = box36647_7_gram399_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x42104296406550425021219492a691a642966184a96292a661a5a2658194a96491549562a45265424251 box36647_7_gram399_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x42104296406550425021219492a691a642966184a96292a661a5 box36647_7_gram399_run8_eq (box36647_7_gram399_run16_eq))

def box36647_7_gram399 : Tree 11 := .close 21 0x42104296406550425021219492a691a642966184a96292a661a5a2658194a96491549562a45265424251
private theorem box36647_7_gram399_checked : box36647_7_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram398_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram399_run (by decide +kernel)

private def box36647_7_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram398_right.bind (run row36647Orientation.signs 3 0xa65265424251))).map Grid.toRows)
private def box36647_7_gram400_run0 : Option (Grid 11) := box36647_7_gram400_run0Rows.map Grid.ofRows
private theorem box36647_7_gram400_run0_eq : (box36647_7_gram398_right.bind (run row36647Orientation.signs 3 0xa65265424251)) = box36647_7_gram400_run0 := by decide +kernel

private theorem box36647_7_gram400_run : box36647_7_gram398_right.bind (run row36647Orientation.signs 3 0xa65265424251) = box36647_7_gram400_run0 :=
  box36647_7_gram400_run0_eq

def box36647_7_gram400 : Tree 11 := .close 3 0xa65265424251
private theorem box36647_7_gram400_checked : box36647_7_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram398_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram400_run (by decide +kernel)

def box36647_7_gram398 : Tree 11 := .split 10 0x429692a6a964a462429692a621a66184a9649864 4 5 (45600282120599) box36647_7_gram399 box36647_7_gram400
private theorem box36647_7_gram398_checked : box36647_7_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram386_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram398_run box36647_7_gram398_left_eq box36647_7_gram398_right_eq box36647_7_gram399_checked box36647_7_gram400_checked

def box36647_7_gram386 : Tree 11 := .split 2 0x61a5a265 4 6 (-45600282120600) box36647_7_gram387 box36647_7_gram398
private theorem box36647_7_gram386_checked : box36647_7_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram385_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram386_run box36647_7_gram386_left_eq box36647_7_gram386_right_eq box36647_7_gram387_checked box36647_7_gram398_checked

private def box36647_7_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram385_right.bind (run row36647Orientation.signs 3 0x927650626052))).map Grid.toRows)
private def box36647_7_gram401_run0 : Option (Grid 11) := box36647_7_gram401_run0Rows.map Grid.ofRows
private theorem box36647_7_gram401_run0_eq : (box36647_7_gram385_right.bind (run row36647Orientation.signs 3 0x927650626052)) = box36647_7_gram401_run0 := by decide +kernel

private theorem box36647_7_gram401_run : box36647_7_gram385_right.bind (run row36647Orientation.signs 3 0x927650626052) = box36647_7_gram401_run0 :=
  box36647_7_gram401_run0_eq

private def box36647_7_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram401_run0 0 0 4 6 (-45600282120600) false).map Grid.toRows)
private def box36647_7_gram401_left : Option (Grid 11) := box36647_7_gram401_leftRows.map Grid.ofRows
private theorem box36647_7_gram401_left_eq : splitChild? row36647Orientation.signs box36647_7_gram401_run0 0 0 4 6 (-45600282120600) false = box36647_7_gram401_left := by decide +kernel

private def box36647_7_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram401_run0 0 0 4 6 (-45600282120600) true).map Grid.toRows)
private def box36647_7_gram401_right : Option (Grid 11) := box36647_7_gram401_rightRows.map Grid.ofRows
private theorem box36647_7_gram401_right_eq : splitChild? row36647Orientation.signs box36647_7_gram401_run0 0 0 4 6 (-45600282120600) true = box36647_7_gram401_right := by decide +kernel

private theorem box36647_7_gram402_run : box36647_7_gram401_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram401_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram401_left

private def box36647_7_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram401_left 0 0 5 6 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram402_left : Option (Grid 11) := box36647_7_gram402_leftRows.map Grid.ofRows
private theorem box36647_7_gram402_left_eq : splitChild? row36647Orientation.signs box36647_7_gram401_left 0 0 5 6 (146971197012409) false = box36647_7_gram402_left := by decide +kernel

private def box36647_7_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram401_left 0 0 5 6 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram402_right : Option (Grid 11) := box36647_7_gram402_rightRows.map Grid.ofRows
private theorem box36647_7_gram402_right_eq : splitChild? row36647Orientation.signs box36647_7_gram401_left 0 0 5 6 (146971197012409) true = box36647_7_gram402_right := by decide +kernel

private def box36647_7_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram402_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_7_gram403_run0 : Option (Grid 11) := box36647_7_gram403_run0Rows.map Grid.ofRows
private theorem box36647_7_gram403_run0_eq : (box36647_7_gram402_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_7_gram403_run0 := by decide +kernel

private theorem box36647_7_gram403_run : box36647_7_gram402_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_7_gram403_run0 :=
  box36647_7_gram403_run0_eq

private def box36647_7_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram403_run0 0 0 4 5 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram403_left : Option (Grid 11) := box36647_7_gram403_leftRows.map Grid.ofRows
private theorem box36647_7_gram403_left_eq : splitChild? row36647Orientation.signs box36647_7_gram403_run0 0 0 4 5 (45600282120599) false = box36647_7_gram403_left := by decide +kernel

private def box36647_7_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram403_run0 0 0 4 5 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram403_right : Option (Grid 11) := box36647_7_gram403_rightRows.map Grid.ofRows
private theorem box36647_7_gram403_right_eq : splitChild? row36647Orientation.signs box36647_7_gram403_run0 0 0 4 5 (45600282120599) true = box36647_7_gram403_right := by decide +kernel

private def box36647_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram403_left.bind (run row36647Orientation.signs 8 0x65424210406560525042506150214265216561949154546261526542425121a6a26561949564915454626452615265424251))).map Grid.toRows)
private def box36647_7_gram404_run0 : Option (Grid 11) := box36647_7_gram404_run0Rows.map Grid.ofRows
private theorem box36647_7_gram404_run0_eq : (box36647_7_gram403_left.bind (run row36647Orientation.signs 8 0x65424210406560525042506150214265216561949154546261526542425121a6a26561949564915454626452615265424251)) = box36647_7_gram404_run0 := by decide +kernel

private def box36647_7_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram404_run0.bind (run row36647Orientation.signs 8 0x65424210406560525042506150214265216561949154546261526542425121a6a265))).map Grid.toRows)
private def box36647_7_gram404_run8 : Option (Grid 11) := box36647_7_gram404_run8Rows.map Grid.ofRows
private theorem box36647_7_gram404_run8_eq : (box36647_7_gram404_run0.bind (run row36647Orientation.signs 8 0x65424210406560525042506150214265216561949154546261526542425121a6a265)) = box36647_7_gram404_run8 := by decide +kernel

private def box36647_7_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram404_run8.bind (run row36647Orientation.signs 8 0x654242104065605250425061502142652165))).map Grid.toRows)
private def box36647_7_gram404_run16 : Option (Grid 11) := box36647_7_gram404_run16Rows.map Grid.ofRows
private theorem box36647_7_gram404_run16_eq : (box36647_7_gram404_run8.bind (run row36647Orientation.signs 8 0x654242104065605250425061502142652165)) = box36647_7_gram404_run16 := by decide +kernel

private def box36647_7_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram404_run16.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_7_gram404_run24 : Option (Grid 11) := box36647_7_gram404_run24Rows.map Grid.ofRows
private theorem box36647_7_gram404_run24_eq : (box36647_7_gram404_run16.bind (run row36647Orientation.signs 1 0x6542)) = box36647_7_gram404_run24 := by decide +kernel

private theorem box36647_7_gram404_run : box36647_7_gram403_left.bind (run row36647Orientation.signs 25 0x65424210406560525042506150214265216561949154546261526542425121a6a26561949564915454626452615265424251) = box36647_7_gram404_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x65424210406560525042506150214265216561949154546261526542425121a6a26561949564915454626452615265424251 box36647_7_gram404_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x65424210406560525042506150214265216561949154546261526542425121a6a265 box36647_7_gram404_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x654242104065605250425061502142652165 box36647_7_gram404_run16_eq (box36647_7_gram404_run24_eq)))

def box36647_7_gram404 : Tree 11 := .close 25 0x65424210406560525042506150214265216561949154546261526542425121a6a26561949564915454626452615265424251
private theorem box36647_7_gram404_checked : box36647_7_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram403_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram404_run (by decide +kernel)

private def box36647_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram403_right.bind (run row36647Orientation.signs 4 0x4265546265424251))).map Grid.toRows)
private def box36647_7_gram405_run0 : Option (Grid 11) := box36647_7_gram405_run0Rows.map Grid.ofRows
private theorem box36647_7_gram405_run0_eq : (box36647_7_gram403_right.bind (run row36647Orientation.signs 4 0x4265546265424251)) = box36647_7_gram405_run0 := by decide +kernel

private theorem box36647_7_gram405_run : box36647_7_gram403_right.bind (run row36647Orientation.signs 4 0x4265546265424251) = box36647_7_gram405_run0 :=
  box36647_7_gram405_run0_eq

def box36647_7_gram405 : Tree 11 := .close 4 0x4265546265424251
private theorem box36647_7_gram405_checked : box36647_7_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram403_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram405_run (by decide +kernel)

def box36647_7_gram403 : Tree 11 := .split 3 0x42a621a5a265 4 5 (45600282120599) box36647_7_gram404 box36647_7_gram405
private theorem box36647_7_gram403_checked : box36647_7_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram402_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram403_run box36647_7_gram403_left_eq box36647_7_gram403_right_eq box36647_7_gram404_checked box36647_7_gram405_checked

private def box36647_7_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram402_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a26550627652))).map Grid.toRows)
private def box36647_7_gram406_run0 : Option (Grid 11) := box36647_7_gram406_run0Rows.map Grid.ofRows
private theorem box36647_7_gram406_run0_eq : (box36647_7_gram402_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a26550627652)) = box36647_7_gram406_run0 := by decide +kernel

private def box36647_7_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram406_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_7_gram406_run8 : Option (Grid 11) := box36647_7_gram406_run8Rows.map Grid.ofRows
private theorem box36647_7_gram406_run8_eq : (box36647_7_gram406_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_7_gram406_run8 := by decide +kernel

private theorem box36647_7_gram406_run : box36647_7_gram402_right.bind (run row36647Orientation.signs 10 0x2150506260525062605242969276a26550627652) = box36647_7_gram406_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2150506260525062605242969276a26550627652 box36647_7_gram406_run0_eq (box36647_7_gram406_run8_eq)

private def box36647_7_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram406_run8 0 0 4 5 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram406_left : Option (Grid 11) := box36647_7_gram406_leftRows.map Grid.ofRows
private theorem box36647_7_gram406_left_eq : splitChild? row36647Orientation.signs box36647_7_gram406_run8 0 0 4 5 (45600282120599) false = box36647_7_gram406_left := by decide +kernel

private def box36647_7_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram406_run8 0 0 4 5 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram406_right : Option (Grid 11) := box36647_7_gram406_rightRows.map Grid.ofRows
private theorem box36647_7_gram406_right_eq : splitChild? row36647Orientation.signs box36647_7_gram406_run8 0 0 4 5 (45600282120599) true = box36647_7_gram406_right := by decide +kernel

private def box36647_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram406_left.bind (run row36647Orientation.signs 8 0x4251426554626542426542a6a4654251))).map Grid.toRows)
private def box36647_7_gram407_run0 : Option (Grid 11) := box36647_7_gram407_run0Rows.map Grid.ofRows
private theorem box36647_7_gram407_run0_eq : (box36647_7_gram406_left.bind (run row36647Orientation.signs 8 0x4251426554626542426542a6a4654251)) = box36647_7_gram407_run0 := by decide +kernel

private theorem box36647_7_gram407_run : box36647_7_gram406_left.bind (run row36647Orientation.signs 8 0x4251426554626542426542a6a4654251) = box36647_7_gram407_run0 :=
  box36647_7_gram407_run0_eq

def box36647_7_gram407 : Tree 11 := .close 8 0x4251426554626542426542a6a4654251
private theorem box36647_7_gram407_checked : box36647_7_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram406_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram407_run (by decide +kernel)

private def box36647_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram406_right.bind (run row36647Orientation.signs 8 0x427676947264647274624297769474624251))).map Grid.toRows)
private def box36647_7_gram408_run0 : Option (Grid 11) := box36647_7_gram408_run0Rows.map Grid.ofRows
private theorem box36647_7_gram408_run0_eq : (box36647_7_gram406_right.bind (run row36647Orientation.signs 8 0x427676947264647274624297769474624251)) = box36647_7_gram408_run0 := by decide +kernel

private def box36647_7_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram408_run0.bind (run row36647Orientation.signs 1 0x4276))).map Grid.toRows)
private def box36647_7_gram408_run8 : Option (Grid 11) := box36647_7_gram408_run8Rows.map Grid.ofRows
private theorem box36647_7_gram408_run8_eq : (box36647_7_gram408_run0.bind (run row36647Orientation.signs 1 0x4276)) = box36647_7_gram408_run8 := by decide +kernel

private theorem box36647_7_gram408_run : box36647_7_gram406_right.bind (run row36647Orientation.signs 9 0x427676947264647274624297769474624251) = box36647_7_gram408_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x427676947264647274624297769474624251 box36647_7_gram408_run0_eq (box36647_7_gram408_run8_eq)

def box36647_7_gram408 : Tree 11 := .close 9 0x427676947264647274624297769474624251
private theorem box36647_7_gram408_checked : box36647_7_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram406_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram408_run (by decide +kernel)

def box36647_7_gram406 : Tree 11 := .split 10 0x2150506260525062605242969276a26550627652 4 5 (45600282120599) box36647_7_gram407 box36647_7_gram408
private theorem box36647_7_gram406_checked : box36647_7_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram402_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram406_run box36647_7_gram406_left_eq box36647_7_gram406_right_eq box36647_7_gram407_checked box36647_7_gram408_checked

def box36647_7_gram402 : Tree 11 := .split 0 0x0 5 6 (146971197012409) box36647_7_gram403 box36647_7_gram406
private theorem box36647_7_gram402_checked : box36647_7_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram401_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram402_run box36647_7_gram402_left_eq box36647_7_gram402_right_eq box36647_7_gram403_checked box36647_7_gram406_checked

private def box36647_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram401_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_7_gram409_run0 : Option (Grid 11) := box36647_7_gram409_run0Rows.map Grid.ofRows
private theorem box36647_7_gram409_run0_eq : (box36647_7_gram401_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_7_gram409_run0 := by decide +kernel

private theorem box36647_7_gram409_run : box36647_7_gram401_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_7_gram409_run0 :=
  box36647_7_gram409_run0_eq

private def box36647_7_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram409_run0 0 0 5 6 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram409_left : Option (Grid 11) := box36647_7_gram409_leftRows.map Grid.ofRows
private theorem box36647_7_gram409_left_eq : splitChild? row36647Orientation.signs box36647_7_gram409_run0 0 0 5 6 (146971197012409) false = box36647_7_gram409_left := by decide +kernel

private def box36647_7_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram409_run0 0 0 5 6 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram409_right : Option (Grid 11) := box36647_7_gram409_rightRows.map Grid.ofRows
private theorem box36647_7_gram409_right_eq : splitChild? row36647Orientation.signs box36647_7_gram409_run0 0 0 5 6 (146971197012409) true = box36647_7_gram409_right := by decide +kernel

private def box36647_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram409_left.bind (run row36647Orientation.signs 8 0x20414021426521654065615421545462654242a6a2656452))).map Grid.toRows)
private def box36647_7_gram410_run0 : Option (Grid 11) := box36647_7_gram410_run0Rows.map Grid.ofRows
private theorem box36647_7_gram410_run0_eq : (box36647_7_gram409_left.bind (run row36647Orientation.signs 8 0x20414021426521654065615421545462654242a6a2656452)) = box36647_7_gram410_run0 := by decide +kernel

private def box36647_7_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram410_run0.bind (run row36647Orientation.signs 4 0x2041402142652165))).map Grid.toRows)
private def box36647_7_gram410_run8 : Option (Grid 11) := box36647_7_gram410_run8Rows.map Grid.ofRows
private theorem box36647_7_gram410_run8_eq : (box36647_7_gram410_run0.bind (run row36647Orientation.signs 4 0x2041402142652165)) = box36647_7_gram410_run8 := by decide +kernel

private theorem box36647_7_gram410_run : box36647_7_gram409_left.bind (run row36647Orientation.signs 12 0x20414021426521654065615421545462654242a6a2656452) = box36647_7_gram410_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x20414021426521654065615421545462654242a6a2656452 box36647_7_gram410_run0_eq (box36647_7_gram410_run8_eq)

def box36647_7_gram410 : Tree 11 := .close 12 0x20414021426521654065615421545462654242a6a2656452
private theorem box36647_7_gram410_checked : box36647_7_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram409_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram410_run (by decide +kernel)

private def box36647_7_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram409_right.bind (run row36647Orientation.signs 8 0x76527642654242514296927621a5a26554627652))).map Grid.toRows)
private def box36647_7_gram411_run0 : Option (Grid 11) := box36647_7_gram411_run0Rows.map Grid.ofRows
private theorem box36647_7_gram411_run0_eq : (box36647_7_gram409_right.bind (run row36647Orientation.signs 8 0x76527642654242514296927621a5a26554627652)) = box36647_7_gram411_run0 := by decide +kernel

private def box36647_7_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram411_run0.bind (run row36647Orientation.signs 2 0x76527642))).map Grid.toRows)
private def box36647_7_gram411_run8 : Option (Grid 11) := box36647_7_gram411_run8Rows.map Grid.ofRows
private theorem box36647_7_gram411_run8_eq : (box36647_7_gram411_run0.bind (run row36647Orientation.signs 2 0x76527642)) = box36647_7_gram411_run8 := by decide +kernel

private theorem box36647_7_gram411_run : box36647_7_gram409_right.bind (run row36647Orientation.signs 10 0x76527642654242514296927621a5a26554627652) = box36647_7_gram411_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x76527642654242514296927621a5a26554627652 box36647_7_gram411_run0_eq (box36647_7_gram411_run8_eq)

def box36647_7_gram411 : Tree 11 := .close 10 0x76527642654242514296927621a5a26554627652
private theorem box36647_7_gram411_checked : box36647_7_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram409_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram411_run (by decide +kernel)

def box36647_7_gram409 : Tree 11 := .split 1 0x4296 5 6 (146971197012409) box36647_7_gram410 box36647_7_gram411
private theorem box36647_7_gram409_checked : box36647_7_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram401_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram409_run box36647_7_gram409_left_eq box36647_7_gram409_right_eq box36647_7_gram410_checked box36647_7_gram411_checked

def box36647_7_gram401 : Tree 11 := .split 3 0x927650626052 4 6 (-45600282120600) box36647_7_gram402 box36647_7_gram409
private theorem box36647_7_gram401_checked : box36647_7_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram385_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram401_run box36647_7_gram401_left_eq box36647_7_gram401_right_eq box36647_7_gram402_checked box36647_7_gram409_checked

def box36647_7_gram385 : Tree 11 := .split 0 0x0 5 6 (96285739566504) box36647_7_gram386 box36647_7_gram401
theorem box36647_7_gram385_checked : box36647_7_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram385_run box36647_7_gram385_left_eq box36647_7_gram385_right_eq box36647_7_gram386_checked box36647_7_gram401_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
