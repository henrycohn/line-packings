module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1863_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_15_gram1883_run0 : Option (Grid 11) := box17503_15_gram1883_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1883_run0_eq : (box17503_15_gram1863_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram1883_run0 := by decide +kernel

private theorem box17503_15_gram1883_run : box17503_15_gram1863_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram1883_run0 :=
  box17503_15_gram1883_run0_eq

private def box17503_15_gram1883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1883_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1883_left : Option (Grid 11) := box17503_15_gram1883_leftRows.map Grid.ofRows
private theorem box17503_15_gram1883_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1883_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1883_left := by decide +kernel

private def box17503_15_gram1883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1883_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1883_right : Option (Grid 11) := box17503_15_gram1883_rightRows.map Grid.ofRows
private theorem box17503_15_gram1883_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1883_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1883_right := by decide +kernel

private def box17503_15_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1883_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_15_gram1884_run0 : Option (Grid 11) := box17503_15_gram1884_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1884_run0_eq : (box17503_15_gram1883_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_15_gram1884_run0 := by decide +kernel

private theorem box17503_15_gram1884_run : box17503_15_gram1883_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_15_gram1884_run0 :=
  box17503_15_gram1884_run0_eq

private def box17503_15_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1884_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1884_left : Option (Grid 11) := box17503_15_gram1884_leftRows.map Grid.ofRows
private theorem box17503_15_gram1884_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1884_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1884_left := by decide +kernel

private def box17503_15_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1884_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1884_right : Option (Grid 11) := box17503_15_gram1884_rightRows.map Grid.ofRows
private theorem box17503_15_gram1884_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1884_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1884_right := by decide +kernel

private def box17503_15_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1884_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1885_run0 : Option (Grid 11) := box17503_15_gram1885_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1885_run0_eq : (box17503_15_gram1884_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a3819381a0818031)) = box17503_15_gram1885_run0 := by decide +kernel

private def box17503_15_gram1885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1885_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943954354a14381))).map Grid.toRows)
private def box17503_15_gram1885_run8 : Option (Grid 11) := box17503_15_gram1885_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1885_run8_eq : (box17503_15_gram1885_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a943954354a14381)) = box17503_15_gram1885_run8 := by decide +kernel

private def box17503_15_gram1885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1885_run8.bind (run row17503Orientation.signs 3 0xa28582a093a8))).map Grid.toRows)
private def box17503_15_gram1885_run16 : Option (Grid 11) := box17503_15_gram1885_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1885_run16_eq : (box17503_15_gram1885_run8.bind (run row17503Orientation.signs 3 0xa28582a093a8)) = box17503_15_gram1885_run16 := by decide +kernel

private theorem box17503_15_gram1885_run : box17503_15_gram1884_left.bind (run row17503Orientation.signs 19 0xa28582a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a3819381a0818031) = box17503_15_gram1885_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a3819381a0818031 box17503_15_gram1885_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a093a8a285a94382a093a8a943954354a14381 box17503_15_gram1885_run8_eq (box17503_15_gram1885_run16_eq))

private def box17503_15_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1885_run16 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1885_left : Option (Grid 11) := box17503_15_gram1885_leftRows.map Grid.ofRows
private theorem box17503_15_gram1885_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1885_run16 0 0 1 10 (145841692991968) false = box17503_15_gram1885_left := by decide +kernel

private def box17503_15_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1885_run16 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1885_right : Option (Grid 11) := box17503_15_gram1885_rightRows.map Grid.ofRows
private theorem box17503_15_gram1885_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1885_run16 0 0 1 10 (145841692991968) true = box17503_15_gram1885_right := by decide +kernel

private def box17503_15_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1885_left.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a121a0a28582a050a89184908484a140a1a081))).map Grid.toRows)
private def box17503_15_gram1886_run0 : Option (Grid 11) := box17503_15_gram1886_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1886_run0_eq : (box17503_15_gram1885_left.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a121a0a28582a050a89184908484a140a1a081)) = box17503_15_gram1886_run0 := by decide +kernel

private def box17503_15_gram1886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1886_run0.bind (run row17503Orientation.signs 7 0x809490a2a9419180905292a121a0))).map Grid.toRows)
private def box17503_15_gram1886_run8 : Option (Grid 11) := box17503_15_gram1886_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1886_run8_eq : (box17503_15_gram1886_run0.bind (run row17503Orientation.signs 7 0x809490a2a9419180905292a121a0)) = box17503_15_gram1886_run8 := by decide +kernel

private theorem box17503_15_gram1886_run : box17503_15_gram1885_left.bind (run row17503Orientation.signs 15 0x809490a2a9419180905292a121a0a28582a050a89184908484a140a1a081) = box17503_15_gram1886_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2a9419180905292a121a0a28582a050a89184908484a140a1a081 box17503_15_gram1886_run0_eq (box17503_15_gram1886_run8_eq)

def box17503_15_gram1886 : Tree 11 := .close 15 0x809490a2a9419180905292a121a0a28582a050a89184908484a140a1a081
private theorem box17503_15_gram1886_checked : box17503_15_gram1886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1885_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1886_run (by decide +kernel)

private def box17503_15_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1885_right.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a893a891a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1887_run0 : Option (Grid 11) := box17503_15_gram1887_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run0_eq : (box17503_15_gram1885_right.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a893a891a850a8a94384a140a1a381a081)) = box17503_15_gram1887_run0 := by decide +kernel

private def box17503_15_gram1887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run0.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a8))).map Grid.toRows)
private def box17503_15_gram1887_run8 : Option (Grid 11) := box17503_15_gram1887_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run8_eq : (box17503_15_gram1887_run0.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a8)) = box17503_15_gram1887_run8 := by decide +kernel

private def box17503_15_gram1887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run8.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a8))).map Grid.toRows)
private def box17503_15_gram1887_run16 : Option (Grid 11) := box17503_15_gram1887_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run16_eq : (box17503_15_gram1887_run8.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a8)) = box17503_15_gram1887_run16 := by decide +kernel

private def box17503_15_gram1887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run16.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a8))).map Grid.toRows)
private def box17503_15_gram1887_run24 : Option (Grid 11) := box17503_15_gram1887_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run24_eq : (box17503_15_gram1887_run16.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a8)) = box17503_15_gram1887_run24 := by decide +kernel

private def box17503_15_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run24.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a9419180))).map Grid.toRows)
private def box17503_15_gram1887_run32 : Option (Grid 11) := box17503_15_gram1887_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run32_eq : (box17503_15_gram1887_run24.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a9419180)) = box17503_15_gram1887_run32 := by decide +kernel

private def box17503_15_gram1887_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run32.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941))).map Grid.toRows)
private def box17503_15_gram1887_run40 : Option (Grid 11) := box17503_15_gram1887_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run40_eq : (box17503_15_gram1887_run32.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941)) = box17503_15_gram1887_run40 := by decide +kernel

private def box17503_15_gram1887_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run40.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a4))).map Grid.toRows)
private def box17503_15_gram1887_run48 : Option (Grid 11) := box17503_15_gram1887_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run48_eq : (box17503_15_gram1887_run40.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a4)) = box17503_15_gram1887_run48 := by decide +kernel

private def box17503_15_gram1887_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run48.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a941))).map Grid.toRows)
private def box17503_15_gram1887_run56 : Option (Grid 11) := box17503_15_gram1887_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run56_eq : (box17503_15_gram1887_run48.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a941)) = box17503_15_gram1887_run56 := by decide +kernel

private def box17503_15_gram1887_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run56.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a94184909180324021303210))).map Grid.toRows)
private def box17503_15_gram1887_run64 : Option (Grid 11) := box17503_15_gram1887_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run64_eq : (box17503_15_gram1887_run56.bind (run row17503Orientation.signs 8 0x42808240842082a9429392a142a14381a94184909180324021303210)) = box17503_15_gram1887_run64 := by decide +kernel

private def box17503_15_gram1887_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1887_run64.bind (run row17503Orientation.signs 6 0x42808240842082a9429392a1))).map Grid.toRows)
private def box17503_15_gram1887_run72 : Option (Grid 11) := box17503_15_gram1887_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1887_run72_eq : (box17503_15_gram1887_run64.bind (run row17503Orientation.signs 6 0x42808240842082a9429392a1)) = box17503_15_gram1887_run72 := by decide +kernel

private theorem box17503_15_gram1887_run : box17503_15_gram1885_right.bind (run row17503Orientation.signs 78 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a893a891a850a8a94384a140a1a381a081) = box17503_15_gram1887_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a893a891a850a8a94384a140a1a381a081 box17503_15_gram1887_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a8 box17503_15_gram1887_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a8 box17503_15_gram1887_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a8 box17503_15_gram1887_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a9419180 box17503_15_gram1887_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941 box17503_15_gram1887_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a4 box17503_15_gram1887_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a941 box17503_15_gram1887_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x42808240842082a9429392a142a14381a94184909180324021303210 box17503_15_gram1887_run64_eq (box17503_15_gram1887_run72_eq)))))))))

def box17503_15_gram1887 : Tree 11 := .close 78 0x42808240842082a9429392a142a14381a9418490918032402130321032a993a842988295918490524381a94184909180213032a995a893a8928591a490529081a941918095a892859052a941918095a8928591a490529081a941918095a89285a943905290819180321095a893a8928591a4a9439052908121a095a893a8a2859285a9434381425182a095a893a891a850a8a94384a140a1a381a081
private theorem box17503_15_gram1887_checked : box17503_15_gram1887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1885_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1887_run (by decide +kernel)

def box17503_15_gram1885 : Tree 11 := .split 19 0xa28582a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a3819381a0818031 1 10 (145841692991968) box17503_15_gram1886 box17503_15_gram1887
private theorem box17503_15_gram1885_checked : box17503_15_gram1885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1884_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1885_run box17503_15_gram1885_left_eq box17503_15_gram1885_right_eq box17503_15_gram1886_checked box17503_15_gram1887_checked

private def box17503_15_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1884_right.bind (run row17503Orientation.signs 8 0x954354a153a851a850a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_15_gram1888_run0 : Option (Grid 11) := box17503_15_gram1888_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1888_run0_eq : (box17503_15_gram1884_right.bind (run row17503Orientation.signs 8 0x954354a153a851a850a1a38193814381a08184318031)) = box17503_15_gram1888_run0 := by decide +kernel

private def box17503_15_gram1888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1888_run0.bind (run row17503Orientation.signs 3 0x954354a153a8))).map Grid.toRows)
private def box17503_15_gram1888_run8 : Option (Grid 11) := box17503_15_gram1888_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1888_run8_eq : (box17503_15_gram1888_run0.bind (run row17503Orientation.signs 3 0x954354a153a8)) = box17503_15_gram1888_run8 := by decide +kernel

private theorem box17503_15_gram1888_run : box17503_15_gram1884_right.bind (run row17503Orientation.signs 11 0x954354a153a851a850a1a38193814381a08184318031) = box17503_15_gram1888_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a153a851a850a1a38193814381a08184318031 box17503_15_gram1888_run0_eq (box17503_15_gram1888_run8_eq)

private def box17503_15_gram1888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1888_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1888_left : Option (Grid 11) := box17503_15_gram1888_leftRows.map Grid.ofRows
private theorem box17503_15_gram1888_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1888_run8 0 0 1 10 (145841692991968) false = box17503_15_gram1888_left := by decide +kernel

private def box17503_15_gram1888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1888_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1888_right : Option (Grid 11) := box17503_15_gram1888_rightRows.map Grid.ofRows
private theorem box17503_15_gram1888_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1888_run8 0 0 1 10 (145841692991968) true = box17503_15_gram1888_right := by decide +kernel

private def box17503_15_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1888_left.bind (run row17503Orientation.signs 8 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a9434381a25151a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1889_run0 : Option (Grid 11) := box17503_15_gram1889_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1889_run0_eq : (box17503_15_gram1888_left.bind (run row17503Orientation.signs 8 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a9434381a25151a884a1a381a081)) = box17503_15_gram1889_run0 := by decide +kernel

private def box17503_15_gram1889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1889_run0.bind (run row17503Orientation.signs 8 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a0))).map Grid.toRows)
private def box17503_15_gram1889_run8 : Option (Grid 11) := box17503_15_gram1889_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1889_run8_eq : (box17503_15_gram1889_run0.bind (run row17503Orientation.signs 8 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a0)) = box17503_15_gram1889_run8 := by decide +kernel

private def box17503_15_gram1889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1889_run8.bind (run row17503Orientation.signs 5 0x82a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1889_run16 : Option (Grid 11) := box17503_15_gram1889_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1889_run16_eq : (box17503_15_gram1889_run8.bind (run row17503Orientation.signs 5 0x82a0a25121a0a25121a0)) = box17503_15_gram1889_run16 := by decide +kernel

private theorem box17503_15_gram1889_run : box17503_15_gram1888_left.bind (run row17503Orientation.signs 21 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a9434381a25151a884a1a381a081) = box17503_15_gram1889_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a9434381a25151a884a1a381a081 box17503_15_gram1889_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a0 box17503_15_gram1889_run8_eq (box17503_15_gram1889_run16_eq))

private def box17503_15_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1889_run16 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1889_left : Option (Grid 11) := box17503_15_gram1889_leftRows.map Grid.ofRows
private theorem box17503_15_gram1889_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1889_run16 0 0 8 10 (-72169850332888) false = box17503_15_gram1889_left := by decide +kernel

private def box17503_15_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1889_run16 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1889_right : Option (Grid 11) := box17503_15_gram1889_rightRows.map Grid.ofRows
private theorem box17503_15_gram1889_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1889_run16 0 0 8 10 (-72169850332888) true = box17503_15_gram1889_right := by decide +kernel

private def box17503_15_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1889_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1890_run0 : Option (Grid 11) := box17503_15_gram1890_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run0_eq : (box17503_15_gram1889_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a285a94384a140a1a381a081)) = box17503_15_gram1890_run0 := by decide +kernel

private def box17503_15_gram1890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1890_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a8))).map Grid.toRows)
private def box17503_15_gram1890_run8 : Option (Grid 11) := box17503_15_gram1890_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run8_eq : (box17503_15_gram1890_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a8)) = box17503_15_gram1890_run8 := by decide +kernel

private def box17503_15_gram1890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1890_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295))).map Grid.toRows)
private def box17503_15_gram1890_run16 : Option (Grid 11) := box17503_15_gram1890_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run16_eq : (box17503_15_gram1890_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295)) = box17503_15_gram1890_run16 := by decide +kernel

private def box17503_15_gram1890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1890_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a5))).map Grid.toRows)
private def box17503_15_gram1890_run24 : Option (Grid 11) := box17503_15_gram1890_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run24_eq : (box17503_15_gram1890_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a5)) = box17503_15_gram1890_run24 := by decide +kernel

private def box17503_15_gram1890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1890_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a28590439052))).map Grid.toRows)
private def box17503_15_gram1890_run32 : Option (Grid 11) := box17503_15_gram1890_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run32_eq : (box17503_15_gram1890_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a28590439052)) = box17503_15_gram1890_run32 := by decide +kernel

private def box17503_15_gram1890_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1890_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130))).map Grid.toRows)
private def box17503_15_gram1890_run40 : Option (Grid 11) := box17503_15_gram1890_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run40_eq : (box17503_15_gram1890_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130)) = box17503_15_gram1890_run40 := by decide +kernel

private def box17503_15_gram1890_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1890_run40.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_15_gram1890_run48 : Option (Grid 11) := box17503_15_gram1890_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1890_run48_eq : (box17503_15_gram1890_run40.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_15_gram1890_run48 := by decide +kernel

private theorem box17503_15_gram1890_run : box17503_15_gram1889_left.bind (run row17503Orientation.signs 51 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a285a94384a140a1a381a081) = box17503_15_gram1890_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a285a94384a140a1a381a081 box17503_15_gram1890_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a8 box17503_15_gram1890_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295 box17503_15_gram1890_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a5 box17503_15_gram1890_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a28590439052 box17503_15_gram1890_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a14381a251a9415021849091802130 box17503_15_gram1890_run40_eq (box17503_15_gram1890_run48_eq))))))

def box17503_15_gram1890 : Tree 11 := .close 51 0x80944093905292a14381a251a9415021849091802130321093a832a882a58295a2859043905292a1a25150212130321095a832a882a58295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_15_gram1890_checked : box17503_15_gram1890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1889_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1890_run (by decide +kernel)

private def box17503_15_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1889_right.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a851a8a285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1891_run0 : Option (Grid 11) := box17503_15_gram1891_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1891_run0_eq : (box17503_15_gram1889_right.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a851a8a285a94384a140a1a381a08182a0)) = box17503_15_gram1891_run0 := by decide +kernel

private def box17503_15_gram1891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1891_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a8))).map Grid.toRows)
private def box17503_15_gram1891_run8 : Option (Grid 11) := box17503_15_gram1891_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1891_run8_eq : (box17503_15_gram1891_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a8)) = box17503_15_gram1891_run8 := by decide +kernel

private def box17503_15_gram1891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1891_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043))).map Grid.toRows)
private def box17503_15_gram1891_run16 : Option (Grid 11) := box17503_15_gram1891_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1891_run16_eq : (box17503_15_gram1891_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043)) = box17503_15_gram1891_run16 := by decide +kernel

private def box17503_15_gram1891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1891_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130))).map Grid.toRows)
private def box17503_15_gram1891_run24 : Option (Grid 11) := box17503_15_gram1891_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1891_run24_eq : (box17503_15_gram1891_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a041a280918082a940988295a2859052a2512130)) = box17503_15_gram1891_run24 := by decide +kernel

private def box17503_15_gram1891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1891_run24.bind (run row17503Orientation.signs 5 0x809490a2a941a041a280))).map Grid.toRows)
private def box17503_15_gram1891_run32 : Option (Grid 11) := box17503_15_gram1891_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1891_run32_eq : (box17503_15_gram1891_run24.bind (run row17503Orientation.signs 5 0x809490a2a941a041a280)) = box17503_15_gram1891_run32 := by decide +kernel

private theorem box17503_15_gram1891_run : box17503_15_gram1889_right.bind (run row17503Orientation.signs 37 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a851a8a285a94384a140a1a381a08182a0) = box17503_15_gram1891_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a851a8a285a94384a140a1a381a08182a0 box17503_15_gram1891_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a8 box17503_15_gram1891_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043 box17503_15_gram1891_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a941a041a280918082a940988295a2859052a2512130 box17503_15_gram1891_run24_eq (box17503_15_gram1891_run32_eq))))

def box17503_15_gram1891 : Tree 11 := .close 37 0x809490a2a941a041a280918082a940988295a2859052a2512130321095a832a88295a2859285a9439043504354a1438182a021a095a893a853a851a8a285a94384a140a1a381a08182a0
private theorem box17503_15_gram1891_checked : box17503_15_gram1891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1889_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1891_run (by decide +kernel)

def box17503_15_gram1889 : Tree 11 := .split 21 0x82a0a25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a9434381a25151a884a1a381a081 8 10 (-72169850332888) box17503_15_gram1890 box17503_15_gram1891
private theorem box17503_15_gram1889_checked : box17503_15_gram1889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1888_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1889_run box17503_15_gram1889_left_eq box17503_15_gram1889_right_eq box17503_15_gram1890_checked box17503_15_gram1891_checked

private def box17503_15_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1888_right.bind (run row17503Orientation.signs 8 0xa251215093a851a4a94393a8a943438151a850a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1892_run0 : Option (Grid 11) := box17503_15_gram1892_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1892_run0_eq : (box17503_15_gram1888_right.bind (run row17503Orientation.signs 8 0xa251215093a851a4a94393a8a943438151a850a884a1a381a081)) = box17503_15_gram1892_run0 := by decide +kernel

private def box17503_15_gram1892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1892_run0.bind (run row17503Orientation.signs 5 0xa251215093a851a4a943))).map Grid.toRows)
private def box17503_15_gram1892_run8 : Option (Grid 11) := box17503_15_gram1892_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1892_run8_eq : (box17503_15_gram1892_run0.bind (run row17503Orientation.signs 5 0xa251215093a851a4a943)) = box17503_15_gram1892_run8 := by decide +kernel

private theorem box17503_15_gram1892_run : box17503_15_gram1888_right.bind (run row17503Orientation.signs 13 0xa251215093a851a4a94393a8a943438151a850a884a1a381a081) = box17503_15_gram1892_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa251215093a851a4a94393a8a943438151a850a884a1a381a081 box17503_15_gram1892_run0_eq (box17503_15_gram1892_run8_eq)

private def box17503_15_gram1892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1892_run8 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1892_left : Option (Grid 11) := box17503_15_gram1892_leftRows.map Grid.ofRows
private theorem box17503_15_gram1892_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1892_run8 0 0 8 10 (-72169850332888) false = box17503_15_gram1892_left := by decide +kernel

private def box17503_15_gram1892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1892_run8 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1892_right : Option (Grid 11) := box17503_15_gram1892_rightRows.map Grid.ofRows
private theorem box17503_15_gram1892_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1892_run8 0 0 8 10 (-72169850332888) true = box17503_15_gram1892_right := by decide +kernel

private def box17503_15_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1892_left.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a850a891a4a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1893_run0 : Option (Grid 11) := box17503_15_gram1893_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run0_eq : (box17503_15_gram1892_left.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a850a891a4a94387a184a140a1a381a081)) = box17503_15_gram1893_run0 := by decide +kernel

private def box17503_15_gram1893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run0.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a8))).map Grid.toRows)
private def box17503_15_gram1893_run8 : Option (Grid 11) := box17503_15_gram1893_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run8_eq : (box17503_15_gram1893_run0.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a8)) = box17503_15_gram1893_run8 := by decide +kernel

private def box17503_15_gram1893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run8.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a1))).map Grid.toRows)
private def box17503_15_gram1893_run16 : Option (Grid 11) := box17503_15_gram1893_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run16_eq : (box17503_15_gram1893_run8.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a1)) = box17503_15_gram1893_run16 := by decide +kernel

private def box17503_15_gram1893_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run16.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a0))).map Grid.toRows)
private def box17503_15_gram1893_run24 : Option (Grid 11) := box17503_15_gram1893_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run24_eq : (box17503_15_gram1893_run16.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a0)) = box17503_15_gram1893_run24 := by decide +kernel

private def box17503_15_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run24.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8))).map Grid.toRows)
private def box17503_15_gram1893_run32 : Option (Grid 11) := box17503_15_gram1893_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run32_eq : (box17503_15_gram1893_run24.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8)) = box17503_15_gram1893_run32 := by decide +kernel

private def box17503_15_gram1893_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run32.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052))).map Grid.toRows)
private def box17503_15_gram1893_run40 : Option (Grid 11) := box17503_15_gram1893_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run40_eq : (box17503_15_gram1893_run32.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052)) = box17503_15_gram1893_run40 := by decide +kernel

private def box17503_15_gram1893_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run40.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a251823165215021869091802130))).map Grid.toRows)
private def box17503_15_gram1893_run48 : Option (Grid 11) := box17503_15_gram1893_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run48_eq : (box17503_15_gram1893_run40.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a19081a251823165215021869091802130)) = box17503_15_gram1893_run48 := by decide +kernel

private def box17503_15_gram1893_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run48.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a1))).map Grid.toRows)
private def box17503_15_gram1893_run56 : Option (Grid 11) := box17503_15_gram1893_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run56_eq : (box17503_15_gram1893_run48.bind (run row17503Orientation.signs 8 0x605464926092509264826082905292a142a1)) = box17503_15_gram1893_run56 := by decide +kernel

private def box17503_15_gram1893_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1893_run56.bind (run row17503Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17503_15_gram1893_run64 : Option (Grid 11) := box17503_15_gram1893_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1893_run64_eq : (box17503_15_gram1893_run56.bind (run row17503Orientation.signs 1 0x6054)) = box17503_15_gram1893_run64 := by decide +kernel

private theorem box17503_15_gram1893_run : box17503_15_gram1892_left.bind (run row17503Orientation.signs 65 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a850a891a4a94387a184a140a1a381a081) = box17503_15_gram1893_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a850a891a4a94387a184a140a1a381a081 box17503_15_gram1893_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a8 box17503_15_gram1893_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a1 box17503_15_gram1893_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a0 box17503_15_gram1893_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8 box17503_15_gram1893_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052 box17503_15_gram1893_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x605464926092509264826082905292a142a19081a251823165215021869091802130 box17503_15_gram1893_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x605464926092509264826082905292a142a1 box17503_15_gram1893_run56_eq (box17503_15_gram1893_run64_eq))))))))

def box17503_15_gram1893 : Tree 11 := .close 65 0x605464926092509264826082905292a142a19081a2518231652150218690918021306120321032a8429682a5a28561949052605292a19081a25150212130321032a8659886a7a6978295a2859285a25121a064a997a895a882a5829551a4a94354a192a14381a25121a095a893a891a851a850a891a4a94387a184a140a1a381a081
private theorem box17503_15_gram1893_checked : box17503_15_gram1893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1892_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1893_run (by decide +kernel)

private def box17503_15_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1892_right.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a853a891a851a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1894_run0 : Option (Grid 11) := box17503_15_gram1894_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1894_run0_eq : (box17503_15_gram1892_right.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a853a891a851a8a94384a140a1a381a081)) = box17503_15_gram1894_run0 := by decide +kernel

private def box17503_15_gram1894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1894_run0.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a8))).map Grid.toRows)
private def box17503_15_gram1894_run8 : Option (Grid 11) := box17503_15_gram1894_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1894_run8_eq : (box17503_15_gram1894_run0.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a8)) = box17503_15_gram1894_run8 := by decide +kernel

private def box17503_15_gram1894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1894_run8.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a94390435043))).map Grid.toRows)
private def box17503_15_gram1894_run16 : Option (Grid 11) := box17503_15_gram1894_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1894_run16_eq : (box17503_15_gram1894_run8.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a94390435043)) = box17503_15_gram1894_run16 := by decide +kernel

private def box17503_15_gram1894_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1894_run16.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a9))).map Grid.toRows)
private def box17503_15_gram1894_run24 : Option (Grid 11) := box17503_15_gram1894_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1894_run24_eq : (box17503_15_gram1894_run16.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a9)) = box17503_15_gram1894_run24 := by decide +kernel

private def box17503_15_gram1894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1894_run24.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295))).map Grid.toRows)
private def box17503_15_gram1894_run32 : Option (Grid 11) := box17503_15_gram1894_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1894_run32_eq : (box17503_15_gram1894_run24.bind (run row17503Orientation.signs 8 0x312032942194429392a1a2804280918042302130321032a8429682a58295)) = box17503_15_gram1894_run32 := by decide +kernel

private def box17503_15_gram1894_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1894_run32.bind (run row17503Orientation.signs 7 0x312032942194429392a1a2804280))).map Grid.toRows)
private def box17503_15_gram1894_run40 : Option (Grid 11) := box17503_15_gram1894_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1894_run40_eq : (box17503_15_gram1894_run32.bind (run row17503Orientation.signs 7 0x312032942194429392a1a2804280)) = box17503_15_gram1894_run40 := by decide +kernel

private theorem box17503_15_gram1894_run : box17503_15_gram1892_right.bind (run row17503Orientation.signs 47 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a853a891a851a8a94384a140a1a381a081) = box17503_15_gram1894_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a853a891a851a8a94384a140a1a381a081 box17503_15_gram1894_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a8 box17503_15_gram1894_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a94390435043 box17503_15_gram1894_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a9 box17503_15_gram1894_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x312032942194429392a1a2804280918042302130321032a8429682a58295 box17503_15_gram1894_run32_eq (box17503_15_gram1894_run40_eq)))))

def box17503_15_gram1894 : Tree 11 := .close 47 0x312032942194429392a1a2804280918042302130321032a8429682a58295a285905292a1a25142512130321064a995a893a832a8829591a4a9439043504354a192a14381a25182a021a095a893a853a891a851a8a94384a140a1a381a081
private theorem box17503_15_gram1894_checked : box17503_15_gram1894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1892_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1894_run (by decide +kernel)

def box17503_15_gram1892 : Tree 11 := .split 13 0xa251215093a851a4a94393a8a943438151a850a884a1a381a081 8 10 (-72169850332888) box17503_15_gram1893 box17503_15_gram1894
private theorem box17503_15_gram1892_checked : box17503_15_gram1892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1888_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1892_run box17503_15_gram1892_left_eq box17503_15_gram1892_right_eq box17503_15_gram1893_checked box17503_15_gram1894_checked

def box17503_15_gram1888 : Tree 11 := .split 11 0x954354a153a851a850a1a38193814381a08184318031 1 10 (145841692991968) box17503_15_gram1889 box17503_15_gram1892
private theorem box17503_15_gram1888_checked : box17503_15_gram1888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1884_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1888_run box17503_15_gram1888_left_eq box17503_15_gram1888_right_eq box17503_15_gram1889_checked box17503_15_gram1892_checked

def box17503_15_gram1884 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (165292165390749) box17503_15_gram1885 box17503_15_gram1888
private theorem box17503_15_gram1884_checked : box17503_15_gram1884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1883_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1884_run box17503_15_gram1884_left_eq box17503_15_gram1884_right_eq box17503_15_gram1885_checked box17503_15_gram1888_checked

private def box17503_15_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1883_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_15_gram1895_run0 : Option (Grid 11) := box17503_15_gram1895_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1895_run0_eq : (box17503_15_gram1883_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_15_gram1895_run0 := by decide +kernel

private theorem box17503_15_gram1895_run : box17503_15_gram1883_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_15_gram1895_run0 :=
  box17503_15_gram1895_run0_eq

private def box17503_15_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1895_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1895_left : Option (Grid 11) := box17503_15_gram1895_leftRows.map Grid.ofRows
private theorem box17503_15_gram1895_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1895_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1895_left := by decide +kernel

private def box17503_15_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1895_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1895_right : Option (Grid 11) := box17503_15_gram1895_rightRows.map Grid.ofRows
private theorem box17503_15_gram1895_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1895_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1895_right := by decide +kernel

private def box17503_15_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1895_left.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081a25153a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1896_run0 : Option (Grid 11) := box17503_15_gram1896_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1896_run0_eq : (box17503_15_gram1895_left.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081a25153a851a850a884a1a381a0818031)) = box17503_15_gram1896_run0 := by decide +kernel

private def box17503_15_gram1896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1896_run0.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081))).map Grid.toRows)
private def box17503_15_gram1896_run8 : Option (Grid 11) := box17503_15_gram1896_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1896_run8_eq : (box17503_15_gram1896_run0.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081)) = box17503_15_gram1896_run8 := by decide +kernel

private def box17503_15_gram1896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1896_run8.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a943))).map Grid.toRows)
private def box17503_15_gram1896_run16 : Option (Grid 11) := box17503_15_gram1896_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1896_run16_eq : (box17503_15_gram1896_run8.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a943)) = box17503_15_gram1896_run16 := by decide +kernel

private def box17503_15_gram1896_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1896_run16.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a0))).map Grid.toRows)
private def box17503_15_gram1896_run24 : Option (Grid 11) := box17503_15_gram1896_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1896_run24_eq : (box17503_15_gram1896_run16.bind (run row17503Orientation.signs 8 0xa0949084a943905250a140a1a0418490a980431040989052928582a0)) = box17503_15_gram1896_run24 := by decide +kernel

private def box17503_15_gram1896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1896_run24.bind (run row17503Orientation.signs 6 0xa0949084a943905250a140a1))).map Grid.toRows)
private def box17503_15_gram1896_run32 : Option (Grid 11) := box17503_15_gram1896_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1896_run32_eq : (box17503_15_gram1896_run24.bind (run row17503Orientation.signs 6 0xa0949084a943905250a140a1)) = box17503_15_gram1896_run32 := by decide +kernel

private theorem box17503_15_gram1896_run : box17503_15_gram1895_left.bind (run row17503Orientation.signs 38 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081a25153a851a850a884a1a381a0818031) = box17503_15_gram1896_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081a25153a851a850a884a1a381a0818031 box17503_15_gram1896_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081 box17503_15_gram1896_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a943 box17503_15_gram1896_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa0949084a943905250a140a1a0418490a980431040989052928582a0 box17503_15_gram1896_run24_eq (box17503_15_gram1896_run32_eq))))

def box17503_15_gram1896 : Tree 11 := .close 38 0xa0949084a943905250a140a1a0418490a980431040989052928582a095a8a285a943954382a093a8a285a94382a093a8a94354a1a981938143814081a25153a851a850a884a1a381a0818031
private theorem box17503_15_gram1896_checked : box17503_15_gram1896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1895_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1896_run (by decide +kernel)

private def box17503_15_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1895_right.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a981a38193818031))).map Grid.toRows)
private def box17503_15_gram1897_run0 : Option (Grid 11) := box17503_15_gram1897_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1897_run0_eq : (box17503_15_gram1895_right.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a981a38193818031)) = box17503_15_gram1897_run0 := by decide +kernel

private def box17503_15_gram1897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1897_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_15_gram1897_run8 : Option (Grid 11) := box17503_15_gram1897_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1897_run8_eq : (box17503_15_gram1897_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_15_gram1897_run8 := by decide +kernel

private theorem box17503_15_gram1897_run : box17503_15_gram1895_right.bind (run row17503Orientation.signs 10 0x954354a1438153a851a884a1a981a38193818031) = box17503_15_gram1897_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a1438153a851a884a1a981a38193818031 box17503_15_gram1897_run0_eq (box17503_15_gram1897_run8_eq)

private def box17503_15_gram1897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1897_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1897_left : Option (Grid 11) := box17503_15_gram1897_leftRows.map Grid.ofRows
private theorem box17503_15_gram1897_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1897_run8 0 0 1 10 (145841692991968) false = box17503_15_gram1897_left := by decide +kernel

private def box17503_15_gram1897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1897_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1897_right : Option (Grid 11) := box17503_15_gram1897_rightRows.map Grid.ofRows
private theorem box17503_15_gram1897_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1897_run8 0 0 1 10 (145841692991968) true = box17503_15_gram1897_right := by decide +kernel

private def box17503_15_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1897_left.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1898_run0 : Option (Grid 11) := box17503_15_gram1898_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run0_eq : (box17503_15_gram1897_left.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a853a851a850a8a94384a140a1a381a081)) = box17503_15_gram1898_run0 := by decide +kernel

private def box17503_15_gram1898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1898_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a8))).map Grid.toRows)
private def box17503_15_gram1898_run8 : Option (Grid 11) := box17503_15_gram1898_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run8_eq : (box17503_15_gram1898_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a8)) = box17503_15_gram1898_run8 := by decide +kernel

private def box17503_15_gram1898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1898_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8))).map Grid.toRows)
private def box17503_15_gram1898_run16 : Option (Grid 11) := box17503_15_gram1898_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run16_eq : (box17503_15_gram1898_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8)) = box17503_15_gram1898_run16 := by decide +kernel

private def box17503_15_gram1898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1898_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285))).map Grid.toRows)
private def box17503_15_gram1898_run24 : Option (Grid 11) := box17503_15_gram1898_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run24_eq : (box17503_15_gram1898_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285)) = box17503_15_gram1898_run24 := by decide +kernel

private def box17503_15_gram1898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1898_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a8))).map Grid.toRows)
private def box17503_15_gram1898_run32 : Option (Grid 11) := box17503_15_gram1898_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run32_eq : (box17503_15_gram1898_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a8)) = box17503_15_gram1898_run32 := by decide +kernel

private def box17503_15_gram1898_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1898_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098))).map Grid.toRows)
private def box17503_15_gram1898_run40 : Option (Grid 11) := box17503_15_gram1898_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run40_eq : (box17503_15_gram1898_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a941a0419180a2984098)) = box17503_15_gram1898_run40 := by decide +kernel

private def box17503_15_gram1898_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1898_run40.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1898_run48 : Option (Grid 11) := box17503_15_gram1898_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1898_run48_eq : (box17503_15_gram1898_run40.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1898_run48 := by decide +kernel

private theorem box17503_15_gram1898_run : box17503_15_gram1897_left.bind (run row17503Orientation.signs 49 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a853a851a850a8a94384a140a1a381a081) = box17503_15_gram1898_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a853a851a850a8a94384a140a1a381a081 box17503_15_gram1898_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a8 box17503_15_gram1898_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8 box17503_15_gram1898_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285 box17503_15_gram1898_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a8 box17503_15_gram1898_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905240a1a941a0419180a2984098 box17503_15_gram1898_run40_eq (box17503_15_gram1898_run48_eq))))))

def box17503_15_gram1898 : Tree 11 := .close 49 0x809490a2905240a1a941a0419180a2984098829592859052a9419180913095a893a891849084a9435043438184909052a285928582a095a893a8a285a94382a093a8a285a94382a054a14381a251215093a853a851a850a8a94384a140a1a381a081
private theorem box17503_15_gram1898_checked : box17503_15_gram1898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1897_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1898_run (by decide +kernel)

private def box17503_15_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1897_right.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1899_run0 : Option (Grid 11) := box17503_15_gram1899_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run0_eq : (box17503_15_gram1897_right.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a853a851a850a8a94384a140a1a381a081)) = box17503_15_gram1899_run0 := by decide +kernel

private def box17503_15_gram1899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_run0.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a8))).map Grid.toRows)
private def box17503_15_gram1899_run8 : Option (Grid 11) := box17503_15_gram1899_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run8_eq : (box17503_15_gram1899_run0.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a8)) = box17503_15_gram1899_run8 := by decide +kernel

private def box17503_15_gram1899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_run8.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_15_gram1899_run16 : Option (Grid 11) := box17503_15_gram1899_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run16_eq : (box17503_15_gram1899_run8.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285)) = box17503_15_gram1899_run16 := by decide +kernel

private def box17503_15_gram1899_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_run16.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a943))).map Grid.toRows)
private def box17503_15_gram1899_run24 : Option (Grid 11) := box17503_15_gram1899_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run24_eq : (box17503_15_gram1899_run16.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a943)) = box17503_15_gram1899_run24 := by decide +kernel

private def box17503_15_gram1899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_run24.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295))).map Grid.toRows)
private def box17503_15_gram1899_run32 : Option (Grid 11) := box17503_15_gram1899_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run32_eq : (box17503_15_gram1899_run24.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295)) = box17503_15_gram1899_run32 := by decide +kernel

private def box17503_15_gram1899_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_run32.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a2859052))).map Grid.toRows)
private def box17503_15_gram1899_run40 : Option (Grid 11) := box17503_15_gram1899_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run40_eq : (box17503_15_gram1899_run32.bind (run row17503Orientation.signs 8 0x95a88295a94395a893a8a943438182a08490a2859052)) = box17503_15_gram1899_run40 := by decide +kernel

private def box17503_15_gram1899_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_run40.bind (run row17503Orientation.signs 3 0x95a88295a943))).map Grid.toRows)
private def box17503_15_gram1899_run48 : Option (Grid 11) := box17503_15_gram1899_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1899_run48_eq : (box17503_15_gram1899_run40.bind (run row17503Orientation.signs 3 0x95a88295a943)) = box17503_15_gram1899_run48 := by decide +kernel

private theorem box17503_15_gram1899_run : box17503_15_gram1897_right.bind (run row17503Orientation.signs 51 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a853a851a850a8a94384a140a1a381a081) = box17503_15_gram1899_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a853a851a850a8a94384a140a1a381a081 box17503_15_gram1899_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a8 box17503_15_gram1899_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285 box17503_15_gram1899_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a943 box17503_15_gram1899_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295 box17503_15_gram1899_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x95a88295a94395a893a8a943438182a08490a2859052 box17503_15_gram1899_run40_eq (box17503_15_gram1899_run48_eq))))))

private def box17503_15_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1899_run48 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1899_left : Option (Grid 11) := box17503_15_gram1899_leftRows.map Grid.ofRows
private theorem box17503_15_gram1899_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1899_run48 0 0 8 10 (-59891209889708) false = box17503_15_gram1899_left := by decide +kernel

private def box17503_15_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1899_run48 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1899_right : Option (Grid 11) := box17503_15_gram1899_rightRows.map Grid.ofRows
private theorem box17503_15_gram1899_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1899_run48 0 0 8 10 (-59891209889708) true = box17503_15_gram1899_right := by decide +kernel

private def box17503_15_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_left.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a88295a2859285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1900_run0 : Option (Grid 11) := box17503_15_gram1900_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1900_run0_eq : (box17503_15_gram1899_left.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a88295a2859285a94384a140a1a381a081)) = box17503_15_gram1900_run0 := by decide +kernel

private def box17503_15_gram1900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1900_run0.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a8))).map Grid.toRows)
private def box17503_15_gram1900_run8 : Option (Grid 11) := box17503_15_gram1900_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1900_run8_eq : (box17503_15_gram1900_run0.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a8)) = box17503_15_gram1900_run8 := by decide +kernel

private def box17503_15_gram1900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1900_run8.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a943))).map Grid.toRows)
private def box17503_15_gram1900_run16 : Option (Grid 11) := box17503_15_gram1900_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1900_run16_eq : (box17503_15_gram1900_run8.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a943)) = box17503_15_gram1900_run16 := by decide +kernel

private def box17503_15_gram1900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1900_run16.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a9))).map Grid.toRows)
private def box17503_15_gram1900_run24 : Option (Grid 11) := box17503_15_gram1900_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1900_run24_eq : (box17503_15_gram1900_run16.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a9)) = box17503_15_gram1900_run24 := by decide +kernel

private def box17503_15_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1900_run24.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941))).map Grid.toRows)
private def box17503_15_gram1900_run32 : Option (Grid 11) := box17503_15_gram1900_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1900_run32_eq : (box17503_15_gram1900_run24.bind (run row17503Orientation.signs 8 0x40988094409390a292a140a14381a941)) = box17503_15_gram1900_run32 := by decide +kernel

private theorem box17503_15_gram1900_run : box17503_15_gram1899_left.bind (run row17503Orientation.signs 40 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a88295a2859285a94384a140a1a381a081) = box17503_15_gram1900_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a88295a2859285a94384a140a1a381a081 box17503_15_gram1900_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a8 box17503_15_gram1900_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a943 box17503_15_gram1900_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a9 box17503_15_gram1900_run24_eq (box17503_15_gram1900_run32_eq))))

def box17503_15_gram1900 : Tree 11 := .close 40 0x40988094409390a292a140a14381a941a0418490a280918091302130321082a993a832a840988295a285928591a4a94390439052438182a021a095a893a850a88295a2859285a94384a140a1a381a081
private theorem box17503_15_gram1900_checked : box17503_15_gram1900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1899_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1900_run (by decide +kernel)

private def box17503_15_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1899_right.bind (run row17503Orientation.signs 8 0x8410409880944093905295a893a850a89285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1901_run0 : Option (Grid 11) := box17503_15_gram1901_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1901_run0_eq : (box17503_15_gram1899_right.bind (run row17503Orientation.signs 8 0x8410409880944093905295a893a850a89285a94384a140a1a381a08182a0)) = box17503_15_gram1901_run0 := by decide +kernel

private def box17503_15_gram1901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1901_run0.bind (run row17503Orientation.signs 7 0x8410409880944093905295a893a8))).map Grid.toRows)
private def box17503_15_gram1901_run8 : Option (Grid 11) := box17503_15_gram1901_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1901_run8_eq : (box17503_15_gram1901_run0.bind (run row17503Orientation.signs 7 0x8410409880944093905295a893a8)) = box17503_15_gram1901_run8 := by decide +kernel

private theorem box17503_15_gram1901_run : box17503_15_gram1899_right.bind (run row17503Orientation.signs 15 0x8410409880944093905295a893a850a89285a94384a140a1a381a08182a0) = box17503_15_gram1901_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8410409880944093905295a893a850a89285a94384a140a1a381a08182a0 box17503_15_gram1901_run0_eq (box17503_15_gram1901_run8_eq)

def box17503_15_gram1901 : Tree 11 := .close 15 0x8410409880944093905295a893a850a89285a94384a140a1a381a08182a0
private theorem box17503_15_gram1901_checked : box17503_15_gram1901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1899_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1901_run (by decide +kernel)

def box17503_15_gram1899 : Tree 11 := .split 51 0x95a88295a94395a893a8a943438182a08490a28590528295928582a095a8a285a94382a08295a28582a095a893a88295a2859285a94382a095a893a8a285a94382a093a8a285a94382a0a2512150504354a1438193a853a851a850a8a94384a140a1a381a081 8 10 (-59891209889708) box17503_15_gram1900 box17503_15_gram1901
private theorem box17503_15_gram1899_checked : box17503_15_gram1899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1897_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1899_run box17503_15_gram1899_left_eq box17503_15_gram1899_right_eq box17503_15_gram1900_checked box17503_15_gram1901_checked

def box17503_15_gram1897 : Tree 11 := .split 10 0x954354a1438153a851a884a1a981a38193818031 1 10 (145841692991968) box17503_15_gram1898 box17503_15_gram1899
private theorem box17503_15_gram1897_checked : box17503_15_gram1897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1895_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1897_run box17503_15_gram1897_left_eq box17503_15_gram1897_right_eq box17503_15_gram1898_checked box17503_15_gram1899_checked

def box17503_15_gram1895 : Tree 11 := .split 3 0x9031938191a8 1 8 (165292165390749) box17503_15_gram1896 box17503_15_gram1897
private theorem box17503_15_gram1895_checked : box17503_15_gram1895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1883_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1895_run box17503_15_gram1895_left_eq box17503_15_gram1895_right_eq box17503_15_gram1896_checked box17503_15_gram1897_checked

def box17503_15_gram1883 : Tree 11 := .split 2 0x91a451a4 8 10 (-66030530111298) box17503_15_gram1884 box17503_15_gram1895
theorem box17503_15_gram1883_checked : box17503_15_gram1883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1863_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1883_run box17503_15_gram1883_left_eq box17503_15_gram1883_right_eq box17503_15_gram1884_checked box17503_15_gram1895_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
