module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram943_run : box17503_2_gram942_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram942_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram942_left

private def box17503_2_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram942_left 0 0 1 10 (169684363381540) false).map Grid.toRows)
private def box17503_2_gram943_left : Option (Grid 11) := box17503_2_gram943_leftRows.map Grid.ofRows
private theorem box17503_2_gram943_left_eq : splitChild? row17503Orientation.signs box17503_2_gram942_left 0 0 1 10 (169684363381540) false = box17503_2_gram943_left := by decide +kernel

private def box17503_2_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram942_left 0 0 1 10 (169684363381540) true).map Grid.toRows)
private def box17503_2_gram943_right : Option (Grid 11) := box17503_2_gram943_rightRows.map Grid.ofRows
private theorem box17503_2_gram943_right_eq : splitChild? row17503Orientation.signs box17503_2_gram942_left 0 0 1 10 (169684363381540) true = box17503_2_gram943_right := by decide +kernel

private theorem box17503_2_gram944_run : box17503_2_gram943_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram943_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram943_left

private def box17503_2_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram943_left 0 0 8 10 (-14746568900761) false).map Grid.toRows)
private def box17503_2_gram944_left : Option (Grid 11) := box17503_2_gram944_leftRows.map Grid.ofRows
private theorem box17503_2_gram944_left_eq : splitChild? row17503Orientation.signs box17503_2_gram943_left 0 0 8 10 (-14746568900761) false = box17503_2_gram944_left := by decide +kernel

private def box17503_2_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram943_left 0 0 8 10 (-14746568900761) true).map Grid.toRows)
private def box17503_2_gram944_right : Option (Grid 11) := box17503_2_gram944_rightRows.map Grid.ofRows
private theorem box17503_2_gram944_right_eq : splitChild? row17503Orientation.signs box17503_2_gram943_left 0 0 8 10 (-14746568900761) true = box17503_2_gram944_right := by decide +kernel

private def box17503_2_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram944_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_2_gram945_run0 : Option (Grid 11) := box17503_2_gram945_run0Rows.map Grid.ofRows
private theorem box17503_2_gram945_run0_eq : (box17503_2_gram944_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_2_gram945_run0 := by decide +kernel

private theorem box17503_2_gram945_run : box17503_2_gram944_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_2_gram945_run0 :=
  box17503_2_gram945_run0_eq

private def box17503_2_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram945_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram945_left : Option (Grid 11) := box17503_2_gram945_leftRows.map Grid.ofRows
private theorem box17503_2_gram945_left_eq : splitChild? row17503Orientation.signs box17503_2_gram945_run0 0 0 1 8 (120579426961502) false = box17503_2_gram945_left := by decide +kernel

private def box17503_2_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram945_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram945_right : Option (Grid 11) := box17503_2_gram945_rightRows.map Grid.ofRows
private theorem box17503_2_gram945_right_eq : splitChild? row17503Orientation.signs box17503_2_gram945_run0 0 0 1 8 (120579426961502) true = box17503_2_gram945_right := by decide +kernel

private def box17503_2_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram945_left.bind (run row17503Orientation.signs 8 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031))).map Grid.toRows)
private def box17503_2_gram946_run0 : Option (Grid 11) := box17503_2_gram946_run0Rows.map Grid.ofRows
private theorem box17503_2_gram946_run0_eq : (box17503_2_gram945_left.bind (run row17503Orientation.signs 8 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031)) = box17503_2_gram946_run0 := by decide +kernel

private def box17503_2_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram946_run0.bind (run row17503Orientation.signs 8 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250))).map Grid.toRows)
private def box17503_2_gram946_run8 : Option (Grid 11) := box17503_2_gram946_run8Rows.map Grid.ofRows
private theorem box17503_2_gram946_run8_eq : (box17503_2_gram946_run0.bind (run row17503Orientation.signs 8 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250)) = box17503_2_gram946_run8 := by decide +kernel

private def box17503_2_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram946_run8.bind (run row17503Orientation.signs 8 0x509450929582905290819231403154a082a032a021a0958021a8a2859184))).map Grid.toRows)
private def box17503_2_gram946_run16 : Option (Grid 11) := box17503_2_gram946_run16Rows.map Grid.ofRows
private theorem box17503_2_gram946_run16_eq : (box17503_2_gram946_run8.bind (run row17503Orientation.signs 8 0x509450929582905290819231403154a082a032a021a0958021a8a2859184)) = box17503_2_gram946_run16 := by decide +kernel

private def box17503_2_gram946_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram946_run16.bind (run row17503Orientation.signs 7 0x5094509295829052908192314031))).map Grid.toRows)
private def box17503_2_gram946_run24 : Option (Grid 11) := box17503_2_gram946_run24Rows.map Grid.ofRows
private theorem box17503_2_gram946_run24_eq : (box17503_2_gram946_run16.bind (run row17503Orientation.signs 7 0x5094509295829052908192314031)) = box17503_2_gram946_run24 := by decide +kernel

private theorem box17503_2_gram946_run : box17503_2_gram945_left.bind (run row17503Orientation.signs 31 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031) = box17503_2_gram946_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031 box17503_2_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250 box17503_2_gram946_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x509450929582905290819231403154a082a032a021a0958021a8a2859184 box17503_2_gram946_run16_eq (box17503_2_gram946_run24_eq)))

def box17503_2_gram946 : Tree 11 := .close 31 0x509450929582905290819231403154a082a032a021a0958021a8a2859184908493814381408184a082a0a380a250431050a891a490a440a1a981a0818031
private theorem box17503_2_gram946_checked : box17503_2_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram945_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram946_run (by decide +kernel)

private def box17503_2_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram945_right.bind (run row17503Orientation.signs 5 0x51a490319381a0818031))).map Grid.toRows)
private def box17503_2_gram947_run0 : Option (Grid 11) := box17503_2_gram947_run0Rows.map Grid.ofRows
private theorem box17503_2_gram947_run0_eq : (box17503_2_gram945_right.bind (run row17503Orientation.signs 5 0x51a490319381a0818031)) = box17503_2_gram947_run0 := by decide +kernel

private theorem box17503_2_gram947_run : box17503_2_gram945_right.bind (run row17503Orientation.signs 5 0x51a490319381a0818031) = box17503_2_gram947_run0 :=
  box17503_2_gram947_run0_eq

private def box17503_2_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram947_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram947_left : Option (Grid 11) := box17503_2_gram947_leftRows.map Grid.ofRows
private theorem box17503_2_gram947_left_eq : splitChild? row17503Orientation.signs box17503_2_gram947_run0 0 0 1 10 (156772880508141) false = box17503_2_gram947_left := by decide +kernel

private def box17503_2_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram947_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram947_right : Option (Grid 11) := box17503_2_gram947_rightRows.map Grid.ofRows
private theorem box17503_2_gram947_right_eq : splitChild? row17503Orientation.signs box17503_2_gram947_run0 0 0 1 10 (156772880508141) true = box17503_2_gram947_right := by decide +kernel

private def box17503_2_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram947_left.bind (run row17503Orientation.signs 8 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a25184a051a850a89184908484a140a1a081))).map Grid.toRows)
private def box17503_2_gram948_run0 : Option (Grid 11) := box17503_2_gram948_run0Rows.map Grid.ofRows
private theorem box17503_2_gram948_run0_eq : (box17503_2_gram947_left.bind (run row17503Orientation.signs 8 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a25184a051a850a89184908484a140a1a081)) = box17503_2_gram948_run0 := by decide +kernel

private def box17503_2_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram948_run0.bind (run row17503Orientation.signs 8 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a251))).map Grid.toRows)
private def box17503_2_gram948_run8 : Option (Grid 11) := box17503_2_gram948_run8Rows.map Grid.ofRows
private theorem box17503_2_gram948_run8_eq : (box17503_2_gram948_run0.bind (run row17503Orientation.signs 8 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a251)) = box17503_2_gram948_run8 := by decide +kernel

private def box17503_2_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram948_run8.bind (run row17503Orientation.signs 8 0x21a44293924342a021a0a24032404298a2859285))).map Grid.toRows)
private def box17503_2_gram948_run16 : Option (Grid 11) := box17503_2_gram948_run16Rows.map Grid.ofRows
private theorem box17503_2_gram948_run16_eq : (box17503_2_gram948_run8.bind (run row17503Orientation.signs 8 0x21a44293924342a021a0a24032404298a2859285)) = box17503_2_gram948_run16 := by decide +kernel

private def box17503_2_gram948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram948_run16.bind (run row17503Orientation.signs 2 0x21a44293))).map Grid.toRows)
private def box17503_2_gram948_run24 : Option (Grid 11) := box17503_2_gram948_run24Rows.map Grid.ofRows
private theorem box17503_2_gram948_run24_eq : (box17503_2_gram948_run16.bind (run row17503Orientation.signs 2 0x21a44293)) = box17503_2_gram948_run24 := by decide +kernel

private theorem box17503_2_gram948_run : box17503_2_gram947_left.bind (run row17503Orientation.signs 26 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a25184a051a850a89184908484a140a1a081) = box17503_2_gram948_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a25184a051a850a89184908484a140a1a081 box17503_2_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a251 box17503_2_gram948_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a44293924342a021a0a24032404298a2859285 box17503_2_gram948_run16_eq (box17503_2_gram948_run24_eq)))

def box17503_2_gram948 : Tree 11 := .close 26 0x21a44293924342a021a0a24032404298a285928582a042a0a285938182a095804381a25184a051a850a89184908484a140a1a081
private theorem box17503_2_gram948_checked : box17503_2_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram948_run (by decide +kernel)

private def box17503_2_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram947_right.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310431051a851a4918484a154a140a1a041))).map Grid.toRows)
private def box17503_2_gram949_run0 : Option (Grid 11) := box17503_2_gram949_run0Rows.map Grid.ofRows
private theorem box17503_2_gram949_run0_eq : (box17503_2_gram947_right.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310431051a851a4918484a154a140a1a041)) = box17503_2_gram949_run0 := by decide +kernel

private def box17503_2_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram949_run0.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310))).map Grid.toRows)
private def box17503_2_gram949_run8 : Option (Grid 11) := box17503_2_gram949_run8Rows.map Grid.ofRows
private theorem box17503_2_gram949_run8_eq : (box17503_2_gram949_run0.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310)) = box17503_2_gram949_run8 := by decide +kernel

private def box17503_2_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram949_run8.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8))).map Grid.toRows)
private def box17503_2_gram949_run16 : Option (Grid 11) := box17503_2_gram949_run16Rows.map Grid.ofRows
private theorem box17503_2_gram949_run16_eq : (box17503_2_gram949_run8.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8)) = box17503_2_gram949_run16 := by decide +kernel

private def box17503_2_gram949_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram949_run16.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285))).map Grid.toRows)
private def box17503_2_gram949_run24 : Option (Grid 11) := box17503_2_gram949_run24Rows.map Grid.ofRows
private theorem box17503_2_gram949_run24_eq : (box17503_2_gram949_run16.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285)) = box17503_2_gram949_run24 := by decide +kernel

private def box17503_2_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram949_run24.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4))).map Grid.toRows)
private def box17503_2_gram949_run32 : Option (Grid 11) := box17503_2_gram949_run32Rows.map Grid.ofRows
private theorem box17503_2_gram949_run32_eq : (box17503_2_gram949_run24.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4)) = box17503_2_gram949_run32 := by decide +kernel

private def box17503_2_gram949_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram949_run32.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a0419231))).map Grid.toRows)
private def box17503_2_gram949_run40 : Option (Grid 11) := box17503_2_gram949_run40Rows.map Grid.ofRows
private theorem box17503_2_gram949_run40_eq : (box17503_2_gram949_run32.bind (run row17503Orientation.signs 8 0xa09440a29062a042a932603240a1a9819381a0419231)) = box17503_2_gram949_run40 := by decide +kernel

private def box17503_2_gram949_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram949_run40.bind (run row17503Orientation.signs 3 0xa09440a29062))).map Grid.toRows)
private def box17503_2_gram949_run48 : Option (Grid 11) := box17503_2_gram949_run48Rows.map Grid.ofRows
private theorem box17503_2_gram949_run48_eq : (box17503_2_gram949_run40.bind (run row17503Orientation.signs 3 0xa09440a29062)) = box17503_2_gram949_run48 := by decide +kernel

private theorem box17503_2_gram949_run : box17503_2_gram947_right.bind (run row17503Orientation.signs 51 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310431051a851a4918484a154a140a1a041) = box17503_2_gram949_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310431051a851a4918484a154a140a1a041 box17503_2_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310 box17503_2_gram949_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8 box17503_2_gram949_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285 box17503_2_gram949_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4 box17503_2_gram949_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa09440a29062a042a932603240a1a9819381a0419231 box17503_2_gram949_run40_eq (box17503_2_gram949_run48_eq))))))

def box17503_2_gram949 : Tree 11 := .close 51 0xa09440a29062a042a932603240a1a9819381a041923190313240431042984098a28591a421a4a9829052923182a021a032404298a285928582a042a0a285954382a053a850a8a28554a150a1a9819381438182a0a310431051a851a4918484a154a140a1a041
private theorem box17503_2_gram949_checked : box17503_2_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram949_run (by decide +kernel)

def box17503_2_gram947 : Tree 11 := .split 5 0x51a490319381a0818031 1 10 (156772880508141) box17503_2_gram948 box17503_2_gram949
private theorem box17503_2_gram947_checked : box17503_2_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram945_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram947_run box17503_2_gram947_left_eq box17503_2_gram947_right_eq box17503_2_gram948_checked box17503_2_gram949_checked

def box17503_2_gram945 : Tree 11 := .split 2 0x918484a1 1 8 (120579426961502) box17503_2_gram946 box17503_2_gram947
private theorem box17503_2_gram945_checked : box17503_2_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram944_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram945_run box17503_2_gram945_left_eq box17503_2_gram945_right_eq box17503_2_gram946_checked box17503_2_gram947_checked

private def box17503_2_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram944_right.bind (run row17503Orientation.signs 3 0x40a1a081a083))).map Grid.toRows)
private def box17503_2_gram950_run0 : Option (Grid 11) := box17503_2_gram950_run0Rows.map Grid.ofRows
private theorem box17503_2_gram950_run0_eq : (box17503_2_gram944_right.bind (run row17503Orientation.signs 3 0x40a1a081a083)) = box17503_2_gram950_run0 := by decide +kernel

private theorem box17503_2_gram950_run : box17503_2_gram944_right.bind (run row17503Orientation.signs 3 0x40a1a081a083) = box17503_2_gram950_run0 :=
  box17503_2_gram950_run0_eq

private def box17503_2_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram950_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram950_left : Option (Grid 11) := box17503_2_gram950_leftRows.map Grid.ofRows
private theorem box17503_2_gram950_left_eq : splitChild? row17503Orientation.signs box17503_2_gram950_run0 0 0 1 8 (120579426961502) false = box17503_2_gram950_left := by decide +kernel

private def box17503_2_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram950_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram950_right : Option (Grid 11) := box17503_2_gram950_rightRows.map Grid.ofRows
private theorem box17503_2_gram950_right_eq : splitChild? row17503Orientation.signs box17503_2_gram950_run0 0 0 1 8 (120579426961502) true = box17503_2_gram950_right := by decide +kernel

private def box17503_2_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram950_left.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25050a893849184a0418041403184a0a180a84043104381a0814081803184a0))).map Grid.toRows)
private def box17503_2_gram951_run0 : Option (Grid 11) := box17503_2_gram951_run0Rows.map Grid.ofRows
private theorem box17503_2_gram951_run0_eq : (box17503_2_gram950_left.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25050a893849184a0418041403184a0a180a84043104381a0814081803184a0)) = box17503_2_gram951_run0 := by decide +kernel

private def box17503_2_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram951_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25050a893849184a0418041403184a0))).map Grid.toRows)
private def box17503_2_gram951_run8 : Option (Grid 11) := box17503_2_gram951_run8Rows.map Grid.ofRows
private theorem box17503_2_gram951_run8_eq : (box17503_2_gram951_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a380a25050a893849184a0418041403184a0)) = box17503_2_gram951_run8 := by decide +kernel

private def box17503_2_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram951_run8.bind (run row17503Orientation.signs 4 0x932132a021a0a380))).map Grid.toRows)
private def box17503_2_gram951_run16 : Option (Grid 11) := box17503_2_gram951_run16Rows.map Grid.ofRows
private theorem box17503_2_gram951_run16_eq : (box17503_2_gram951_run8.bind (run row17503Orientation.signs 4 0x932132a021a0a380)) = box17503_2_gram951_run16 := by decide +kernel

private theorem box17503_2_gram951_run : box17503_2_gram950_left.bind (run row17503Orientation.signs 20 0x932132a021a0a380a25050a893849184a0418041403184a0a180a84043104381a0814081803184a0) = box17503_2_gram951_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x932132a021a0a380a25050a893849184a0418041403184a0a180a84043104381a0814081803184a0 box17503_2_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x932132a021a0a380a25050a893849184a0418041403184a0 box17503_2_gram951_run8_eq (box17503_2_gram951_run16_eq))

def box17503_2_gram951 : Tree 11 := .close 20 0x932132a021a0a380a25050a893849184a0418041403184a0a180a84043104381a0814081803184a0
private theorem box17503_2_gram951_checked : box17503_2_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram950_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram951_run (by decide +kernel)

private def box17503_2_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram950_right.bind (run row17503Orientation.signs 5 0x4031438184a0a0818031))).map Grid.toRows)
private def box17503_2_gram952_run0 : Option (Grid 11) := box17503_2_gram952_run0Rows.map Grid.ofRows
private theorem box17503_2_gram952_run0_eq : (box17503_2_gram950_right.bind (run row17503Orientation.signs 5 0x4031438184a0a0818031)) = box17503_2_gram952_run0 := by decide +kernel

private theorem box17503_2_gram952_run : box17503_2_gram950_right.bind (run row17503Orientation.signs 5 0x4031438184a0a0818031) = box17503_2_gram952_run0 :=
  box17503_2_gram952_run0_eq

private def box17503_2_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram952_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram952_left : Option (Grid 11) := box17503_2_gram952_leftRows.map Grid.ofRows
private theorem box17503_2_gram952_left_eq : splitChild? row17503Orientation.signs box17503_2_gram952_run0 0 0 1 10 (156772880508141) false = box17503_2_gram952_left := by decide +kernel

private def box17503_2_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram952_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram952_right : Option (Grid 11) := box17503_2_gram952_rightRows.map Grid.ofRows
private theorem box17503_2_gram952_right_eq : splitChild? row17503Orientation.signs box17503_2_gram952_run0 0 0 1 10 (156772880508141) true = box17503_2_gram952_right := by decide +kernel

private def box17503_2_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram952_left.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380a840a3104310918440a1a981a08184a0))).map Grid.toRows)
private def box17503_2_gram953_run0 : Option (Grid 11) := box17503_2_gram953_run0Rows.map Grid.ofRows
private theorem box17503_2_gram953_run0_eq : (box17503_2_gram952_left.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380a840a3104310918440a1a981a08184a0)) = box17503_2_gram953_run0 := by decide +kernel

private def box17503_2_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram953_run0.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380))).map Grid.toRows)
private def box17503_2_gram953_run8 : Option (Grid 11) := box17503_2_gram953_run8Rows.map Grid.ofRows
private theorem box17503_2_gram953_run8_eq : (box17503_2_gram953_run0.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380)) = box17503_2_gram953_run8 := by decide +kernel

private def box17503_2_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram953_run8.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941))).map Grid.toRows)
private def box17503_2_gram953_run16 : Option (Grid 11) := box17503_2_gram953_run16Rows.map Grid.ofRows
private theorem box17503_2_gram953_run16_eq : (box17503_2_gram953_run8.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941)) = box17503_2_gram953_run16 := by decide +kernel

private def box17503_2_gram953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram953_run16.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a8))).map Grid.toRows)
private def box17503_2_gram953_run24 : Option (Grid 11) := box17503_2_gram953_run24Rows.map Grid.ofRows
private theorem box17503_2_gram953_run24_eq : (box17503_2_gram953_run16.bind (run row17503Orientation.signs 8 0x976272919231972172302130321093a871a870a8)) = box17503_2_gram953_run24 := by decide +kernel

private def box17503_2_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram953_run24.bind (run row17503Orientation.signs 2 0x97627291))).map Grid.toRows)
private def box17503_2_gram953_run32 : Option (Grid 11) := box17503_2_gram953_run32Rows.map Grid.ofRows
private theorem box17503_2_gram953_run32_eq : (box17503_2_gram953_run24.bind (run row17503Orientation.signs 2 0x97627291)) = box17503_2_gram953_run32 := by decide +kernel

private theorem box17503_2_gram953_run : box17503_2_gram952_left.bind (run row17503Orientation.signs 34 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380a840a3104310918440a1a981a08184a0) = box17503_2_gram953_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380a840a3104310918440a1a981a08184a0 box17503_2_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380 box17503_2_gram953_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941 box17503_2_gram953_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x976272919231972172302130321093a871a870a8 box17503_2_gram953_run24_eq (box17503_2_gram953_run32_eq))))

def box17503_2_gram953 : Tree 11 := .close 34 0x976272919231972172302130321093a871a870a82187729697837183a94387a19381a941a34192314398918487a3938184a0a380a840a3104310918440a1a981a08184a0
private theorem box17503_2_gram953_checked : box17503_2_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram953_run (by decide +kernel)

private def box17503_2_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram952_right.bind (run row17503Orientation.signs 8 0xa25151a491849381a94184a05480a38051a8918440a1a041))).map Grid.toRows)
private def box17503_2_gram954_run0 : Option (Grid 11) := box17503_2_gram954_run0Rows.map Grid.ofRows
private theorem box17503_2_gram954_run0_eq : (box17503_2_gram952_right.bind (run row17503Orientation.signs 8 0xa25151a491849381a94184a05480a38051a8918440a1a041)) = box17503_2_gram954_run0 := by decide +kernel

private def box17503_2_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram954_run0.bind (run row17503Orientation.signs 4 0xa25151a491849381))).map Grid.toRows)
private def box17503_2_gram954_run8 : Option (Grid 11) := box17503_2_gram954_run8Rows.map Grid.ofRows
private theorem box17503_2_gram954_run8_eq : (box17503_2_gram954_run0.bind (run row17503Orientation.signs 4 0xa25151a491849381)) = box17503_2_gram954_run8 := by decide +kernel

private theorem box17503_2_gram954_run : box17503_2_gram952_right.bind (run row17503Orientation.signs 12 0xa25151a491849381a94184a05480a38051a8918440a1a041) = box17503_2_gram954_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25151a491849381a94184a05480a38051a8918440a1a041 box17503_2_gram954_run0_eq (box17503_2_gram954_run8_eq)

private def box17503_2_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram954_run8 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram954_left : Option (Grid 11) := box17503_2_gram954_leftRows.map Grid.ofRows
private theorem box17503_2_gram954_left_eq : splitChild? row17503Orientation.signs box17503_2_gram954_run8 0 0 8 10 (-1835086027363) false = box17503_2_gram954_left := by decide +kernel

private def box17503_2_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram954_run8 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram954_right : Option (Grid 11) := box17503_2_gram954_rightRows.map Grid.ofRows
private theorem box17503_2_gram954_right_eq : splitChild? row17503Orientation.signs box17503_2_gram954_run8 0 0 8 10 (-1835086027363) true = box17503_2_gram954_right := by decide +kernel

private def box17503_2_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram954_left.bind (run row17503Orientation.signs 8 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a032a093a851a850a8a285a94382a04310))).map Grid.toRows)
private def box17503_2_gram955_run0 : Option (Grid 11) := box17503_2_gram955_run0Rows.map Grid.ofRows
private theorem box17503_2_gram955_run0_eq : (box17503_2_gram954_left.bind (run row17503Orientation.signs 8 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a032a093a851a850a8a285a94382a04310)) = box17503_2_gram955_run0 := by decide +kernel

private def box17503_2_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram955_run0.bind (run row17503Orientation.signs 8 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a0))).map Grid.toRows)
private def box17503_2_gram955_run8 : Option (Grid 11) := box17503_2_gram955_run8Rows.map Grid.ofRows
private theorem box17503_2_gram955_run8_eq : (box17503_2_gram955_run0.bind (run row17503Orientation.signs 8 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a0)) = box17503_2_gram955_run8 := by decide +kernel

private def box17503_2_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram955_run8.bind (run row17503Orientation.signs 8 0x95219150954021309520321092a850a8a28521935092))).map Grid.toRows)
private def box17503_2_gram955_run16 : Option (Grid 11) := box17503_2_gram955_run16Rows.map Grid.ofRows
private theorem box17503_2_gram955_run16_eq : (box17503_2_gram955_run8.bind (run row17503Orientation.signs 8 0x95219150954021309520321092a850a8a28521935092)) = box17503_2_gram955_run16 := by decide +kernel

private def box17503_2_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram955_run16.bind (run row17503Orientation.signs 3 0x952191509540))).map Grid.toRows)
private def box17503_2_gram955_run24 : Option (Grid 11) := box17503_2_gram955_run24Rows.map Grid.ofRows
private theorem box17503_2_gram955_run24_eq : (box17503_2_gram955_run16.bind (run row17503Orientation.signs 3 0x952191509540)) = box17503_2_gram955_run24 := by decide +kernel

private theorem box17503_2_gram955_run : box17503_2_gram954_left.bind (run row17503Orientation.signs 27 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a032a093a851a850a8a285a94382a04310) = box17503_2_gram955_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a032a093a851a850a8a285a94382a04310 box17503_2_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a0 box17503_2_gram955_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x95219150954021309520321092a850a8a28521935092 box17503_2_gram955_run16_eq (box17503_2_gram955_run24_eq)))

def box17503_2_gram955 : Tree 11 := .close 27 0x95219150954021309520321092a850a8a285219350929582905254a150a195819231903182a032a093a851a850a8a285a94382a04310
private theorem box17503_2_gram955_checked : box17503_2_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram954_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram955_run (by decide +kernel)

private def box17503_2_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram954_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_2_gram956_run0 : Option (Grid 11) := box17503_2_gram956_run0Rows.map Grid.ofRows
private theorem box17503_2_gram956_run0_eq : (box17503_2_gram954_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_2_gram956_run0 := by decide +kernel

private theorem box17503_2_gram956_run : box17503_2_gram954_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_2_gram956_run0 :=
  box17503_2_gram956_run0_eq

def box17503_2_gram956 : Tree 11 := .close 1 0x41a8
private theorem box17503_2_gram956_checked : box17503_2_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram954_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram956_run (by decide +kernel)

def box17503_2_gram954 : Tree 11 := .split 12 0xa25151a491849381a94184a05480a38051a8918440a1a041 8 10 (-1835086027363) box17503_2_gram955 box17503_2_gram956
private theorem box17503_2_gram954_checked : box17503_2_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram952_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram954_run box17503_2_gram954_left_eq box17503_2_gram954_right_eq box17503_2_gram955_checked box17503_2_gram956_checked

def box17503_2_gram952 : Tree 11 := .split 5 0x4031438184a0a0818031 1 10 (156772880508141) box17503_2_gram953 box17503_2_gram954
private theorem box17503_2_gram952_checked : box17503_2_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram950_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram952_run box17503_2_gram952_left_eq box17503_2_gram952_right_eq box17503_2_gram953_checked box17503_2_gram954_checked

def box17503_2_gram950 : Tree 11 := .split 3 0x40a1a081a083 1 8 (120579426961502) box17503_2_gram951 box17503_2_gram952
private theorem box17503_2_gram950_checked : box17503_2_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram944_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram950_run box17503_2_gram950_left_eq box17503_2_gram950_right_eq box17503_2_gram951_checked box17503_2_gram952_checked

def box17503_2_gram944 : Tree 11 := .split 0 0x0 8 10 (-14746568900761) box17503_2_gram945 box17503_2_gram950
private theorem box17503_2_gram944_checked : box17503_2_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram943_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram944_run box17503_2_gram944_left_eq box17503_2_gram944_right_eq box17503_2_gram945_checked box17503_2_gram950_checked

private def box17503_2_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram943_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram957_run0 : Option (Grid 11) := box17503_2_gram957_run0Rows.map Grid.ofRows
private theorem box17503_2_gram957_run0_eq : (box17503_2_gram943_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram957_run0 := by decide +kernel

private theorem box17503_2_gram957_run : box17503_2_gram943_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram957_run0 :=
  box17503_2_gram957_run0_eq

private def box17503_2_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram957_run0 0 0 8 10 (-14746568900761) false).map Grid.toRows)
private def box17503_2_gram957_left : Option (Grid 11) := box17503_2_gram957_leftRows.map Grid.ofRows
private theorem box17503_2_gram957_left_eq : splitChild? row17503Orientation.signs box17503_2_gram957_run0 0 0 8 10 (-14746568900761) false = box17503_2_gram957_left := by decide +kernel

private def box17503_2_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram957_run0 0 0 8 10 (-14746568900761) true).map Grid.toRows)
private def box17503_2_gram957_right : Option (Grid 11) := box17503_2_gram957_rightRows.map Grid.ofRows
private theorem box17503_2_gram957_right_eq : splitChild? row17503Orientation.signs box17503_2_gram957_run0 0 0 8 10 (-14746568900761) true = box17503_2_gram957_right := by decide +kernel

private theorem box17503_2_gram958_run : box17503_2_gram957_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram957_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram957_left

private def box17503_2_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram957_left 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram958_left : Option (Grid 11) := box17503_2_gram958_leftRows.map Grid.ofRows
private theorem box17503_2_gram958_left_eq : splitChild? row17503Orientation.signs box17503_2_gram957_left 0 0 1 8 (120579426961502) false = box17503_2_gram958_left := by decide +kernel

private def box17503_2_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram957_left 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram958_right : Option (Grid 11) := box17503_2_gram958_rightRows.map Grid.ofRows
private theorem box17503_2_gram958_right_eq : splitChild? row17503Orientation.signs box17503_2_gram957_left 0 0 1 8 (120579426961502) true = box17503_2_gram958_right := by decide +kernel

private def box17503_2_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram958_left.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a28591849084938143814081904184a082a0a310918484a1a08140818031))).map Grid.toRows)
private def box17503_2_gram959_run0 : Option (Grid 11) := box17503_2_gram959_run0Rows.map Grid.ofRows
private theorem box17503_2_gram959_run0_eq : (box17503_2_gram958_left.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a28591849084938143814081904184a082a0a310918484a1a08140818031)) = box17503_2_gram959_run0 := by decide +kernel

private def box17503_2_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram959_run0.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a285918490849381438140819041))).map Grid.toRows)
private def box17503_2_gram959_run8 : Option (Grid 11) := box17503_2_gram959_run8Rows.map Grid.ofRows
private theorem box17503_2_gram959_run8_eq : (box17503_2_gram959_run0.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a285918490849381438140819041)) = box17503_2_gram959_run8 := by decide +kernel

private def box17503_2_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram959_run8.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a0))).map Grid.toRows)
private def box17503_2_gram959_run16 : Option (Grid 11) := box17503_2_gram959_run16Rows.map Grid.ofRows
private theorem box17503_2_gram959_run16_eq : (box17503_2_gram959_run8.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a0)) = box17503_2_gram959_run16 := by decide +kernel

private def box17503_2_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram959_run16.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a285))).map Grid.toRows)
private def box17503_2_gram959_run24 : Option (Grid 11) := box17503_2_gram959_run24Rows.map Grid.ofRows
private theorem box17503_2_gram959_run24_eq : (box17503_2_gram959_run16.bind (run row17503Orientation.signs 8 0x809490529231403184a021a095803240431050a84298a285)) = box17503_2_gram959_run24 := by decide +kernel

private def box17503_2_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram959_run24.bind (run row17503Orientation.signs 4 0x8094905292314031))).map Grid.toRows)
private def box17503_2_gram959_run32 : Option (Grid 11) := box17503_2_gram959_run32Rows.map Grid.ofRows
private theorem box17503_2_gram959_run32_eq : (box17503_2_gram959_run24.bind (run row17503Orientation.signs 4 0x8094905292314031)) = box17503_2_gram959_run32 := by decide +kernel

private theorem box17503_2_gram959_run : box17503_2_gram958_left.bind (run row17503Orientation.signs 36 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a28591849084938143814081904184a082a0a310918484a1a08140818031) = box17503_2_gram959_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a28591849084938143814081904184a082a0a310918484a1a08140818031 box17503_2_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a285918490849381438140819041 box17503_2_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a0 box17503_2_gram959_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529231403184a021a095803240431050a84298a285 box17503_2_gram959_run24_eq (box17503_2_gram959_run32_eq))))

def box17503_2_gram959 : Tree 11 := .close 36 0x809490529231403184a021a095803240431050a84298a28550a493819231403154a082a042a032a04310a28591849084938143814081904184a082a0a310918484a1a08140818031
private theorem box17503_2_gram959_checked : box17503_2_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram959_run (by decide +kernel)

private def box17503_2_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram958_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031))).map Grid.toRows)
private def box17503_2_gram960_run0 : Option (Grid 11) := box17503_2_gram960_run0Rows.map Grid.ofRows
private theorem box17503_2_gram960_run0_eq : (box17503_2_gram958_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031)) = box17503_2_gram960_run0 := by decide +kernel

private theorem box17503_2_gram960_run : box17503_2_gram958_right.bind (run row17503Orientation.signs 4 0x51a451a8a0818031) = box17503_2_gram960_run0 :=
  box17503_2_gram960_run0_eq

private def box17503_2_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram960_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram960_left : Option (Grid 11) := box17503_2_gram960_leftRows.map Grid.ofRows
private theorem box17503_2_gram960_left_eq : splitChild? row17503Orientation.signs box17503_2_gram960_run0 0 0 1 10 (182595846254938) false = box17503_2_gram960_left := by decide +kernel

private def box17503_2_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram960_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram960_right : Option (Grid 11) := box17503_2_gram960_rightRows.map Grid.ofRows
private theorem box17503_2_gram960_right_eq : splitChild? row17503Orientation.signs box17503_2_gram960_run0 0 0 1 10 (182595846254938) true = box17503_2_gram960_right := by decide +kernel

private def box17503_2_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram960_left.bind (run row17503Orientation.signs 8 0x82a0a285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_2_gram961_run0 : Option (Grid 11) := box17503_2_gram961_run0Rows.map Grid.ofRows
private theorem box17503_2_gram961_run0_eq : (box17503_2_gram960_left.bind (run row17503Orientation.signs 8 0x82a0a285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081)) = box17503_2_gram961_run0 := by decide +kernel

private def box17503_2_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram961_run0.bind (run row17503Orientation.signs 8 0x82a0a285954382a053a8a28554a150a193814381904182a0))).map Grid.toRows)
private def box17503_2_gram961_run8 : Option (Grid 11) := box17503_2_gram961_run8Rows.map Grid.ofRows
private theorem box17503_2_gram961_run8_eq : (box17503_2_gram961_run0.bind (run row17503Orientation.signs 8 0x82a0a285954382a053a8a28554a150a193814381904182a0)) = box17503_2_gram961_run8 := by decide +kernel

private def box17503_2_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram961_run8.bind (run row17503Orientation.signs 4 0x82a0a285954382a0))).map Grid.toRows)
private def box17503_2_gram961_run16 : Option (Grid 11) := box17503_2_gram961_run16Rows.map Grid.ofRows
private theorem box17503_2_gram961_run16_eq : (box17503_2_gram961_run8.bind (run row17503Orientation.signs 4 0x82a0a285954382a0)) = box17503_2_gram961_run16 := by decide +kernel

private theorem box17503_2_gram961_run : box17503_2_gram960_left.bind (run row17503Orientation.signs 20 0x82a0a285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081) = box17503_2_gram961_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a0a285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081 box17503_2_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a0a285954382a053a8a28554a150a193814381904182a0 box17503_2_gram961_run8_eq (box17503_2_gram961_run16_eq))

private def box17503_2_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram961_run16 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram961_left : Option (Grid 11) := box17503_2_gram961_leftRows.map Grid.ofRows
private theorem box17503_2_gram961_left_eq : splitChild? row17503Orientation.signs box17503_2_gram961_run16 0 0 8 10 (-27658051774160) false = box17503_2_gram961_left := by decide +kernel

private def box17503_2_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram961_run16 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram961_right : Option (Grid 11) := box17503_2_gram961_rightRows.map Grid.ofRows
private theorem box17503_2_gram961_right_eq : splitChild? row17503Orientation.signs box17503_2_gram961_run16 0 0 8 10 (-27658051774160) true = box17503_2_gram961_right := by decide +kernel

private def box17503_2_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram961_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a153a851a850a8))).map Grid.toRows)
private def box17503_2_gram962_run0 : Option (Grid 11) := box17503_2_gram962_run0Rows.map Grid.ofRows
private theorem box17503_2_gram962_run0_eq : (box17503_2_gram961_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a153a851a850a8)) = box17503_2_gram962_run0 := by decide +kernel

private def box17503_2_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram962_run0.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_2_gram962_run8 : Option (Grid 11) := box17503_2_gram962_run8Rows.map Grid.ofRows
private theorem box17503_2_gram962_run8_eq : (box17503_2_gram962_run0.bind (run row17503Orientation.signs 1 0x8410)) = box17503_2_gram962_run8 := by decide +kernel

private theorem box17503_2_gram962_run : box17503_2_gram961_left.bind (run row17503Orientation.signs 9 0x8410409890529285954354a153a851a850a8) = box17503_2_gram962_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8410409890529285954354a153a851a850a8 box17503_2_gram962_run0_eq (box17503_2_gram962_run8_eq)

def box17503_2_gram962 : Tree 11 := .close 9 0x8410409890529285954354a153a851a850a8
private theorem box17503_2_gram962_checked : box17503_2_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram961_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram962_run (by decide +kernel)

private def box17503_2_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram961_right.bind (run row17503Orientation.signs 8 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8a2859285918484a140a1a08182a0a380))).map Grid.toRows)
private def box17503_2_gram963_run0 : Option (Grid 11) := box17503_2_gram963_run0Rows.map Grid.ofRows
private theorem box17503_2_gram963_run0_eq : (box17503_2_gram961_right.bind (run row17503Orientation.signs 8 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8a2859285918484a140a1a08182a0a380)) = box17503_2_gram963_run0 := by decide +kernel

private def box17503_2_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram963_run0.bind (run row17503Orientation.signs 8 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8))).map Grid.toRows)
private def box17503_2_gram963_run8 : Option (Grid 11) := box17503_2_gram963_run8Rows.map Grid.ofRows
private theorem box17503_2_gram963_run8_eq : (box17503_2_gram963_run0.bind (run row17503Orientation.signs 8 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8)) = box17503_2_gram963_run8 := by decide +kernel

private def box17503_2_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram963_run8.bind (run row17503Orientation.signs 8 0x905290819231903121a0a24032404298a28591a49543a982958254a1a981))).map Grid.toRows)
private def box17503_2_gram963_run16 : Option (Grid 11) := box17503_2_gram963_run16Rows.map Grid.ofRows
private theorem box17503_2_gram963_run16_eq : (box17503_2_gram963_run8.bind (run row17503Orientation.signs 8 0x905290819231903121a0a24032404298a28591a49543a982958254a1a981)) = box17503_2_gram963_run16 := by decide +kernel

private def box17503_2_gram963_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram963_run16.bind (run row17503Orientation.signs 7 0x905290819231903121a0a2403240))).map Grid.toRows)
private def box17503_2_gram963_run24 : Option (Grid 11) := box17503_2_gram963_run24Rows.map Grid.ofRows
private theorem box17503_2_gram963_run24_eq : (box17503_2_gram963_run16.bind (run row17503Orientation.signs 7 0x905290819231903121a0a2403240)) = box17503_2_gram963_run24 := by decide +kernel

private theorem box17503_2_gram963_run : box17503_2_gram961_right.bind (run row17503Orientation.signs 31 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8a2859285918484a140a1a08182a0a380) = box17503_2_gram963_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8a2859285918484a140a1a08182a0a380 box17503_2_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8 box17503_2_gram963_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905290819231903121a0a24032404298a28591a49543a982958254a1a981 box17503_2_gram963_run16_eq (box17503_2_gram963_run24_eq)))

def box17503_2_gram963 : Tree 11 := .close 31 0x905290819231903121a0a24032404298a28591a49543a982958254a1a9819381438182a042a0431053a851a850a8a2859285918484a140a1a08182a0a380
private theorem box17503_2_gram963_checked : box17503_2_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram961_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram963_run (by decide +kernel)

def box17503_2_gram961 : Tree 11 := .split 20 0x82a0a285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081 8 10 (-27658051774160) box17503_2_gram962 box17503_2_gram963
private theorem box17503_2_gram961_checked : box17503_2_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram960_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram961_run box17503_2_gram961_left_eq box17503_2_gram961_right_eq box17503_2_gram962_checked box17503_2_gram963_checked

private def box17503_2_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram960_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a450a454a1904182a0a310918484a140a1a041))).map Grid.toRows)
private def box17503_2_gram964_run0 : Option (Grid 11) := box17503_2_gram964_run0Rows.map Grid.ofRows
private theorem box17503_2_gram964_run0_eq : (box17503_2_gram960_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a450a454a1904182a0a310918484a140a1a041)) = box17503_2_gram964_run0 := by decide +kernel

private def box17503_2_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram964_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28551a450a4))).map Grid.toRows)
private def box17503_2_gram964_run8 : Option (Grid 11) := box17503_2_gram964_run8Rows.map Grid.ofRows
private theorem box17503_2_gram964_run8_eq : (box17503_2_gram964_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28551a450a4)) = box17503_2_gram964_run8 := by decide +kernel

private theorem box17503_2_gram964_run : box17503_2_gram960_right.bind (run row17503Orientation.signs 14 0x82a0a28582a0a28551a450a454a1904182a0a310918484a140a1a041) = box17503_2_gram964_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a0a28582a0a28551a450a454a1904182a0a310918484a140a1a041 box17503_2_gram964_run0_eq (box17503_2_gram964_run8_eq)

private def box17503_2_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram964_run8 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram964_left : Option (Grid 11) := box17503_2_gram964_leftRows.map Grid.ofRows
private theorem box17503_2_gram964_left_eq : splitChild? row17503Orientation.signs box17503_2_gram964_run8 0 0 8 10 (-27658051774160) false = box17503_2_gram964_left := by decide +kernel

private def box17503_2_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram964_run8 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram964_right : Option (Grid 11) := box17503_2_gram964_rightRows.map Grid.ofRows
private theorem box17503_2_gram964_right_eq : splitChild? row17503Orientation.signs box17503_2_gram964_run8 0 0 8 10 (-27658051774160) true = box17503_2_gram964_right := by decide +kernel

private def box17503_2_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram964_left.bind (run row17503Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box17503_2_gram965_run0 : Option (Grid 11) := box17503_2_gram965_run0Rows.map Grid.ofRows
private theorem box17503_2_gram965_run0_eq : (box17503_2_gram964_left.bind (run row17503Orientation.signs 2 0x53a8a285)) = box17503_2_gram965_run0 := by decide +kernel

private theorem box17503_2_gram965_run : box17503_2_gram964_left.bind (run row17503Orientation.signs 2 0x53a8a285) = box17503_2_gram965_run0 :=
  box17503_2_gram965_run0_eq

private def box17503_2_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram965_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram965_left : Option (Grid 11) := box17503_2_gram965_leftRows.map Grid.ofRows
private theorem box17503_2_gram965_left_eq : splitChild? row17503Orientation.signs box17503_2_gram965_run0 0 0 1 8 (133067410655974) false = box17503_2_gram965_left := by decide +kernel

private def box17503_2_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram965_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram965_right : Option (Grid 11) := box17503_2_gram965_rightRows.map Grid.ofRows
private theorem box17503_2_gram965_right_eq : splitChild? row17503Orientation.signs box17503_2_gram965_run0 0 0 1 8 (133067410655974) true = box17503_2_gram965_right := by decide +kernel

private def box17503_2_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram965_left.bind (run row17503Orientation.signs 8 0xa298a2859285a943954354a1a9819381438182a051a89184a381a0818031))).map Grid.toRows)
private def box17503_2_gram966_run0 : Option (Grid 11) := box17503_2_gram966_run0Rows.map Grid.ofRows
private theorem box17503_2_gram966_run0_eq : (box17503_2_gram965_left.bind (run row17503Orientation.signs 8 0xa298a2859285a943954354a1a9819381438182a051a89184a381a0818031)) = box17503_2_gram966_run0 := by decide +kernel

private def box17503_2_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram966_run0.bind (run row17503Orientation.signs 7 0xa298a2859285a943954354a1a981))).map Grid.toRows)
private def box17503_2_gram966_run8 : Option (Grid 11) := box17503_2_gram966_run8Rows.map Grid.ofRows
private theorem box17503_2_gram966_run8_eq : (box17503_2_gram966_run0.bind (run row17503Orientation.signs 7 0xa298a2859285a943954354a1a981)) = box17503_2_gram966_run8 := by decide +kernel

private theorem box17503_2_gram966_run : box17503_2_gram965_left.bind (run row17503Orientation.signs 15 0xa298a2859285a943954354a1a9819381438182a051a89184a381a0818031) = box17503_2_gram966_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa298a2859285a943954354a1a9819381438182a051a89184a381a0818031 box17503_2_gram966_run0_eq (box17503_2_gram966_run8_eq)

def box17503_2_gram966 : Tree 11 := .close 15 0xa298a2859285a943954354a1a9819381438182a051a89184a381a0818031
private theorem box17503_2_gram966_checked : box17503_2_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram965_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram966_run (by decide +kernel)

private def box17503_2_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram965_right.bind (run row17503Orientation.signs 8 0x90a29052a932a2818231213032a993a892a890a850a895a392a3a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram967_run0 : Option (Grid 11) := box17503_2_gram967_run0Rows.map Grid.ofRows
private theorem box17503_2_gram967_run0_eq : (box17503_2_gram965_right.bind (run row17503Orientation.signs 8 0x90a29052a932a2818231213032a993a892a890a850a895a392a3a943a981a38193814381a0818031)) = box17503_2_gram967_run0 := by decide +kernel

private def box17503_2_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram967_run0.bind (run row17503Orientation.signs 8 0x90a29052a932a2818231213032a993a892a890a850a895a3))).map Grid.toRows)
private def box17503_2_gram967_run8 : Option (Grid 11) := box17503_2_gram967_run8Rows.map Grid.ofRows
private theorem box17503_2_gram967_run8_eq : (box17503_2_gram967_run0.bind (run row17503Orientation.signs 8 0x90a29052a932a2818231213032a993a892a890a850a895a3)) = box17503_2_gram967_run8 := by decide +kernel

private def box17503_2_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram967_run8.bind (run row17503Orientation.signs 4 0x90a29052a932a281))).map Grid.toRows)
private def box17503_2_gram967_run16 : Option (Grid 11) := box17503_2_gram967_run16Rows.map Grid.ofRows
private theorem box17503_2_gram967_run16_eq : (box17503_2_gram967_run8.bind (run row17503Orientation.signs 4 0x90a29052a932a281)) = box17503_2_gram967_run16 := by decide +kernel

private theorem box17503_2_gram967_run : box17503_2_gram965_right.bind (run row17503Orientation.signs 20 0x90a29052a932a2818231213032a993a892a890a850a895a392a3a943a981a38193814381a0818031) = box17503_2_gram967_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a29052a932a2818231213032a993a892a890a850a895a392a3a943a981a38193814381a0818031 box17503_2_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a29052a932a2818231213032a993a892a890a850a895a3 box17503_2_gram967_run8_eq (box17503_2_gram967_run16_eq))

def box17503_2_gram967 : Tree 11 := .close 20 0x90a29052a932a2818231213032a993a892a890a850a895a392a3a943a981a38193814381a0818031
private theorem box17503_2_gram967_checked : box17503_2_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram965_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram967_run (by decide +kernel)

def box17503_2_gram965 : Tree 11 := .split 2 0x53a8a285 1 8 (133067410655974) box17503_2_gram966 box17503_2_gram967
private theorem box17503_2_gram965_checked : box17503_2_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram964_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram965_run box17503_2_gram965_left_eq box17503_2_gram965_right_eq box17503_2_gram966_checked box17503_2_gram967_checked

private def box17503_2_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram964_right.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0a310431053a851a8918484a140a1a081))).map Grid.toRows)
private def box17503_2_gram968_run0 : Option (Grid 11) := box17503_2_gram968_run0Rows.map Grid.ofRows
private theorem box17503_2_gram968_run0_eq : (box17503_2_gram964_right.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0a310431053a851a8918484a140a1a081)) = box17503_2_gram968_run0 := by decide +kernel

private def box17503_2_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram968_run0.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0))).map Grid.toRows)
private def box17503_2_gram968_run8 : Option (Grid 11) := box17503_2_gram968_run8Rows.map Grid.ofRows
private theorem box17503_2_gram968_run8_eq : (box17503_2_gram968_run0.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0)) = box17503_2_gram968_run8 := by decide +kernel

private def box17503_2_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram968_run8.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a8))).map Grid.toRows)
private def box17503_2_gram968_run16 : Option (Grid 11) := box17503_2_gram968_run16Rows.map Grid.ofRows
private theorem box17503_2_gram968_run16_eq : (box17503_2_gram968_run8.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a8)) = box17503_2_gram968_run16 := by decide +kernel

private def box17503_2_gram968_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram968_run16.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431))).map Grid.toRows)
private def box17503_2_gram968_run24 : Option (Grid 11) := box17503_2_gram968_run24Rows.map Grid.ofRows
private theorem box17503_2_gram968_run24_eq : (box17503_2_gram968_run16.bind (run row17503Orientation.signs 8 0x90a4a0949084a943905240a1a341a0418431)) = box17503_2_gram968_run24 := by decide +kernel

private def box17503_2_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram968_run24.bind (run row17503Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box17503_2_gram968_run32 : Option (Grid 11) := box17503_2_gram968_run32Rows.map Grid.ofRows
private theorem box17503_2_gram968_run32_eq : (box17503_2_gram968_run24.bind (run row17503Orientation.signs 1 0x90a4)) = box17503_2_gram968_run32 := by decide +kernel

private theorem box17503_2_gram968_run : box17503_2_gram964_right.bind (run row17503Orientation.signs 33 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0a310431053a851a8918484a140a1a081) = box17503_2_gram968_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0a310431053a851a8918484a140a1a081 box17503_2_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0 box17503_2_gram968_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a8 box17503_2_gram968_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x90a4a0949084a943905240a1a341a0418431 box17503_2_gram968_run24_eq (box17503_2_gram968_run32_eq))))

def box17503_2_gram968 : Tree 11 := .close 33 0x90a4a0949084a943905240a1a341a0418431a9804310409892859543905253a850a89285954354a150a1a9819381438182a0a310431053a851a8918484a140a1a081
private theorem box17503_2_gram968_checked : box17503_2_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram964_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram968_run (by decide +kernel)

def box17503_2_gram964 : Tree 11 := .split 14 0x82a0a28582a0a28551a450a454a1904182a0a310918484a140a1a041 8 10 (-27658051774160) box17503_2_gram965 box17503_2_gram968
private theorem box17503_2_gram964_checked : box17503_2_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram960_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram964_run box17503_2_gram964_left_eq box17503_2_gram964_right_eq box17503_2_gram965_checked box17503_2_gram968_checked

def box17503_2_gram960 : Tree 11 := .split 4 0x51a451a8a0818031 1 10 (182595846254938) box17503_2_gram961 box17503_2_gram964
private theorem box17503_2_gram960_checked : box17503_2_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram958_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram960_run box17503_2_gram960_left_eq box17503_2_gram960_right_eq box17503_2_gram961_checked box17503_2_gram964_checked

def box17503_2_gram958 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram959 box17503_2_gram960
private theorem box17503_2_gram958_checked : box17503_2_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram957_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram958_run box17503_2_gram958_left_eq box17503_2_gram958_right_eq box17503_2_gram959_checked box17503_2_gram960_checked

private def box17503_2_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram957_right.bind (run row17503Orientation.signs 2 0x904140a1))).map Grid.toRows)
private def box17503_2_gram969_run0 : Option (Grid 11) := box17503_2_gram969_run0Rows.map Grid.ofRows
private theorem box17503_2_gram969_run0_eq : (box17503_2_gram957_right.bind (run row17503Orientation.signs 2 0x904140a1)) = box17503_2_gram969_run0 := by decide +kernel

private theorem box17503_2_gram969_run : box17503_2_gram957_right.bind (run row17503Orientation.signs 2 0x904140a1) = box17503_2_gram969_run0 :=
  box17503_2_gram969_run0_eq

private def box17503_2_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram969_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram969_left : Option (Grid 11) := box17503_2_gram969_leftRows.map Grid.ofRows
private theorem box17503_2_gram969_left_eq : splitChild? row17503Orientation.signs box17503_2_gram969_run0 0 0 1 8 (120579426961502) false = box17503_2_gram969_left := by decide +kernel

private def box17503_2_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram969_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram969_right : Option (Grid 11) := box17503_2_gram969_rightRows.map Grid.ofRows
private theorem box17503_2_gram969_right_eq : splitChild? row17503Orientation.signs box17503_2_gram969_run0 0 0 1 8 (120579426961502) true = box17503_2_gram969_right := by decide +kernel

private def box17503_2_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram969_left.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a042a0a38050a8918484a1a08140818031))).map Grid.toRows)
private def box17503_2_gram970_run0 : Option (Grid 11) := box17503_2_gram970_run0Rows.map Grid.ofRows
private theorem box17503_2_gram970_run0_eq : (box17503_2_gram969_left.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a042a0a38050a8918484a1a08140818031)) = box17503_2_gram970_run0 := by decide +kernel

private def box17503_2_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram970_run0.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a0))).map Grid.toRows)
private def box17503_2_gram970_run8 : Option (Grid 11) := box17503_2_gram970_run8Rows.map Grid.ofRows
private theorem box17503_2_gram970_run8_eq : (box17503_2_gram970_run0.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a0)) = box17503_2_gram970_run8 := by decide +kernel

private def box17503_2_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram970_run8.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a4))).map Grid.toRows)
private def box17503_2_gram970_run16 : Option (Grid 11) := box17503_2_gram970_run16Rows.map Grid.ofRows
private theorem box17503_2_gram970_run16_eq : (box17503_2_gram970_run8.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a4)) = box17503_2_gram970_run16 := by decide +kernel

private def box17503_2_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram970_run16.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a9439381))).map Grid.toRows)
private def box17503_2_gram970_run24 : Option (Grid 11) := box17503_2_gram970_run24Rows.map Grid.ofRows
private theorem box17503_2_gram970_run24_eq : (box17503_2_gram970_run16.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240431093a890a8429850a49184a9439381)) = box17503_2_gram970_run24 := by decide +kernel

private def box17503_2_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram970_run24.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240))).map Grid.toRows)
private def box17503_2_gram970_run32 : Option (Grid 11) := box17503_2_gram970_run32Rows.map Grid.ofRows
private theorem box17503_2_gram970_run32_eq : (box17503_2_gram970_run24.bind (run row17503Orientation.signs 8 0x8094905284319231403184a095803240)) = box17503_2_gram970_run32 := by decide +kernel

private theorem box17503_2_gram970_run : box17503_2_gram969_left.bind (run row17503Orientation.signs 40 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a042a0a38050a8918484a1a08140818031) = box17503_2_gram970_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a042a0a38050a8918484a1a08140818031 box17503_2_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a0 box17503_2_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a4 box17503_2_gram970_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905284319231403184a095803240431093a890a8429850a49184a9439381 box17503_2_gram970_run24_eq (box17503_2_gram970_run32_eq))))

def box17503_2_gram970 : Tree 11 := .close 40 0x8094905284319231403184a095803240431093a890a8429850a49184a94393819231403184a054a082a04310a28550a49384918443814081a94184a054a082a042a0a38050a8918484a1a08140818031
private theorem box17503_2_gram970_checked : box17503_2_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram969_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram970_run (by decide +kernel)

private def box17503_2_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram969_right.bind (run row17503Orientation.signs 3 0x9381a0818031))).map Grid.toRows)
private def box17503_2_gram971_run0 : Option (Grid 11) := box17503_2_gram971_run0Rows.map Grid.ofRows
private theorem box17503_2_gram971_run0_eq : (box17503_2_gram969_right.bind (run row17503Orientation.signs 3 0x9381a0818031)) = box17503_2_gram971_run0 := by decide +kernel

private theorem box17503_2_gram971_run : box17503_2_gram969_right.bind (run row17503Orientation.signs 3 0x9381a0818031) = box17503_2_gram971_run0 :=
  box17503_2_gram971_run0_eq

private def box17503_2_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram971_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram971_left : Option (Grid 11) := box17503_2_gram971_leftRows.map Grid.ofRows
private theorem box17503_2_gram971_left_eq : splitChild? row17503Orientation.signs box17503_2_gram971_run0 0 0 1 10 (182595846254938) false = box17503_2_gram971_left := by decide +kernel

private def box17503_2_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram971_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram971_right : Option (Grid 11) := box17503_2_gram971_rightRows.map Grid.ofRows
private theorem box17503_2_gram971_right_eq : splitChild? row17503Orientation.signs box17503_2_gram971_run0 0 0 1 10 (182595846254938) true = box17503_2_gram971_right := by decide +kernel

private def box17503_2_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram971_left.bind (run row17503Orientation.signs 8 0xa25151a4a94354a19381a94151a4918484a054a0a380431051a850a840a1a081))).map Grid.toRows)
private def box17503_2_gram972_run0 : Option (Grid 11) := box17503_2_gram972_run0Rows.map Grid.ofRows
private theorem box17503_2_gram972_run0_eq : (box17503_2_gram971_left.bind (run row17503Orientation.signs 8 0xa25151a4a94354a19381a94151a4918484a054a0a380431051a850a840a1a081)) = box17503_2_gram972_run0 := by decide +kernel

private def box17503_2_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram972_run0.bind (run row17503Orientation.signs 8 0xa25151a4a94354a19381a94151a49184))).map Grid.toRows)
private def box17503_2_gram972_run8 : Option (Grid 11) := box17503_2_gram972_run8Rows.map Grid.ofRows
private theorem box17503_2_gram972_run8_eq : (box17503_2_gram972_run0.bind (run row17503Orientation.signs 8 0xa25151a4a94354a19381a94151a49184)) = box17503_2_gram972_run8 := by decide +kernel

private theorem box17503_2_gram972_run : box17503_2_gram971_left.bind (run row17503Orientation.signs 16 0xa25151a4a94354a19381a94151a4918484a054a0a380431051a850a840a1a081) = box17503_2_gram972_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25151a4a94354a19381a94151a4918484a054a0a380431051a850a840a1a081 box17503_2_gram972_run0_eq (box17503_2_gram972_run8_eq)

private def box17503_2_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram972_run8 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram972_left : Option (Grid 11) := box17503_2_gram972_leftRows.map Grid.ofRows
private theorem box17503_2_gram972_left_eq : splitChild? row17503Orientation.signs box17503_2_gram972_run8 0 0 8 10 (-1835086027363) false = box17503_2_gram972_left := by decide +kernel

private def box17503_2_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram972_run8 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram972_right : Option (Grid 11) := box17503_2_gram972_rightRows.map Grid.ofRows
private theorem box17503_2_gram972_right_eq : splitChild? row17503Orientation.signs box17503_2_gram972_run8 0 0 8 10 (-1835086027363) true = box17503_2_gram972_right := by decide +kernel

private def box17503_2_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram972_left.bind (run row17503Orientation.signs 8 0x312032a9a285219382a032a093a8a28582a0))).map Grid.toRows)
private def box17503_2_gram973_run0 : Option (Grid 11) := box17503_2_gram973_run0Rows.map Grid.ofRows
private theorem box17503_2_gram973_run0_eq : (box17503_2_gram972_left.bind (run row17503Orientation.signs 8 0x312032a9a285219382a032a093a8a28582a0)) = box17503_2_gram973_run0 := by decide +kernel

private def box17503_2_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram973_run0.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_2_gram973_run8 : Option (Grid 11) := box17503_2_gram973_run8Rows.map Grid.ofRows
private theorem box17503_2_gram973_run8_eq : (box17503_2_gram973_run0.bind (run row17503Orientation.signs 1 0x3120)) = box17503_2_gram973_run8 := by decide +kernel

private theorem box17503_2_gram973_run : box17503_2_gram972_left.bind (run row17503Orientation.signs 9 0x312032a9a285219382a032a093a8a28582a0) = box17503_2_gram973_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x312032a9a285219382a032a093a8a28582a0 box17503_2_gram973_run0_eq (box17503_2_gram973_run8_eq)

def box17503_2_gram973 : Tree 11 := .close 9 0x312032a9a285219382a032a093a8a28582a0
private theorem box17503_2_gram973_checked : box17503_2_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram972_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram973_run (by decide +kernel)

private def box17503_2_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram972_right.bind (run row17503Orientation.signs 8 0x905295a1923132a093a891a890a850a4a984a943a25184a0a38051a840a8a081))).map Grid.toRows)
private def box17503_2_gram974_run0 : Option (Grid 11) := box17503_2_gram974_run0Rows.map Grid.ofRows
private theorem box17503_2_gram974_run0_eq : (box17503_2_gram972_right.bind (run row17503Orientation.signs 8 0x905295a1923132a093a891a890a850a4a984a943a25184a0a38051a840a8a081)) = box17503_2_gram974_run0 := by decide +kernel

private def box17503_2_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram974_run0.bind (run row17503Orientation.signs 8 0x905295a1923132a093a891a890a850a4))).map Grid.toRows)
private def box17503_2_gram974_run8 : Option (Grid 11) := box17503_2_gram974_run8Rows.map Grid.ofRows
private theorem box17503_2_gram974_run8_eq : (box17503_2_gram974_run0.bind (run row17503Orientation.signs 8 0x905295a1923132a093a891a890a850a4)) = box17503_2_gram974_run8 := by decide +kernel

private theorem box17503_2_gram974_run : box17503_2_gram972_right.bind (run row17503Orientation.signs 16 0x905295a1923132a093a891a890a850a4a984a943a25184a0a38051a840a8a081) = box17503_2_gram974_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905295a1923132a093a891a890a850a4a984a943a25184a0a38051a840a8a081 box17503_2_gram974_run0_eq (box17503_2_gram974_run8_eq)

def box17503_2_gram974 : Tree 11 := .close 16 0x905295a1923132a093a891a890a850a4a984a943a25184a0a38051a840a8a081
private theorem box17503_2_gram974_checked : box17503_2_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram972_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram974_run (by decide +kernel)

def box17503_2_gram972 : Tree 11 := .split 16 0xa25151a4a94354a19381a94151a4918484a054a0a380431051a850a840a1a081 8 10 (-1835086027363) box17503_2_gram973 box17503_2_gram974
private theorem box17503_2_gram972_checked : box17503_2_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram971_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram972_run box17503_2_gram972_left_eq box17503_2_gram972_right_eq box17503_2_gram973_checked box17503_2_gram974_checked

private def box17503_2_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram971_right.bind (run row17503Orientation.signs 8 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941a380431051a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_2_gram975_run0 : Option (Grid 11) := box17503_2_gram975_run0Rows.map Grid.ofRows
private theorem box17503_2_gram975_run0_eq : (box17503_2_gram971_right.bind (run row17503Orientation.signs 8 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941a380431051a851a4918484a140a1a041)) = box17503_2_gram975_run0 := by decide +kernel

private def box17503_2_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram975_run0.bind (run row17503Orientation.signs 8 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941))).map Grid.toRows)
private def box17503_2_gram975_run8 : Option (Grid 11) := box17503_2_gram975_run8Rows.map Grid.ofRows
private theorem box17503_2_gram975_run8_eq : (box17503_2_gram975_run0.bind (run row17503Orientation.signs 8 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941)) = box17503_2_gram975_run8 := by decide +kernel

private def box17503_2_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram975_run8.bind (run row17503Orientation.signs 5 0x51a454a151a4a29354a1))).map Grid.toRows)
private def box17503_2_gram975_run16 : Option (Grid 11) := box17503_2_gram975_run16Rows.map Grid.ofRows
private theorem box17503_2_gram975_run16_eq : (box17503_2_gram975_run8.bind (run row17503Orientation.signs 5 0x51a454a151a4a29354a1)) = box17503_2_gram975_run16 := by decide +kernel

private theorem box17503_2_gram975_run : box17503_2_gram971_right.bind (run row17503Orientation.signs 21 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941a380431051a851a4918484a140a1a041) = box17503_2_gram975_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941a380431051a851a4918484a140a1a041 box17503_2_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941 box17503_2_gram975_run8_eq (box17503_2_gram975_run16_eq))

private def box17503_2_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram975_run16 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram975_left : Option (Grid 11) := box17503_2_gram975_leftRows.map Grid.ofRows
private theorem box17503_2_gram975_left_eq : splitChild? row17503Orientation.signs box17503_2_gram975_run16 0 0 8 10 (-1835086027363) false = box17503_2_gram975_left := by decide +kernel

private def box17503_2_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram975_run16 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram975_right : Option (Grid 11) := box17503_2_gram975_rightRows.map Grid.ofRows
private theorem box17503_2_gram975_right_eq : splitChild? row17503Orientation.signs box17503_2_gram975_run16 0 0 8 10 (-1835086027363) true = box17503_2_gram975_right := by decide +kernel

private def box17503_2_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram975_left.bind (run row17503Orientation.signs 8 0x82a992a882a5a28592a3a29382a032a0a28582a0))).map Grid.toRows)
private def box17503_2_gram976_run0 : Option (Grid 11) := box17503_2_gram976_run0Rows.map Grid.ofRows
private theorem box17503_2_gram976_run0_eq : (box17503_2_gram975_left.bind (run row17503Orientation.signs 8 0x82a992a882a5a28592a3a29382a032a0a28582a0)) = box17503_2_gram976_run0 := by decide +kernel

private def box17503_2_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram976_run0.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_2_gram976_run8 : Option (Grid 11) := box17503_2_gram976_run8Rows.map Grid.ofRows
private theorem box17503_2_gram976_run8_eq : (box17503_2_gram976_run0.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_2_gram976_run8 := by decide +kernel

private theorem box17503_2_gram976_run : box17503_2_gram975_left.bind (run row17503Orientation.signs 10 0x82a992a882a5a28592a3a29382a032a0a28582a0) = box17503_2_gram976_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a992a882a5a28592a3a29382a032a0a28582a0 box17503_2_gram976_run0_eq (box17503_2_gram976_run8_eq)

def box17503_2_gram976 : Tree 11 := .close 10 0x82a992a882a5a28592a3a29382a032a0a28582a0
private theorem box17503_2_gram976_checked : box17503_2_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram975_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram976_run (by decide +kernel)

private def box17503_2_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram975_right.bind (run row17503Orientation.signs 8 0x905292312130321095a890a821a551a450a4a9849184a293a94354a184a0a380431093a851a840a1a081))).map Grid.toRows)
private def box17503_2_gram977_run0 : Option (Grid 11) := box17503_2_gram977_run0Rows.map Grid.ofRows
private theorem box17503_2_gram977_run0_eq : (box17503_2_gram975_right.bind (run row17503Orientation.signs 8 0x905292312130321095a890a821a551a450a4a9849184a293a94354a184a0a380431093a851a840a1a081)) = box17503_2_gram977_run0 := by decide +kernel

private def box17503_2_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram977_run0.bind (run row17503Orientation.signs 8 0x905292312130321095a890a821a551a450a4a9849184a293a943))).map Grid.toRows)
private def box17503_2_gram977_run8 : Option (Grid 11) := box17503_2_gram977_run8Rows.map Grid.ofRows
private theorem box17503_2_gram977_run8_eq : (box17503_2_gram977_run0.bind (run row17503Orientation.signs 8 0x905292312130321095a890a821a551a450a4a9849184a293a943)) = box17503_2_gram977_run8 := by decide +kernel

private def box17503_2_gram977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram977_run8.bind (run row17503Orientation.signs 5 0x905292312130321095a8))).map Grid.toRows)
private def box17503_2_gram977_run16 : Option (Grid 11) := box17503_2_gram977_run16Rows.map Grid.ofRows
private theorem box17503_2_gram977_run16_eq : (box17503_2_gram977_run8.bind (run row17503Orientation.signs 5 0x905292312130321095a8)) = box17503_2_gram977_run16 := by decide +kernel

private theorem box17503_2_gram977_run : box17503_2_gram975_right.bind (run row17503Orientation.signs 21 0x905292312130321095a890a821a551a450a4a9849184a293a94354a184a0a380431093a851a840a1a081) = box17503_2_gram977_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292312130321095a890a821a551a450a4a9849184a293a94354a184a0a380431093a851a840a1a081 box17503_2_gram977_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292312130321095a890a821a551a450a4a9849184a293a943 box17503_2_gram977_run8_eq (box17503_2_gram977_run16_eq))

def box17503_2_gram977 : Tree 11 := .close 21 0x905292312130321095a890a821a551a450a4a9849184a293a94354a184a0a380431093a851a840a1a081
private theorem box17503_2_gram977_checked : box17503_2_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram975_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram977_run (by decide +kernel)

def box17503_2_gram975 : Tree 11 := .split 21 0x51a454a151a4a29354a193a851a4a94354a193a851a454a1a941a380431051a851a4918484a140a1a041 8 10 (-1835086027363) box17503_2_gram976 box17503_2_gram977
private theorem box17503_2_gram975_checked : box17503_2_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram971_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram975_run box17503_2_gram975_left_eq box17503_2_gram975_right_eq box17503_2_gram976_checked box17503_2_gram977_checked

def box17503_2_gram971 : Tree 11 := .split 3 0x9381a0818031 1 10 (182595846254938) box17503_2_gram972 box17503_2_gram975
private theorem box17503_2_gram971_checked : box17503_2_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram969_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram971_run box17503_2_gram971_left_eq box17503_2_gram971_right_eq box17503_2_gram972_checked box17503_2_gram975_checked

def box17503_2_gram969 : Tree 11 := .split 2 0x904140a1 1 8 (120579426961502) box17503_2_gram970 box17503_2_gram971
private theorem box17503_2_gram969_checked : box17503_2_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram957_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram969_run box17503_2_gram969_left_eq box17503_2_gram969_right_eq box17503_2_gram970_checked box17503_2_gram971_checked

def box17503_2_gram957 : Tree 11 := .split 1 0xa041 8 10 (-14746568900761) box17503_2_gram958 box17503_2_gram969
private theorem box17503_2_gram957_checked : box17503_2_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram943_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram957_run box17503_2_gram957_left_eq box17503_2_gram957_right_eq box17503_2_gram958_checked box17503_2_gram969_checked

def box17503_2_gram943 : Tree 11 := .split 0 0x0 1 10 (169684363381540) box17503_2_gram944 box17503_2_gram957
theorem box17503_2_gram943_checked : box17503_2_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram942_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram943_run box17503_2_gram943_left_eq box17503_2_gram943_right_eq box17503_2_gram944_checked box17503_2_gram957_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
