module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram724_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram725_run0 : Option (Grid 11) := box17503_3_gram725_run0Rows.map Grid.ofRows
private theorem box17503_3_gram725_run0_eq : (box17503_3_gram724_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram725_run0 := by decide +kernel

private theorem box17503_3_gram725_run : box17503_3_gram724_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram725_run0 :=
  box17503_3_gram725_run0_eq

private def box17503_3_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram725_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram725_left : Option (Grid 11) := box17503_3_gram725_leftRows.map Grid.ofRows
private theorem box17503_3_gram725_left_eq : splitChild? row17503Orientation.signs box17503_3_gram725_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram725_left := by decide +kernel

private def box17503_3_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram725_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram725_right : Option (Grid 11) := box17503_3_gram725_rightRows.map Grid.ofRows
private theorem box17503_3_gram725_right_eq : splitChild? row17503Orientation.signs box17503_3_gram725_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram725_right := by decide +kernel

private theorem box17503_3_gram726_run : box17503_3_gram725_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram725_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram725_left

private def box17503_3_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram725_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram726_left : Option (Grid 11) := box17503_3_gram726_leftRows.map Grid.ofRows
private theorem box17503_3_gram726_left_eq : splitChild? row17503Orientation.signs box17503_3_gram725_left 0 0 1 8 (171043600849265) false = box17503_3_gram726_left := by decide +kernel

private def box17503_3_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram725_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram726_right : Option (Grid 11) := box17503_3_gram726_rightRows.map Grid.ofRows
private theorem box17503_3_gram726_right_eq : splitChild? row17503Orientation.signs box17503_3_gram725_left 0 0 1 8 (171043600849265) true = box17503_3_gram726_right := by decide +kernel

private def box17503_3_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram726_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram727_run0 : Option (Grid 11) := box17503_3_gram727_run0Rows.map Grid.ofRows
private theorem box17503_3_gram727_run0_eq : (box17503_3_gram726_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram727_run0 := by decide +kernel

private theorem box17503_3_gram727_run : box17503_3_gram726_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram727_run0 :=
  box17503_3_gram727_run0_eq

private def box17503_3_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram727_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram727_left : Option (Grid 11) := box17503_3_gram727_leftRows.map Grid.ofRows
private theorem box17503_3_gram727_left_eq : splitChild? row17503Orientation.signs box17503_3_gram727_run0 0 0 1 10 (105890682301289) false = box17503_3_gram727_left := by decide +kernel

private def box17503_3_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram727_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram727_right : Option (Grid 11) := box17503_3_gram727_rightRows.map Grid.ofRows
private theorem box17503_3_gram727_right_eq : splitChild? row17503Orientation.signs box17503_3_gram727_run0 0 0 1 10 (105890682301289) true = box17503_3_gram727_right := by decide +kernel

private def box17503_3_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram727_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1a081a25151a8918487a3a08384a1a381))).map Grid.toRows)
private def box17503_3_gram728_run0 : Option (Grid 11) := box17503_3_gram728_run0Rows.map Grid.ofRows
private theorem box17503_3_gram728_run0_eq : (box17503_3_gram727_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1a081a25151a8918487a3a08384a1a381)) = box17503_3_gram728_run0 := by decide +kernel

private def box17503_3_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram728_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1))).map Grid.toRows)
private def box17503_3_gram728_run8 : Option (Grid 11) := box17503_3_gram728_run8Rows.map Grid.ofRows
private theorem box17503_3_gram728_run8_eq : (box17503_3_gram728_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1)) = box17503_3_gram728_run8 := by decide +kernel

private def box17503_3_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram728_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a4))).map Grid.toRows)
private def box17503_3_gram728_run16 : Option (Grid 11) := box17503_3_gram728_run16Rows.map Grid.ofRows
private theorem box17503_3_gram728_run16_eq : (box17503_3_gram728_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a4)) = box17503_3_gram728_run16 := by decide +kernel

private def box17503_3_gram728_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram728_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a285))).map Grid.toRows)
private def box17503_3_gram728_run24 : Option (Grid 11) := box17503_3_gram728_run24Rows.map Grid.ofRows
private theorem box17503_3_gram728_run24_eq : (box17503_3_gram728_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2914251a92121a021a942969276a285)) = box17503_3_gram728_run24 := by decide +kernel

private def box17503_3_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram728_run24.bind (run row17503Orientation.signs 3 0xa94292a142a1))).map Grid.toRows)
private def box17503_3_gram728_run32 : Option (Grid 11) := box17503_3_gram728_run32Rows.map Grid.ofRows
private theorem box17503_3_gram728_run32_eq : (box17503_3_gram728_run24.bind (run row17503Orientation.signs 3 0xa94292a142a1)) = box17503_3_gram728_run32 := by decide +kernel

private theorem box17503_3_gram728_run : box17503_3_gram727_left.bind (run row17503Orientation.signs 35 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1a081a25151a8918487a3a08384a1a381) = box17503_3_gram728_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1a081a25151a8918487a3a08384a1a381 box17503_3_gram728_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1 box17503_3_gram728_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a4 box17503_3_gram728_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a142a1a2914251a92121a021a942969276a285 box17503_3_gram728_run24_eq (box17503_3_gram728_run32_eq))))

def box17503_3_gram728 : Tree 11 := .close 35 0xa94292a142a1a2914251a92121a021a942969276a2857285a97475a174a1978182a0a28571a491839381745182a0a08787a175a154a1a081a25151a8918487a3a08384a1a381
private theorem box17503_3_gram728_checked : box17503_3_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram727_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram728_run (by decide +kernel)

private def box17503_3_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram727_right.bind (run row17503Orientation.signs 8 0x93819183938191839381918354a1438151a891a451a4a08384a1a381a371))).map Grid.toRows)
private def box17503_3_gram729_run0 : Option (Grid 11) := box17503_3_gram729_run0Rows.map Grid.ofRows
private theorem box17503_3_gram729_run0_eq : (box17503_3_gram727_right.bind (run row17503Orientation.signs 8 0x93819183938191839381918354a1438151a891a451a4a08384a1a381a371)) = box17503_3_gram729_run0 := by decide +kernel

private def box17503_3_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram729_run0.bind (run row17503Orientation.signs 7 0x93819183938191839381918354a1))).map Grid.toRows)
private def box17503_3_gram729_run8 : Option (Grid 11) := box17503_3_gram729_run8Rows.map Grid.ofRows
private theorem box17503_3_gram729_run8_eq : (box17503_3_gram729_run0.bind (run row17503Orientation.signs 7 0x93819183938191839381918354a1)) = box17503_3_gram729_run8 := by decide +kernel

private theorem box17503_3_gram729_run : box17503_3_gram727_right.bind (run row17503Orientation.signs 15 0x93819183938191839381918354a1438151a891a451a4a08384a1a381a371) = box17503_3_gram729_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93819183938191839381918354a1438151a891a451a4a08384a1a381a371 box17503_3_gram729_run0_eq (box17503_3_gram729_run8_eq)

private def box17503_3_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram729_run8 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram729_left : Option (Grid 11) := box17503_3_gram729_leftRows.map Grid.ofRows
private theorem box17503_3_gram729_left_eq : splitChild? row17503Orientation.signs box17503_3_gram729_run8 0 0 8 10 (-80163107474708) false = box17503_3_gram729_left := by decide +kernel

private def box17503_3_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram729_run8 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram729_right : Option (Grid 11) := box17503_3_gram729_rightRows.map Grid.ofRows
private theorem box17503_3_gram729_right_eq : splitChild? row17503Orientation.signs box17503_3_gram729_run8 0 0 8 10 (-80163107474708) true = box17503_3_gram729_right := by decide +kernel

private def box17503_3_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram729_left.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a25175a851a882a587a384a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram730_run0 : Option (Grid 11) := box17503_3_gram730_run0Rows.map Grid.ofRows
private theorem box17503_3_gram730_run0_eq : (box17503_3_gram729_left.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a25175a851a882a587a384a1a981a381a081)) = box17503_3_gram730_run0 := by decide +kernel

private def box17503_3_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram730_run0.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a251))).map Grid.toRows)
private def box17503_3_gram730_run8 : Option (Grid 11) := box17503_3_gram730_run8Rows.map Grid.ofRows
private theorem box17503_3_gram730_run8_eq : (box17503_3_gram730_run0.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a251)) = box17503_3_gram730_run8 := by decide +kernel

private def box17503_3_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram730_run8.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1))).map Grid.toRows)
private def box17503_3_gram730_run16 : Option (Grid 11) := box17503_3_gram730_run16Rows.map Grid.ofRows
private theorem box17503_3_gram730_run16_eq : (box17503_3_gram730_run8.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1)) = box17503_3_gram730_run16 := by decide +kernel

private def box17503_3_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram730_run16.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0))).map Grid.toRows)
private def box17503_3_gram730_run24 : Option (Grid 11) := box17503_3_gram730_run24Rows.map Grid.ofRows
private theorem box17503_3_gram730_run24_eq : (box17503_3_gram730_run16.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0)) = box17503_3_gram730_run24 := by decide +kernel

private def box17503_3_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram730_run24.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a1))).map Grid.toRows)
private def box17503_3_gram730_run32 : Option (Grid 11) := box17503_3_gram730_run32Rows.map Grid.ofRows
private theorem box17503_3_gram730_run32_eq : (box17503_3_gram730_run24.bind (run row17503Orientation.signs 8 0x8143439292a142a19381a94132104298927621a491a272a1)) = box17503_3_gram730_run32 := by decide +kernel

private def box17503_3_gram730_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram730_run32.bind (run row17503Orientation.signs 4 0x8143439292a142a1))).map Grid.toRows)
private def box17503_3_gram730_run40 : Option (Grid 11) := box17503_3_gram730_run40Rows.map Grid.ofRows
private theorem box17503_3_gram730_run40_eq : (box17503_3_gram730_run32.bind (run row17503Orientation.signs 4 0x8143439292a142a1)) = box17503_3_gram730_run40 := by decide +kernel

private theorem box17503_3_gram730_run : box17503_3_gram729_left.bind (run row17503Orientation.signs 44 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a25175a851a882a587a384a1a981a381a081) = box17503_3_gram730_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a25175a851a882a587a384a1a981a381a081 box17503_3_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a251 box17503_3_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1 box17503_3_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0 box17503_3_gram730_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8143439292a142a19381a94132104298927621a491a272a1 box17503_3_gram730_run32_eq (box17503_3_gram730_run40_eq)))))

def box17503_3_gram730 : Tree 11 := .close 44 0x8143439292a142a19381a94132104298927621a491a272a121a042989276a285928572a182a021a0a2859543425182a053a8a28597a474a1a37182a071a474a154a143817451a25175a851a882a587a384a1a981a381a081
private theorem box17503_3_gram730_checked : box17503_3_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram729_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram730_run (by decide +kernel)

private def box17503_3_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram729_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a25175a853a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram731_run0 : Option (Grid 11) := box17503_3_gram731_run0Rows.map Grid.ofRows
private theorem box17503_3_gram731_run0_eq : (box17503_3_gram729_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a25175a853a851a8918487a384a1a381a081)) = box17503_3_gram731_run0 := by decide +kernel

private def box17503_3_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram731_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a251))).map Grid.toRows)
private def box17503_3_gram731_run8 : Option (Grid 11) := box17503_3_gram731_run8Rows.map Grid.ofRows
private theorem box17503_3_gram731_run8_eq : (box17503_3_gram731_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a251)) = box17503_3_gram731_run8 := by decide +kernel

private def box17503_3_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram731_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183))).map Grid.toRows)
private def box17503_3_gram731_run16 : Option (Grid 11) := box17503_3_gram731_run16Rows.map Grid.ofRows
private theorem box17503_3_gram731_run16_eq : (box17503_3_gram731_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183)) = box17503_3_gram731_run16 := by decide +kernel

private def box17503_3_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram731_run16.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251))).map Grid.toRows)
private def box17503_3_gram731_run24 : Option (Grid 11) := box17503_3_gram731_run24Rows.map Grid.ofRows
private theorem box17503_3_gram731_run24_eq : (box17503_3_gram731_run16.bind (run row17503Orientation.signs 8 0xa14221a042989276a285928597817251)) = box17503_3_gram731_run24 := by decide +kernel

private theorem box17503_3_gram731_run : box17503_3_gram729_right.bind (run row17503Orientation.signs 32 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a25175a853a851a8918487a384a1a381a081) = box17503_3_gram731_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a25175a853a851a8918487a384a1a381a081 box17503_3_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a251 box17503_3_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183 box17503_3_gram731_run16_eq (box17503_3_gram731_run24_eq)))

def box17503_3_gram731 : Tree 11 := .close 32 0xa14221a042989276a285928597817251425182a021a0a28582a0a08771a49183954387a175a174a154a193817451a25175a853a851a8918487a384a1a381a081
private theorem box17503_3_gram731_checked : box17503_3_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram729_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram731_run (by decide +kernel)

def box17503_3_gram729 : Tree 11 := .split 15 0x93819183938191839381918354a1438151a891a451a4a08384a1a381a371 8 10 (-80163107474708) box17503_3_gram730 box17503_3_gram731
private theorem box17503_3_gram729_checked : box17503_3_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram727_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram729_run box17503_3_gram729_left_eq box17503_3_gram729_right_eq box17503_3_gram730_checked box17503_3_gram731_checked

def box17503_3_gram727 : Tree 11 := .split 1 0x8031 1 10 (105890682301289) box17503_3_gram728 box17503_3_gram729
private theorem box17503_3_gram727_checked : box17503_3_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram726_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram727_run box17503_3_gram727_left_eq box17503_3_gram727_right_eq box17503_3_gram728_checked box17503_3_gram729_checked

private def box17503_3_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram726_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_3_gram732_run0 : Option (Grid 11) := box17503_3_gram732_run0Rows.map Grid.ofRows
private theorem box17503_3_gram732_run0_eq : (box17503_3_gram726_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_3_gram732_run0 := by decide +kernel

private theorem box17503_3_gram732_run : box17503_3_gram726_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_3_gram732_run0 :=
  box17503_3_gram732_run0_eq

private def box17503_3_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram732_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram732_left : Option (Grid 11) := box17503_3_gram732_leftRows.map Grid.ofRows
private theorem box17503_3_gram732_left_eq : splitChild? row17503Orientation.signs box17503_3_gram732_run0 0 0 1 10 (105890682301289) false = box17503_3_gram732_left := by decide +kernel

private def box17503_3_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram732_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram732_right : Option (Grid 11) := box17503_3_gram732_rightRows.map Grid.ofRows
private theorem box17503_3_gram732_right_eq : splitChild? row17503Orientation.signs box17503_3_gram732_run0 0 0 1 10 (105890682301289) true = box17503_3_gram732_right := by decide +kernel

private def box17503_3_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram732_left.bind (run row17503Orientation.signs 3 0x54a151a89183))).map Grid.toRows)
private def box17503_3_gram733_run0 : Option (Grid 11) := box17503_3_gram733_run0Rows.map Grid.ofRows
private theorem box17503_3_gram733_run0_eq : (box17503_3_gram732_left.bind (run row17503Orientation.signs 3 0x54a151a89183)) = box17503_3_gram733_run0 := by decide +kernel

private theorem box17503_3_gram733_run : box17503_3_gram732_left.bind (run row17503Orientation.signs 3 0x54a151a89183) = box17503_3_gram733_run0 :=
  box17503_3_gram733_run0_eq

private def box17503_3_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram733_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram733_left : Option (Grid 11) := box17503_3_gram733_leftRows.map Grid.ofRows
private theorem box17503_3_gram733_left_eq : splitChild? row17503Orientation.signs box17503_3_gram733_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram733_left := by decide +kernel

private def box17503_3_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram733_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram733_right : Option (Grid 11) := box17503_3_gram733_rightRows.map Grid.ofRows
private theorem box17503_3_gram733_right_eq : splitChild? row17503Orientation.signs box17503_3_gram733_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram733_right := by decide +kernel

private def box17503_3_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram733_left.bind (run row17503Orientation.signs 8 0x97a474a1745175a175a891a851a8a083a381))).map Grid.toRows)
private def box17503_3_gram734_run0 : Option (Grid 11) := box17503_3_gram734_run0Rows.map Grid.ofRows
private theorem box17503_3_gram734_run0_eq : (box17503_3_gram733_left.bind (run row17503Orientation.signs 8 0x97a474a1745175a175a891a851a8a083a381)) = box17503_3_gram734_run0 := by decide +kernel

private def box17503_3_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram734_run0.bind (run row17503Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box17503_3_gram734_run8 : Option (Grid 11) := box17503_3_gram734_run8Rows.map Grid.ofRows
private theorem box17503_3_gram734_run8_eq : (box17503_3_gram734_run0.bind (run row17503Orientation.signs 1 0x97a4)) = box17503_3_gram734_run8 := by decide +kernel

private theorem box17503_3_gram734_run : box17503_3_gram733_left.bind (run row17503Orientation.signs 9 0x97a474a1745175a175a891a851a8a083a381) = box17503_3_gram734_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a474a1745175a175a891a851a8a083a381 box17503_3_gram734_run0_eq (box17503_3_gram734_run8_eq)

private def box17503_3_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram734_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram734_left : Option (Grid 11) := box17503_3_gram734_leftRows.map Grid.ofRows
private theorem box17503_3_gram734_left_eq : splitChild? row17503Orientation.signs box17503_3_gram734_run8 0 0 1 8 (183490397521799) false = box17503_3_gram734_left := by decide +kernel

private def box17503_3_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram734_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram734_right : Option (Grid 11) := box17503_3_gram734_rightRows.map Grid.ofRows
private theorem box17503_3_gram734_right_eq : splitChild? row17503Orientation.signs box17503_3_gram734_run8 0 0 1 8 (183490397521799) true = box17503_3_gram734_right := by decide +kernel

private def box17503_3_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram734_left.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram735_run0 : Option (Grid 11) := box17503_3_gram735_run0Rows.map Grid.ofRows
private theorem box17503_3_gram735_run0_eq : (box17503_3_gram734_left.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a851a850a8918487a384a1a381a0818031)) = box17503_3_gram735_run0 := by decide +kernel

private def box17503_3_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram735_run0.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a8))).map Grid.toRows)
private def box17503_3_gram735_run8 : Option (Grid 11) := box17503_3_gram735_run8Rows.map Grid.ofRows
private theorem box17503_3_gram735_run8_eq : (box17503_3_gram735_run0.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a8)) = box17503_3_gram735_run8 := by decide +kernel

private def box17503_3_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram735_run8.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a192a1))).map Grid.toRows)
private def box17503_3_gram735_run16 : Option (Grid 11) := box17503_3_gram735_run16Rows.map Grid.ofRows
private theorem box17503_3_gram735_run16_eq : (box17503_3_gram735_run8.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a192a1)) = box17503_3_gram735_run16 := by decide +kernel

private theorem box17503_3_gram735_run : box17503_3_gram734_left.bind (run row17503Orientation.signs 24 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a851a850a8918487a384a1a381a0818031) = box17503_3_gram735_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a851a850a8918487a384a1a381a0818031 box17503_3_gram735_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a8 box17503_3_gram735_run8_eq (box17503_3_gram735_run16_eq))

def box17503_3_gram735 : Tree 11 := .close 24 0x512021a99276a985954397a154a192a193814381a2517251a941215075a853a851a850a8918487a384a1a381a0818031
private theorem box17503_3_gram735_checked : box17503_3_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram734_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram735_run (by decide +kernel)

private def box17503_3_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram734_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a25153a891a851a884a1a0818031))).map Grid.toRows)
private def box17503_3_gram736_run0 : Option (Grid 11) := box17503_3_gram736_run0Rows.map Grid.ofRows
private theorem box17503_3_gram736_run0_eq : (box17503_3_gram734_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a25153a891a851a884a1a0818031)) = box17503_3_gram736_run0 := by decide +kernel

private def box17503_3_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram736_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a19381))).map Grid.toRows)
private def box17503_3_gram736_run8 : Option (Grid 11) := box17503_3_gram736_run8Rows.map Grid.ofRows
private theorem box17503_3_gram736_run8_eq : (box17503_3_gram736_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a19381)) = box17503_3_gram736_run8 := by decide +kernel

private def box17503_3_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram736_run8.bind (run row17503Orientation.signs 5 0x927697a492a1a2517251))).map Grid.toRows)
private def box17503_3_gram736_run16 : Option (Grid 11) := box17503_3_gram736_run16Rows.map Grid.ofRows
private theorem box17503_3_gram736_run16_eq : (box17503_3_gram736_run8.bind (run row17503Orientation.signs 5 0x927697a492a1a2517251)) = box17503_3_gram736_run16 := by decide +kernel

private theorem box17503_3_gram736_run : box17503_3_gram734_right.bind (run row17503Orientation.signs 21 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a25153a891a851a884a1a0818031) = box17503_3_gram736_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a25153a891a851a884a1a0818031 box17503_3_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a492a1a2517251a94121a091a8a985954375a154a19381 box17503_3_gram736_run8_eq (box17503_3_gram736_run16_eq))

def box17503_3_gram736 : Tree 11 := .close 21 0x927697a492a1a2517251a94121a091a8a985954375a154a193814381a25153a891a851a884a1a0818031
private theorem box17503_3_gram736_checked : box17503_3_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram734_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram736_run (by decide +kernel)

def box17503_3_gram734 : Tree 11 := .split 9 0x97a474a1745175a175a891a851a8a083a381 1 8 (183490397521799) box17503_3_gram735 box17503_3_gram736
private theorem box17503_3_gram734_checked : box17503_3_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram733_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram734_run box17503_3_gram734_left_eq box17503_3_gram734_right_eq box17503_3_gram735_checked box17503_3_gram736_checked

private def box17503_3_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram733_right.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a143817451a25175a851a887a384a1a381))).map Grid.toRows)
private def box17503_3_gram737_run0 : Option (Grid 11) := box17503_3_gram737_run0Rows.map Grid.ofRows
private theorem box17503_3_gram737_run0_eq : (box17503_3_gram733_right.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a143817451a25175a851a887a384a1a381)) = box17503_3_gram737_run0 := by decide +kernel

private def box17503_3_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a1))).map Grid.toRows)
private def box17503_3_gram737_run8 : Option (Grid 11) := box17503_3_gram737_run8Rows.map Grid.ofRows
private theorem box17503_3_gram737_run8_eq : (box17503_3_gram737_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a1)) = box17503_3_gram737_run8 := by decide +kernel

private def box17503_3_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a7))).map Grid.toRows)
private def box17503_3_gram737_run16 : Option (Grid 11) := box17503_3_gram737_run16Rows.map Grid.ofRows
private theorem box17503_3_gram737_run16_eq : (box17503_3_gram737_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a7)) = box17503_3_gram737_run16 := by decide +kernel

private def box17503_3_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_3_gram737_run24 : Option (Grid 11) := box17503_3_gram737_run24Rows.map Grid.ofRows
private theorem box17503_3_gram737_run24_eq : (box17503_3_gram737_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0)) = box17503_3_gram737_run24 := by decide +kernel

private def box17503_3_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0))).map Grid.toRows)
private def box17503_3_gram737_run32 : Option (Grid 11) := box17503_3_gram737_run32Rows.map Grid.ofRows
private theorem box17503_3_gram737_run32_eq : (box17503_3_gram737_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0)) = box17503_3_gram737_run32 := by decide +kernel

private def box17503_3_gram737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run32.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a17251))).map Grid.toRows)
private def box17503_3_gram737_run40 : Option (Grid 11) := box17503_3_gram737_run40Rows.map Grid.ofRows
private theorem box17503_3_gram737_run40_eq : (box17503_3_gram737_run32.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a17251)) = box17503_3_gram737_run40 := by decide +kernel

private def box17503_3_gram737_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run40.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a1))).map Grid.toRows)
private def box17503_3_gram737_run48 : Option (Grid 11) := box17503_3_gram737_run48Rows.map Grid.ofRows
private theorem box17503_3_gram737_run48_eq : (box17503_3_gram737_run40.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194954391a292a142a1)) = box17503_3_gram737_run48 := by decide +kernel

private def box17503_3_gram737_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram737_run48.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_3_gram737_run56 : Option (Grid 11) := box17503_3_gram737_run56Rows.map Grid.ofRows
private theorem box17503_3_gram737_run56_eq : (box17503_3_gram737_run48.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_3_gram737_run56 := by decide +kernel

private theorem box17503_3_gram737_run : box17503_3_gram733_right.bind (run row17503Orientation.signs 58 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a143817451a25175a851a887a384a1a381) = box17503_3_gram737_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a143817451a25175a851a887a384a1a381 box17503_3_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a1 box17503_3_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a7 box17503_3_gram737_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0 box17503_3_gram737_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0 box17503_3_gram737_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a17251 box17503_3_gram737_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285928582942194954391a292a142a1 box17503_3_gram737_run48_eq (box17503_3_gram737_run56_eq)))))))

def box17503_3_gram737 : Tree 11 := .close 58 0x21a77296a285928582942194954391a292a142a19381a94142969276a28591a292a1725182a021a09276a2857251425182a021a0a28582a0a28582a0a28582a0a28582a0a0717031a087a9747083873153a864a797a487a174a187a571a475a174a154a143817451a25175a851a887a384a1a381
private theorem box17503_3_gram737_checked : box17503_3_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram733_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram737_run (by decide +kernel)

def box17503_3_gram733 : Tree 11 := .split 3 0x54a151a89183 8 10 (-80163107474708) box17503_3_gram734 box17503_3_gram737
private theorem box17503_3_gram733_checked : box17503_3_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram732_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram733_run box17503_3_gram733_left_eq box17503_3_gram733_right_eq box17503_3_gram734_checked box17503_3_gram737_checked

private def box17503_3_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram732_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_3_gram738_run0 : Option (Grid 11) := box17503_3_gram738_run0Rows.map Grid.ofRows
private theorem box17503_3_gram738_run0_eq : (box17503_3_gram732_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_3_gram738_run0 := by decide +kernel

private theorem box17503_3_gram738_run : box17503_3_gram732_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_3_gram738_run0 :=
  box17503_3_gram738_run0_eq

private def box17503_3_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram738_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram738_left : Option (Grid 11) := box17503_3_gram738_leftRows.map Grid.ofRows
private theorem box17503_3_gram738_left_eq : splitChild? row17503Orientation.signs box17503_3_gram738_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram738_left := by decide +kernel

private def box17503_3_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram738_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram738_right : Option (Grid 11) := box17503_3_gram738_rightRows.map Grid.ofRows
private theorem box17503_3_gram738_right_eq : splitChild? row17503Orientation.signs box17503_3_gram738_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram738_right := by decide +kernel

private def box17503_3_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram738_left.bind (run row17503Orientation.signs 8 0x504353a874a1a3717451403175a154a1438175a851a884a1))).map Grid.toRows)
private def box17503_3_gram739_run0 : Option (Grid 11) := box17503_3_gram739_run0Rows.map Grid.ofRows
private theorem box17503_3_gram739_run0_eq : (box17503_3_gram738_left.bind (run row17503Orientation.signs 8 0x504353a874a1a3717451403175a154a1438175a851a884a1)) = box17503_3_gram739_run0 := by decide +kernel

private def box17503_3_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram739_run0.bind (run row17503Orientation.signs 4 0x504353a874a1a371))).map Grid.toRows)
private def box17503_3_gram739_run8 : Option (Grid 11) := box17503_3_gram739_run8Rows.map Grid.ofRows
private theorem box17503_3_gram739_run8_eq : (box17503_3_gram739_run0.bind (run row17503Orientation.signs 4 0x504353a874a1a371)) = box17503_3_gram739_run8 := by decide +kernel

private theorem box17503_3_gram739_run : box17503_3_gram738_left.bind (run row17503Orientation.signs 12 0x504353a874a1a3717451403175a154a1438175a851a884a1) = box17503_3_gram739_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504353a874a1a3717451403175a154a1438175a851a884a1 box17503_3_gram739_run0_eq (box17503_3_gram739_run8_eq)

private def box17503_3_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram739_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram739_left : Option (Grid 11) := box17503_3_gram739_leftRows.map Grid.ofRows
private theorem box17503_3_gram739_left_eq : splitChild? row17503Orientation.signs box17503_3_gram739_run8 0 0 1 8 (183490397521799) false = box17503_3_gram739_left := by decide +kernel

private def box17503_3_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram739_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram739_right : Option (Grid 11) := box17503_3_gram739_rightRows.map Grid.ofRows
private theorem box17503_3_gram739_right_eq : splitChild? row17503Orientation.signs box17503_3_gram739_run8 0 0 1 8 (183490397521799) true = box17503_3_gram739_right := by decide +kernel

private def box17503_3_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram739_left.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251215091a851a850a8a083a381a0818031))).map Grid.toRows)
private def box17503_3_gram740_run0 : Option (Grid 11) := box17503_3_gram740_run0Rows.map Grid.ofRows
private theorem box17503_3_gram740_run0_eq : (box17503_3_gram739_left.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251215091a851a850a8a083a381a0818031)) = box17503_3_gram740_run0 := by decide +kernel

private def box17503_3_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram740_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251))).map Grid.toRows)
private def box17503_3_gram740_run8 : Option (Grid 11) := box17503_3_gram740_run8Rows.map Grid.ofRows
private theorem box17503_3_gram740_run8_eq : (box17503_3_gram740_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251)) = box17503_3_gram740_run8 := by decide +kernel

private def box17503_3_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram740_run8.bind (run row17503Orientation.signs 7 0x927697a492a1a2517251a94121a0))).map Grid.toRows)
private def box17503_3_gram740_run16 : Option (Grid 11) := box17503_3_gram740_run16Rows.map Grid.ofRows
private theorem box17503_3_gram740_run16_eq : (box17503_3_gram740_run8.bind (run row17503Orientation.signs 7 0x927697a492a1a2517251a94121a0)) = box17503_3_gram740_run16 := by decide +kernel

private theorem box17503_3_gram740_run : box17503_3_gram739_left.bind (run row17503Orientation.signs 23 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251215091a851a850a8a083a381a0818031) = box17503_3_gram740_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251215091a851a850a8a083a381a0818031 box17503_3_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251 box17503_3_gram740_run8_eq (box17503_3_gram740_run16_eq))

def box17503_3_gram740 : Tree 11 := .close 23 0x927697a492a1a2517251a94121a091a8a985954375a154a19381a081a251215091a851a850a8a083a381a0818031
private theorem box17503_3_gram740_checked : box17503_3_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram739_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram740_run (by decide +kernel)

private def box17503_3_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram739_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a47251a94191a8a985954375a154a19381a25191a851a8a0818031))).map Grid.toRows)
private def box17503_3_gram741_run0 : Option (Grid 11) := box17503_3_gram741_run0Rows.map Grid.ofRows
private theorem box17503_3_gram741_run0_eq : (box17503_3_gram739_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a47251a94191a8a985954375a154a19381a25191a851a8a0818031)) = box17503_3_gram741_run0 := by decide +kernel

private def box17503_3_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram741_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a47251a94191a8a9859543))).map Grid.toRows)
private def box17503_3_gram741_run8 : Option (Grid 11) := box17503_3_gram741_run8Rows.map Grid.ofRows
private theorem box17503_3_gram741_run8_eq : (box17503_3_gram741_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a47251a94191a8a9859543)) = box17503_3_gram741_run8 := by decide +kernel

private def box17503_3_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram741_run8.bind (run row17503Orientation.signs 3 0x512021a950a8))).map Grid.toRows)
private def box17503_3_gram741_run16 : Option (Grid 11) := box17503_3_gram741_run16Rows.map Grid.ofRows
private theorem box17503_3_gram741_run16_eq : (box17503_3_gram741_run8.bind (run row17503Orientation.signs 3 0x512021a950a8)) = box17503_3_gram741_run16 := by decide +kernel

private theorem box17503_3_gram741_run : box17503_3_gram739_right.bind (run row17503Orientation.signs 19 0x512021a950a8927697a491a47251a94191a8a985954375a154a19381a25191a851a8a0818031) = box17503_3_gram741_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a950a8927697a491a47251a94191a8a985954375a154a19381a25191a851a8a0818031 box17503_3_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a950a8927697a491a47251a94191a8a9859543 box17503_3_gram741_run8_eq (box17503_3_gram741_run16_eq))

def box17503_3_gram741 : Tree 11 := .close 19 0x512021a950a8927697a491a47251a94191a8a985954375a154a19381a25191a851a8a0818031
private theorem box17503_3_gram741_checked : box17503_3_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram739_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram741_run (by decide +kernel)

def box17503_3_gram739 : Tree 11 := .split 12 0x504353a874a1a3717451403175a154a1438175a851a884a1 1 8 (183490397521799) box17503_3_gram740 box17503_3_gram741
private theorem box17503_3_gram739_checked : box17503_3_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram738_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram739_run box17503_3_gram739_left_eq box17503_3_gram739_right_eq box17503_3_gram740_checked box17503_3_gram741_checked

private def box17503_3_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram738_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745187a575a154a1a25191a851a8a08384a1a381))).map Grid.toRows)
private def box17503_3_gram742_run0 : Option (Grid 11) := box17503_3_gram742_run0Rows.map Grid.ofRows
private theorem box17503_3_gram742_run0_eq : (box17503_3_gram738_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745187a575a154a1a25191a851a8a08384a1a381)) = box17503_3_gram742_run0 := by decide +kernel

private def box17503_3_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram742_run0.bind (run row17503Orientation.signs 6 0x53a874a1a37171a4745187a5))).map Grid.toRows)
private def box17503_3_gram742_run8 : Option (Grid 11) := box17503_3_gram742_run8Rows.map Grid.ofRows
private theorem box17503_3_gram742_run8_eq : (box17503_3_gram742_run0.bind (run row17503Orientation.signs 6 0x53a874a1a37171a4745187a5)) = box17503_3_gram742_run8 := by decide +kernel

private theorem box17503_3_gram742_run : box17503_3_gram738_right.bind (run row17503Orientation.signs 14 0x53a874a1a37171a4745187a575a154a1a25191a851a8a08384a1a381) = box17503_3_gram742_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x53a874a1a37171a4745187a575a154a1a25191a851a8a08384a1a381 box17503_3_gram742_run0_eq (box17503_3_gram742_run8_eq)

private def box17503_3_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram742_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram742_left : Option (Grid 11) := box17503_3_gram742_leftRows.map Grid.ofRows
private theorem box17503_3_gram742_left_eq : splitChild? row17503Orientation.signs box17503_3_gram742_run8 0 0 1 8 (183490397521799) false = box17503_3_gram742_left := by decide +kernel

private def box17503_3_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram742_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram742_right : Option (Grid 11) := box17503_3_gram742_rightRows.map Grid.ofRows
private theorem box17503_3_gram742_right_eq : splitChild? row17503Orientation.signs box17503_3_gram742_run8 0 0 1 8 (183490397521799) true = box17503_3_gram742_right := by decide +kernel

private def box17503_3_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram742_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a9859184954387a184a193814381a0818031))).map Grid.toRows)
private def box17503_3_gram743_run0 : Option (Grid 11) := box17503_3_gram743_run0Rows.map Grid.ofRows
private theorem box17503_3_gram743_run0_eq : (box17503_3_gram742_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a9859184954387a184a193814381a0818031)) = box17503_3_gram743_run0 := by decide +kernel

private def box17503_3_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram743_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a985))).map Grid.toRows)
private def box17503_3_gram743_run8 : Option (Grid 11) := box17503_3_gram743_run8Rows.map Grid.ofRows
private theorem box17503_3_gram743_run8_eq : (box17503_3_gram743_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a985)) = box17503_3_gram743_run8 := by decide +kernel

private def box17503_3_gram743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram743_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1))).map Grid.toRows)
private def box17503_3_gram743_run16 : Option (Grid 11) := box17503_3_gram743_run16Rows.map Grid.ofRows
private theorem box17503_3_gram743_run16_eq : (box17503_3_gram743_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1)) = box17503_3_gram743_run16 := by decide +kernel

private def box17503_3_gram743_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram743_run16.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_3_gram743_run24 : Option (Grid 11) := box17503_3_gram743_run24Rows.map Grid.ofRows
private theorem box17503_3_gram743_run24_eq : (box17503_3_gram743_run16.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_3_gram743_run24 := by decide +kernel

private theorem box17503_3_gram743_run : box17503_3_gram742_left.bind (run row17503Orientation.signs 26 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a9859184954387a184a193814381a0818031) = box17503_3_gram743_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a9859184954387a184a193814381a0818031 box17503_3_gram743_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a985 box17503_3_gram743_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a742a772969276a285928597a4954354a1 box17503_3_gram743_run16_eq (box17503_3_gram743_run24_eq)))

def box17503_3_gram743 : Tree 11 := .close 26 0x429882a742a772969276a285928597a4954354a19381438172514251873182a051a8a9859184954387a184a193814381a0818031
private theorem box17503_3_gram743_checked : box17503_3_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram742_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram743_run (by decide +kernel)

private def box17503_3_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram742_right.bind (run row17503Orientation.signs 8 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a850a8a985954384a193814381a0818031))).map Grid.toRows)
private def box17503_3_gram744_run0 : Option (Grid 11) := box17503_3_gram744_run0Rows.map Grid.ofRows
private theorem box17503_3_gram744_run0_eq : (box17503_3_gram742_right.bind (run row17503Orientation.signs 8 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a850a8a985954384a193814381a0818031)) = box17503_3_gram744_run0 := by decide +kernel

private def box17503_3_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram744_run0.bind (run row17503Orientation.signs 8 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a8))).map Grid.toRows)
private def box17503_3_gram744_run8 : Option (Grid 11) := box17503_3_gram744_run8Rows.map Grid.ofRows
private theorem box17503_3_gram744_run8_eq : (box17503_3_gram744_run0.bind (run row17503Orientation.signs 8 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a8)) = box17503_3_gram744_run8 := by decide +kernel

private def box17503_3_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram744_run8.bind (run row17503Orientation.signs 8 0x8541512021a99276a985a28597a491a4))).map Grid.toRows)
private def box17503_3_gram744_run16 : Option (Grid 11) := box17503_3_gram744_run16Rows.map Grid.ofRows
private theorem box17503_3_gram744_run16_eq : (box17503_3_gram744_run8.bind (run row17503Orientation.signs 8 0x8541512021a99276a985a28597a491a4)) = box17503_3_gram744_run16 := by decide +kernel

private theorem box17503_3_gram744_run : box17503_3_gram742_right.bind (run row17503Orientation.signs 24 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a850a8a985954384a193814381a0818031) = box17503_3_gram744_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a850a8a985954384a193814381a0818031 box17503_3_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a8 box17503_3_gram744_run8_eq (box17503_3_gram744_run16_eq))

def box17503_3_gram744 : Tree 11 := .close 24 0x8541512021a99276a985a28597a491a4954343817251a94182a021a091a851a850a8a985954384a193814381a0818031
private theorem box17503_3_gram744_checked : box17503_3_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram742_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram744_run (by decide +kernel)

def box17503_3_gram742 : Tree 11 := .split 14 0x53a874a1a37171a4745187a575a154a1a25191a851a8a08384a1a381 1 8 (183490397521799) box17503_3_gram743 box17503_3_gram744
private theorem box17503_3_gram742_checked : box17503_3_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram742_run box17503_3_gram742_left_eq box17503_3_gram742_right_eq box17503_3_gram743_checked box17503_3_gram744_checked

def box17503_3_gram738 : Tree 11 := .split 2 0x91a451a4 8 10 (-80163107474708) box17503_3_gram739 box17503_3_gram742
private theorem box17503_3_gram738_checked : box17503_3_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram732_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram738_run box17503_3_gram738_left_eq box17503_3_gram738_right_eq box17503_3_gram739_checked box17503_3_gram742_checked

def box17503_3_gram732 : Tree 11 := .split 2 0x84318031 1 10 (105890682301289) box17503_3_gram733 box17503_3_gram738
private theorem box17503_3_gram732_checked : box17503_3_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram726_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram732_run box17503_3_gram732_left_eq box17503_3_gram732_right_eq box17503_3_gram733_checked box17503_3_gram738_checked

def box17503_3_gram726 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram727 box17503_3_gram732
private theorem box17503_3_gram726_checked : box17503_3_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram725_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram726_run box17503_3_gram726_left_eq box17503_3_gram726_right_eq box17503_3_gram727_checked box17503_3_gram732_checked

private theorem box17503_3_gram745_run : box17503_3_gram725_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram725_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram725_right

private def box17503_3_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram725_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram745_left : Option (Grid 11) := box17503_3_gram745_leftRows.map Grid.ofRows
private theorem box17503_3_gram745_left_eq : splitChild? row17503Orientation.signs box17503_3_gram725_right 0 0 1 8 (171043600849265) false = box17503_3_gram745_left := by decide +kernel

private def box17503_3_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram725_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram745_right : Option (Grid 11) := box17503_3_gram745_rightRows.map Grid.ofRows
private theorem box17503_3_gram745_right_eq : splitChild? row17503Orientation.signs box17503_3_gram725_right 0 0 1 8 (171043600849265) true = box17503_3_gram745_right := by decide +kernel

private def box17503_3_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram745_left.bind (run row17503Orientation.signs 7 0xa0819183a08384a1a38193818031))).map Grid.toRows)
private def box17503_3_gram746_run0 : Option (Grid 11) := box17503_3_gram746_run0Rows.map Grid.ofRows
private theorem box17503_3_gram746_run0_eq : (box17503_3_gram745_left.bind (run row17503Orientation.signs 7 0xa0819183a08384a1a38193818031)) = box17503_3_gram746_run0 := by decide +kernel

private theorem box17503_3_gram746_run : box17503_3_gram745_left.bind (run row17503Orientation.signs 7 0xa0819183a08384a1a38193818031) = box17503_3_gram746_run0 :=
  box17503_3_gram746_run0_eq

private def box17503_3_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram746_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram746_left : Option (Grid 11) := box17503_3_gram746_leftRows.map Grid.ofRows
private theorem box17503_3_gram746_left_eq : splitChild? row17503Orientation.signs box17503_3_gram746_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram746_left := by decide +kernel

private def box17503_3_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram746_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram746_right : Option (Grid 11) := box17503_3_gram746_rightRows.map Grid.ofRows
private theorem box17503_3_gram746_right_eq : splitChild? row17503Orientation.signs box17503_3_gram746_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram746_right := by decide +kernel

private def box17503_3_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram746_left.bind (run row17503Orientation.signs 8 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1745182a0a08787a575a154a1a25151a8))).map Grid.toRows)
private def box17503_3_gram747_run0 : Option (Grid 11) := box17503_3_gram747_run0Rows.map Grid.ofRows
private theorem box17503_3_gram747_run0_eq : (box17503_3_gram746_left.bind (run row17503Orientation.signs 8 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1745182a0a08787a575a154a1a25151a8)) = box17503_3_gram747_run0 := by decide +kernel

private def box17503_3_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram747_run0.bind (run row17503Orientation.signs 8 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1))).map Grid.toRows)
private def box17503_3_gram747_run8 : Option (Grid 11) := box17503_3_gram747_run8Rows.map Grid.ofRows
private theorem box17503_3_gram747_run8_eq : (box17503_3_gram747_run0.bind (run row17503Orientation.signs 8 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1)) = box17503_3_gram747_run8 := by decide +kernel

private def box17503_3_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram747_run8.bind (run row17503Orientation.signs 8 0x92a1a291a92121a021a99276a2857285a9749781))).map Grid.toRows)
private def box17503_3_gram747_run16 : Option (Grid 11) := box17503_3_gram747_run16Rows.map Grid.ofRows
private theorem box17503_3_gram747_run16_eq : (box17503_3_gram747_run8.bind (run row17503Orientation.signs 8 0x92a1a291a92121a021a99276a2857285a9749781)) = box17503_3_gram747_run16 := by decide +kernel

private def box17503_3_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram747_run16.bind (run row17503Orientation.signs 2 0x92a1a291))).map Grid.toRows)
private def box17503_3_gram747_run24 : Option (Grid 11) := box17503_3_gram747_run24Rows.map Grid.ofRows
private theorem box17503_3_gram747_run24_eq : (box17503_3_gram747_run16.bind (run row17503Orientation.signs 2 0x92a1a291)) = box17503_3_gram747_run24 := by decide +kernel

private theorem box17503_3_gram747_run : box17503_3_gram746_left.bind (run row17503Orientation.signs 26 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1745182a0a08787a575a154a1a25151a8) = box17503_3_gram747_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1745182a0a08787a575a154a1a25151a8 box17503_3_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1 box17503_3_gram747_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x92a1a291a92121a021a99276a2857285a9749781 box17503_3_gram747_run16_eq (box17503_3_gram747_run24_eq)))

def box17503_3_gram747 : Tree 11 := .close 26 0x92a1a291a92121a021a99276a2857285a974978182a075a8a087a28571a4918487a174a1745182a0a08787a575a154a1a25151a8
private theorem box17503_3_gram747_checked : box17503_3_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram746_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram747_run (by decide +kernel)

private def box17503_3_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram746_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745182a0a08787a175a154a1a25151a887a384a1a381))).map Grid.toRows)
private def box17503_3_gram748_run0 : Option (Grid 11) := box17503_3_gram748_run0Rows.map Grid.ofRows
private theorem box17503_3_gram748_run0_eq : (box17503_3_gram746_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745182a0a08787a175a154a1a25151a887a384a1a381)) = box17503_3_gram748_run0 := by decide +kernel

private def box17503_3_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram748_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745182a0a087))).map Grid.toRows)
private def box17503_3_gram748_run8 : Option (Grid 11) := box17503_3_gram748_run8Rows.map Grid.ofRows
private theorem box17503_3_gram748_run8_eq : (box17503_3_gram748_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745182a0a087)) = box17503_3_gram748_run8 := by decide +kernel

private def box17503_3_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram748_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_3_gram748_run16 : Option (Grid 11) := box17503_3_gram748_run16Rows.map Grid.ofRows
private theorem box17503_3_gram748_run16_eq : (box17503_3_gram748_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_3_gram748_run16 := by decide +kernel

private theorem box17503_3_gram748_run : box17503_3_gram746_right.bind (run row17503Orientation.signs 20 0xa21021a99276a28572859184a97474a19781745182a0a08787a175a154a1a25151a887a384a1a381) = box17503_3_gram748_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a28572859184a97474a19781745182a0a08787a175a154a1a25151a887a384a1a381 box17503_3_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a28572859184a97474a19781745182a0a087 box17503_3_gram748_run8_eq (box17503_3_gram748_run16_eq))

def box17503_3_gram748 : Tree 11 := .close 20 0xa21021a99276a28572859184a97474a19781745182a0a08787a175a154a1a25151a887a384a1a381
private theorem box17503_3_gram748_checked : box17503_3_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram746_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram748_run (by decide +kernel)

def box17503_3_gram746 : Tree 11 := .split 7 0xa0819183a08384a1a38193818031 8 10 (-54435532648124) box17503_3_gram747 box17503_3_gram748
private theorem box17503_3_gram746_checked : box17503_3_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram745_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram746_run box17503_3_gram746_left_eq box17503_3_gram746_right_eq box17503_3_gram747_checked box17503_3_gram748_checked

private def box17503_3_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram745_right.bind (run row17503Orientation.signs 5 0x91839381918384318031))).map Grid.toRows)
private def box17503_3_gram749_run0 : Option (Grid 11) := box17503_3_gram749_run0Rows.map Grid.ofRows
private theorem box17503_3_gram749_run0_eq : (box17503_3_gram745_right.bind (run row17503Orientation.signs 5 0x91839381918384318031)) = box17503_3_gram749_run0 := by decide +kernel

private theorem box17503_3_gram749_run : box17503_3_gram745_right.bind (run row17503Orientation.signs 5 0x91839381918384318031) = box17503_3_gram749_run0 :=
  box17503_3_gram749_run0_eq

private def box17503_3_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram749_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram749_left : Option (Grid 11) := box17503_3_gram749_leftRows.map Grid.ofRows
private theorem box17503_3_gram749_left_eq : splitChild? row17503Orientation.signs box17503_3_gram749_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram749_left := by decide +kernel

private def box17503_3_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram749_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram749_right : Option (Grid 11) := box17503_3_gram749_rightRows.map Grid.ofRows
private theorem box17503_3_gram749_right_eq : splitChild? row17503Orientation.signs box17503_3_gram749_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram749_right := by decide +kernel

private def box17503_3_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram749_left.bind (run row17503Orientation.signs 4 0x75a851a887a3a381))).map Grid.toRows)
private def box17503_3_gram750_run0 : Option (Grid 11) := box17503_3_gram750_run0Rows.map Grid.ofRows
private theorem box17503_3_gram750_run0_eq : (box17503_3_gram749_left.bind (run row17503Orientation.signs 4 0x75a851a887a3a381)) = box17503_3_gram750_run0 := by decide +kernel

private theorem box17503_3_gram750_run : box17503_3_gram749_left.bind (run row17503Orientation.signs 4 0x75a851a887a3a381) = box17503_3_gram750_run0 :=
  box17503_3_gram750_run0_eq

private def box17503_3_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram750_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram750_left : Option (Grid 11) := box17503_3_gram750_leftRows.map Grid.ofRows
private theorem box17503_3_gram750_left_eq : splitChild? row17503Orientation.signs box17503_3_gram750_run0 0 0 1 10 (105890682301289) false = box17503_3_gram750_left := by decide +kernel

private def box17503_3_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram750_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram750_right : Option (Grid 11) := box17503_3_gram750_rightRows.map Grid.ofRows
private theorem box17503_3_gram750_right_eq : splitChild? row17503Orientation.signs box17503_3_gram750_run0 0 0 1 10 (105890682301289) true = box17503_3_gram750_right := by decide +kernel

private def box17503_3_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram750_left.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8918487a3a08375a184a154a1a381a371))).map Grid.toRows)
private def box17503_3_gram751_run0 : Option (Grid 11) := box17503_3_gram751_run0Rows.map Grid.ofRows
private theorem box17503_3_gram751_run0_eq : (box17503_3_gram750_left.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8918487a3a08375a184a154a1a381a371)) = box17503_3_gram751_run0 := by decide +kernel

private def box17503_3_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram751_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8))).map Grid.toRows)
private def box17503_3_gram751_run8 : Option (Grid 11) := box17503_3_gram751_run8Rows.map Grid.ofRows
private theorem box17503_3_gram751_run8_eq : (box17503_3_gram751_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8)) = box17503_3_gram751_run8 := by decide +kernel

private def box17503_3_gram751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram751_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a1))).map Grid.toRows)
private def box17503_3_gram751_run16 : Option (Grid 11) := box17503_3_gram751_run16Rows.map Grid.ofRows
private theorem box17503_3_gram751_run16_eq : (box17503_3_gram751_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a1)) = box17503_3_gram751_run16 := by decide +kernel

private def box17503_3_gram751_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram751_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0))).map Grid.toRows)
private def box17503_3_gram751_run24 : Option (Grid 11) := box17503_3_gram751_run24Rows.map Grid.ofRows
private theorem box17503_3_gram751_run24_eq : (box17503_3_gram751_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0)) = box17503_3_gram751_run24 := by decide +kernel

private def box17503_3_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram751_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251))).map Grid.toRows)
private def box17503_3_gram751_run32 : Option (Grid 11) := box17503_3_gram751_run32Rows.map Grid.ofRows
private theorem box17503_3_gram751_run32_eq : (box17503_3_gram751_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a19381a94121a0321021a942969276a28591a27251)) = box17503_3_gram751_run32 := by decide +kernel

private def box17503_3_gram751_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram751_run32.bind (run row17503Orientation.signs 6 0x4392934292a142a19381a941))).map Grid.toRows)
private def box17503_3_gram751_run40 : Option (Grid 11) := box17503_3_gram751_run40Rows.map Grid.ofRows
private theorem box17503_3_gram751_run40_eq : (box17503_3_gram751_run32.bind (run row17503Orientation.signs 6 0x4392934292a142a19381a941)) = box17503_3_gram751_run40 := by decide +kernel

private theorem box17503_3_gram751_run : box17503_3_gram750_left.bind (run row17503Orientation.signs 46 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8918487a3a08375a184a154a1a381a371) = box17503_3_gram751_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8918487a3a08375a184a154a1a381a371 box17503_3_gram751_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8 box17503_3_gram751_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a1 box17503_3_gram751_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0 box17503_3_gram751_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x4392934292a142a19381a94121a0321021a942969276a28591a27251 box17503_3_gram751_run32_eq (box17503_3_gram751_run40_eq)))))

def box17503_3_gram751 : Tree 11 := .close 46 0x4392934292a142a19381a94121a0321021a942969276a28591a2725182a021a09276a2857251425182a021a0a28582a0a285a97482a0a08797a487a175a174a171a44381a0817451a25151a8918487a3a08375a184a154a1a381a371
private theorem box17503_3_gram751_checked : box17503_3_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram750_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram751_run (by decide +kernel)

private def box17503_3_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram750_right.bind (run row17503Orientation.signs 8 0x87a187a571a475a174a17451a25151a851a454a1))).map Grid.toRows)
private def box17503_3_gram752_run0 : Option (Grid 11) := box17503_3_gram752_run0Rows.map Grid.ofRows
private theorem box17503_3_gram752_run0_eq : (box17503_3_gram750_right.bind (run row17503Orientation.signs 8 0x87a187a571a475a174a17451a25151a851a454a1)) = box17503_3_gram752_run0 := by decide +kernel

private def box17503_3_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram752_run0.bind (run row17503Orientation.signs 2 0x87a187a5))).map Grid.toRows)
private def box17503_3_gram752_run8 : Option (Grid 11) := box17503_3_gram752_run8Rows.map Grid.ofRows
private theorem box17503_3_gram752_run8_eq : (box17503_3_gram752_run0.bind (run row17503Orientation.signs 2 0x87a187a5)) = box17503_3_gram752_run8 := by decide +kernel

private theorem box17503_3_gram752_run : box17503_3_gram750_right.bind (run row17503Orientation.signs 10 0x87a187a571a475a174a17451a25151a851a454a1) = box17503_3_gram752_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a187a571a475a174a17451a25151a851a454a1 box17503_3_gram752_run0_eq (box17503_3_gram752_run8_eq)

private def box17503_3_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram752_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram752_left : Option (Grid 11) := box17503_3_gram752_leftRows.map Grid.ofRows
private theorem box17503_3_gram752_left_eq : splitChild? row17503Orientation.signs box17503_3_gram752_run8 0 0 1 8 (183490397521799) false = box17503_3_gram752_left := by decide +kernel

private def box17503_3_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram752_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram752_right : Option (Grid 11) := box17503_3_gram752_rightRows.map Grid.ofRows
private theorem box17503_3_gram752_right_eq : splitChild? row17503Orientation.signs box17503_3_gram752_run8 0 0 1 8 (183490397521799) true = box17503_3_gram752_right := by decide +kernel

private def box17503_3_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram752_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram753_run0 : Option (Grid 11) := box17503_3_gram753_run0Rows.map Grid.ofRows
private theorem box17503_3_gram753_run0_eq : (box17503_3_gram752_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a89184918387a184a1a3819381a0818031)) = box17503_3_gram753_run0 := by decide +kernel

private def box17503_3_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram753_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a8))).map Grid.toRows)
private def box17503_3_gram753_run8 : Option (Grid 11) := box17503_3_gram753_run8Rows.map Grid.ofRows
private theorem box17503_3_gram753_run8_eq : (box17503_3_gram753_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a8)) = box17503_3_gram753_run8 := by decide +kernel

private def box17503_3_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram753_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285954397a154a1))).map Grid.toRows)
private def box17503_3_gram753_run16 : Option (Grid 11) := box17503_3_gram753_run16Rows.map Grid.ofRows
private theorem box17503_3_gram753_run16_eq : (box17503_3_gram753_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285954397a154a1)) = box17503_3_gram753_run16 := by decide +kernel

private def box17503_3_gram753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram753_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_3_gram753_run24 : Option (Grid 11) := box17503_3_gram753_run24Rows.map Grid.ofRows
private theorem box17503_3_gram753_run24_eq : (box17503_3_gram753_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_3_gram753_run24 := by decide +kernel

private theorem box17503_3_gram753_run : box17503_3_gram752_left.bind (run row17503Orientation.signs 25 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a89184918387a184a1a3819381a0818031) = box17503_3_gram753_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a89184918387a184a1a3819381a0818031 box17503_3_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a8 box17503_3_gram753_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a2859285954397a154a1 box17503_3_gram753_run16_eq (box17503_3_gram753_run24_eq)))

def box17503_3_gram753 : Tree 11 := .close 25 0x21a7219772969276a2859285954397a154a19781938143817251a94182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_3_gram753_checked : box17503_3_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram752_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram753_run (by decide +kernel)

private def box17503_3_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram752_right.bind (run row17503Orientation.signs 8 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a851a850a8918484a1a381a08187318031))).map Grid.toRows)
private def box17503_3_gram754_run0 : Option (Grid 11) := box17503_3_gram754_run0Rows.map Grid.ofRows
private theorem box17503_3_gram754_run0_eq : (box17503_3_gram752_right.bind (run row17503Orientation.signs 8 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a851a850a8918484a1a381a08187318031)) = box17503_3_gram754_run0 := by decide +kernel

private def box17503_3_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram754_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a8))).map Grid.toRows)
private def box17503_3_gram754_run8 : Option (Grid 11) := box17503_3_gram754_run8Rows.map Grid.ofRows
private theorem box17503_3_gram754_run8_eq : (box17503_3_gram754_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a8)) = box17503_3_gram754_run8 := by decide +kernel

private def box17503_3_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram754_run8.bind (run row17503Orientation.signs 8 0x512021a99276a9859785a285954354a19381))).map Grid.toRows)
private def box17503_3_gram754_run16 : Option (Grid 11) := box17503_3_gram754_run16Rows.map Grid.ofRows
private theorem box17503_3_gram754_run16_eq : (box17503_3_gram754_run8.bind (run row17503Orientation.signs 8 0x512021a99276a9859785a285954354a19381)) = box17503_3_gram754_run16 := by decide +kernel

private def box17503_3_gram754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram754_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_3_gram754_run24 : Option (Grid 11) := box17503_3_gram754_run24Rows.map Grid.ofRows
private theorem box17503_3_gram754_run24_eq : (box17503_3_gram754_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_3_gram754_run24 := by decide +kernel

private theorem box17503_3_gram754_run : box17503_3_gram752_right.bind (run row17503Orientation.signs 25 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a851a850a8918484a1a381a08187318031) = box17503_3_gram754_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a851a850a8918484a1a381a08187318031 box17503_3_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a8 box17503_3_gram754_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a99276a9859785a285954354a19381 box17503_3_gram754_run16_eq (box17503_3_gram754_run24_eq)))

def box17503_3_gram754 : Tree 11 := .close 25 0x512021a99276a9859785a285954354a1938143817251a94182a021a075a853a891a851a850a8918484a1a381a08187318031
private theorem box17503_3_gram754_checked : box17503_3_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram752_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram754_run (by decide +kernel)

def box17503_3_gram752 : Tree 11 := .split 10 0x87a187a571a475a174a17451a25151a851a454a1 1 8 (183490397521799) box17503_3_gram753 box17503_3_gram754
private theorem box17503_3_gram752_checked : box17503_3_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram750_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram752_run box17503_3_gram752_left_eq box17503_3_gram752_right_eq box17503_3_gram753_checked box17503_3_gram754_checked

def box17503_3_gram750 : Tree 11 := .split 4 0x75a851a887a3a381 1 10 (105890682301289) box17503_3_gram751 box17503_3_gram752
private theorem box17503_3_gram750_checked : box17503_3_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram749_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram750_run box17503_3_gram750_left_eq box17503_3_gram750_right_eq box17503_3_gram751_checked box17503_3_gram752_checked

private def box17503_3_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram749_right.bind (run row17503Orientation.signs 8 0x71a4745187a575a154a151a89183a083a3819381))).map Grid.toRows)
private def box17503_3_gram755_run0 : Option (Grid 11) := box17503_3_gram755_run0Rows.map Grid.ofRows
private theorem box17503_3_gram755_run0_eq : (box17503_3_gram749_right.bind (run row17503Orientation.signs 8 0x71a4745187a575a154a151a89183a083a3819381)) = box17503_3_gram755_run0 := by decide +kernel

private def box17503_3_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram755_run0.bind (run row17503Orientation.signs 2 0x71a47451))).map Grid.toRows)
private def box17503_3_gram755_run8 : Option (Grid 11) := box17503_3_gram755_run8Rows.map Grid.ofRows
private theorem box17503_3_gram755_run8_eq : (box17503_3_gram755_run0.bind (run row17503Orientation.signs 2 0x71a47451)) = box17503_3_gram755_run8 := by decide +kernel

private theorem box17503_3_gram755_run : box17503_3_gram749_right.bind (run row17503Orientation.signs 10 0x71a4745187a575a154a151a89183a083a3819381) = box17503_3_gram755_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x71a4745187a575a154a151a89183a083a3819381 box17503_3_gram755_run0_eq (box17503_3_gram755_run8_eq)

private def box17503_3_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram755_run8 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram755_left : Option (Grid 11) := box17503_3_gram755_leftRows.map Grid.ofRows
private theorem box17503_3_gram755_left_eq : splitChild? row17503Orientation.signs box17503_3_gram755_run8 0 0 1 10 (105890682301289) false = box17503_3_gram755_left := by decide +kernel

private def box17503_3_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram755_run8 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram755_right : Option (Grid 11) := box17503_3_gram755_rightRows.map Grid.ofRows
private theorem box17503_3_gram755_right_eq : splitChild? row17503Orientation.signs box17503_3_gram755_run8 0 0 1 10 (105890682301289) true = box17503_3_gram755_right := by decide +kernel

private def box17503_3_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram755_left.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a08797a471a4918487a184a174a1a081a251))).map Grid.toRows)
private def box17503_3_gram756_run0 : Option (Grid 11) := box17503_3_gram756_run0Rows.map Grid.ofRows
private theorem box17503_3_gram756_run0_eq : (box17503_3_gram755_left.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a08797a471a4918487a184a174a1a081a251)) = box17503_3_gram756_run0 := by decide +kernel

private def box17503_3_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram756_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a087))).map Grid.toRows)
private def box17503_3_gram756_run8 : Option (Grid 11) := box17503_3_gram756_run8Rows.map Grid.ofRows
private theorem box17503_3_gram756_run8_eq : (box17503_3_gram756_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a087)) = box17503_3_gram756_run8 := by decide +kernel

private def box17503_3_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram756_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a1))).map Grid.toRows)
private def box17503_3_gram756_run16 : Option (Grid 11) := box17503_3_gram756_run16Rows.map Grid.ofRows
private theorem box17503_3_gram756_run16_eq : (box17503_3_gram756_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a1)) = box17503_3_gram756_run16 := by decide +kernel

private def box17503_3_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram756_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a0))).map Grid.toRows)
private def box17503_3_gram756_run24 : Option (Grid 11) := box17503_3_gram756_run24Rows.map Grid.ofRows
private theorem box17503_3_gram756_run24_eq : (box17503_3_gram756_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a0)) = box17503_3_gram756_run24 := by decide +kernel

private def box17503_3_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram756_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a1))).map Grid.toRows)
private def box17503_3_gram756_run32 : Option (Grid 11) := box17503_3_gram756_run32Rows.map Grid.ofRows
private theorem box17503_3_gram756_run32_eq : (box17503_3_gram756_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a2857285a97497629062605292a142a1)) = box17503_3_gram756_run32 := by decide +kernel

private def box17503_3_gram756_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram756_run32.bind (run row17503Orientation.signs 4 0x421021a940989276))).map Grid.toRows)
private def box17503_3_gram756_run40 : Option (Grid 11) := box17503_3_gram756_run40Rows.map Grid.ofRows
private theorem box17503_3_gram756_run40_eq : (box17503_3_gram756_run32.bind (run row17503Orientation.signs 4 0x421021a940989276)) = box17503_3_gram756_run40 := by decide +kernel

private theorem box17503_3_gram756_run : box17503_3_gram755_left.bind (run row17503Orientation.signs 44 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a08797a471a4918487a184a174a1a081a251) = box17503_3_gram756_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a08797a471a4918487a184a174a1a081a251 box17503_3_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a087 box17503_3_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a1 box17503_3_gram756_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a0 box17503_3_gram756_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x421021a940989276a2857285a97497629062605292a142a1 box17503_3_gram756_run32_eq (box17503_3_gram756_run40_eq)))))

def box17503_3_gram756 : Tree 11 := .close 44 0x421021a940989276a2857285a97497629062605292a142a197816571a25172514251903182a021a09276a285728597a46194a974918375a174a1938182a075a851a850a864a7a08797a471a4918487a184a174a1a081a251
private theorem box17503_3_gram756_checked : box17503_3_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram755_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram756_run (by decide +kernel)

private def box17503_3_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram755_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381918375a19381a371a25151a891a471a4))).map Grid.toRows)
private def box17503_3_gram757_run0 : Option (Grid 11) := box17503_3_gram757_run0Rows.map Grid.ofRows
private theorem box17503_3_gram757_run0_eq : (box17503_3_gram755_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381918375a19381a371a25151a891a471a4)) = box17503_3_gram757_run0 := by decide +kernel

private def box17503_3_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram757_run0.bind (run row17503Orientation.signs 6 0x918393819183938191839381))).map Grid.toRows)
private def box17503_3_gram757_run8 : Option (Grid 11) := box17503_3_gram757_run8Rows.map Grid.ofRows
private theorem box17503_3_gram757_run8_eq : (box17503_3_gram757_run0.bind (run row17503Orientation.signs 6 0x918393819183938191839381)) = box17503_3_gram757_run8 := by decide +kernel

private theorem box17503_3_gram757_run : box17503_3_gram755_right.bind (run row17503Orientation.signs 14 0x918393819183938191839381918375a19381a371a25151a891a471a4) = box17503_3_gram757_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393819183938191839381918375a19381a371a25151a891a471a4 box17503_3_gram757_run0_eq (box17503_3_gram757_run8_eq)

private def box17503_3_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram757_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram757_left : Option (Grid 11) := box17503_3_gram757_leftRows.map Grid.ofRows
private theorem box17503_3_gram757_left_eq : splitChild? row17503Orientation.signs box17503_3_gram757_run8 0 0 1 8 (183490397521799) false = box17503_3_gram757_left := by decide +kernel

private def box17503_3_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram757_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram757_right : Option (Grid 11) := box17503_3_gram757_rightRows.map Grid.ofRows
private theorem box17503_3_gram757_right_eq : splitChild? row17503Orientation.signs box17503_3_gram757_run8 0 0 1 8 (183490397521799) true = box17503_3_gram757_right := by decide +kernel

private def box17503_3_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram757_left.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_3_gram758_run0 : Option (Grid 11) := box17503_3_gram758_run0Rows.map Grid.ofRows
private theorem box17503_3_gram758_run0_eq : (box17503_3_gram757_left.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a081)) = box17503_3_gram758_run0 := by decide +kernel

private def box17503_3_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram758_run0.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a193814381))).map Grid.toRows)
private def box17503_3_gram758_run8 : Option (Grid 11) := box17503_3_gram758_run8Rows.map Grid.ofRows
private theorem box17503_3_gram758_run8_eq : (box17503_3_gram758_run0.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a193814381)) = box17503_3_gram758_run8 := by decide +kernel

private def box17503_3_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram758_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram758_run16 : Option (Grid 11) := box17503_3_gram758_run16Rows.map Grid.ofRows
private theorem box17503_3_gram758_run16_eq : (box17503_3_gram758_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram758_run16 := by decide +kernel

private theorem box17503_3_gram758_run : box17503_3_gram757_left.bind (run row17503Orientation.signs 17 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a081) = box17503_3_gram758_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a081 box17503_3_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9276978592857285954375a154a193814381 box17503_3_gram758_run8_eq (box17503_3_gram758_run16_eq))

def box17503_3_gram758 : Tree 11 := .close 17 0x9276978592857285954375a154a19381438182a053a851a8a087918487a184a1a081
private theorem box17503_3_gram758_checked : box17503_3_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram757_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram758_run (by decide +kernel)

private def box17503_3_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram757_right.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a851a850a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_3_gram759_run0 : Option (Grid 11) := box17503_3_gram759_run0Rows.map Grid.ofRows
private theorem box17503_3_gram759_run0_eq : (box17503_3_gram757_right.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a851a850a89184918384a19381a0818031)) = box17503_3_gram759_run0 := by decide +kernel

private def box17503_3_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram759_run0.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a8))).map Grid.toRows)
private def box17503_3_gram759_run8 : Option (Grid 11) := box17503_3_gram759_run8Rows.map Grid.ofRows
private theorem box17503_3_gram759_run8_eq : (box17503_3_gram759_run0.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a8)) = box17503_3_gram759_run8 := by decide +kernel

private def box17503_3_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram759_run8.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a1))).map Grid.toRows)
private def box17503_3_gram759_run16 : Option (Grid 11) := box17503_3_gram759_run16Rows.map Grid.ofRows
private theorem box17503_3_gram759_run16_eq : (box17503_3_gram759_run8.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a1)) = box17503_3_gram759_run16 := by decide +kernel

private def box17503_3_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram759_run16.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_3_gram759_run24 : Option (Grid 11) := box17503_3_gram759_run24Rows.map Grid.ofRows
private theorem box17503_3_gram759_run24_eq : (box17503_3_gram759_run16.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_3_gram759_run24 := by decide +kernel

private theorem box17503_3_gram759_run : box17503_3_gram757_right.bind (run row17503Orientation.signs 25 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a851a850a89184918384a19381a0818031) = box17503_3_gram759_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a851a850a89184918384a19381a0818031 box17503_3_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a8 box17503_3_gram759_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a9a29821a772969276a2859285954397a1 box17503_3_gram759_run16_eq (box17503_3_gram759_run24_eq)))

def box17503_3_gram759 : Tree 11 := .close 25 0x21a9a29821a772969276a2859285954397a154a1938143817251a94182a0215053a851a850a89184918384a19381a0818031
private theorem box17503_3_gram759_checked : box17503_3_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram757_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram759_run (by decide +kernel)

def box17503_3_gram757 : Tree 11 := .split 14 0x918393819183938191839381918375a19381a371a25151a891a471a4 1 8 (183490397521799) box17503_3_gram758 box17503_3_gram759
private theorem box17503_3_gram757_checked : box17503_3_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram755_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram757_run box17503_3_gram757_left_eq box17503_3_gram757_right_eq box17503_3_gram758_checked box17503_3_gram759_checked

def box17503_3_gram755 : Tree 11 := .split 10 0x71a4745187a575a154a151a89183a083a3819381 1 10 (105890682301289) box17503_3_gram756 box17503_3_gram757
private theorem box17503_3_gram755_checked : box17503_3_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram749_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram755_run box17503_3_gram755_left_eq box17503_3_gram755_right_eq box17503_3_gram756_checked box17503_3_gram757_checked

def box17503_3_gram749 : Tree 11 := .split 5 0x91839381918384318031 8 10 (-54435532648124) box17503_3_gram750 box17503_3_gram755
private theorem box17503_3_gram749_checked : box17503_3_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram745_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram749_run box17503_3_gram749_left_eq box17503_3_gram749_right_eq box17503_3_gram750_checked box17503_3_gram755_checked

def box17503_3_gram745 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram746 box17503_3_gram749
private theorem box17503_3_gram745_checked : box17503_3_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram725_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram745_run box17503_3_gram745_left_eq box17503_3_gram745_right_eq box17503_3_gram746_checked box17503_3_gram749_checked

def box17503_3_gram725 : Tree 11 := .split 1 0xa371 8 10 (-67299320061416) box17503_3_gram726 box17503_3_gram745
theorem box17503_3_gram725_checked : box17503_3_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram724_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram725_run box17503_3_gram725_left_eq box17503_3_gram725_right_eq box17503_3_gram726_checked box17503_3_gram745_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
