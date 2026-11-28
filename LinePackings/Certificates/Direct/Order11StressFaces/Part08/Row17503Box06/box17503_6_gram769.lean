module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram768_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_6_gram769_run0 : Option (Grid 11) := box17503_6_gram769_run0Rows.map Grid.ofRows
private theorem box17503_6_gram769_run0_eq : (box17503_6_gram768_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_6_gram769_run0 := by decide +kernel

private theorem box17503_6_gram769_run : box17503_6_gram768_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_6_gram769_run0 :=
  box17503_6_gram769_run0_eq

private def box17503_6_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram769_run0 0 0 1 10 (146347924167765) false).map Grid.toRows)
private def box17503_6_gram769_left : Option (Grid 11) := box17503_6_gram769_leftRows.map Grid.ofRows
private theorem box17503_6_gram769_left_eq : splitChild? row17503Orientation.signs box17503_6_gram769_run0 0 0 1 10 (146347924167765) false = box17503_6_gram769_left := by decide +kernel

private def box17503_6_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram769_run0 0 0 1 10 (146347924167765) true).map Grid.toRows)
private def box17503_6_gram769_right : Option (Grid 11) := box17503_6_gram769_rightRows.map Grid.ofRows
private theorem box17503_6_gram769_right_eq : splitChild? row17503Orientation.signs box17503_6_gram769_run0 0 0 1 10 (146347924167765) true = box17503_6_gram769_right := by decide +kernel

private theorem box17503_6_gram770_run : box17503_6_gram769_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram769_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram769_left

private def box17503_6_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram769_left 0 0 8 10 (-44590193718658) false).map Grid.toRows)
private def box17503_6_gram770_left : Option (Grid 11) := box17503_6_gram770_leftRows.map Grid.ofRows
private theorem box17503_6_gram770_left_eq : splitChild? row17503Orientation.signs box17503_6_gram769_left 0 0 8 10 (-44590193718658) false = box17503_6_gram770_left := by decide +kernel

private def box17503_6_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram769_left 0 0 8 10 (-44590193718658) true).map Grid.toRows)
private def box17503_6_gram770_right : Option (Grid 11) := box17503_6_gram770_rightRows.map Grid.ofRows
private theorem box17503_6_gram770_right_eq : splitChild? row17503Orientation.signs box17503_6_gram769_left 0 0 8 10 (-44590193718658) true = box17503_6_gram770_right := by decide +kernel

private theorem box17503_6_gram771_run : box17503_6_gram770_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram770_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram770_left

private def box17503_6_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram770_left 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram771_left : Option (Grid 11) := box17503_6_gram771_leftRows.map Grid.ofRows
private theorem box17503_6_gram771_left_eq : splitChild? row17503Orientation.signs box17503_6_gram770_left 0 0 1 8 (49364742922310) false = box17503_6_gram771_left := by decide +kernel

private def box17503_6_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram770_left 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram771_right : Option (Grid 11) := box17503_6_gram771_rightRows.map Grid.ofRows
private theorem box17503_6_gram771_right_eq : splitChild? row17503Orientation.signs box17503_6_gram770_left 0 0 1 8 (49364742922310) true = box17503_6_gram771_right := by decide +kernel

private def box17503_6_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram771_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_6_gram772_run0 : Option (Grid 11) := box17503_6_gram772_run0Rows.map Grid.ofRows
private theorem box17503_6_gram772_run0_eq : (box17503_6_gram771_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081)) = box17503_6_gram772_run0 := by decide +kernel

private def box17503_6_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram772_run0.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a180))).map Grid.toRows)
private def box17503_6_gram772_run8 : Option (Grid 11) := box17503_6_gram772_run8Rows.map Grid.ofRows
private theorem box17503_6_gram772_run8_eq : (box17503_6_gram772_run0.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a180)) = box17503_6_gram772_run8 := by decide +kernel

private theorem box17503_6_gram772_run : box17503_6_gram771_left.bind (run row17503Orientation.signs 16 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081) = box17503_6_gram772_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081 box17503_6_gram772_run0_eq (box17503_6_gram772_run8_eq)

def box17503_6_gram772 : Tree 11 := .close 16 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081
private theorem box17503_6_gram772_checked : box17503_6_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram771_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram772_run (by decide +kernel)

private def box17503_6_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram771_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram773_run0 : Option (Grid 11) := box17503_6_gram773_run0Rows.map Grid.ofRows
private theorem box17503_6_gram773_run0_eq : (box17503_6_gram771_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram773_run0 := by decide +kernel

private theorem box17503_6_gram773_run : box17503_6_gram771_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram773_run0 :=
  box17503_6_gram773_run0_eq

private def box17503_6_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram773_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram773_left : Option (Grid 11) := box17503_6_gram773_leftRows.map Grid.ofRows
private theorem box17503_6_gram773_left_eq : splitChild? row17503Orientation.signs box17503_6_gram773_run0 0 0 1 10 (120908491555488) false = box17503_6_gram773_left := by decide +kernel

private def box17503_6_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram773_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram773_right : Option (Grid 11) := box17503_6_gram773_rightRows.map Grid.ofRows
private theorem box17503_6_gram773_right_eq : splitChild? row17503Orientation.signs box17503_6_gram773_run0 0 0 1 10 (120908491555488) true = box17503_6_gram773_right := by decide +kernel

private def box17503_6_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram773_left.bind (run row17503Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box17503_6_gram774_run0 : Option (Grid 11) := box17503_6_gram774_run0Rows.map Grid.ofRows
private theorem box17503_6_gram774_run0_eq : (box17503_6_gram773_left.bind (run row17503Orientation.signs 3 0x81a7718387a1)) = box17503_6_gram774_run0 := by decide +kernel

private theorem box17503_6_gram774_run : box17503_6_gram773_left.bind (run row17503Orientation.signs 3 0x81a7718387a1) = box17503_6_gram774_run0 :=
  box17503_6_gram774_run0_eq

def box17503_6_gram774 : Tree 11 := .close 3 0x81a7718387a1
private theorem box17503_6_gram774_checked : box17503_6_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram774_run (by decide +kernel)

private def box17503_6_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram773_right.bind (run row17503Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box17503_6_gram775_run0 : Option (Grid 11) := box17503_6_gram775_run0Rows.map Grid.ofRows
private theorem box17503_6_gram775_run0_eq : (box17503_6_gram773_right.bind (run row17503Orientation.signs 2 0x91a4a041)) = box17503_6_gram775_run0 := by decide +kernel

private theorem box17503_6_gram775_run : box17503_6_gram773_right.bind (run row17503Orientation.signs 2 0x91a4a041) = box17503_6_gram775_run0 :=
  box17503_6_gram775_run0_eq

private def box17503_6_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram775_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram775_left : Option (Grid 11) := box17503_6_gram775_leftRows.map Grid.ofRows
private theorem box17503_6_gram775_left_eq : splitChild? row17503Orientation.signs box17503_6_gram775_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram775_left := by decide +kernel

private def box17503_6_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram775_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram775_right : Option (Grid 11) := box17503_6_gram775_rightRows.map Grid.ofRows
private theorem box17503_6_gram775_right_eq : splitChild? row17503Orientation.signs box17503_6_gram775_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram775_right := by decide +kernel

private theorem box17503_6_gram776_run : box17503_6_gram775_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram775_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram775_left

private def box17503_6_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram775_left 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram776_left : Option (Grid 11) := box17503_6_gram776_leftRows.map Grid.ofRows
private theorem box17503_6_gram776_left_eq : splitChild? row17503Orientation.signs box17503_6_gram775_left 0 0 1 8 (74008417333978) false = box17503_6_gram776_left := by decide +kernel

private def box17503_6_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram775_left 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram776_right : Option (Grid 11) := box17503_6_gram776_rightRows.map Grid.ofRows
private theorem box17503_6_gram776_right_eq : splitChild? row17503Orientation.signs box17503_6_gram775_left 0 0 1 8 (74008417333978) true = box17503_6_gram776_right := by decide +kernel

private def box17503_6_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram776_left.bind (run row17503Orientation.signs 8 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310431050a891a450a240a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram777_run0 : Option (Grid 11) := box17503_6_gram777_run0Rows.map Grid.ofRows
private theorem box17503_6_gram777_run0_eq : (box17503_6_gram776_left.bind (run row17503Orientation.signs 8 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310431050a891a450a240a1a981a0818031)) = box17503_6_gram777_run0 := by decide +kernel

private def box17503_6_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram777_run0.bind (run row17503Orientation.signs 8 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310))).map Grid.toRows)
private def box17503_6_gram777_run8 : Option (Grid 11) := box17503_6_gram777_run8Rows.map Grid.ofRows
private theorem box17503_6_gram777_run8_eq : (box17503_6_gram777_run0.bind (run row17503Orientation.signs 8 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310)) = box17503_6_gram777_run8 := by decide +kernel

private def box17503_6_gram777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram777_run8.bind (run row17503Orientation.signs 8 0xa940a920a285924390626052603292a1a98193814381908140819041))).map Grid.toRows)
private def box17503_6_gram777_run16 : Option (Grid 11) := box17503_6_gram777_run16Rows.map Grid.ofRows
private theorem box17503_6_gram777_run16_eq : (box17503_6_gram777_run8.bind (run row17503Orientation.signs 8 0xa940a920a285924390626052603292a1a98193814381908140819041)) = box17503_6_gram777_run16 := by decide +kernel

private def box17503_6_gram777_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram777_run16.bind (run row17503Orientation.signs 6 0xa940a920a285924390626052))).map Grid.toRows)
private def box17503_6_gram777_run24 : Option (Grid 11) := box17503_6_gram777_run24Rows.map Grid.ofRows
private theorem box17503_6_gram777_run24_eq : (box17503_6_gram777_run16.bind (run row17503Orientation.signs 6 0xa940a920a285924390626052)) = box17503_6_gram777_run24 := by decide +kernel

private theorem box17503_6_gram777_run : box17503_6_gram776_left.bind (run row17503Orientation.signs 30 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310431050a891a450a240a1a981a0818031) = box17503_6_gram777_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310431050a891a450a240a1a981a0818031 box17503_6_gram777_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310 box17503_6_gram777_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a920a285924390626052603292a1a98193814381908140819041 box17503_6_gram777_run16_eq (box17503_6_gram777_run24_eq)))

def box17503_6_gram777 : Tree 11 := .close 30 0xa940a920a285924390626052603292a1a9819381438190814081904184a082a042a032a021a0a180a250a310431050a891a450a240a1a981a0818031
private theorem box17503_6_gram777_checked : box17503_6_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram776_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram777_run (by decide +kernel)

private def box17503_6_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram776_right.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031))).map Grid.toRows)
private def box17503_6_gram778_run0 : Option (Grid 11) := box17503_6_gram778_run0Rows.map Grid.ofRows
private theorem box17503_6_gram778_run0_eq : (box17503_6_gram776_right.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031)) = box17503_6_gram778_run0 := by decide +kernel

private def box17503_6_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram778_run0.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a851989184))).map Grid.toRows)
private def box17503_6_gram778_run8 : Option (Grid 11) := box17503_6_gram778_run8Rows.map Grid.ofRows
private theorem box17503_6_gram778_run8_eq : (box17503_6_gram778_run0.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a851989184)) = box17503_6_gram778_run8 := by decide +kernel

private def box17503_6_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram778_run8.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_6_gram778_run16 : Option (Grid 11) := box17503_6_gram778_run16Rows.map Grid.ofRows
private theorem box17503_6_gram778_run16_eq : (box17503_6_gram778_run8.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a0)) = box17503_6_gram778_run16 := by decide +kernel

private def box17503_6_gram778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram778_run16.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a0))).map Grid.toRows)
private def box17503_6_gram778_run24 : Option (Grid 11) := box17503_6_gram778_run24Rows.map Grid.ofRows
private theorem box17503_6_gram778_run24_eq : (box17503_6_gram778_run16.bind (run row17503Orientation.signs 8 0x70a8938140314310918487a34381a341403184a0)) = box17503_6_gram778_run24 := by decide +kernel

private def box17503_6_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram778_run24.bind (run row17503Orientation.signs 2 0x70a89381))).map Grid.toRows)
private def box17503_6_gram778_run32 : Option (Grid 11) := box17503_6_gram778_run32Rows.map Grid.ofRows
private theorem box17503_6_gram778_run32_eq : (box17503_6_gram778_run24.bind (run row17503Orientation.signs 2 0x70a89381)) = box17503_6_gram778_run32 := by decide +kernel

private theorem box17503_6_gram778_run : box17503_6_gram776_right.bind (run row17503Orientation.signs 34 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031) = box17503_6_gram778_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031 box17503_6_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a851989184 box17503_6_gram778_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a0 box17503_6_gram778_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x70a8938140314310918487a34381a341403184a0 box17503_6_gram778_run24_eq (box17503_6_gram778_run32_eq))))

private def box17503_6_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram778_run32 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram778_left : Option (Grid 11) := box17503_6_gram778_leftRows.map Grid.ofRows
private theorem box17503_6_gram778_left_eq : splitChild? row17503Orientation.signs box17503_6_gram778_run32 0 0 1 10 (133628207861626) false = box17503_6_gram778_left := by decide +kernel

private def box17503_6_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram778_run32 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram778_right : Option (Grid 11) := box17503_6_gram778_rightRows.map Grid.ofRows
private theorem box17503_6_gram778_right_eq : splitChild? row17503Orientation.signs box17503_6_gram778_run32 0 0 1 10 (133628207861626) true = box17503_6_gram778_right := by decide +kernel

private def box17503_6_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram778_left.bind (run row17503Orientation.signs 8 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a174a1a981a081a251923184a021a07430))).map Grid.toRows)
private def box17503_6_gram779_run0 : Option (Grid 11) := box17503_6_gram779_run0Rows.map Grid.ofRows
private theorem box17503_6_gram779_run0_eq : (box17503_6_gram778_left.bind (run row17503Orientation.signs 8 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a174a1a981a081a251923184a021a07430)) = box17503_6_gram779_run0 := by decide +kernel

private def box17503_6_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram779_run0.bind (run row17503Orientation.signs 8 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a1))).map Grid.toRows)
private def box17503_6_gram779_run8 : Option (Grid 11) := box17503_6_gram779_run8Rows.map Grid.ofRows
private theorem box17503_6_gram779_run8_eq : (box17503_6_gram779_run0.bind (run row17503Orientation.signs 8 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a1)) = box17503_6_gram779_run8 := by decide +kernel

private def box17503_6_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram779_run8.bind (run row17503Orientation.signs 8 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087))).map Grid.toRows)
private def box17503_6_gram779_run16 : Option (Grid 11) := box17503_6_gram779_run16Rows.map Grid.ofRows
private theorem box17503_6_gram779_run16_eq : (box17503_6_gram779_run8.bind (run row17503Orientation.signs 8 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087)) = box17503_6_gram779_run16 := by decide +kernel

private def box17503_6_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram779_run16.bind (run row17503Orientation.signs 7 0x7532729132919781938187319231))).map Grid.toRows)
private def box17503_6_gram779_run24 : Option (Grid 11) := box17503_6_gram779_run24Rows.map Grid.ofRows
private theorem box17503_6_gram779_run24_eq : (box17503_6_gram779_run16.bind (run row17503Orientation.signs 7 0x7532729132919781938187319231)) = box17503_6_gram779_run24 := by decide +kernel

private theorem box17503_6_gram779_run : box17503_6_gram778_left.bind (run row17503Orientation.signs 31 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a174a1a981a081a251923184a021a07430) = box17503_6_gram779_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a174a1a981a081a251923184a021a07430 box17503_6_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a1 box17503_6_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087 box17503_6_gram779_run16_eq (box17503_6_gram779_run24_eq)))

def box17503_6_gram779 : Tree 11 := .close 31 0x753272913291978193818731923132a021a0a25075a853a850a8a387a087729697a470a491847183817350a287a174a1a981a081a251923184a021a07430
private theorem box17503_6_gram779_checked : box17503_6_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram778_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram779_run (by decide +kernel)

private def box17503_6_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram778_right.bind (run row17503Orientation.signs 8 0x80949052923132a09580a2502130321050a89084a341a04121a0))).map Grid.toRows)
private def box17503_6_gram780_run0 : Option (Grid 11) := box17503_6_gram780_run0Rows.map Grid.ofRows
private theorem box17503_6_gram780_run0_eq : (box17503_6_gram778_right.bind (run row17503Orientation.signs 8 0x80949052923132a09580a2502130321050a89084a341a04121a0)) = box17503_6_gram780_run0 := by decide +kernel

private def box17503_6_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram780_run0.bind (run row17503Orientation.signs 5 0x80949052923132a09580))).map Grid.toRows)
private def box17503_6_gram780_run8 : Option (Grid 11) := box17503_6_gram780_run8Rows.map Grid.ofRows
private theorem box17503_6_gram780_run8_eq : (box17503_6_gram780_run0.bind (run row17503Orientation.signs 5 0x80949052923132a09580)) = box17503_6_gram780_run8 := by decide +kernel

private theorem box17503_6_gram780_run : box17503_6_gram778_right.bind (run row17503Orientation.signs 13 0x80949052923132a09580a2502130321050a89084a341a04121a0) = box17503_6_gram780_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x80949052923132a09580a2502130321050a89084a341a04121a0 box17503_6_gram780_run0_eq (box17503_6_gram780_run8_eq)

def box17503_6_gram780 : Tree 11 := .close 13 0x80949052923132a09580a2502130321050a89084a341a04121a0
private theorem box17503_6_gram780_checked : box17503_6_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram778_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram780_run (by decide +kernel)

def box17503_6_gram778 : Tree 11 := .split 34 0x70a8938140314310918487a34381a341403184a043104381403184a043104381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031 1 10 (133628207861626) box17503_6_gram779 box17503_6_gram780
private theorem box17503_6_gram778_checked : box17503_6_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram776_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram778_run box17503_6_gram778_left_eq box17503_6_gram778_right_eq box17503_6_gram779_checked box17503_6_gram780_checked

def box17503_6_gram776 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram777 box17503_6_gram778
private theorem box17503_6_gram776_checked : box17503_6_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram775_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram776_run box17503_6_gram776_left_eq box17503_6_gram776_right_eq box17503_6_gram777_checked box17503_6_gram778_checked

private def box17503_6_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram775_right.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a082a081a021a0a250431050a840a1a081))).map Grid.toRows)
private def box17503_6_gram781_run0 : Option (Grid 11) := box17503_6_gram781_run0Rows.map Grid.ofRows
private theorem box17503_6_gram781_run0_eq : (box17503_6_gram775_right.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a082a081a021a0a250431050a840a1a081)) = box17503_6_gram781_run0 := by decide +kernel

private def box17503_6_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram781_run0.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a0))).map Grid.toRows)
private def box17503_6_gram781_run8 : Option (Grid 11) := box17503_6_gram781_run8Rows.map Grid.ofRows
private theorem box17503_6_gram781_run8_eq : (box17503_6_gram781_run0.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a0)) = box17503_6_gram781_run8 := by decide +kernel

private def box17503_6_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram781_run8.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8))).map Grid.toRows)
private def box17503_6_gram781_run16 : Option (Grid 11) := box17503_6_gram781_run16Rows.map Grid.ofRows
private theorem box17503_6_gram781_run16_eq : (box17503_6_gram781_run8.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8)) = box17503_6_gram781_run16 := by decide +kernel

private def box17503_6_gram781_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram781_run16.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a981804192314031))).map Grid.toRows)
private def box17503_6_gram781_run24 : Option (Grid 11) := box17503_6_gram781_run24Rows.map Grid.ofRows
private theorem box17503_6_gram781_run24_eq : (box17503_6_gram781_run16.bind (run row17503Orientation.signs 8 0xa052a291a081a9402130321021a850a8a28591a49052a981804192314031)) = box17503_6_gram781_run24 := by decide +kernel

private def box17503_6_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram781_run24.bind (run row17503Orientation.signs 7 0xa052a291a081a9402130321021a8))).map Grid.toRows)
private def box17503_6_gram781_run32 : Option (Grid 11) := box17503_6_gram781_run32Rows.map Grid.ofRows
private theorem box17503_6_gram781_run32_eq : (box17503_6_gram781_run24.bind (run row17503Orientation.signs 7 0xa052a291a081a9402130321021a8)) = box17503_6_gram781_run32 := by decide +kernel

private theorem box17503_6_gram781_run : box17503_6_gram775_right.bind (run row17503Orientation.signs 39 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a082a081a021a0a250431050a840a1a081) = box17503_6_gram781_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a082a081a021a0a250431050a840a1a081 box17503_6_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a0 box17503_6_gram781_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8 box17503_6_gram781_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa052a291a081a9402130321021a850a8a28591a49052a981804192314031 box17503_6_gram781_run24_eq (box17503_6_gram781_run32_eq))))

def box17503_6_gram781 : Tree 11 := .close 39 0xa052a291a081a9402130321021a850a8a28591a49052a98180419231403184a082a032a095802130a310321050a8a28593849184908443819041803184a082a081a021a0a250431050a840a1a081
private theorem box17503_6_gram781_checked : box17503_6_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram775_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram781_run (by decide +kernel)

def box17503_6_gram775 : Tree 11 := .split 2 0x91a4a041 8 10 (-70029626330935) box17503_6_gram776 box17503_6_gram781
private theorem box17503_6_gram775_checked : box17503_6_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram775_run box17503_6_gram775_left_eq box17503_6_gram775_right_eq box17503_6_gram776_checked box17503_6_gram781_checked

def box17503_6_gram773 : Tree 11 := .split 1 0x8031 1 10 (120908491555488) box17503_6_gram774 box17503_6_gram775
private theorem box17503_6_gram773_checked : box17503_6_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram771_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram773_run box17503_6_gram773_left_eq box17503_6_gram773_right_eq box17503_6_gram774_checked box17503_6_gram775_checked

def box17503_6_gram771 : Tree 11 := .split 0 0x0 1 8 (49364742922310) box17503_6_gram772 box17503_6_gram773
private theorem box17503_6_gram771_checked : box17503_6_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram771_run box17503_6_gram771_left_eq box17503_6_gram771_right_eq box17503_6_gram772_checked box17503_6_gram773_checked

private def box17503_6_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram770_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_6_gram782_run0 : Option (Grid 11) := box17503_6_gram782_run0Rows.map Grid.ofRows
private theorem box17503_6_gram782_run0_eq : (box17503_6_gram770_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_6_gram782_run0 := by decide +kernel

private theorem box17503_6_gram782_run : box17503_6_gram770_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_6_gram782_run0 :=
  box17503_6_gram782_run0_eq

private def box17503_6_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram782_run0 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram782_left : Option (Grid 11) := box17503_6_gram782_leftRows.map Grid.ofRows
private theorem box17503_6_gram782_left_eq : splitChild? row17503Orientation.signs box17503_6_gram782_run0 0 0 1 8 (49364742922310) false = box17503_6_gram782_left := by decide +kernel

private def box17503_6_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram782_run0 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram782_right : Option (Grid 11) := box17503_6_gram782_rightRows.map Grid.ofRows
private theorem box17503_6_gram782_right_eq : splitChild? row17503Orientation.signs box17503_6_gram782_run0 0 0 1 8 (49364742922310) true = box17503_6_gram782_right := by decide +kernel

private def box17503_6_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram782_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_6_gram783_run0 : Option (Grid 11) := box17503_6_gram783_run0Rows.map Grid.ofRows
private theorem box17503_6_gram783_run0_eq : (box17503_6_gram782_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_6_gram783_run0 := by decide +kernel

private theorem box17503_6_gram783_run : box17503_6_gram782_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_6_gram783_run0 :=
  box17503_6_gram783_run0_eq

def box17503_6_gram783 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_6_gram783_checked : box17503_6_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram782_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram783_run (by decide +kernel)

private def box17503_6_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram782_right.bind (run row17503Orientation.signs 8 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381a08140814031a08387a184a143818031))).map Grid.toRows)
private def box17503_6_gram784_run0 : Option (Grid 11) := box17503_6_gram784_run0Rows.map Grid.ofRows
private theorem box17503_6_gram784_run0_eq : (box17503_6_gram782_right.bind (run row17503Orientation.signs 8 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381a08140814031a08387a184a143818031)) = box17503_6_gram784_run0 := by decide +kernel

private def box17503_6_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram784_run0.bind (run row17503Orientation.signs 8 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381))).map Grid.toRows)
private def box17503_6_gram784_run8 : Option (Grid 11) := box17503_6_gram784_run8Rows.map Grid.ofRows
private theorem box17503_6_gram784_run8_eq : (box17503_6_gram784_run0.bind (run row17503Orientation.signs 8 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381)) = box17503_6_gram784_run8 := by decide +kernel

private def box17503_6_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram784_run8.bind (run row17503Orientation.signs 8 0x81a787a3a873a3414310a38787a387a14381a341403184a0a1804310))).map Grid.toRows)
private def box17503_6_gram784_run16 : Option (Grid 11) := box17503_6_gram784_run16Rows.map Grid.ofRows
private theorem box17503_6_gram784_run16_eq : (box17503_6_gram784_run8.bind (run row17503Orientation.signs 8 0x81a787a3a873a3414310a38787a387a14381a341403184a0a1804310)) = box17503_6_gram784_run16 := by decide +kernel

private def box17503_6_gram784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram784_run16.bind (run row17503Orientation.signs 6 0x81a787a3a873a3414310a387))).map Grid.toRows)
private def box17503_6_gram784_run24 : Option (Grid 11) := box17503_6_gram784_run24Rows.map Grid.ofRows
private theorem box17503_6_gram784_run24_eq : (box17503_6_gram784_run16.bind (run row17503Orientation.signs 6 0x81a787a3a873a3414310a387)) = box17503_6_gram784_run24 := by decide +kernel

private theorem box17503_6_gram784_run : box17503_6_gram782_right.bind (run row17503Orientation.signs 30 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381a08140814031a08387a184a143818031) = box17503_6_gram784_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381a08140814031a08387a184a143818031 box17503_6_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381 box17503_6_gram784_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x81a787a3a873a3414310a38787a387a14381a341403184a0a1804310 box17503_6_gram784_run16_eq (box17503_6_gram784_run24_eq)))

def box17503_6_gram784 : Tree 11 := .close 30 0x81a787a3a873a3414310a38787a387a14381a341403184a0a18043104381a041403184a0a1804310a3874381a08140814031a08387a184a143818031
private theorem box17503_6_gram784_checked : box17503_6_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram782_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram784_run (by decide +kernel)

def box17503_6_gram782 : Tree 11 := .split 1 0x84a1 1 8 (49364742922310) box17503_6_gram783 box17503_6_gram784
private theorem box17503_6_gram782_checked : box17503_6_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram770_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram782_run box17503_6_gram782_left_eq box17503_6_gram782_right_eq box17503_6_gram783_checked box17503_6_gram784_checked

def box17503_6_gram770 : Tree 11 := .split 0 0x0 8 10 (-44590193718658) box17503_6_gram771 box17503_6_gram782
private theorem box17503_6_gram770_checked : box17503_6_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram769_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram770_run box17503_6_gram770_left_eq box17503_6_gram770_right_eq box17503_6_gram771_checked box17503_6_gram782_checked

private def box17503_6_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram769_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_6_gram785_run0 : Option (Grid 11) := box17503_6_gram785_run0Rows.map Grid.ofRows
private theorem box17503_6_gram785_run0_eq : (box17503_6_gram769_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram785_run0 := by decide +kernel

private theorem box17503_6_gram785_run : box17503_6_gram769_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram785_run0 :=
  box17503_6_gram785_run0_eq

private def box17503_6_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram785_run0 0 0 8 10 (-44590193718658) false).map Grid.toRows)
private def box17503_6_gram785_left : Option (Grid 11) := box17503_6_gram785_leftRows.map Grid.ofRows
private theorem box17503_6_gram785_left_eq : splitChild? row17503Orientation.signs box17503_6_gram785_run0 0 0 8 10 (-44590193718658) false = box17503_6_gram785_left := by decide +kernel

private def box17503_6_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram785_run0 0 0 8 10 (-44590193718658) true).map Grid.toRows)
private def box17503_6_gram785_right : Option (Grid 11) := box17503_6_gram785_rightRows.map Grid.ofRows
private theorem box17503_6_gram785_right_eq : splitChild? row17503Orientation.signs box17503_6_gram785_run0 0 0 8 10 (-44590193718658) true = box17503_6_gram785_right := by decide +kernel

private theorem box17503_6_gram786_run : box17503_6_gram785_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram785_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram785_left

private def box17503_6_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram785_left 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram786_left : Option (Grid 11) := box17503_6_gram786_leftRows.map Grid.ofRows
private theorem box17503_6_gram786_left_eq : splitChild? row17503Orientation.signs box17503_6_gram785_left 0 0 1 8 (49364742922310) false = box17503_6_gram786_left := by decide +kernel

private def box17503_6_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram785_left 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram786_right : Option (Grid 11) := box17503_6_gram786_rightRows.map Grid.ofRows
private theorem box17503_6_gram786_right_eq : splitChild? row17503Orientation.signs box17503_6_gram785_left 0 0 1 8 (49364742922310) true = box17503_6_gram786_right := by decide +kernel

private def box17503_6_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram786_left.bind (run row17503Orientation.signs 8 0x804184a0a081a043431040314310403143104381403184a1a3814381))).map Grid.toRows)
private def box17503_6_gram787_run0 : Option (Grid 11) := box17503_6_gram787_run0Rows.map Grid.ofRows
private theorem box17503_6_gram787_run0_eq : (box17503_6_gram786_left.bind (run row17503Orientation.signs 8 0x804184a0a081a043431040314310403143104381403184a1a3814381)) = box17503_6_gram787_run0 := by decide +kernel

private def box17503_6_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram787_run0.bind (run row17503Orientation.signs 6 0x804184a0a081a04343104031))).map Grid.toRows)
private def box17503_6_gram787_run8 : Option (Grid 11) := box17503_6_gram787_run8Rows.map Grid.ofRows
private theorem box17503_6_gram787_run8_eq : (box17503_6_gram787_run0.bind (run row17503Orientation.signs 6 0x804184a0a081a04343104031)) = box17503_6_gram787_run8 := by decide +kernel

private theorem box17503_6_gram787_run : box17503_6_gram786_left.bind (run row17503Orientation.signs 14 0x804184a0a081a043431040314310403143104381403184a1a3814381) = box17503_6_gram787_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x804184a0a081a043431040314310403143104381403184a1a3814381 box17503_6_gram787_run0_eq (box17503_6_gram787_run8_eq)

def box17503_6_gram787 : Tree 11 := .close 14 0x804184a0a081a043431040314310403143104381403184a1a3814381
private theorem box17503_6_gram787_checked : box17503_6_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram786_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram787_run (by decide +kernel)

private def box17503_6_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram786_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram788_run0 : Option (Grid 11) := box17503_6_gram788_run0Rows.map Grid.ofRows
private theorem box17503_6_gram788_run0_eq : (box17503_6_gram786_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram788_run0 := by decide +kernel

private theorem box17503_6_gram788_run : box17503_6_gram786_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram788_run0 :=
  box17503_6_gram788_run0_eq

private def box17503_6_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram788_run0 0 0 1 10 (171787356780042) false).map Grid.toRows)
private def box17503_6_gram788_left : Option (Grid 11) := box17503_6_gram788_leftRows.map Grid.ofRows
private theorem box17503_6_gram788_left_eq : splitChild? row17503Orientation.signs box17503_6_gram788_run0 0 0 1 10 (171787356780042) false = box17503_6_gram788_left := by decide +kernel

private def box17503_6_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram788_run0 0 0 1 10 (171787356780042) true).map Grid.toRows)
private def box17503_6_gram788_right : Option (Grid 11) := box17503_6_gram788_rightRows.map Grid.ofRows
private theorem box17503_6_gram788_right_eq : splitChild? row17503Orientation.signs box17503_6_gram788_run0 0 0 1 10 (171787356780042) true = box17503_6_gram788_right := by decide +kernel

private theorem box17503_6_gram789_run : box17503_6_gram788_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram788_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram788_left

private def box17503_6_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram788_left 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram789_left : Option (Grid 11) := box17503_6_gram789_leftRows.map Grid.ofRows
private theorem box17503_6_gram789_left_eq : splitChild? row17503Orientation.signs box17503_6_gram788_left 0 0 8 10 (-70029626330935) false = box17503_6_gram789_left := by decide +kernel

private def box17503_6_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram788_left 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram789_right : Option (Grid 11) := box17503_6_gram789_rightRows.map Grid.ofRows
private theorem box17503_6_gram789_right_eq : splitChild? row17503Orientation.signs box17503_6_gram788_left 0 0 8 10 (-70029626330935) true = box17503_6_gram789_right := by decide +kernel

private theorem box17503_6_gram790_run : box17503_6_gram789_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram789_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram789_left

private def box17503_6_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram789_left 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram790_left : Option (Grid 11) := box17503_6_gram790_leftRows.map Grid.ofRows
private theorem box17503_6_gram790_left_eq : splitChild? row17503Orientation.signs box17503_6_gram789_left 0 0 1 8 (74008417333978) false = box17503_6_gram790_left := by decide +kernel

private def box17503_6_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram789_left 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram790_right : Option (Grid 11) := box17503_6_gram790_rightRows.map Grid.ofRows
private theorem box17503_6_gram790_right_eq : splitChild? row17503Orientation.signs box17503_6_gram789_left 0 0 1 8 (74008417333978) true = box17503_6_gram790_right := by decide +kernel

private def box17503_6_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram790_left.bind (run row17503Orientation.signs 8 0x8032829132919231932132a021a0a285938491844381a04184a082a0a180a250a310431050a840a1a0818031))).map Grid.toRows)
private def box17503_6_gram791_run0 : Option (Grid 11) := box17503_6_gram791_run0Rows.map Grid.ofRows
private theorem box17503_6_gram791_run0_eq : (box17503_6_gram790_left.bind (run row17503Orientation.signs 8 0x8032829132919231932132a021a0a285938491844381a04184a082a0a180a250a310431050a840a1a0818031)) = box17503_6_gram791_run0 := by decide +kernel

private def box17503_6_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram791_run0.bind (run row17503Orientation.signs 8 0x8032829132919231932132a021a0a285938491844381a04184a082a0))).map Grid.toRows)
private def box17503_6_gram791_run8 : Option (Grid 11) := box17503_6_gram791_run8Rows.map Grid.ofRows
private theorem box17503_6_gram791_run8_eq : (box17503_6_gram791_run0.bind (run row17503Orientation.signs 8 0x8032829132919231932132a021a0a285938491844381a04184a082a0)) = box17503_6_gram791_run8 := by decide +kernel

private def box17503_6_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram791_run8.bind (run row17503Orientation.signs 6 0x8032829132919231932132a0))).map Grid.toRows)
private def box17503_6_gram791_run16 : Option (Grid 11) := box17503_6_gram791_run16Rows.map Grid.ofRows
private theorem box17503_6_gram791_run16_eq : (box17503_6_gram791_run8.bind (run row17503Orientation.signs 6 0x8032829132919231932132a0)) = box17503_6_gram791_run16 := by decide +kernel

private theorem box17503_6_gram791_run : box17503_6_gram790_left.bind (run row17503Orientation.signs 22 0x8032829132919231932132a021a0a285938491844381a04184a082a0a180a250a310431050a840a1a0818031) = box17503_6_gram791_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8032829132919231932132a021a0a285938491844381a04184a082a0a180a250a310431050a840a1a0818031 box17503_6_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8032829132919231932132a021a0a285938491844381a04184a082a0 box17503_6_gram791_run8_eq (box17503_6_gram791_run16_eq))

def box17503_6_gram791 : Tree 11 := .close 22 0x8032829132919231932132a021a0a285938491844381a04184a082a0a180a250a310431050a840a1a0818031
private theorem box17503_6_gram791_checked : box17503_6_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram790_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram791_run (by decide +kernel)

private def box17503_6_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram790_right.bind (run row17503Orientation.signs 8 0x938191849084904184a091a440a1a0818031))).map Grid.toRows)
private def box17503_6_gram792_run0 : Option (Grid 11) := box17503_6_gram792_run0Rows.map Grid.ofRows
private theorem box17503_6_gram792_run0_eq : (box17503_6_gram790_right.bind (run row17503Orientation.signs 8 0x938191849084904184a091a440a1a0818031)) = box17503_6_gram792_run0 := by decide +kernel

private def box17503_6_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram792_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_6_gram792_run8 : Option (Grid 11) := box17503_6_gram792_run8Rows.map Grid.ofRows
private theorem box17503_6_gram792_run8_eq : (box17503_6_gram792_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_6_gram792_run8 := by decide +kernel

private theorem box17503_6_gram792_run : box17503_6_gram790_right.bind (run row17503Orientation.signs 9 0x938191849084904184a091a440a1a0818031) = box17503_6_gram792_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938191849084904184a091a440a1a0818031 box17503_6_gram792_run0_eq (box17503_6_gram792_run8_eq)

private def box17503_6_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram792_run8 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram792_left : Option (Grid 11) := box17503_6_gram792_leftRows.map Grid.ofRows
private theorem box17503_6_gram792_left_eq : splitChild? row17503Orientation.signs box17503_6_gram792_run8 0 0 1 10 (159067640473903) false = box17503_6_gram792_left := by decide +kernel

private def box17503_6_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram792_run8 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram792_right : Option (Grid 11) := box17503_6_gram792_rightRows.map Grid.ofRows
private theorem box17503_6_gram792_right_eq : splitChild? row17503Orientation.signs box17503_6_gram792_run8 0 0 1 10 (159067640473903) true = box17503_6_gram792_right := by decide +kernel

private def box17503_6_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram792_left.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859184908484a082a0a250a31050a840a1a081))).map Grid.toRows)
private def box17503_6_gram793_run0 : Option (Grid 11) := box17503_6_gram793_run0Rows.map Grid.ofRows
private theorem box17503_6_gram793_run0_eq : (box17503_6_gram792_left.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859184908484a082a0a250a31050a840a1a081)) = box17503_6_gram793_run0 := by decide +kernel

private def box17503_6_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram793_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859184))).map Grid.toRows)
private def box17503_6_gram793_run8 : Option (Grid 11) := box17503_6_gram793_run8Rows.map Grid.ofRows
private theorem box17503_6_gram793_run8_eq : (box17503_6_gram793_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859184)) = box17503_6_gram793_run8 := by decide +kernel

private theorem box17503_6_gram793_run : box17503_6_gram792_left.bind (run row17503Orientation.signs 16 0x90529081923132a021a09580a2859184908484a082a0a250a31050a840a1a081) = box17503_6_gram793_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90529081923132a021a09580a2859184908484a082a0a250a31050a840a1a081 box17503_6_gram793_run0_eq (box17503_6_gram793_run8_eq)

def box17503_6_gram793 : Tree 11 := .close 16 0x90529081923132a021a09580a2859184908484a082a0a250a31050a840a1a081
private theorem box17503_6_gram793_checked : box17503_6_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram792_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram793_run (by decide +kernel)

private def box17503_6_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram792_right.bind (run row17503Orientation.signs 8 0x90a2a092905292819081923182a032a021a09580a285918484a082a0a250a31050a8a981a041))).map Grid.toRows)
private def box17503_6_gram794_run0 : Option (Grid 11) := box17503_6_gram794_run0Rows.map Grid.ofRows
private theorem box17503_6_gram794_run0_eq : (box17503_6_gram792_right.bind (run row17503Orientation.signs 8 0x90a2a092905292819081923182a032a021a09580a285918484a082a0a250a31050a8a981a041)) = box17503_6_gram794_run0 := by decide +kernel

private def box17503_6_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram794_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292819081923182a032a021a09580a285))).map Grid.toRows)
private def box17503_6_gram794_run8 : Option (Grid 11) := box17503_6_gram794_run8Rows.map Grid.ofRows
private theorem box17503_6_gram794_run8_eq : (box17503_6_gram794_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292819081923182a032a021a09580a285)) = box17503_6_gram794_run8 := by decide +kernel

private def box17503_6_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram794_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_6_gram794_run16 : Option (Grid 11) := box17503_6_gram794_run16Rows.map Grid.ofRows
private theorem box17503_6_gram794_run16_eq : (box17503_6_gram794_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_6_gram794_run16 := by decide +kernel

private theorem box17503_6_gram794_run : box17503_6_gram792_right.bind (run row17503Orientation.signs 19 0x90a2a092905292819081923182a032a021a09580a285918484a082a0a250a31050a8a981a041) = box17503_6_gram794_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292819081923182a032a021a09580a285918484a082a0a250a31050a8a981a041 box17503_6_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292819081923182a032a021a09580a285 box17503_6_gram794_run8_eq (box17503_6_gram794_run16_eq))

def box17503_6_gram794 : Tree 11 := .close 19 0x90a2a092905292819081923182a032a021a09580a285918484a082a0a250a31050a8a981a041
private theorem box17503_6_gram794_checked : box17503_6_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram792_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram794_run (by decide +kernel)

def box17503_6_gram792 : Tree 11 := .split 9 0x938191849084904184a091a440a1a0818031 1 10 (159067640473903) box17503_6_gram793 box17503_6_gram794
private theorem box17503_6_gram792_checked : box17503_6_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram790_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram792_run box17503_6_gram792_left_eq box17503_6_gram792_right_eq box17503_6_gram793_checked box17503_6_gram794_checked

def box17503_6_gram790 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram791 box17503_6_gram792
private theorem box17503_6_gram790_checked : box17503_6_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram789_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram790_run box17503_6_gram790_left_eq box17503_6_gram790_right_eq box17503_6_gram791_checked box17503_6_gram792_checked

private def box17503_6_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram789_right.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a082a0a250a310431050a890a440a1a081))).map Grid.toRows)
private def box17503_6_gram795_run0 : Option (Grid 11) := box17503_6_gram795_run0Rows.map Grid.ofRows
private theorem box17503_6_gram795_run0_eq : (box17503_6_gram789_right.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a082a0a250a310431050a890a440a1a081)) = box17503_6_gram795_run0 := by decide +kernel

private def box17503_6_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram795_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a0))).map Grid.toRows)
private def box17503_6_gram795_run8 : Option (Grid 11) := box17503_6_gram795_run8Rows.map Grid.ofRows
private theorem box17503_6_gram795_run8_eq : (box17503_6_gram795_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a0)) = box17503_6_gram795_run8 := by decide +kernel

private def box17503_6_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram795_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580431021a8a285))).map Grid.toRows)
private def box17503_6_gram795_run16 : Option (Grid 11) := box17503_6_gram795_run16Rows.map Grid.ofRows
private theorem box17503_6_gram795_run16_eq : (box17503_6_gram795_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580431021a8a285)) = box17503_6_gram795_run16 := by decide +kernel

private def box17503_6_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram795_run16.bind (run row17503Orientation.signs 3 0x809490528041))).map Grid.toRows)
private def box17503_6_gram795_run24 : Option (Grid 11) := box17503_6_gram795_run24Rows.map Grid.ofRows
private theorem box17503_6_gram795_run24_eq : (box17503_6_gram795_run16.bind (run row17503Orientation.signs 3 0x809490528041)) = box17503_6_gram795_run24 := by decide +kernel

private theorem box17503_6_gram795_run : box17503_6_gram789_right.bind (run row17503Orientation.signs 27 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a082a0a250a310431050a890a440a1a081) = box17503_6_gram795_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a082a0a250a310431050a890a440a1a081 box17503_6_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a0 box17503_6_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905280419231403132a021a09580431021a8a285 box17503_6_gram795_run16_eq (box17503_6_gram795_run24_eq)))

def box17503_6_gram795 : Tree 11 := .close 27 0x8094905280419231403132a021a09580431021a8a2859084403182a0a28593849184438184a082a0a250a310431050a890a440a1a081
private theorem box17503_6_gram795_checked : box17503_6_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram789_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram795_run (by decide +kernel)

def box17503_6_gram789 : Tree 11 := .split 0 0x0 8 10 (-70029626330935) box17503_6_gram790 box17503_6_gram795
private theorem box17503_6_gram789_checked : box17503_6_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram788_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram789_run box17503_6_gram789_left_eq box17503_6_gram789_right_eq box17503_6_gram790_checked box17503_6_gram795_checked

private def box17503_6_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram788_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_6_gram796_run0 : Option (Grid 11) := box17503_6_gram796_run0Rows.map Grid.ofRows
private theorem box17503_6_gram796_run0_eq : (box17503_6_gram788_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_6_gram796_run0 := by decide +kernel

private theorem box17503_6_gram796_run : box17503_6_gram788_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_6_gram796_run0 :=
  box17503_6_gram796_run0_eq

private def box17503_6_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram796_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram796_left : Option (Grid 11) := box17503_6_gram796_leftRows.map Grid.ofRows
private theorem box17503_6_gram796_left_eq : splitChild? row17503Orientation.signs box17503_6_gram796_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram796_left := by decide +kernel

private def box17503_6_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram796_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram796_right : Option (Grid 11) := box17503_6_gram796_rightRows.map Grid.ofRows
private theorem box17503_6_gram796_right_eq : splitChild? row17503Orientation.signs box17503_6_gram796_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram796_right := by decide +kernel

private theorem box17503_6_gram797_run : box17503_6_gram796_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram796_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram796_left

private def box17503_6_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram796_left 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram797_left : Option (Grid 11) := box17503_6_gram797_leftRows.map Grid.ofRows
private theorem box17503_6_gram797_left_eq : splitChild? row17503Orientation.signs box17503_6_gram796_left 0 0 1 8 (74008417333978) false = box17503_6_gram797_left := by decide +kernel

private def box17503_6_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram796_left 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram797_right : Option (Grid 11) := box17503_6_gram797_rightRows.map Grid.ofRows
private theorem box17503_6_gram797_right_eq : splitChild? row17503Orientation.signs box17503_6_gram796_left 0 0 1 8 (74008417333978) true = box17503_6_gram797_right := by decide +kernel

private def box17503_6_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram797_left.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250a310431050a840a1a081708187318031))).map Grid.toRows)
private def box17503_6_gram798_run0 : Option (Grid 11) := box17503_6_gram798_run0Rows.map Grid.ofRows
private theorem box17503_6_gram798_run0_eq : (box17503_6_gram797_left.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250a310431050a840a1a081708187318031)) = box17503_6_gram798_run0 := by decide +kernel

private def box17503_6_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram798_run0.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250))).map Grid.toRows)
private def box17503_6_gram798_run8 : Option (Grid 11) := box17503_6_gram798_run8Rows.map Grid.ofRows
private theorem box17503_6_gram798_run8_eq : (box17503_6_gram798_run0.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250)) = box17503_6_gram798_run8 := by decide +kernel

private def box17503_6_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram798_run8.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a2859384))).map Grid.toRows)
private def box17503_6_gram798_run16 : Option (Grid 11) := box17503_6_gram798_run16Rows.map Grid.ofRows
private theorem box17503_6_gram798_run16_eq : (box17503_6_gram798_run8.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a2859384)) = box17503_6_gram798_run16 := by decide +kernel

private def box17503_6_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram798_run16.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a34190418431))).map Grid.toRows)
private def box17503_6_gram798_run24 : Option (Grid 11) := box17503_6_gram798_run24Rows.map Grid.ofRows
private theorem box17503_6_gram798_run24_eq : (box17503_6_gram798_run16.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a34190418431)) = box17503_6_gram798_run24 := by decide +kernel

private def box17503_6_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram798_run24.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a981))).map Grid.toRows)
private def box17503_6_gram798_run32 : Option (Grid 11) := box17503_6_gram798_run32Rows.map Grid.ofRows
private theorem box17503_6_gram798_run32_eq : (box17503_6_gram798_run24.bind (run row17503Orientation.signs 8 0x907690a470a46084a943869260929062a9328291a981)) = box17503_6_gram798_run32 := by decide +kernel

private def box17503_6_gram798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram798_run32.bind (run row17503Orientation.signs 3 0x907690a470a4))).map Grid.toRows)
private def box17503_6_gram798_run40 : Option (Grid 11) := box17503_6_gram798_run40Rows.map Grid.ofRows
private theorem box17503_6_gram798_run40_eq : (box17503_6_gram798_run32.bind (run row17503Orientation.signs 3 0x907690a470a4)) = box17503_6_gram798_run40 := by decide +kernel

private theorem box17503_6_gram798_run : box17503_6_gram797_left.bind (run row17503Orientation.signs 43 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250a310431050a840a1a081708187318031) = box17503_6_gram798_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250a310431050a840a1a081708187318031 box17503_6_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250 box17503_6_gram798_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a2859384 box17503_6_gram798_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a34190418431 box17503_6_gram798_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x907690a470a46084a943869260929062a9328291a981 box17503_6_gram798_run32_eq (box17503_6_gram798_run40_eq)))))

def box17503_6_gram798 : Tree 11 := .close 43 0x907690a470a46084a943869260929062a9328291a98197819381928190819271a341904184319231403182a032a021a04310a28593849184605297814381408184a082a0a250a310431050a840a1a081708187318031
private theorem box17503_6_gram798_checked : box17503_6_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram797_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram798_run (by decide +kernel)

private def box17503_6_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram797_right.bind (run row17503Orientation.signs 8 0x91a4a980a285904182a0a25050a891a4a08140818031))).map Grid.toRows)
private def box17503_6_gram799_run0 : Option (Grid 11) := box17503_6_gram799_run0Rows.map Grid.ofRows
private theorem box17503_6_gram799_run0_eq : (box17503_6_gram797_right.bind (run row17503Orientation.signs 8 0x91a4a980a285904182a0a25050a891a4a08140818031)) = box17503_6_gram799_run0 := by decide +kernel

private def box17503_6_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram799_run0.bind (run row17503Orientation.signs 3 0x91a4a980a285))).map Grid.toRows)
private def box17503_6_gram799_run8 : Option (Grid 11) := box17503_6_gram799_run8Rows.map Grid.ofRows
private theorem box17503_6_gram799_run8_eq : (box17503_6_gram799_run0.bind (run row17503Orientation.signs 3 0x91a4a980a285)) = box17503_6_gram799_run8 := by decide +kernel

private theorem box17503_6_gram799_run : box17503_6_gram797_right.bind (run row17503Orientation.signs 11 0x91a4a980a285904182a0a25050a891a4a08140818031) = box17503_6_gram799_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a980a285904182a0a25050a891a4a08140818031 box17503_6_gram799_run0_eq (box17503_6_gram799_run8_eq)

private def box17503_6_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram799_run8 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram799_left : Option (Grid 11) := box17503_6_gram799_leftRows.map Grid.ofRows
private theorem box17503_6_gram799_left_eq : splitChild? row17503Orientation.signs box17503_6_gram799_run8 0 0 1 10 (184507073086180) false = box17503_6_gram799_left := by decide +kernel

private def box17503_6_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram799_run8 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram799_right : Option (Grid 11) := box17503_6_gram799_rightRows.map Grid.ofRows
private theorem box17503_6_gram799_right_eq : splitChild? row17503Orientation.signs box17503_6_gram799_run8 0 0 1 10 (184507073086180) true = box17503_6_gram799_right := by decide +kernel

private def box17503_6_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram799_left.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a28591849084904184a082a091a440a1a081))).map Grid.toRows)
private def box17503_6_gram800_run0 : Option (Grid 11) := box17503_6_gram800_run0Rows.map Grid.ofRows
private theorem box17503_6_gram800_run0_eq : (box17503_6_gram799_left.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a28591849084904184a082a091a440a1a081)) = box17503_6_gram800_run0 := by decide +kernel

private def box17503_6_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram800_run0.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a285))).map Grid.toRows)
private def box17503_6_gram800_run8 : Option (Grid 11) := box17503_6_gram800_run8Rows.map Grid.ofRows
private theorem box17503_6_gram800_run8_eq : (box17503_6_gram800_run0.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a285)) = box17503_6_gram800_run8 := by decide +kernel

private def box17503_6_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram800_run8.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_6_gram800_run16 : Option (Grid 11) := box17503_6_gram800_run16Rows.map Grid.ofRows
private theorem box17503_6_gram800_run16_eq : (box17503_6_gram800_run8.bind (run row17503Orientation.signs 1 0xa940)) = box17503_6_gram800_run16 := by decide +kernel

private theorem box17503_6_gram800_run : box17503_6_gram799_left.bind (run row17503Orientation.signs 17 0xa940a920905292a1908121a0a9809580a28591849084904184a082a091a440a1a081) = box17503_6_gram800_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa940a920905292a1908121a0a9809580a28591849084904184a082a091a440a1a081 box17503_6_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920905292a1908121a0a9809580a285 box17503_6_gram800_run8_eq (box17503_6_gram800_run16_eq))

def box17503_6_gram800 : Tree 11 := .close 17 0xa940a920905292a1908121a0a9809580a28591849084904184a082a091a440a1a081
private theorem box17503_6_gram800_checked : box17503_6_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram799_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram800_run (by decide +kernel)

private def box17503_6_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram799_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a981438184a082a0a310431091a440a1a981a041))).map Grid.toRows)
private def box17503_6_gram801_run0 : Option (Grid 11) := box17503_6_gram801_run0Rows.map Grid.ofRows
private theorem box17503_6_gram801_run0_eq : (box17503_6_gram799_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a981438184a082a0a310431091a440a1a981a041)) = box17503_6_gram801_run0 := by decide +kernel

private def box17503_6_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram801_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a9814381))).map Grid.toRows)
private def box17503_6_gram801_run8 : Option (Grid 11) := box17503_6_gram801_run8Rows.map Grid.ofRows
private theorem box17503_6_gram801_run8_eq : (box17503_6_gram801_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a9814381)) = box17503_6_gram801_run8 := by decide +kernel

private def box17503_6_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram801_run8.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980904191a4a980904191a4a9803210))).map Grid.toRows)
private def box17503_6_gram801_run16 : Option (Grid 11) := box17503_6_gram801_run16Rows.map Grid.ofRows
private theorem box17503_6_gram801_run16_eq : (box17503_6_gram801_run8.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980904191a4a980904191a4a9803210)) = box17503_6_gram801_run16 := by decide +kernel

private def box17503_6_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram801_run16.bind (run row17503Orientation.signs 4 0x91a4a980908191a4))).map Grid.toRows)
private def box17503_6_gram801_run24 : Option (Grid 11) := box17503_6_gram801_run24Rows.map Grid.ofRows
private theorem box17503_6_gram801_run24_eq : (box17503_6_gram801_run16.bind (run row17503Orientation.signs 4 0x91a4a980908191a4)) = box17503_6_gram801_run24 := by decide +kernel

private theorem box17503_6_gram801_run : box17503_6_gram799_right.bind (run row17503Orientation.signs 28 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a981438184a082a0a310431091a440a1a981a041) = box17503_6_gram801_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a981438184a082a0a310431091a440a1a981a041 box17503_6_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a9814381 box17503_6_gram801_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a980908191a4a980904191a4a980904191a4a9803210 box17503_6_gram801_run16_eq (box17503_6_gram801_run24_eq)))

private def box17503_6_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram801_run24 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram801_left : Option (Grid 11) := box17503_6_gram801_leftRows.map Grid.ofRows
private theorem box17503_6_gram801_left_eq : splitChild? row17503Orientation.signs box17503_6_gram801_run24 0 0 8 10 (-82749342637074) false = box17503_6_gram801_left := by decide +kernel

private def box17503_6_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram801_run24 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram801_right : Option (Grid 11) := box17503_6_gram801_rightRows.map Grid.ofRows
private theorem box17503_6_gram801_right_eq : splitChild? row17503Orientation.signs box17503_6_gram801_run24 0 0 8 10 (-82749342637074) true = box17503_6_gram801_right := by decide +kernel

private def box17503_6_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram801_left.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a943938121a082a5a28591a4a9439381a9809580))).map Grid.toRows)
private def box17503_6_gram802_run0 : Option (Grid 11) := box17503_6_gram802_run0Rows.map Grid.ofRows
private theorem box17503_6_gram802_run0_eq : (box17503_6_gram801_left.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a943938121a082a5a28591a4a9439381a9809580)) = box17503_6_gram802_run0 := by decide +kernel

private def box17503_6_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram802_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a9439381))).map Grid.toRows)
private def box17503_6_gram802_run8 : Option (Grid 11) := box17503_6_gram802_run8Rows.map Grid.ofRows
private theorem box17503_6_gram802_run8_eq : (box17503_6_gram802_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a9439381)) = box17503_6_gram802_run8 := by decide +kernel

private def box17503_6_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram802_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a92092a3a94393a29052))).map Grid.toRows)
private def box17503_6_gram802_run16 : Option (Grid 11) := box17503_6_gram802_run16Rows.map Grid.ofRows
private theorem box17503_6_gram802_run16_eq : (box17503_6_gram802_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a92092a3a94393a29052)) = box17503_6_gram802_run16 := by decide +kernel

private def box17503_6_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram802_run16.bind (run row17503Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box17503_6_gram802_run24 : Option (Grid 11) := box17503_6_gram802_run24Rows.map Grid.ofRows
private theorem box17503_6_gram802_run24_eq : (box17503_6_gram802_run16.bind (run row17503Orientation.signs 2 0xa941a921)) = box17503_6_gram802_run24 := by decide +kernel

private theorem box17503_6_gram802_run : box17503_6_gram801_left.bind (run row17503Orientation.signs 26 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a943938121a082a5a28591a4a9439381a9809580) = box17503_6_gram802_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a943938121a082a5a28591a4a9439381a9809580 box17503_6_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a9439381 box17503_6_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa941a921918091a49052a92092a3a94393a29052 box17503_6_gram802_run16_eq (box17503_6_gram802_run24_eq)))

def box17503_6_gram802 : Tree 11 := .close 26 0xa941a921918091a49052a92092a3a94393a29052938190813210a28591a492a3a943938121a082a5a28591a4a9439381a9809580
private theorem box17503_6_gram802_checked : box17503_6_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram801_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram802_run (by decide +kernel)

private def box17503_6_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram801_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a920a285918492a3a94393814381908184a082a032a021a09580a310a081))).map Grid.toRows)
private def box17503_6_gram803_run0 : Option (Grid 11) := box17503_6_gram803_run0Rows.map Grid.ofRows
private theorem box17503_6_gram803_run0_eq : (box17503_6_gram801_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a920a285918492a3a94393814381908184a082a032a021a09580a310a081)) = box17503_6_gram803_run0 := by decide +kernel

private def box17503_6_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram803_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a920a285918492a3a94393814381))).map Grid.toRows)
private def box17503_6_gram803_run8 : Option (Grid 11) := box17503_6_gram803_run8Rows.map Grid.ofRows
private theorem box17503_6_gram803_run8_eq : (box17503_6_gram803_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a920a285918492a3a94393814381)) = box17503_6_gram803_run8 := by decide +kernel

private def box17503_6_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram803_run8.bind (run row17503Orientation.signs 3 0x90a2905292a1))).map Grid.toRows)
private def box17503_6_gram803_run16 : Option (Grid 11) := box17503_6_gram803_run16Rows.map Grid.ofRows
private theorem box17503_6_gram803_run16_eq : (box17503_6_gram803_run8.bind (run row17503Orientation.signs 3 0x90a2905292a1)) = box17503_6_gram803_run16 := by decide +kernel

private theorem box17503_6_gram803_run : box17503_6_gram801_right.bind (run row17503Orientation.signs 19 0x90a2905292a19081a920a285918492a3a94393814381908184a082a032a021a09580a310a081) = box17503_6_gram803_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2905292a19081a920a285918492a3a94393814381908184a082a032a021a09580a310a081 box17503_6_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2905292a19081a920a285918492a3a94393814381 box17503_6_gram803_run8_eq (box17503_6_gram803_run16_eq))

def box17503_6_gram803 : Tree 11 := .close 19 0x90a2905292a19081a920a285918492a3a94393814381908184a082a032a021a09580a310a081
private theorem box17503_6_gram803_checked : box17503_6_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram801_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram803_run (by decide +kernel)

def box17503_6_gram801 : Tree 11 := .split 28 0x91a4a980908191a4a980904191a4a980904191a4a98032109062904121a0a28591a46052a981438184a082a0a310431091a440a1a981a041 8 10 (-82749342637074) box17503_6_gram802 box17503_6_gram803
private theorem box17503_6_gram801_checked : box17503_6_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram799_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram801_run box17503_6_gram801_left_eq box17503_6_gram801_right_eq box17503_6_gram802_checked box17503_6_gram803_checked

def box17503_6_gram799 : Tree 11 := .split 11 0x91a4a980a285904182a0a25050a891a4a08140818031 1 10 (184507073086180) box17503_6_gram800 box17503_6_gram801
private theorem box17503_6_gram799_checked : box17503_6_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram797_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram799_run box17503_6_gram799_left_eq box17503_6_gram799_right_eq box17503_6_gram800_checked box17503_6_gram801_checked

def box17503_6_gram797 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram798 box17503_6_gram799
private theorem box17503_6_gram797_checked : box17503_6_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram796_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram797_run box17503_6_gram797_left_eq box17503_6_gram797_right_eq box17503_6_gram798_checked box17503_6_gram799_checked

private def box17503_6_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram796_right.bind (run row17503Orientation.signs 8 0x40314310a2859041403182a0a2859184438184a082a0431040a1a081))).map Grid.toRows)
private def box17503_6_gram804_run0 : Option (Grid 11) := box17503_6_gram804_run0Rows.map Grid.ofRows
private theorem box17503_6_gram804_run0_eq : (box17503_6_gram796_right.bind (run row17503Orientation.signs 8 0x40314310a2859041403182a0a2859184438184a082a0431040a1a081)) = box17503_6_gram804_run0 := by decide +kernel

private def box17503_6_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram804_run0.bind (run row17503Orientation.signs 6 0x40314310a2859041403182a0))).map Grid.toRows)
private def box17503_6_gram804_run8 : Option (Grid 11) := box17503_6_gram804_run8Rows.map Grid.ofRows
private theorem box17503_6_gram804_run8_eq : (box17503_6_gram804_run0.bind (run row17503Orientation.signs 6 0x40314310a2859041403182a0)) = box17503_6_gram804_run8 := by decide +kernel

private theorem box17503_6_gram804_run : box17503_6_gram796_right.bind (run row17503Orientation.signs 14 0x40314310a2859041403182a0a2859184438184a082a0431040a1a081) = box17503_6_gram804_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40314310a2859041403182a0a2859184438184a082a0431040a1a081 box17503_6_gram804_run0_eq (box17503_6_gram804_run8_eq)

private def box17503_6_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram804_run8 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram804_left : Option (Grid 11) := box17503_6_gram804_leftRows.map Grid.ofRows
private theorem box17503_6_gram804_left_eq : splitChild? row17503Orientation.signs box17503_6_gram804_run8 0 0 1 8 (74008417333978) false = box17503_6_gram804_left := by decide +kernel

private def box17503_6_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram804_run8 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram804_right : Option (Grid 11) := box17503_6_gram804_rightRows.map Grid.ofRows
private theorem box17503_6_gram804_right_eq : splitChild? row17503Orientation.signs box17503_6_gram804_run8 0 0 1 8 (74008417333978) true = box17503_6_gram804_right := by decide +kernel

private def box17503_6_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram804_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081))).map Grid.toRows)
private def box17503_6_gram805_run0 : Option (Grid 11) := box17503_6_gram805_run0Rows.map Grid.ofRows
private theorem box17503_6_gram805_run0_eq : (box17503_6_gram804_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081)) = box17503_6_gram805_run0 := by decide +kernel

private theorem box17503_6_gram805_run : box17503_6_gram804_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081) = box17503_6_gram805_run0 :=
  box17503_6_gram805_run0_eq

def box17503_6_gram805 : Tree 11 := .close 5 0x8041403184a04381a081
private theorem box17503_6_gram805_checked : box17503_6_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram804_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram805_run (by decide +kernel)

private def box17503_6_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram804_right.bind (run row17503Orientation.signs 8 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a0958050a891844381a0819081843180314310))).map Grid.toRows)
private def box17503_6_gram806_run0 : Option (Grid 11) := box17503_6_gram806_run0Rows.map Grid.ofRows
private theorem box17503_6_gram806_run0_eq : (box17503_6_gram804_right.bind (run row17503Orientation.signs 8 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a0958050a891844381a0819081843180314310)) = box17503_6_gram806_run0 := by decide +kernel

private def box17503_6_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram806_run0.bind (run row17503Orientation.signs 8 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a09580))).map Grid.toRows)
private def box17503_6_gram806_run8 : Option (Grid 11) := box17503_6_gram806_run8Rows.map Grid.ofRows
private theorem box17503_6_gram806_run8_eq : (box17503_6_gram806_run0.bind (run row17503Orientation.signs 8 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a09580)) = box17503_6_gram806_run8 := by decide +kernel

private def box17503_6_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram806_run8.bind (run row17503Orientation.signs 8 0x8094905284319231403121a0a2404310321042982198a28592859184))).map Grid.toRows)
private def box17503_6_gram806_run16 : Option (Grid 11) := box17503_6_gram806_run16Rows.map Grid.ofRows
private theorem box17503_6_gram806_run16_eq : (box17503_6_gram806_run8.bind (run row17503Orientation.signs 8 0x8094905284319231403121a0a2404310321042982198a28592859184)) = box17503_6_gram806_run16 := by decide +kernel

private def box17503_6_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram806_run16.bind (run row17503Orientation.signs 6 0x8094905284319231403121a0))).map Grid.toRows)
private def box17503_6_gram806_run24 : Option (Grid 11) := box17503_6_gram806_run24Rows.map Grid.ofRows
private theorem box17503_6_gram806_run24_eq : (box17503_6_gram806_run16.bind (run row17503Orientation.signs 6 0x8094905284319231403121a0)) = box17503_6_gram806_run24 := by decide +kernel

private theorem box17503_6_gram806_run : box17503_6_gram804_right.bind (run row17503Orientation.signs 30 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a0958050a891844381a0819081843180314310) = box17503_6_gram806_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a0958050a891844381a0819081843180314310 box17503_6_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a09580 box17503_6_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905284319231403121a0a2404310321042982198a28592859184 box17503_6_gram806_run16_eq (box17503_6_gram806_run24_eq)))

def box17503_6_gram806 : Tree 11 := .close 30 0x8094905284319231403121a0a2404310321042982198a2859285918493814381403184a082a042a021a0958050a891844381a0819081843180314310
private theorem box17503_6_gram806_checked : box17503_6_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram804_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram806_run (by decide +kernel)

def box17503_6_gram804 : Tree 11 := .split 14 0x40314310a2859041403182a0a2859184438184a082a0431040a1a081 1 8 (74008417333978) box17503_6_gram805 box17503_6_gram806
private theorem box17503_6_gram804_checked : box17503_6_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram796_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram804_run box17503_6_gram804_left_eq box17503_6_gram804_right_eq box17503_6_gram805_checked box17503_6_gram806_checked

def box17503_6_gram796 : Tree 11 := .split 2 0xa041a031 8 10 (-70029626330935) box17503_6_gram797 box17503_6_gram804
private theorem box17503_6_gram796_checked : box17503_6_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram788_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram796_run box17503_6_gram796_left_eq box17503_6_gram796_right_eq box17503_6_gram797_checked box17503_6_gram804_checked

def box17503_6_gram788 : Tree 11 := .split 1 0x8031 1 10 (171787356780042) box17503_6_gram789 box17503_6_gram796
private theorem box17503_6_gram788_checked : box17503_6_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram786_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram788_run box17503_6_gram788_left_eq box17503_6_gram788_right_eq box17503_6_gram789_checked box17503_6_gram796_checked

def box17503_6_gram786 : Tree 11 := .split 0 0x0 1 8 (49364742922310) box17503_6_gram787 box17503_6_gram788
private theorem box17503_6_gram786_checked : box17503_6_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram785_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram786_run box17503_6_gram786_left_eq box17503_6_gram786_right_eq box17503_6_gram787_checked box17503_6_gram788_checked

private theorem box17503_6_gram807_run : box17503_6_gram785_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram785_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram785_right

private def box17503_6_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram785_right 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram807_left : Option (Grid 11) := box17503_6_gram807_leftRows.map Grid.ofRows
private theorem box17503_6_gram807_left_eq : splitChild? row17503Orientation.signs box17503_6_gram785_right 0 0 1 8 (49364742922310) false = box17503_6_gram807_left := by decide +kernel

private def box17503_6_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram785_right 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram807_right : Option (Grid 11) := box17503_6_gram807_rightRows.map Grid.ofRows
private theorem box17503_6_gram807_right_eq : splitChild? row17503Orientation.signs box17503_6_gram785_right 0 0 1 8 (49364742922310) true = box17503_6_gram807_right := by decide +kernel

private def box17503_6_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram807_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_6_gram808_run0 : Option (Grid 11) := box17503_6_gram808_run0Rows.map Grid.ofRows
private theorem box17503_6_gram808_run0_eq : (box17503_6_gram807_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_6_gram808_run0 := by decide +kernel

private theorem box17503_6_gram808_run : box17503_6_gram807_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_6_gram808_run0 :=
  box17503_6_gram808_run0_eq

def box17503_6_gram808 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_6_gram808_checked : box17503_6_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram808_run (by decide +kernel)

private def box17503_6_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram807_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a043104381408184a040a1a081a0838031))).map Grid.toRows)
private def box17503_6_gram809_run0 : Option (Grid 11) := box17503_6_gram809_run0Rows.map Grid.ofRows
private theorem box17503_6_gram809_run0_eq : (box17503_6_gram807_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a043104381408184a040a1a081a0838031)) = box17503_6_gram809_run0 := by decide +kernel

private def box17503_6_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram809_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a0))).map Grid.toRows)
private def box17503_6_gram809_run8 : Option (Grid 11) := box17503_6_gram809_run8Rows.map Grid.ofRows
private theorem box17503_6_gram809_run8_eq : (box17503_6_gram809_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a0)) = box17503_6_gram809_run8 := by decide +kernel

private def box17503_6_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram809_run8.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a1404310))).map Grid.toRows)
private def box17503_6_gram809_run16 : Option (Grid 11) := box17503_6_gram809_run16Rows.map Grid.ofRows
private theorem box17503_6_gram809_run16_eq : (box17503_6_gram809_run8.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a1404310)) = box17503_6_gram809_run16 := by decide +kernel

private def box17503_6_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram809_run16.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a1409384918490848143))).map Grid.toRows)
private def box17503_6_gram809_run24 : Option (Grid 11) := box17503_6_gram809_run24Rows.map Grid.ofRows
private theorem box17503_6_gram809_run24_eq : (box17503_6_gram809_run16.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a1409384918490848143)) = box17503_6_gram809_run24 := by decide +kernel

private def box17503_6_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram809_run24.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a04180414031))).map Grid.toRows)
private def box17503_6_gram809_run32 : Option (Grid 11) := box17503_6_gram809_run32Rows.map Grid.ofRows
private theorem box17503_6_gram809_run32_eq : (box17503_6_gram809_run24.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a8a081a341a04180414031)) = box17503_6_gram809_run32 := by decide +kernel

private def box17503_6_gram809_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram809_run32.bind (run row17503Orientation.signs 3 0x9052923132a0))).map Grid.toRows)
private def box17503_6_gram809_run40 : Option (Grid 11) := box17503_6_gram809_run40Rows.map Grid.ofRows
private theorem box17503_6_gram809_run40_eq : (box17503_6_gram809_run32.bind (run row17503Orientation.signs 3 0x9052923132a0)) = box17503_6_gram809_run40 := by decide +kernel

private theorem box17503_6_gram809_run : box17503_6_gram807_right.bind (run row17503Orientation.signs 43 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a043104381408184a040a1a081a0838031) = box17503_6_gram809_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a043104381408184a040a1a081a0838031 box17503_6_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a0 box17503_6_gram809_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a1404310 box17503_6_gram809_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a1409384918490848143 box17503_6_gram809_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9052923132a09580a25050a8a081a341a04180414031 box17503_6_gram809_run32_eq (box17503_6_gram809_run40_eq)))))

def box17503_6_gram809 : Tree 11 := .close 43 0x9052923132a09580a25050a8a081a341a0418041403184a0a180a840a14093849184908481434381a08180418431403184a0a14043108041403184a0431043819041403184a043104381408184a040a1a081a0838031
private theorem box17503_6_gram809_checked : box17503_6_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram807_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram809_run (by decide +kernel)

def box17503_6_gram807 : Tree 11 := .split 0 0x0 1 8 (49364742922310) box17503_6_gram808 box17503_6_gram809
private theorem box17503_6_gram807_checked : box17503_6_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram785_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram807_run box17503_6_gram807_left_eq box17503_6_gram807_right_eq box17503_6_gram808_checked box17503_6_gram809_checked

def box17503_6_gram785 : Tree 11 := .split 1 0xa041 8 10 (-44590193718658) box17503_6_gram786 box17503_6_gram807
private theorem box17503_6_gram785_checked : box17503_6_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram769_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram785_run box17503_6_gram785_left_eq box17503_6_gram785_right_eq box17503_6_gram786_checked box17503_6_gram807_checked

def box17503_6_gram769 : Tree 11 := .split 1 0x8731 1 10 (146347924167765) box17503_6_gram770 box17503_6_gram785
theorem box17503_6_gram769_checked : box17503_6_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram768_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram769_run box17503_6_gram769_left_eq box17503_6_gram769_right_eq box17503_6_gram770_checked box17503_6_gram785_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
