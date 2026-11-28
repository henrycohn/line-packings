module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1064_run : box17503_8_gram1063_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1063_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1063_left

private def box17503_8_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1063_left 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1064_left : Option (Grid 11) := box17503_8_gram1064_leftRows.map Grid.ofRows
private theorem box17503_8_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1063_left 0 0 1 10 (134972278045933) false = box17503_8_gram1064_left := by decide +kernel

private def box17503_8_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1063_left 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1064_right : Option (Grid 11) := box17503_8_gram1064_rightRows.map Grid.ofRows
private theorem box17503_8_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1063_left 0 0 1 10 (134972278045933) true = box17503_8_gram1064_right := by decide +kernel

private theorem box17503_8_gram1065_run : box17503_8_gram1064_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1064_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1064_left

private def box17503_8_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1064_left 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1065_left : Option (Grid 11) := box17503_8_gram1065_leftRows.map Grid.ofRows
private theorem box17503_8_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1064_left 0 0 8 10 (-84480884863233) false = box17503_8_gram1065_left := by decide +kernel

private def box17503_8_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1064_left 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1065_right : Option (Grid 11) := box17503_8_gram1065_rightRows.map Grid.ofRows
private theorem box17503_8_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1064_left 0 0 8 10 (-84480884863233) true = box17503_8_gram1065_right := by decide +kernel

private def box17503_8_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1065_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_8_gram1066_run0 : Option (Grid 11) := box17503_8_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1066_run0_eq : (box17503_8_gram1065_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_8_gram1066_run0 := by decide +kernel

private theorem box17503_8_gram1066_run : box17503_8_gram1065_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_8_gram1066_run0 :=
  box17503_8_gram1066_run0_eq

private def box17503_8_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1066_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1066_left : Option (Grid 11) := box17503_8_gram1066_leftRows.map Grid.ofRows
private theorem box17503_8_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1066_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1066_left := by decide +kernel

private def box17503_8_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1066_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1066_right : Option (Grid 11) := box17503_8_gram1066_rightRows.map Grid.ofRows
private theorem box17503_8_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1066_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1066_right := by decide +kernel

private def box17503_8_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1066_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1067_run0 : Option (Grid 11) := box17503_8_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1067_run0_eq : (box17503_8_gram1066_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_8_gram1067_run0 := by decide +kernel

private def box17503_8_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1067_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a2512150))).map Grid.toRows)
private def box17503_8_gram1067_run8 : Option (Grid 11) := box17503_8_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1067_run8_eq : (box17503_8_gram1067_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a2512150)) = box17503_8_gram1067_run8 := by decide +kernel

private def box17503_8_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1067_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a94382a0))).map Grid.toRows)
private def box17503_8_gram1067_run16 : Option (Grid 11) := box17503_8_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1067_run16_eq : (box17503_8_gram1067_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a94382a0)) = box17503_8_gram1067_run16 := by decide +kernel

private theorem box17503_8_gram1067_run : box17503_8_gram1066_left.bind (run row17503Orientation.signs 24 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_8_gram1067_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a251215053a851a850a8918484a1a381a0818031 box17503_8_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a2512150 box17503_8_gram1067_run8_eq (box17503_8_gram1067_run16_eq))

def box17503_8_gram1067 : Tree 11 := .close 24 0x809490a2905292a121a0a285a94382a0a985954354a1938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1067_checked : box17503_8_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1066_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1067_run (by decide +kernel)

private def box17503_8_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1066_right.bind (run row17503Orientation.signs 8 0xa28582a0a985954354a193814381a081a251a031903153a891a851a884a1a38193818031))).map Grid.toRows)
private def box17503_8_gram1068_run0 : Option (Grid 11) := box17503_8_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1068_run0_eq : (box17503_8_gram1066_right.bind (run row17503Orientation.signs 8 0xa28582a0a985954354a193814381a081a251a031903153a891a851a884a1a38193818031)) = box17503_8_gram1068_run0 := by decide +kernel

private def box17503_8_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1068_run0.bind (run row17503Orientation.signs 8 0xa28582a0a985954354a193814381a081a251a031))).map Grid.toRows)
private def box17503_8_gram1068_run8 : Option (Grid 11) := box17503_8_gram1068_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1068_run8_eq : (box17503_8_gram1068_run0.bind (run row17503Orientation.signs 8 0xa28582a0a985954354a193814381a081a251a031)) = box17503_8_gram1068_run8 := by decide +kernel

private def box17503_8_gram1068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1068_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_8_gram1068_run16 : Option (Grid 11) := box17503_8_gram1068_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1068_run16_eq : (box17503_8_gram1068_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_8_gram1068_run16 := by decide +kernel

private theorem box17503_8_gram1068_run : box17503_8_gram1066_right.bind (run row17503Orientation.signs 18 0xa28582a0a985954354a193814381a081a251a031903153a891a851a884a1a38193818031) = box17503_8_gram1068_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a985954354a193814381a081a251a031903153a891a851a884a1a38193818031 box17503_8_gram1068_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a985954354a193814381a081a251a031 box17503_8_gram1068_run8_eq (box17503_8_gram1068_run16_eq))

private def box17503_8_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1068_run16 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1068_left : Option (Grid 11) := box17503_8_gram1068_leftRows.map Grid.ofRows
private theorem box17503_8_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1068_run16 0 0 1 10 (128660853898095) false = box17503_8_gram1068_left := by decide +kernel

private def box17503_8_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1068_run16 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1068_right : Option (Grid 11) := box17503_8_gram1068_rightRows.map Grid.ofRows
private theorem box17503_8_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1068_run16 0 0 1 10 (128660853898095) true = box17503_8_gram1068_right := by decide +kernel

private def box17503_8_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1068_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180905292a121a0a285a943438182a050a8908484a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1069_run0 : Option (Grid 11) := box17503_8_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1069_run0_eq : (box17503_8_gram1068_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180905292a121a0a285a943438182a050a8908484a140a1a381a081)) = box17503_8_gram1069_run0 := by decide +kernel

private def box17503_8_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1069_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180905292a121a0a285a943))).map Grid.toRows)
private def box17503_8_gram1069_run8 : Option (Grid 11) := box17503_8_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1069_run8_eq : (box17503_8_gram1069_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180905292a121a0a285a943)) = box17503_8_gram1069_run8 := by decide +kernel

private def box17503_8_gram1069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1069_run8.bind (run row17503Orientation.signs 4 0x4098809490a29052))).map Grid.toRows)
private def box17503_8_gram1069_run16 : Option (Grid 11) := box17503_8_gram1069_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1069_run16_eq : (box17503_8_gram1069_run8.bind (run row17503Orientation.signs 4 0x4098809490a29052)) = box17503_8_gram1069_run16 := by decide +kernel

private theorem box17503_8_gram1069_run : box17503_8_gram1068_left.bind (run row17503Orientation.signs 20 0x4098809490a2905292a1a9419180905292a121a0a285a943438182a050a8908484a140a1a381a081) = box17503_8_gram1069_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098809490a2905292a1a9419180905292a121a0a285a943438182a050a8908484a140a1a381a081 box17503_8_gram1069_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a2905292a1a9419180905292a121a0a285a943 box17503_8_gram1069_run8_eq (box17503_8_gram1069_run16_eq))

def box17503_8_gram1069 : Tree 11 := .close 20 0x4098809490a2905292a1a9419180905292a121a0a285a943438182a050a8908484a140a1a381a081
private theorem box17503_8_gram1069_checked : box17503_8_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1068_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1069_run (by decide +kernel)

private def box17503_8_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1068_right.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a891a851a850a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_8_gram1070_run0 : Option (Grid 11) := box17503_8_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run0_eq : (box17503_8_gram1068_right.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a891a851a850a891a4a94384a1a381a081)) = box17503_8_gram1070_run0 := by decide +kernel

private def box17503_8_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run0.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a8))).map Grid.toRows)
private def box17503_8_gram1070_run8 : Option (Grid 11) := box17503_8_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run8_eq : (box17503_8_gram1070_run0.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a8)) = box17503_8_gram1070_run8 := by decide +kernel

private def box17503_8_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run8.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a9439052))).map Grid.toRows)
private def box17503_8_gram1070_run16 : Option (Grid 11) := box17503_8_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run16_eq : (box17503_8_gram1070_run8.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a9439052)) = box17503_8_gram1070_run16 := by decide +kernel

private def box17503_8_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run16.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a1))).map Grid.toRows)
private def box17503_8_gram1070_run24 : Option (Grid 11) := box17503_8_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run24_eq : (box17503_8_gram1070_run16.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a1)) = box17503_8_gram1070_run24 := by decide +kernel

private def box17503_8_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run24.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a941918021303210))).map Grid.toRows)
private def box17503_8_gram1070_run32 : Option (Grid 11) := box17503_8_gram1070_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run32_eq : (box17503_8_gram1070_run24.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a941918021303210)) = box17503_8_gram1070_run32 := by decide +kernel

private def box17503_8_gram1070_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run32.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a85198))).map Grid.toRows)
private def box17503_8_gram1070_run40 : Option (Grid 11) := box17503_8_gram1070_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run40_eq : (box17503_8_gram1070_run32.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a85198)) = box17503_8_gram1070_run40 := by decide +kernel

private def box17503_8_gram1070_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run40.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280))).map Grid.toRows)
private def box17503_8_gram1070_run48 : Option (Grid 11) := box17503_8_gram1070_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run48_eq : (box17503_8_gram1070_run40.bind (run row17503Orientation.signs 8 0x9762973292a172a1a2917261a251a921a280)) = box17503_8_gram1070_run48 := by decide +kernel

private def box17503_8_gram1070_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1070_run48.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_8_gram1070_run56 : Option (Grid 11) := box17503_8_gram1070_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1070_run56_eq : (box17503_8_gram1070_run48.bind (run row17503Orientation.signs 1 0x9762)) = box17503_8_gram1070_run56 := by decide +kernel

private theorem box17503_8_gram1070_run : box17503_8_gram1068_right.bind (run row17503Orientation.signs 57 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a891a851a850a891a4a94384a1a381a081) = box17503_8_gram1070_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a891a851a850a891a4a94384a1a381a081 box17503_8_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a8 box17503_8_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a9439052 box17503_8_gram1070_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a1 box17503_8_gram1070_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a941918021303210 box17503_8_gram1070_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a85198 box17503_8_gram1070_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x9762973292a172a1a2917261a251a921a280 box17503_8_gram1070_run48_eq (box17503_8_gram1070_run56_eq)))))))

def box17503_8_gram1070 : Tree 11 := .close 57 0x9762973292a172a1a2917261a251a921a280918021306120321082a932a993a851986194905292a1a251a94191802130321064a995a832a8729682959052605292a19081a251a94121a0918095a8a943905292a143819081a25182a021a095a893a891a851a850a891a4a94384a1a381a081
private theorem box17503_8_gram1070_checked : box17503_8_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1068_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1070_run (by decide +kernel)

def box17503_8_gram1068 : Tree 11 := .split 18 0xa28582a0a985954354a193814381a081a251a031903153a891a851a884a1a38193818031 1 10 (128660853898095) box17503_8_gram1069 box17503_8_gram1070
private theorem box17503_8_gram1068_checked : box17503_8_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1066_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1068_run box17503_8_gram1068_left_eq box17503_8_gram1068_right_eq box17503_8_gram1069_checked box17503_8_gram1070_checked

def box17503_8_gram1066 : Tree 11 := .split 1 0x91a8 1 8 (161374410411196) box17503_8_gram1067 box17503_8_gram1068
private theorem box17503_8_gram1066_checked : box17503_8_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1065_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1066_run box17503_8_gram1066_left_eq box17503_8_gram1066_right_eq box17503_8_gram1067_checked box17503_8_gram1068_checked

private def box17503_8_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1065_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_8_gram1071_run0 : Option (Grid 11) := box17503_8_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1071_run0_eq : (box17503_8_gram1065_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_8_gram1071_run0 := by decide +kernel

private theorem box17503_8_gram1071_run : box17503_8_gram1065_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_8_gram1071_run0 :=
  box17503_8_gram1071_run0_eq

private def box17503_8_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1071_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1071_left : Option (Grid 11) := box17503_8_gram1071_leftRows.map Grid.ofRows
private theorem box17503_8_gram1071_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1071_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1071_left := by decide +kernel

private def box17503_8_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1071_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1071_right : Option (Grid 11) := box17503_8_gram1071_rightRows.map Grid.ofRows
private theorem box17503_8_gram1071_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1071_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1071_right := by decide +kernel

private def box17503_8_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1071_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1072_run0 : Option (Grid 11) := box17503_8_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1072_run0_eq : (box17503_8_gram1071_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_8_gram1072_run0 := by decide +kernel

private def box17503_8_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1072_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_8_gram1072_run8 : Option (Grid 11) := box17503_8_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1072_run8_eq : (box17503_8_gram1072_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a981938143814081)) = box17503_8_gram1072_run8 := by decide +kernel

private def box17503_8_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1072_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a285))).map Grid.toRows)
private def box17503_8_gram1072_run16 : Option (Grid 11) := box17503_8_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1072_run16_eq : (box17503_8_gram1072_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a285)) = box17503_8_gram1072_run16 := by decide +kernel

private def box17503_8_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1072_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a920))).map Grid.toRows)
private def box17503_8_gram1072_run24 : Option (Grid 11) := box17503_8_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1072_run24_eq : (box17503_8_gram1072_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a1a041a940a920)) = box17503_8_gram1072_run24 := by decide +kernel

private theorem box17503_8_gram1072_run : box17503_8_gram1071_left.bind (run row17503Orientation.signs 32 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_8_gram1072_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_8_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a981938143814081 box17503_8_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a285 box17503_8_gram1072_run16_eq (box17503_8_gram1072_run24_eq)))

def box17503_8_gram1072 : Tree 11 := .close 32 0x90a2a092905292a190a1a041a940a9204098a28591a2905292a182a021a0a2859084a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_8_gram1072_checked : box17503_8_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1071_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1072_run (by decide +kernel)

private def box17503_8_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1071_right.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1073_run0 : Option (Grid 11) := box17503_8_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1073_run0_eq : (box17503_8_gram1071_right.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031)) = box17503_8_gram1073_run0 := by decide +kernel

private def box17503_8_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1073_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a0))).map Grid.toRows)
private def box17503_8_gram1073_run8 : Option (Grid 11) := box17503_8_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1073_run8_eq : (box17503_8_gram1073_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a0)) = box17503_8_gram1073_run8 := by decide +kernel

private def box17503_8_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1073_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8))).map Grid.toRows)
private def box17503_8_gram1073_run16 : Option (Grid 11) := box17503_8_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1073_run16_eq : (box17503_8_gram1073_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8)) = box17503_8_gram1073_run16 := by decide +kernel

private def box17503_8_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1073_run16.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052))).map Grid.toRows)
private def box17503_8_gram1073_run24 : Option (Grid 11) := box17503_8_gram1073_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1073_run24_eq : (box17503_8_gram1073_run16.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052)) = box17503_8_gram1073_run24 := by decide +kernel

private def box17503_8_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1073_run24.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084))).map Grid.toRows)
private def box17503_8_gram1073_run32 : Option (Grid 11) := box17503_8_gram1073_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1073_run32_eq : (box17503_8_gram1073_run24.bind (run row17503Orientation.signs 8 0x809490a292a1a941918091a2905292a191849084)) = box17503_8_gram1073_run32 := by decide +kernel

private def box17503_8_gram1073_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1073_run32.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_8_gram1073_run40 : Option (Grid 11) := box17503_8_gram1073_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1073_run40_eq : (box17503_8_gram1073_run32.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_8_gram1073_run40 := by decide +kernel

private theorem box17503_8_gram1073_run : box17503_8_gram1071_right.bind (run row17503Orientation.signs 42 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031) = box17503_8_gram1073_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031 box17503_8_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a0 box17503_8_gram1073_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8 box17503_8_gram1073_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052 box17503_8_gram1073_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a292a1a941918091a2905292a191849084 box17503_8_gram1073_run32_eq (box17503_8_gram1073_run40_eq)))))

def box17503_8_gram1073 : Tree 11 := .close 42 0x809490a292a1a941918091a2905292a191849084a94391a24381408184904098a9439052928521a095a893a8a285a94382a093a8a285a943954354a193814381a94182a053a891a850a884a140a1a381a0818031
private theorem box17503_8_gram1073_checked : box17503_8_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1071_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1073_run (by decide +kernel)

def box17503_8_gram1071 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (161374410411196) box17503_8_gram1072 box17503_8_gram1073
private theorem box17503_8_gram1071_checked : box17503_8_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1065_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1071_run box17503_8_gram1071_left_eq box17503_8_gram1071_right_eq box17503_8_gram1072_checked box17503_8_gram1073_checked

def box17503_8_gram1065 : Tree 11 := .split 0 0x0 8 10 (-84480884863233) box17503_8_gram1066 box17503_8_gram1071
private theorem box17503_8_gram1065_checked : box17503_8_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1064_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1065_run box17503_8_gram1065_left_eq box17503_8_gram1065_right_eq box17503_8_gram1066_checked box17503_8_gram1071_checked

private def box17503_8_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1064_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_8_gram1074_run0 : Option (Grid 11) := box17503_8_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1074_run0_eq : (box17503_8_gram1064_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram1074_run0 := by decide +kernel

private theorem box17503_8_gram1074_run : box17503_8_gram1064_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram1074_run0 :=
  box17503_8_gram1074_run0_eq

private def box17503_8_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1074_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1074_left : Option (Grid 11) := box17503_8_gram1074_leftRows.map Grid.ofRows
private theorem box17503_8_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1074_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1074_left := by decide +kernel

private def box17503_8_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1074_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1074_right : Option (Grid 11) := box17503_8_gram1074_rightRows.map Grid.ofRows
private theorem box17503_8_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1074_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1074_right := by decide +kernel

private def box17503_8_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1074_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a981a381))).map Grid.toRows)
private def box17503_8_gram1075_run0 : Option (Grid 11) := box17503_8_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1075_run0_eq : (box17503_8_gram1074_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a981a381)) = box17503_8_gram1075_run0 := by decide +kernel

private def box17503_8_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1075_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_8_gram1075_run8 : Option (Grid 11) := box17503_8_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1075_run8_eq : (box17503_8_gram1075_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_8_gram1075_run8 := by decide +kernel

private theorem box17503_8_gram1075_run : box17503_8_gram1074_left.bind (run row17503Orientation.signs 9 0x903154a1938153a891a851a884a1a981a381) = box17503_8_gram1075_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903154a1938153a891a851a884a1a981a381 box17503_8_gram1075_run0_eq (box17503_8_gram1075_run8_eq)

private def box17503_8_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1075_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1075_left : Option (Grid 11) := box17503_8_gram1075_leftRows.map Grid.ofRows
private theorem box17503_8_gram1075_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1075_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1075_left := by decide +kernel

private def box17503_8_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1075_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1075_right : Option (Grid 11) := box17503_8_gram1075_rightRows.map Grid.ofRows
private theorem box17503_8_gram1075_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1075_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1075_right := by decide +kernel

private def box17503_8_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1075_left.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1076_run0 : Option (Grid 11) := box17503_8_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run0_eq : (box17503_8_gram1075_left.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a251215053a851a850a884a1a3819381a0818031)) = box17503_8_gram1076_run0 := by decide +kernel

private def box17503_8_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1076_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a2512150))).map Grid.toRows)
private def box17503_8_gram1076_run8 : Option (Grid 11) := box17503_8_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run8_eq : (box17503_8_gram1076_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a2512150)) = box17503_8_gram1076_run8 := by decide +kernel

private def box17503_8_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1076_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a19081))).map Grid.toRows)
private def box17503_8_gram1076_run16 : Option (Grid 11) := box17503_8_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run16_eq : (box17503_8_gram1076_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a19081)) = box17503_8_gram1076_run16 := by decide +kernel

private def box17503_8_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1076_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a941918032109052))).map Grid.toRows)
private def box17503_8_gram1076_run24 : Option (Grid 11) := box17503_8_gram1076_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run24_eq : (box17503_8_gram1076_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a941918032109052)) = box17503_8_gram1076_run24 := by decide +kernel

private def box17503_8_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1076_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a9))).map Grid.toRows)
private def box17503_8_gram1076_run32 : Option (Grid 11) := box17503_8_gram1076_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run32_eq : (box17503_8_gram1076_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a9)) = box17503_8_gram1076_run32 := by decide +kernel

private def box17503_8_gram1076_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1076_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8))).map Grid.toRows)
private def box17503_8_gram1076_run40 : Option (Grid 11) := box17503_8_gram1076_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run40_eq : (box17503_8_gram1076_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a28091802130321082a932a8)) = box17503_8_gram1076_run40 := by decide +kernel

private def box17503_8_gram1076_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1076_run40.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_8_gram1076_run48 : Option (Grid 11) := box17503_8_gram1076_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1076_run48_eq : (box17503_8_gram1076_run40.bind (run row17503Orientation.signs 1 0xa291)) = box17503_8_gram1076_run48 := by decide +kernel

private theorem box17503_8_gram1076_run : box17503_8_gram1075_left.bind (run row17503Orientation.signs 49 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a251215053a851a850a884a1a3819381a0818031) = box17503_8_gram1076_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a251215053a851a850a884a1a3819381a0818031 box17503_8_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a2512150 box17503_8_gram1076_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a19081 box17503_8_gram1076_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a941918032109052 box17503_8_gram1076_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a9 box17503_8_gram1076_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a2717261a28091802130321082a932a8 box17503_8_gram1076_run40_eq (box17503_8_gram1076_run48_eq))))))

def box17503_8_gram1076 : Tree 11 := .close 49 0xa291a2717261a28091802130321082a932a8829561946152905292a1a251213064a932a995a893a85198a94191803210905292a1908121a09180a285905292a1908182a095a8a985a94395434381a251215053a851a850a884a1a3819381a0818031
private theorem box17503_8_gram1076_checked : box17503_8_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1075_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1076_run (by decide +kernel)

private def box17503_8_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1075_right.bind (run row17503Orientation.signs 8 0x91a85198a9859381908195a891a850a8a943954350a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_8_gram1077_run0 : Option (Grid 11) := box17503_8_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1077_run0_eq : (box17503_8_gram1075_right.bind (run row17503Orientation.signs 8 0x91a85198a9859381908195a891a850a8a943954350a1a38193814381a08184318031)) = box17503_8_gram1077_run0 := by decide +kernel

private def box17503_8_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1077_run0.bind (run row17503Orientation.signs 8 0x91a85198a9859381908195a891a850a8a943))).map Grid.toRows)
private def box17503_8_gram1077_run8 : Option (Grid 11) := box17503_8_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1077_run8_eq : (box17503_8_gram1077_run0.bind (run row17503Orientation.signs 8 0x91a85198a9859381908195a891a850a8a943)) = box17503_8_gram1077_run8 := by decide +kernel

private def box17503_8_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1077_run8.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_8_gram1077_run16 : Option (Grid 11) := box17503_8_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1077_run16_eq : (box17503_8_gram1077_run8.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_8_gram1077_run16 := by decide +kernel

private theorem box17503_8_gram1077_run : box17503_8_gram1075_right.bind (run row17503Orientation.signs 17 0x91a85198a9859381908195a891a850a8a943954350a1a38193814381a08184318031) = box17503_8_gram1077_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a85198a9859381908195a891a850a8a943954350a1a38193814381a08184318031 box17503_8_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a85198a9859381908195a891a850a8a943 box17503_8_gram1077_run8_eq (box17503_8_gram1077_run16_eq))

private def box17503_8_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1077_run16 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1077_left : Option (Grid 11) := box17503_8_gram1077_leftRows.map Grid.ofRows
private theorem box17503_8_gram1077_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1077_run16 0 0 1 10 (141283702193771) false = box17503_8_gram1077_left := by decide +kernel

private def box17503_8_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1077_run16 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1077_right : Option (Grid 11) := box17503_8_gram1077_rightRows.map Grid.ofRows
private theorem box17503_8_gram1077_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1077_run16 0 0 1 10 (141283702193771) true = box17503_8_gram1077_right := by decide +kernel

private def box17503_8_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1077_left.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a031215095a853a851a8718387a184a1a381a941))).map Grid.toRows)
private def box17503_8_gram1078_run0 : Option (Grid 11) := box17503_8_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run0_eq : (box17503_8_gram1077_left.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a031215095a853a851a8718387a184a1a381a941)) = box17503_8_gram1078_run0 := by decide +kernel

private def box17503_8_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run0.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a0312150))).map Grid.toRows)
private def box17503_8_gram1078_run8 : Option (Grid 11) := box17503_8_gram1078_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run8_eq : (box17503_8_gram1078_run0.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a0312150)) = box17503_8_gram1078_run8 := by decide +kernel

private def box17503_8_gram1078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run8.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a94350439052))).map Grid.toRows)
private def box17503_8_gram1078_run16 : Option (Grid 11) := box17503_8_gram1078_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run16_eq : (box17503_8_gram1078_run8.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a94350439052)) = box17503_8_gram1078_run16 := by decide +kernel

private def box17503_8_gram1078_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run16.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381))).map Grid.toRows)
private def box17503_8_gram1078_run24 : Option (Grid 11) := box17503_8_gram1078_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run24_eq : (box17503_8_gram1078_run16.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381)) = box17503_8_gram1078_run24 := by decide +kernel

private def box17503_8_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run24.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598))).map Grid.toRows)
private def box17503_8_gram1078_run32 : Option (Grid 11) := box17503_8_gram1078_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run32_eq : (box17503_8_gram1078_run24.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598)) = box17503_8_gram1078_run32 := by decide +kernel

private def box17503_8_gram1078_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run32.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1))).map Grid.toRows)
private def box17503_8_gram1078_run40 : Option (Grid 11) := box17503_8_gram1078_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run40_eq : (box17503_8_gram1078_run32.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1)) = box17503_8_gram1078_run40 := by decide +kernel

private def box17503_8_gram1078_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run40.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198))).map Grid.toRows)
private def box17503_8_gram1078_run48 : Option (Grid 11) := box17503_8_gram1078_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run48_eq : (box17503_8_gram1078_run40.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198)) = box17503_8_gram1078_run48 := by decide +kernel

private def box17503_8_gram1078_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run48.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a251))).map Grid.toRows)
private def box17503_8_gram1078_run56 : Option (Grid 11) := box17503_8_gram1078_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run56_eq : (box17503_8_gram1078_run48.bind (run row17503Orientation.signs 8 0x321032a9a397217661946453659263729762615292a193817261a251)) = box17503_8_gram1078_run56 := by decide +kernel

private def box17503_8_gram1078_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1078_run56.bind (run row17503Orientation.signs 6 0x321032a9a397217661946453))).map Grid.toRows)
private def box17503_8_gram1078_run64 : Option (Grid 11) := box17503_8_gram1078_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1078_run64_eq : (box17503_8_gram1078_run56.bind (run row17503Orientation.signs 6 0x321032a9a397217661946453)) = box17503_8_gram1078_run64 := by decide +kernel

private theorem box17503_8_gram1078_run : box17503_8_gram1077_left.bind (run row17503Orientation.signs 70 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a031215095a853a851a8718387a184a1a381a941) = box17503_8_gram1078_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a031215095a853a851a8718387a184a1a381a941 box17503_8_gram1078_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a0312150 box17503_8_gram1078_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a94350439052 box17503_8_gram1078_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381 box17503_8_gram1078_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598 box17503_8_gram1078_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1 box17503_8_gram1078_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198 box17503_8_gram1078_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a9a397217661946453659263729762615292a193817261a251 box17503_8_gram1078_run56_eq (box17503_8_gram1078_run64_eq))))))))

def box17503_8_gram1078 : Tree 11 := .close 70 0x321032a9a397217661946453659263729762615292a193817261a2517251a941918021306120321032a85198729682a5829561949052605275a192a1a25191802130321064a995a832a86598519882a58295a285a943905292a19381a2519180215095a88295a9435043905254a192a140a14381a081a251a031215095a853a851a8718387a184a1a381a941
private theorem box17503_8_gram1078_checked : box17503_8_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1077_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1078_run (by decide +kernel)

private def box17503_8_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1077_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a850a891a451a4718387a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram1079_run0 : Option (Grid 11) := box17503_8_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1079_run0_eq : (box17503_8_gram1077_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a850a891a451a4718387a1a381a081a941)) = box17503_8_gram1079_run0 := by decide +kernel

private def box17503_8_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1079_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a8))).map Grid.toRows)
private def box17503_8_gram1079_run8 : Option (Grid 11) := box17503_8_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1079_run8_eq : (box17503_8_gram1079_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a8)) = box17503_8_gram1079_run8 := by decide +kernel

private def box17503_8_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1079_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a19381))).map Grid.toRows)
private def box17503_8_gram1079_run16 : Option (Grid 11) := box17503_8_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1079_run16_eq : (box17503_8_gram1079_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a19381)) = box17503_8_gram1079_run16 := by decide +kernel

private def box17503_8_gram1079_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1079_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1))).map Grid.toRows)
private def box17503_8_gram1079_run24 : Option (Grid 11) := box17503_8_gram1079_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1079_run24_eq : (box17503_8_gram1079_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1)) = box17503_8_gram1079_run24 := by decide +kernel

private def box17503_8_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1079_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918092302130))).map Grid.toRows)
private def box17503_8_gram1079_run32 : Option (Grid 11) := box17503_8_gram1079_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1079_run32_eq : (box17503_8_gram1079_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918092302130)) = box17503_8_gram1079_run32 := by decide +kernel

private theorem box17503_8_gram1079_run : box17503_8_gram1077_right.bind (run row17503Orientation.signs 40 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a850a891a451a4718387a1a381a081a941) = box17503_8_gram1079_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a850a891a451a4718387a1a381a081a941 box17503_8_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a8 box17503_8_gram1079_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a19381 box17503_8_gram1079_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1 box17503_8_gram1079_run24_eq (box17503_8_gram1079_run32_eq))))

def box17503_8_gram1079 : Tree 11 := .close 40 0xa291a2717261a251a9419180923021306120321032a882a582956194905292a1a2512130321064a995a8329592a193819081a251a941215095a853a891a851a850a891a451a4718387a1a381a081a941
private theorem box17503_8_gram1079_checked : box17503_8_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1077_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1079_run (by decide +kernel)

def box17503_8_gram1077 : Tree 11 := .split 17 0x91a85198a9859381908195a891a850a8a943954350a1a38193814381a08184318031 1 10 (141283702193771) box17503_8_gram1078 box17503_8_gram1079
private theorem box17503_8_gram1077_checked : box17503_8_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1075_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1077_run box17503_8_gram1077_left_eq box17503_8_gram1077_right_eq box17503_8_gram1078_checked box17503_8_gram1079_checked

def box17503_8_gram1075 : Tree 11 := .split 9 0x903154a1938153a891a851a884a1a981a381 1 8 (161374410411196) box17503_8_gram1076 box17503_8_gram1077
private theorem box17503_8_gram1075_checked : box17503_8_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1074_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1075_run box17503_8_gram1075_left_eq box17503_8_gram1075_right_eq box17503_8_gram1076_checked box17503_8_gram1077_checked

private def box17503_8_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1074_right.bind (run row17503Orientation.signs 6 0x90319381a251a94191a851a8))).map Grid.toRows)
private def box17503_8_gram1080_run0 : Option (Grid 11) := box17503_8_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1080_run0_eq : (box17503_8_gram1074_right.bind (run row17503Orientation.signs 6 0x90319381a251a94191a851a8)) = box17503_8_gram1080_run0 := by decide +kernel

private theorem box17503_8_gram1080_run : box17503_8_gram1074_right.bind (run row17503Orientation.signs 6 0x90319381a251a94191a851a8) = box17503_8_gram1080_run0 :=
  box17503_8_gram1080_run0_eq

private def box17503_8_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1080_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1080_left : Option (Grid 11) := box17503_8_gram1080_leftRows.map Grid.ofRows
private theorem box17503_8_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1080_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1080_left := by decide +kernel

private def box17503_8_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1080_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1080_right : Option (Grid 11) := box17503_8_gram1080_rightRows.map Grid.ofRows
private theorem box17503_8_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1080_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1080_right := by decide +kernel

private def box17503_8_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1080_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a053a850a884a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1081_run0 : Option (Grid 11) := box17503_8_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1081_run0_eq : (box17503_8_gram1080_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a053a850a884a140a1a3819381a0818031)) = box17503_8_gram1081_run0 := by decide +kernel

private def box17503_8_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1081_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a0))).map Grid.toRows)
private def box17503_8_gram1081_run8 : Option (Grid 11) := box17503_8_gram1081_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1081_run8_eq : (box17503_8_gram1081_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a0)) = box17503_8_gram1081_run8 := by decide +kernel

private def box17503_8_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1081_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285))).map Grid.toRows)
private def box17503_8_gram1081_run16 : Option (Grid 11) := box17503_8_gram1081_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1081_run16_eq : (box17503_8_gram1081_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285)) = box17503_8_gram1081_run16 := by decide +kernel

private theorem box17503_8_gram1081_run : box17503_8_gram1080_left.bind (run row17503Orientation.signs 21 0x809490a29052a285928582a095a8a285a943954354a1438182a053a850a884a140a1a3819381a0818031) = box17503_8_gram1081_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a29052a285928582a095a8a285a943954354a1438182a053a850a884a140a1a3819381a0818031 box17503_8_gram1081_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a285928582a095a8a285a943954354a1438182a0 box17503_8_gram1081_run8_eq (box17503_8_gram1081_run16_eq))

def box17503_8_gram1081 : Tree 11 := .close 21 0x809490a29052a285928582a095a8a285a943954354a1438182a053a850a884a140a1a3819381a0818031
private theorem box17503_8_gram1081_checked : box17503_8_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1080_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1081_run (by decide +kernel)

private def box17503_8_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1080_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a1a381a08184318031))).map Grid.toRows)
private def box17503_8_gram1082_run0 : Option (Grid 11) := box17503_8_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1082_run0_eq : (box17503_8_gram1080_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a1a381a08184318031)) = box17503_8_gram1082_run0 := by decide +kernel

private def box17503_8_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1082_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a8))).map Grid.toRows)
private def box17503_8_gram1082_run8 : Option (Grid 11) := box17503_8_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1082_run8_eq : (box17503_8_gram1082_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a8)) = box17503_8_gram1082_run8 := by decide +kernel

private def box17503_8_gram1082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1082_run8.bind (run row17503Orientation.signs 4 0x93a8a94393a8a943))).map Grid.toRows)
private def box17503_8_gram1082_run16 : Option (Grid 11) := box17503_8_gram1082_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1082_run16_eq : (box17503_8_gram1082_run8.bind (run row17503Orientation.signs 4 0x93a8a94393a8a943)) = box17503_8_gram1082_run16 := by decide +kernel

private theorem box17503_8_gram1082_run : box17503_8_gram1080_right.bind (run row17503Orientation.signs 20 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a1a381a08184318031) = box17503_8_gram1082_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a1a381a08184318031 box17503_8_gram1082_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a94393a8a943954354a193814381a251215053a891a8 box17503_8_gram1082_run8_eq (box17503_8_gram1082_run16_eq))

private def box17503_8_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1082_run16 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1082_left : Option (Grid 11) := box17503_8_gram1082_leftRows.map Grid.ofRows
private theorem box17503_8_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1082_run16 0 0 1 10 (141283702193771) false = box17503_8_gram1082_left := by decide +kernel

private def box17503_8_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1082_run16 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1082_right : Option (Grid 11) := box17503_8_gram1082_rightRows.map Grid.ofRows
private theorem box17503_8_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1082_run16 0 0 1 10 (141283702193771) true = box17503_8_gram1082_right := by decide +kernel

private def box17503_8_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1082_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a095a893a851a884a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1083_run0 : Option (Grid 11) := box17503_8_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1083_run0_eq : (box17503_8_gram1082_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a095a893a851a884a140a1a381a081a251)) = box17503_8_gram1083_run0 := by decide +kernel

private def box17503_8_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1083_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a0))).map Grid.toRows)
private def box17503_8_gram1083_run8 : Option (Grid 11) := box17503_8_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1083_run8_eq : (box17503_8_gram1083_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a0)) = box17503_8_gram1083_run8 := by decide +kernel

private def box17503_8_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1083_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25191802130321032a993a8))).map Grid.toRows)
private def box17503_8_gram1083_run16 : Option (Grid 11) := box17503_8_gram1083_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1083_run16_eq : (box17503_8_gram1083_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25191802130321032a993a8)) = box17503_8_gram1083_run16 := by decide +kernel

private def box17503_8_gram1083_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1083_run16.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_8_gram1083_run24 : Option (Grid 11) := box17503_8_gram1083_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1083_run24_eq : (box17503_8_gram1083_run16.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_8_gram1083_run24 := by decide +kernel

private theorem box17503_8_gram1083_run : box17503_8_gram1082_left.bind (run row17503Orientation.signs 26 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a095a893a851a884a140a1a381a081a251) = box17503_8_gram1083_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a095a893a851a884a140a1a381a081a251 box17503_8_gram1083_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a0 box17503_8_gram1083_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1a25191802130321032a993a8 box17503_8_gram1083_run16_eq (box17503_8_gram1083_run24_eq)))

def box17503_8_gram1083 : Tree 11 := .close 26 0x80944093905292a1a25191802130321032a993a8a285a9439043905292a1438182a021a095a893a851a884a140a1a381a081a251
private theorem box17503_8_gram1083_checked : box17503_8_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1082_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1083_run (by decide +kernel)

private def box17503_8_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1082_right.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1084_run0 : Option (Grid 11) := box17503_8_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1084_run0_eq : (box17503_8_gram1082_right.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a851a850a891a4a94384a140a1a381a081)) = box17503_8_gram1084_run0 := by decide +kernel

private def box17503_8_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1084_run0.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a8))).map Grid.toRows)
private def box17503_8_gram1084_run8 : Option (Grid 11) := box17503_8_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1084_run8_eq : (box17503_8_gram1084_run0.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a8)) = box17503_8_gram1084_run8 := by decide +kernel

private def box17503_8_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1084_run8.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a14381))).map Grid.toRows)
private def box17503_8_gram1084_run16 : Option (Grid 11) := box17503_8_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1084_run16_eq : (box17503_8_gram1084_run8.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a14381)) = box17503_8_gram1084_run16 := by decide +kernel

private def box17503_8_gram1084_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1084_run16.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a9414280918042302130))).map Grid.toRows)
private def box17503_8_gram1084_run24 : Option (Grid 11) := box17503_8_gram1084_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1084_run24_eq : (box17503_8_gram1084_run16.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a1a251a9414280918042302130)) = box17503_8_gram1084_run24 := by decide +kernel

private def box17503_8_gram1084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1084_run24.bind (run row17503Orientation.signs 4 0x312021a9a28591a4))).map Grid.toRows)
private def box17503_8_gram1084_run32 : Option (Grid 11) := box17503_8_gram1084_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1084_run32_eq : (box17503_8_gram1084_run24.bind (run row17503Orientation.signs 4 0x312021a9a28591a4)) = box17503_8_gram1084_run32 := by decide +kernel

private theorem box17503_8_gram1084_run : box17503_8_gram1082_right.bind (run row17503Orientation.signs 36 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a851a850a891a4a94384a140a1a381a081) = box17503_8_gram1084_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a851a850a891a4a94384a140a1a381a081 box17503_8_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a8 box17503_8_gram1084_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a14381 box17503_8_gram1084_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a9a28591a4329492a1a251a9414280918042302130 box17503_8_gram1084_run24_eq (box17503_8_gram1084_run32_eq))))

def box17503_8_gram1084 : Tree 11 := .close 36 0x312021a9a28591a4329492a1a251a941428091804230213093a832a8409842968295905292a143819081a251425182a0215064a995a891a851a850a891a4a94384a140a1a381a081
private theorem box17503_8_gram1084_checked : box17503_8_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1082_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1084_run (by decide +kernel)

def box17503_8_gram1082 : Tree 11 := .split 20 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a1a381a08184318031 1 10 (141283702193771) box17503_8_gram1083 box17503_8_gram1084
private theorem box17503_8_gram1082_checked : box17503_8_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1080_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1082_run box17503_8_gram1082_left_eq box17503_8_gram1082_right_eq box17503_8_gram1083_checked box17503_8_gram1084_checked

def box17503_8_gram1080 : Tree 11 := .split 6 0x90319381a251a94191a851a8 1 8 (161374410411196) box17503_8_gram1081 box17503_8_gram1082
private theorem box17503_8_gram1080_checked : box17503_8_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1074_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1080_run box17503_8_gram1080_left_eq box17503_8_gram1080_right_eq box17503_8_gram1081_checked box17503_8_gram1082_checked

def box17503_8_gram1074 : Tree 11 := .split 2 0x91a451a4 8 10 (-84480884863233) box17503_8_gram1075 box17503_8_gram1080
private theorem box17503_8_gram1074_checked : box17503_8_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1064_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1074_run box17503_8_gram1074_left_eq box17503_8_gram1074_right_eq box17503_8_gram1075_checked box17503_8_gram1080_checked

def box17503_8_gram1064 : Tree 11 := .split 0 0x0 1 10 (134972278045933) box17503_8_gram1065 box17503_8_gram1074
theorem box17503_8_gram1064_checked : box17503_8_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1063_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1064_run box17503_8_gram1064_left_eq box17503_8_gram1064_right_eq box17503_8_gram1065_checked box17503_8_gram1074_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
