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
private def box17503_8_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram695_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_8_gram696_run0 : Option (Grid 11) := box17503_8_gram696_run0Rows.map Grid.ofRows
private theorem box17503_8_gram696_run0_eq : (box17503_8_gram695_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_8_gram696_run0 := by decide +kernel

private theorem box17503_8_gram696_run : box17503_8_gram695_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_8_gram696_run0 :=
  box17503_8_gram696_run0_eq

private def box17503_8_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram696_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram696_left : Option (Grid 11) := box17503_8_gram696_leftRows.map Grid.ofRows
private theorem box17503_8_gram696_left_eq : splitChild? row17503Orientation.signs box17503_8_gram696_run0 0 0 1 8 (173611780115567) false = box17503_8_gram696_left := by decide +kernel

private def box17503_8_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram696_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram696_right : Option (Grid 11) := box17503_8_gram696_rightRows.map Grid.ofRows
private theorem box17503_8_gram696_right_eq : splitChild? row17503Orientation.signs box17503_8_gram696_run0 0 0 1 8 (173611780115567) true = box17503_8_gram696_right := by decide +kernel

private def box17503_8_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram696_left.bind (run row17503Orientation.signs 3 0x908393818031))).map Grid.toRows)
private def box17503_8_gram697_run0 : Option (Grid 11) := box17503_8_gram697_run0Rows.map Grid.ofRows
private theorem box17503_8_gram697_run0_eq : (box17503_8_gram696_left.bind (run row17503Orientation.signs 3 0x908393818031)) = box17503_8_gram697_run0 := by decide +kernel

private theorem box17503_8_gram697_run : box17503_8_gram696_left.bind (run row17503Orientation.signs 3 0x908393818031) = box17503_8_gram697_run0 :=
  box17503_8_gram697_run0_eq

private def box17503_8_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram697_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram697_left : Option (Grid 11) := box17503_8_gram697_leftRows.map Grid.ofRows
private theorem box17503_8_gram697_left_eq : splitChild? row17503Orientation.signs box17503_8_gram697_run0 0 0 1 10 (109726581454583) false = box17503_8_gram697_left := by decide +kernel

private def box17503_8_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram697_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram697_right : Option (Grid 11) := box17503_8_gram697_rightRows.map Grid.ofRows
private theorem box17503_8_gram697_right_eq : splitChild? row17503Orientation.signs box17503_8_gram697_run0 0 0 1 10 (109726581454583) true = box17503_8_gram697_right := by decide +kernel

private def box17503_8_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram697_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_8_gram698_run0 : Option (Grid 11) := box17503_8_gram698_run0Rows.map Grid.ofRows
private theorem box17503_8_gram698_run0_eq : (box17503_8_gram697_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_8_gram698_run0 := by decide +kernel

private theorem box17503_8_gram698_run : box17503_8_gram697_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_8_gram698_run0 :=
  box17503_8_gram698_run0_eq

private def box17503_8_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram698_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram698_left : Option (Grid 11) := box17503_8_gram698_leftRows.map Grid.ofRows
private theorem box17503_8_gram698_left_eq : splitChild? row17503Orientation.signs box17503_8_gram698_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram698_left := by decide +kernel

private def box17503_8_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram698_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram698_right : Option (Grid 11) := box17503_8_gram698_rightRows.map Grid.ofRows
private theorem box17503_8_gram698_right_eq : splitChild? row17503Orientation.signs box17503_8_gram698_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram698_right := by decide +kernel

private def box17503_8_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram698_left.bind (run row17503Orientation.signs 8 0x54a190a1a94153a891a851a8a28584a1a381a081))).map Grid.toRows)
private def box17503_8_gram699_run0 : Option (Grid 11) := box17503_8_gram699_run0Rows.map Grid.ofRows
private theorem box17503_8_gram699_run0_eq : (box17503_8_gram698_left.bind (run row17503Orientation.signs 8 0x54a190a1a94153a891a851a8a28584a1a381a081)) = box17503_8_gram699_run0 := by decide +kernel

private def box17503_8_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram699_run0.bind (run row17503Orientation.signs 2 0x54a190a1))).map Grid.toRows)
private def box17503_8_gram699_run8 : Option (Grid 11) := box17503_8_gram699_run8Rows.map Grid.ofRows
private theorem box17503_8_gram699_run8_eq : (box17503_8_gram699_run0.bind (run row17503Orientation.signs 2 0x54a190a1)) = box17503_8_gram699_run8 := by decide +kernel

private theorem box17503_8_gram699_run : box17503_8_gram698_left.bind (run row17503Orientation.signs 10 0x54a190a1a94153a891a851a8a28584a1a381a081) = box17503_8_gram699_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x54a190a1a94153a891a851a8a28584a1a381a081 box17503_8_gram699_run0_eq (box17503_8_gram699_run8_eq)

private def box17503_8_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram699_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram699_left : Option (Grid 11) := box17503_8_gram699_leftRows.map Grid.ofRows
private theorem box17503_8_gram699_left_eq : splitChild? row17503Orientation.signs box17503_8_gram699_run8 0 0 1 8 (161374410411196) false = box17503_8_gram699_left := by decide +kernel

private def box17503_8_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram699_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram699_right : Option (Grid 11) := box17503_8_gram699_rightRows.map Grid.ofRows
private theorem box17503_8_gram699_right_eq : splitChild? row17503Orientation.signs box17503_8_gram699_run8 0 0 1 8 (161374410411196) true = box17503_8_gram699_right := by decide +kernel

private def box17503_8_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram699_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1a041403151989543438153a851a8718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram700_run0 : Option (Grid 11) := box17503_8_gram700_run0Rows.map Grid.ofRows
private theorem box17503_8_gram700_run0_eq : (box17503_8_gram699_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1a041403151989543438153a851a8718387a184a1a3819381a0818031)) = box17503_8_gram700_run0 := by decide +kernel

private def box17503_8_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram700_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1a041403151989543438153a8))).map Grid.toRows)
private def box17503_8_gram700_run8 : Option (Grid 11) := box17503_8_gram700_run8Rows.map Grid.ofRows
private theorem box17503_8_gram700_run8_eq : (box17503_8_gram700_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1a041403151989543438153a8)) = box17503_8_gram700_run8 := by decide +kernel

private def box17503_8_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram700_run8.bind (run row17503Orientation.signs 4 0x5198954354a15198))).map Grid.toRows)
private def box17503_8_gram700_run16 : Option (Grid 11) := box17503_8_gram700_run16Rows.map Grid.ofRows
private theorem box17503_8_gram700_run16_eq : (box17503_8_gram700_run8.bind (run row17503Orientation.signs 4 0x5198954354a15198)) = box17503_8_gram700_run16 := by decide +kernel

private theorem box17503_8_gram700_run : box17503_8_gram699_left.bind (run row17503Orientation.signs 20 0x5198954354a15198954354a1a041403151989543438153a851a8718387a184a1a3819381a0818031) = box17503_8_gram700_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x5198954354a15198954354a1a041403151989543438153a851a8718387a184a1a3819381a0818031 box17503_8_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x5198954354a15198954354a1a041403151989543438153a8 box17503_8_gram700_run8_eq (box17503_8_gram700_run16_eq))

private def box17503_8_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram700_run16 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram700_left : Option (Grid 11) := box17503_8_gram700_leftRows.map Grid.ofRows
private theorem box17503_8_gram700_left_eq : splitChild? row17503Orientation.signs box17503_8_gram700_run16 0 0 1 10 (103415157306745) false = box17503_8_gram700_left := by decide +kernel

private def box17503_8_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram700_run16 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram700_right : Option (Grid 11) := box17503_8_gram700_rightRows.map Grid.ofRows
private theorem box17503_8_gram700_right_eq : splitChild? row17503Orientation.signs box17503_8_gram700_run16 0 0 1 10 (103415157306745) true = box17503_8_gram700_right := by decide +kernel

private def box17503_8_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram700_left.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a051a875a1a081a251a941a04121a0))).map Grid.toRows)
private def box17503_8_gram701_run0 : Option (Grid 11) := box17503_8_gram701_run0Rows.map Grid.ofRows
private theorem box17503_8_gram701_run0_eq : (box17503_8_gram700_left.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a051a875a1a081a251a941a04121a0)) = box17503_8_gram701_run0 := by decide +kernel

private def box17503_8_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram701_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a2517251))).map Grid.toRows)
private def box17503_8_gram701_run8 : Option (Grid 11) := box17503_8_gram701_run8Rows.map Grid.ofRows
private theorem box17503_8_gram701_run8_eq : (box17503_8_gram701_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a2517251)) = box17503_8_gram701_run8 := by decide +kernel

private theorem box17503_8_gram701_run : box17503_8_gram700_left.bind (run row17503Orientation.signs 13 0x927697a192a1a251725121a051a875a1a081a251a941a04121a0) = box17503_8_gram701_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a1a251725121a051a875a1a081a251a941a04121a0 box17503_8_gram701_run0_eq (box17503_8_gram701_run8_eq)

def box17503_8_gram701 : Tree 11 := .close 13 0x927697a192a1a251725121a051a875a1a081a251a941a04121a0
private theorem box17503_8_gram701_checked : box17503_8_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram700_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram701_run (by decide +kernel)

private def box17503_8_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram700_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081))).map Grid.toRows)
private def box17503_8_gram702_run0 : Option (Grid 11) := box17503_8_gram702_run0Rows.map Grid.ofRows
private theorem box17503_8_gram702_run0_eq : (box17503_8_gram700_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081)) = box17503_8_gram702_run0 := by decide +kernel

private def box17503_8_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram702_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a85198))).map Grid.toRows)
private def box17503_8_gram702_run8 : Option (Grid 11) := box17503_8_gram702_run8Rows.map Grid.ofRows
private theorem box17503_8_gram702_run8_eq : (box17503_8_gram702_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a85198)) = box17503_8_gram702_run8 := by decide +kernel

private def box17503_8_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram702_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_8_gram702_run16 : Option (Grid 11) := box17503_8_gram702_run16Rows.map Grid.ofRows
private theorem box17503_8_gram702_run16_eq : (box17503_8_gram702_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_8_gram702_run16 := by decide +kernel

private theorem box17503_8_gram702_run : box17503_8_gram700_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081) = box17503_8_gram702_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081 box17503_8_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a1a2517251a94121a091a851a85198 box17503_8_gram702_run8_eq (box17503_8_gram702_run16_eq))

def box17503_8_gram702 : Tree 11 := .close 20 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081
private theorem box17503_8_gram702_checked : box17503_8_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram700_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram702_run (by decide +kernel)

def box17503_8_gram700 : Tree 11 := .split 20 0x5198954354a15198954354a1a041403151989543438153a851a8718387a184a1a3819381a0818031 1 10 (103415157306745) box17503_8_gram701 box17503_8_gram702
private theorem box17503_8_gram700_checked : box17503_8_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram699_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram700_run box17503_8_gram700_left_eq box17503_8_gram700_right_eq box17503_8_gram701_checked box17503_8_gram702_checked

private def box17503_8_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram699_right.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a140a1a38193814381a081908184318031))).map Grid.toRows)
private def box17503_8_gram703_run0 : Option (Grid 11) := box17503_8_gram703_run0Rows.map Grid.ofRows
private theorem box17503_8_gram703_run0_eq : (box17503_8_gram699_right.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a140a1a38193814381a081908184318031)) = box17503_8_gram703_run0 := by decide +kernel

private def box17503_8_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram703_run0.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a1))).map Grid.toRows)
private def box17503_8_gram703_run8 : Option (Grid 11) := box17503_8_gram703_run8Rows.map Grid.ofRows
private theorem box17503_8_gram703_run8_eq : (box17503_8_gram703_run0.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a1)) = box17503_8_gram703_run8 := by decide +kernel

private def box17503_8_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram703_run8.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041))).map Grid.toRows)
private def box17503_8_gram703_run16 : Option (Grid 11) := box17503_8_gram703_run16Rows.map Grid.ofRows
private theorem box17503_8_gram703_run16_eq : (box17503_8_gram703_run8.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041)) = box17503_8_gram703_run16 := by decide +kernel

private def box17503_8_gram703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram703_run16.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a1))).map Grid.toRows)
private def box17503_8_gram703_run24 : Option (Grid 11) := box17503_8_gram703_run24Rows.map Grid.ofRows
private theorem box17503_8_gram703_run24_eq : (box17503_8_gram703_run16.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a1)) = box17503_8_gram703_run24 := by decide +kernel

private def box17503_8_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram703_run24.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251))).map Grid.toRows)
private def box17503_8_gram703_run32 : Option (Grid 11) := box17503_8_gram703_run32Rows.map Grid.ofRows
private theorem box17503_8_gram703_run32_eq : (box17503_8_gram703_run24.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251)) = box17503_8_gram703_run32 := by decide +kernel

private def box17503_8_gram703_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram703_run32.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a972964296))).map Grid.toRows)
private def box17503_8_gram703_run40 : Option (Grid 11) := box17503_8_gram703_run40Rows.map Grid.ofRows
private theorem box17503_8_gram703_run40_eq : (box17503_8_gram703_run32.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271725182402130321032a972964296)) = box17503_8_gram703_run40 := by decide +kernel

private def box17503_8_gram703_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram703_run40.bind (run row17503Orientation.signs 7 0x20989276907682a5605292a16571))).map Grid.toRows)
private def box17503_8_gram703_run48 : Option (Grid 11) := box17503_8_gram703_run48Rows.map Grid.ofRows
private theorem box17503_8_gram703_run48_eq : (box17503_8_gram703_run40.bind (run row17503Orientation.signs 7 0x20989276907682a5605292a16571)) = box17503_8_gram703_run48 := by decide +kernel

private theorem box17503_8_gram703_run : box17503_8_gram699_right.bind (run row17503Orientation.signs 55 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a140a1a38193814381a081908184318031) = box17503_8_gram703_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a140a1a38193814381a081908184318031 box17503_8_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a1 box17503_8_gram703_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041 box17503_8_gram703_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a1 box17503_8_gram703_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251 box17503_8_gram703_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x20989276907682a5605292a16571a271725182402130321032a972964296 box17503_8_gram703_run40_eq (box17503_8_gram703_run48_eq))))))

def box17503_8_gram703 : Tree 11 := .close 55 0x20989276907682a5605292a16571a271725182402130321032a97296429692766194504375a192a1a25172514251403121a064a961a953a85198954397a175a154a170a1978193814381a941a041403191a851a851987183954387a184a140a1a38193814381a081908184318031
private theorem box17503_8_gram703_checked : box17503_8_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram699_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram703_run (by decide +kernel)

def box17503_8_gram699 : Tree 11 := .split 10 0x54a190a1a94153a891a851a8a28584a1a381a081 1 8 (161374410411196) box17503_8_gram700 box17503_8_gram703
private theorem box17503_8_gram699_checked : box17503_8_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram698_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram699_run box17503_8_gram699_left_eq box17503_8_gram699_right_eq box17503_8_gram700_checked box17503_8_gram703_checked

private def box17503_8_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram698_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_8_gram704_run0 : Option (Grid 11) := box17503_8_gram704_run0Rows.map Grid.ofRows
private theorem box17503_8_gram704_run0_eq : (box17503_8_gram698_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_8_gram704_run0 := by decide +kernel

private theorem box17503_8_gram704_run : box17503_8_gram698_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_8_gram704_run0 :=
  box17503_8_gram704_run0_eq

private def box17503_8_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram704_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram704_left : Option (Grid 11) := box17503_8_gram704_leftRows.map Grid.ofRows
private theorem box17503_8_gram704_left_eq : splitChild? row17503Orientation.signs box17503_8_gram704_run0 0 0 1 8 (161374410411196) false = box17503_8_gram704_left := by decide +kernel

private def box17503_8_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram704_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram704_right : Option (Grid 11) := box17503_8_gram704_rightRows.map Grid.ofRows
private theorem box17503_8_gram704_right_eq : splitChild? row17503Orientation.signs box17503_8_gram704_run0 0 0 1 8 (161374410411196) true = box17503_8_gram704_right := by decide +kernel

private def box17503_8_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram704_left.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381a081a03153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_8_gram705_run0 : Option (Grid 11) := box17503_8_gram705_run0Rows.map Grid.ofRows
private theorem box17503_8_gram705_run0_eq : (box17503_8_gram704_left.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381a081a03153a851a884a1a38193818031)) = box17503_8_gram705_run0 := by decide +kernel

private def box17503_8_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram705_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381))).map Grid.toRows)
private def box17503_8_gram705_run8 : Option (Grid 11) := box17503_8_gram705_run8Rows.map Grid.ofRows
private theorem box17503_8_gram705_run8_eq : (box17503_8_gram705_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381)) = box17503_8_gram705_run8 := by decide +kernel

private def box17503_8_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram705_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a19081))).map Grid.toRows)
private def box17503_8_gram705_run16 : Option (Grid 11) := box17503_8_gram705_run16Rows.map Grid.ofRows
private theorem box17503_8_gram705_run16_eq : (box17503_8_gram705_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a19081)) = box17503_8_gram705_run16 := by decide +kernel

private def box17503_8_gram705_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram705_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a1))).map Grid.toRows)
private def box17503_8_gram705_run24 : Option (Grid 11) := box17503_8_gram705_run24Rows.map Grid.ofRows
private theorem box17503_8_gram705_run24_eq : (box17503_8_gram705_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120321021a932a842989276a28597a1)) = box17503_8_gram705_run24 := by decide +kernel

private def box17503_8_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram705_run24.bind (run row17503Orientation.signs 6 0x943292a142a1a25142512130))).map Grid.toRows)
private def box17503_8_gram705_run32 : Option (Grid 11) := box17503_8_gram705_run32Rows.map Grid.ofRows
private theorem box17503_8_gram705_run32_eq : (box17503_8_gram705_run24.bind (run row17503Orientation.signs 6 0x943292a142a1a25142512130)) = box17503_8_gram705_run32 := by decide +kernel

private theorem box17503_8_gram705_run : box17503_8_gram704_left.bind (run row17503Orientation.signs 38 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381a081a03153a851a884a1a38193818031) = box17503_8_gram705_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381a081a03153a851a884a1a38193818031 box17503_8_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381 box17503_8_gram705_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a19081 box17503_8_gram705_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x943292a142a1a251425121305120321021a932a842989276a28597a1 box17503_8_gram705_run24_eq (box17503_8_gram705_run32_eq))))

def box17503_8_gram705 : Tree 11 := .close 38 0x943292a142a1a251425121305120321021a932a842989276a28597a192a1725182a021a0a980a28575a1908182a051a850a85198954354a190a14381a081a03153a851a884a1a38193818031
private theorem box17503_8_gram705_checked : box17503_8_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram704_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram705_run (by decide +kernel)

private def box17503_8_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram704_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8748387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram706_run0 : Option (Grid 11) := box17503_8_gram706_run0Rows.map Grid.ofRows
private theorem box17503_8_gram706_run0_eq : (box17503_8_gram704_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8748387a184a1a3814381a08184318031)) = box17503_8_gram706_run0 := by decide +kernel

private def box17503_8_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram706_run0.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8))).map Grid.toRows)
private def box17503_8_gram706_run8 : Option (Grid 11) := box17503_8_gram706_run8Rows.map Grid.ofRows
private theorem box17503_8_gram706_run8_eq : (box17503_8_gram706_run0.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8)) = box17503_8_gram706_run8 := by decide +kernel

private def box17503_8_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram706_run8.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a05198954354a15198954354a1a0414031))).map Grid.toRows)
private def box17503_8_gram706_run16 : Option (Grid 11) := box17503_8_gram706_run16Rows.map Grid.ofRows
private theorem box17503_8_gram706_run16_eq : (box17503_8_gram706_run8.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a05198954354a15198954354a1a0414031)) = box17503_8_gram706_run16 := by decide +kernel

private def box17503_8_gram706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram706_run16.bind (run row17503Orientation.signs 5 0xa25121a075a1a25121a0))).map Grid.toRows)
private def box17503_8_gram706_run24 : Option (Grid 11) := box17503_8_gram706_run24Rows.map Grid.ofRows
private theorem box17503_8_gram706_run24_eq : (box17503_8_gram706_run16.bind (run row17503Orientation.signs 5 0xa25121a075a1a25121a0)) = box17503_8_gram706_run24 := by decide +kernel

private theorem box17503_8_gram706_run : box17503_8_gram704_right.bind (run row17503Orientation.signs 29 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8748387a184a1a3814381a08184318031) = box17503_8_gram706_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8748387a184a1a3814381a08184318031 box17503_8_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8 box17503_8_gram706_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a075a1a25121a05198954354a15198954354a1a0414031 box17503_8_gram706_run16_eq (box17503_8_gram706_run24_eq)))

private def box17503_8_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram706_run24 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram706_left : Option (Grid 11) := box17503_8_gram706_leftRows.map Grid.ofRows
private theorem box17503_8_gram706_left_eq : splitChild? row17503Orientation.signs box17503_8_gram706_run24 0 0 1 10 (103415157306745) false = box17503_8_gram706_left := by decide +kernel

private def box17503_8_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram706_run24 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram706_right : Option (Grid 11) := box17503_8_gram706_rightRows.map Grid.ofRows
private theorem box17503_8_gram706_right_eq : splitChild? row17503Orientation.signs box17503_8_gram706_run24 0 0 1 10 (103415157306745) true = box17503_8_gram706_right := by decide +kernel

private def box17503_8_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram706_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a081a941a041))).map Grid.toRows)
private def box17503_8_gram707_run0 : Option (Grid 11) := box17503_8_gram707_run0Rows.map Grid.ofRows
private theorem box17503_8_gram707_run0_eq : (box17503_8_gram706_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a081a941a041)) = box17503_8_gram707_run0 := by decide +kernel

private def box17503_8_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram707_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a251))).map Grid.toRows)
private def box17503_8_gram707_run8 : Option (Grid 11) := box17503_8_gram707_run8Rows.map Grid.ofRows
private theorem box17503_8_gram707_run8_eq : (box17503_8_gram707_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a251)) = box17503_8_gram707_run8 := by decide +kernel

private theorem box17503_8_gram707_run : box17503_8_gram706_left.bind (run row17503Orientation.signs 13 0x312032a921a99276a251725121a051a897a175a1a081a941a041) = box17503_8_gram707_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a99276a251725121a051a897a175a1a081a941a041 box17503_8_gram707_run0_eq (box17503_8_gram707_run8_eq)

def box17503_8_gram707 : Tree 11 := .close 13 0x312032a921a99276a251725121a051a897a175a1a081a941a041
private theorem box17503_8_gram707_checked : box17503_8_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram706_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram707_run (by decide +kernel)

private def box17503_8_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram706_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4718387a184a174a1a081a251a94121a0))).map Grid.toRows)
private def box17503_8_gram708_run0 : Option (Grid 11) := box17503_8_gram708_run0Rows.map Grid.ofRows
private theorem box17503_8_gram708_run0_eq : (box17503_8_gram706_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4718387a184a174a1a081a251a94121a0)) = box17503_8_gram708_run0 := by decide +kernel

private def box17503_8_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram708_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4))).map Grid.toRows)
private def box17503_8_gram708_run8 : Option (Grid 11) := box17503_8_gram708_run8Rows.map Grid.ofRows
private theorem box17503_8_gram708_run8_eq : (box17503_8_gram708_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4)) = box17503_8_gram708_run8 := by decide +kernel

private def box17503_8_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram708_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251))).map Grid.toRows)
private def box17503_8_gram708_run16 : Option (Grid 11) := box17503_8_gram708_run16Rows.map Grid.ofRows
private theorem box17503_8_gram708_run16_eq : (box17503_8_gram708_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251)) = box17503_8_gram708_run16 := by decide +kernel

private def box17503_8_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram708_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a2103210))).map Grid.toRows)
private def box17503_8_gram708_run24 : Option (Grid 11) := box17503_8_gram708_run24Rows.map Grid.ofRows
private theorem box17503_8_gram708_run24_eq : (box17503_8_gram708_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a2517251425121a0a2103210)) = box17503_8_gram708_run24 := by decide +kernel

private def box17503_8_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram708_run24.bind (run row17503Orientation.signs 7 0x219821a77296927682a5a2858243))).map Grid.toRows)
private def box17503_8_gram708_run32 : Option (Grid 11) := box17503_8_gram708_run32Rows.map Grid.ofRows
private theorem box17503_8_gram708_run32_eq : (box17503_8_gram708_run24.bind (run row17503Orientation.signs 7 0x219821a77296927682a5a2858243)) = box17503_8_gram708_run32 := by decide +kernel

private theorem box17503_8_gram708_run : box17503_8_gram706_right.bind (run row17503Orientation.signs 39 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4718387a184a174a1a081a251a94121a0) = box17503_8_gram708_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4718387a184a174a1a081a251a94121a0 box17503_8_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4 box17503_8_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251 box17503_8_gram708_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x219821a77296927682a5a285824392a142a1a2517251425121a0a2103210 box17503_8_gram708_run24_eq (box17503_8_gram708_run32_eq))))

def box17503_8_gram708 : Tree 11 := .close 39 0x219821a77296927682a5a285824392a142a1a2517251425121a0a210321021a94296927697a175a192a1a2517251a94121a064a991a851a8519891a471a4718387a184a174a1a081a251a94121a0
private theorem box17503_8_gram708_checked : box17503_8_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram706_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram708_run (by decide +kernel)

def box17503_8_gram706 : Tree 11 := .split 29 0xa25121a075a1a25121a05198954354a15198954354a1a04140315198954354a19381438153a891a851a8748387a184a1a3814381a08184318031 1 10 (103415157306745) box17503_8_gram707 box17503_8_gram708
private theorem box17503_8_gram706_checked : box17503_8_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram704_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram706_run box17503_8_gram706_left_eq box17503_8_gram706_right_eq box17503_8_gram707_checked box17503_8_gram708_checked

def box17503_8_gram704 : Tree 11 := .split 1 0xa941 1 8 (161374410411196) box17503_8_gram705 box17503_8_gram706
private theorem box17503_8_gram704_checked : box17503_8_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram698_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram704_run box17503_8_gram704_left_eq box17503_8_gram704_right_eq box17503_8_gram705_checked box17503_8_gram706_checked

def box17503_8_gram698 : Tree 11 := .split 1 0x84a1 8 10 (-134972278045934) box17503_8_gram699 box17503_8_gram704
private theorem box17503_8_gram698_checked : box17503_8_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram697_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram698_run box17503_8_gram698_left_eq box17503_8_gram698_right_eq box17503_8_gram699_checked box17503_8_gram704_checked

private def box17503_8_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram697_right.bind (run row17503Orientation.signs 4 0x903191a451a484a1))).map Grid.toRows)
private def box17503_8_gram709_run0 : Option (Grid 11) := box17503_8_gram709_run0Rows.map Grid.ofRows
private theorem box17503_8_gram709_run0_eq : (box17503_8_gram697_right.bind (run row17503Orientation.signs 4 0x903191a451a484a1)) = box17503_8_gram709_run0 := by decide +kernel

private theorem box17503_8_gram709_run : box17503_8_gram697_right.bind (run row17503Orientation.signs 4 0x903191a451a484a1) = box17503_8_gram709_run0 :=
  box17503_8_gram709_run0_eq

private def box17503_8_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram709_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram709_left : Option (Grid 11) := box17503_8_gram709_leftRows.map Grid.ofRows
private theorem box17503_8_gram709_left_eq : splitChild? row17503Orientation.signs box17503_8_gram709_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram709_left := by decide +kernel

private def box17503_8_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram709_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram709_right : Option (Grid 11) := box17503_8_gram709_rightRows.map Grid.ofRows
private theorem box17503_8_gram709_right_eq : splitChild? row17503Orientation.signs box17503_8_gram709_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram709_right := by decide +kernel

private def box17503_8_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram709_left.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a94153a891a851a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_8_gram710_run0 : Option (Grid 11) := box17503_8_gram710_run0Rows.map Grid.ofRows
private theorem box17503_8_gram710_run0_eq : (box17503_8_gram709_left.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a94153a891a851a8718387a184a1a381a081)) = box17503_8_gram710_run0 := by decide +kernel

private def box17503_8_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram710_run0.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a941))).map Grid.toRows)
private def box17503_8_gram710_run8 : Option (Grid 11) := box17503_8_gram710_run8Rows.map Grid.ofRows
private theorem box17503_8_gram710_run8_eq : (box17503_8_gram710_run0.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a941)) = box17503_8_gram710_run8 := by decide +kernel

private def box17503_8_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram710_run8.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697))).map Grid.toRows)
private def box17503_8_gram710_run16 : Option (Grid 11) := box17503_8_gram710_run16Rows.map Grid.ofRows
private theorem box17503_8_gram710_run16_eq : (box17503_8_gram710_run8.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697)) = box17503_8_gram710_run16 := by decide +kernel

private def box17503_8_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram710_run16.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a186716571519861945043))).map Grid.toRows)
private def box17503_8_gram710_run24 : Option (Grid 11) := box17503_8_gram710_run24Rows.map Grid.ofRows
private theorem box17503_8_gram710_run24_eq : (box17503_8_gram710_run16.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a186716571519861945043)) = box17503_8_gram710_run24 := by decide +kernel

private def box17503_8_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram710_run24.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084))).map Grid.toRows)
private def box17503_8_gram710_run32 : Option (Grid 11) := box17503_8_gram710_run32Rows.map Grid.ofRows
private theorem box17503_8_gram710_run32_eq : (box17503_8_gram710_run24.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084)) = box17503_8_gram710_run32 := by decide +kernel

private def box17503_8_gram710_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram710_run32.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096))).map Grid.toRows)
private def box17503_8_gram710_run40 : Option (Grid 11) := box17503_8_gram710_run40Rows.map Grid.ofRows
private theorem box17503_8_gram710_run40_eq : (box17503_8_gram710_run32.bind (run row17503Orientation.signs 8 0x605260816571652121a0869065206120a21060a95098a096)) = box17503_8_gram710_run40 := by decide +kernel

private def box17503_8_gram710_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram710_run40.bind (run row17503Orientation.signs 4 0x6052608165716521))).map Grid.toRows)
private def box17503_8_gram710_run48 : Option (Grid 11) := box17503_8_gram710_run48Rows.map Grid.ofRows
private theorem box17503_8_gram710_run48_eq : (box17503_8_gram710_run40.bind (run row17503Orientation.signs 4 0x6052608165716521)) = box17503_8_gram710_run48 := by decide +kernel

private theorem box17503_8_gram710_run : box17503_8_gram709_left.bind (run row17503Orientation.signs 52 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a94153a891a851a8718387a184a1a381a081) = box17503_8_gram710_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a94153a891a851a8718387a184a1a381a081 box17503_8_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a941 box17503_8_gram710_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697 box17503_8_gram710_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a186716571519861945043 box17503_8_gram710_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084 box17503_8_gram710_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x605260816571652121a0869065206120a21060a95098a096 box17503_8_gram710_run40_eq (box17503_8_gram710_run48_eq))))))

def box17503_8_gram710 : Tree 11 := .close 52 0x605260816571652121a0869065206120a21060a95098a096907661946052a6716571648061205084605275a154a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a1938143819081a94153a891a851a8718387a184a1a381a081
private theorem box17503_8_gram710_checked : box17503_8_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram709_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram710_run (by decide +kernel)

private def box17503_8_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram709_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381))).map Grid.toRows)
private def box17503_8_gram711_run0 : Option (Grid 11) := box17503_8_gram711_run0Rows.map Grid.ofRows
private theorem box17503_8_gram711_run0_eq : (box17503_8_gram709_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381)) = box17503_8_gram711_run0 := by decide +kernel

private theorem box17503_8_gram711_run : box17503_8_gram709_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381) = box17503_8_gram711_run0 :=
  box17503_8_gram711_run0_eq

private def box17503_8_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram711_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram711_left : Option (Grid 11) := box17503_8_gram711_leftRows.map Grid.ofRows
private theorem box17503_8_gram711_left_eq : splitChild? row17503Orientation.signs box17503_8_gram711_run0 0 0 1 8 (161374410411196) false = box17503_8_gram711_left := by decide +kernel

private def box17503_8_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram711_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram711_right : Option (Grid 11) := box17503_8_gram711_rightRows.map Grid.ofRows
private theorem box17503_8_gram711_right_eq : splitChild? row17503Orientation.signs box17503_8_gram711_run0 0 0 1 8 (161374410411196) true = box17503_8_gram711_right := by decide +kernel

private def box17503_8_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram711_left.bind (run row17503Orientation.signs 8 0x75a15198954354a153a851a8519874837183954387a1a3819381438190818031))).map Grid.toRows)
private def box17503_8_gram712_run0 : Option (Grid 11) := box17503_8_gram712_run0Rows.map Grid.ofRows
private theorem box17503_8_gram712_run0_eq : (box17503_8_gram711_left.bind (run row17503Orientation.signs 8 0x75a15198954354a153a851a8519874837183954387a1a3819381438190818031)) = box17503_8_gram712_run0 := by decide +kernel

private def box17503_8_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram712_run0.bind (run row17503Orientation.signs 8 0x75a15198954354a153a851a851987483))).map Grid.toRows)
private def box17503_8_gram712_run8 : Option (Grid 11) := box17503_8_gram712_run8Rows.map Grid.ofRows
private theorem box17503_8_gram712_run8_eq : (box17503_8_gram712_run0.bind (run row17503Orientation.signs 8 0x75a15198954354a153a851a851987483)) = box17503_8_gram712_run8 := by decide +kernel

private theorem box17503_8_gram712_run : box17503_8_gram711_left.bind (run row17503Orientation.signs 16 0x75a15198954354a153a851a8519874837183954387a1a3819381438190818031) = box17503_8_gram712_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x75a15198954354a153a851a8519874837183954387a1a3819381438190818031 box17503_8_gram712_run0_eq (box17503_8_gram712_run8_eq)

private def box17503_8_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram712_run8 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram712_left : Option (Grid 11) := box17503_8_gram712_leftRows.map Grid.ofRows
private theorem box17503_8_gram712_left_eq : splitChild? row17503Orientation.signs box17503_8_gram712_run8 0 0 1 10 (116038005602420) false = box17503_8_gram712_left := by decide +kernel

private def box17503_8_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram712_run8 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram712_right : Option (Grid 11) := box17503_8_gram712_rightRows.map Grid.ofRows
private theorem box17503_8_gram712_right_eq : splitChild? row17503Orientation.signs box17503_8_gram712_run8 0 0 1 10 (116038005602420) true = box17503_8_gram712_right := by decide +kernel

private def box17503_8_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram712_left.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a03153a851a864a775a184a174a1a381a941))).map Grid.toRows)
private def box17503_8_gram713_run0 : Option (Grid 11) := box17503_8_gram713_run0Rows.map Grid.ofRows
private theorem box17503_8_gram713_run0_eq : (box17503_8_gram712_left.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a03153a851a864a775a184a174a1a381a941)) = box17503_8_gram713_run0 := by decide +kernel

private def box17503_8_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram713_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a031))).map Grid.toRows)
private def box17503_8_gram713_run8 : Option (Grid 11) := box17503_8_gram713_run8Rows.map Grid.ofRows
private theorem box17503_8_gram713_run8_eq : (box17503_8_gram713_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a031)) = box17503_8_gram713_run8 := by decide +kernel

private def box17503_8_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram713_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a1))).map Grid.toRows)
private def box17503_8_gram713_run16 : Option (Grid 11) := box17503_8_gram713_run16Rows.map Grid.ofRows
private theorem box17503_8_gram713_run16_eq : (box17503_8_gram713_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a1)) = box17503_8_gram713_run16 := by decide +kernel

private def box17503_8_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram713_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a0))).map Grid.toRows)
private def box17503_8_gram713_run24 : Option (Grid 11) := box17503_8_gram713_run24Rows.map Grid.ofRows
private theorem box17503_8_gram713_run24_eq : (box17503_8_gram713_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a251425121a0)) = box17503_8_gram713_run24 := by decide +kernel

private theorem box17503_8_gram713_run : box17503_8_gram712_left.bind (run row17503Orientation.signs 32 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a03153a851a864a775a184a174a1a381a941) = box17503_8_gram713_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a03153a851a864a775a184a174a1a381a941 box17503_8_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a031 box17503_8_gram713_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a1 box17503_8_gram713_run16_eq (box17503_8_gram713_run24_eq)))

def box17503_8_gram713 : Tree 11 := .close 32 0x90525042953254a192a1a251425121a05120a210321021a942969276504397a154a192a140a14381a081a2517251a03153a851a864a775a184a174a1a381a941
private theorem box17503_8_gram713_checked : box17503_8_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram712_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram713_run (by decide +kernel)

private def box17503_8_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram712_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a94191a851a8519891a4718387a1a381))).map Grid.toRows)
private def box17503_8_gram714_run0 : Option (Grid 11) := box17503_8_gram714_run0Rows.map Grid.ofRows
private theorem box17503_8_gram714_run0_eq : (box17503_8_gram712_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a94191a851a8519891a4718387a1a381)) = box17503_8_gram714_run0 := by decide +kernel

private def box17503_8_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram714_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251))).map Grid.toRows)
private def box17503_8_gram714_run8 : Option (Grid 11) := box17503_8_gram714_run8Rows.map Grid.ofRows
private theorem box17503_8_gram714_run8_eq : (box17503_8_gram714_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251)) = box17503_8_gram714_run8 := by decide +kernel

private theorem box17503_8_gram714_run : box17503_8_gram712_right.bind (run row17503Orientation.signs 15 0x312032a921a9927697a1a2517251a94191a851a8519891a4718387a1a381) = box17503_8_gram714_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a1a2517251a94191a851a8519891a4718387a1a381 box17503_8_gram714_run0_eq (box17503_8_gram714_run8_eq)

def box17503_8_gram714 : Tree 11 := .close 15 0x312032a921a9927697a1a2517251a94191a851a8519891a4718387a1a381
private theorem box17503_8_gram714_checked : box17503_8_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram712_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram714_run (by decide +kernel)

def box17503_8_gram712 : Tree 11 := .split 16 0x75a15198954354a153a851a8519874837183954387a1a3819381438190818031 1 10 (116038005602420) box17503_8_gram713 box17503_8_gram714
private theorem box17503_8_gram712_checked : box17503_8_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram711_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram712_run box17503_8_gram712_left_eq box17503_8_gram712_right_eq box17503_8_gram713_checked box17503_8_gram714_checked

private def box17503_8_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram711_right.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a3718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram715_run0 : Option (Grid 11) := box17503_8_gram715_run0Rows.map Grid.ofRows
private theorem box17503_8_gram715_run0_eq : (box17503_8_gram711_right.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a3718387a184a140a1a3814381a08184318031)) = box17503_8_gram715_run0 := by decide +kernel

private def box17503_8_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram715_run0.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a37183))).map Grid.toRows)
private def box17503_8_gram715_run8 : Option (Grid 11) := box17503_8_gram715_run8Rows.map Grid.ofRows
private theorem box17503_8_gram715_run8_eq : (box17503_8_gram715_run0.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a37183)) = box17503_8_gram715_run8 := by decide +kernel

private def box17503_8_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram715_run8.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194504375a154a164a961a995a851989543))).map Grid.toRows)
private def box17503_8_gram715_run16 : Option (Grid 11) := box17503_8_gram715_run16Rows.map Grid.ofRows
private theorem box17503_8_gram715_run16_eq : (box17503_8_gram715_run8.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194504375a154a164a961a995a851989543)) = box17503_8_gram715_run16 := by decide +kernel

private def box17503_8_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram715_run16.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194))).map Grid.toRows)
private def box17503_8_gram715_run24 : Option (Grid 11) := box17503_8_gram715_run24Rows.map Grid.ofRows
private theorem box17503_8_gram715_run24_eq : (box17503_8_gram715_run16.bind (run row17503Orientation.signs 8 0x84608640863063106052657151986194)) = box17503_8_gram715_run24 := by decide +kernel

private theorem box17503_8_gram715_run : box17503_8_gram711_right.bind (run row17503Orientation.signs 32 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a3718387a184a140a1a3814381a08184318031) = box17503_8_gram715_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a3718387a184a140a1a3814381a08184318031 box17503_8_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a37183 box17503_8_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x84608640863063106052657151986194504375a154a164a961a995a851989543 box17503_8_gram715_run16_eq (box17503_8_gram715_run24_eq)))

def box17503_8_gram715 : Tree 11 := .close 32 0x84608640863063106052657151986194504375a154a164a961a995a85198954393814381a941403153a891a854a3718387a184a140a1a3814381a08184318031
private theorem box17503_8_gram715_checked : box17503_8_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram711_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram715_run (by decide +kernel)

def box17503_8_gram711 : Tree 11 := .split 5 0x54a153a891a851a8a381 1 8 (161374410411196) box17503_8_gram712 box17503_8_gram715
private theorem box17503_8_gram711_checked : box17503_8_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram709_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram711_run box17503_8_gram711_left_eq box17503_8_gram711_right_eq box17503_8_gram712_checked box17503_8_gram715_checked

def box17503_8_gram709 : Tree 11 := .split 4 0x903191a451a484a1 8 10 (-134972278045934) box17503_8_gram710 box17503_8_gram711
private theorem box17503_8_gram709_checked : box17503_8_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram697_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram709_run box17503_8_gram709_left_eq box17503_8_gram709_right_eq box17503_8_gram710_checked box17503_8_gram711_checked

def box17503_8_gram697 : Tree 11 := .split 3 0x908393818031 1 10 (109726581454583) box17503_8_gram698 box17503_8_gram709
private theorem box17503_8_gram697_checked : box17503_8_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram696_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram697_run box17503_8_gram697_left_eq box17503_8_gram697_right_eq box17503_8_gram698_checked box17503_8_gram709_checked

private def box17503_8_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram696_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431))).map Grid.toRows)
private def box17503_8_gram716_run0 : Option (Grid 11) := box17503_8_gram716_run0Rows.map Grid.ofRows
private theorem box17503_8_gram716_run0_eq : (box17503_8_gram696_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431)) = box17503_8_gram716_run0 := by decide +kernel

private theorem box17503_8_gram716_run : box17503_8_gram696_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431) = box17503_8_gram716_run0 :=
  box17503_8_gram716_run0_eq

private def box17503_8_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram716_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram716_left : Option (Grid 11) := box17503_8_gram716_leftRows.map Grid.ofRows
private theorem box17503_8_gram716_left_eq : splitChild? row17503Orientation.signs box17503_8_gram716_run0 0 0 1 10 (109726581454583) false = box17503_8_gram716_left := by decide +kernel

private def box17503_8_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram716_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram716_right : Option (Grid 11) := box17503_8_gram716_rightRows.map Grid.ofRows
private theorem box17503_8_gram716_right_eq : splitChild? row17503Orientation.signs box17503_8_gram716_run0 0 0 1 10 (109726581454583) true = box17503_8_gram716_right := by decide +kernel

private def box17503_8_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram716_left.bind (run row17503Orientation.signs 7 0x954353a854a14381a31051a884a1))).map Grid.toRows)
private def box17503_8_gram717_run0 : Option (Grid 11) := box17503_8_gram717_run0Rows.map Grid.ofRows
private theorem box17503_8_gram717_run0_eq : (box17503_8_gram716_left.bind (run row17503Orientation.signs 7 0x954353a854a14381a31051a884a1)) = box17503_8_gram717_run0 := by decide +kernel

private theorem box17503_8_gram717_run : box17503_8_gram716_left.bind (run row17503Orientation.signs 7 0x954353a854a14381a31051a884a1) = box17503_8_gram717_run0 :=
  box17503_8_gram717_run0_eq

private def box17503_8_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram717_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram717_left : Option (Grid 11) := box17503_8_gram717_leftRows.map Grid.ofRows
private theorem box17503_8_gram717_left_eq : splitChild? row17503Orientation.signs box17503_8_gram717_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram717_left := by decide +kernel

private def box17503_8_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram717_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram717_right : Option (Grid 11) := box17503_8_gram717_rightRows.map Grid.ofRows
private theorem box17503_8_gram717_right_eq : splitChild? row17503Orientation.signs box17503_8_gram717_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram717_right := by decide +kernel

private def box17503_8_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram717_left.bind (run row17503Orientation.signs 8 0x8132328182312130321032a882a521a0a310a210a285a081))).map Grid.toRows)
private def box17503_8_gram718_run0 : Option (Grid 11) := box17503_8_gram718_run0Rows.map Grid.ofRows
private theorem box17503_8_gram718_run0_eq : (box17503_8_gram717_left.bind (run row17503Orientation.signs 8 0x8132328182312130321032a882a521a0a310a210a285a081)) = box17503_8_gram718_run0 := by decide +kernel

private def box17503_8_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram718_run0.bind (run row17503Orientation.signs 4 0x8132328182312130))).map Grid.toRows)
private def box17503_8_gram718_run8 : Option (Grid 11) := box17503_8_gram718_run8Rows.map Grid.ofRows
private theorem box17503_8_gram718_run8_eq : (box17503_8_gram718_run0.bind (run row17503Orientation.signs 4 0x8132328182312130)) = box17503_8_gram718_run8 := by decide +kernel

private theorem box17503_8_gram718_run : box17503_8_gram717_left.bind (run row17503Orientation.signs 12 0x8132328182312130321032a882a521a0a310a210a285a081) = box17503_8_gram718_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8132328182312130321032a882a521a0a310a210a285a081 box17503_8_gram718_run0_eq (box17503_8_gram718_run8_eq)

def box17503_8_gram718 : Tree 11 := .close 12 0x8132328182312130321032a882a521a0a310a210a285a081
private theorem box17503_8_gram718_checked : box17503_8_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram718_run (by decide +kernel)

private def box17503_8_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram717_right.bind (run row17503Orientation.signs 7 0xa0414031619464a995a8a94191a8))).map Grid.toRows)
private def box17503_8_gram719_run0 : Option (Grid 11) := box17503_8_gram719_run0Rows.map Grid.ofRows
private theorem box17503_8_gram719_run0_eq : (box17503_8_gram717_right.bind (run row17503Orientation.signs 7 0xa0414031619464a995a8a94191a8)) = box17503_8_gram719_run0 := by decide +kernel

private theorem box17503_8_gram719_run : box17503_8_gram717_right.bind (run row17503Orientation.signs 7 0xa0414031619464a995a8a94191a8) = box17503_8_gram719_run0 :=
  box17503_8_gram719_run0_eq

private def box17503_8_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram719_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram719_left : Option (Grid 11) := box17503_8_gram719_leftRows.map Grid.ofRows
private theorem box17503_8_gram719_left_eq : splitChild? row17503Orientation.signs box17503_8_gram719_run0 0 0 1 8 (185849149819938) false = box17503_8_gram719_left := by decide +kernel

private def box17503_8_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram719_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram719_right : Option (Grid 11) := box17503_8_gram719_rightRows.map Grid.ofRows
private theorem box17503_8_gram719_right_eq : splitChild? row17503Orientation.signs box17503_8_gram719_run0 0 0 1 8 (185849149819938) true = box17503_8_gram719_right := by decide +kernel

private def box17503_8_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram719_left.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram720_run0 : Option (Grid 11) := box17503_8_gram720_run0Rows.map Grid.ofRows
private theorem box17503_8_gram720_run0_eq : (box17503_8_gram719_left.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a3814381a0818031)) = box17503_8_gram720_run0 := by decide +kernel

private def box17503_8_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram720_run0.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198))).map Grid.toRows)
private def box17503_8_gram720_run8 : Option (Grid 11) := box17503_8_gram720_run8Rows.map Grid.ofRows
private theorem box17503_8_gram720_run8_eq : (box17503_8_gram720_run0.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198)) = box17503_8_gram720_run8 := by decide +kernel

private def box17503_8_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram720_run8.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a1))).map Grid.toRows)
private def box17503_8_gram720_run16 : Option (Grid 11) := box17503_8_gram720_run16Rows.map Grid.ofRows
private theorem box17503_8_gram720_run16_eq : (box17503_8_gram720_run8.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a1)) = box17503_8_gram720_run16 := by decide +kernel

private def box17503_8_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram720_run16.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a251))).map Grid.toRows)
private def box17503_8_gram720_run24 : Option (Grid 11) := box17503_8_gram720_run24Rows.map Grid.ofRows
private theorem box17503_8_gram720_run24_eq : (box17503_8_gram720_run16.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a251)) = box17503_8_gram720_run24 := by decide +kernel

private def box17503_8_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram720_run24.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120))).map Grid.toRows)
private def box17503_8_gram720_run32 : Option (Grid 11) := box17503_8_gram720_run32Rows.map Grid.ofRows
private theorem box17503_8_gram720_run32_eq : (box17503_8_gram720_run24.bind (run row17503Orientation.signs 8 0xa2102176a28561948243725121a064806120)) = box17503_8_gram720_run32 := by decide +kernel

private def box17503_8_gram720_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram720_run32.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_8_gram720_run40 : Option (Grid 11) := box17503_8_gram720_run40Rows.map Grid.ofRows
private theorem box17503_8_gram720_run40_eq : (box17503_8_gram720_run32.bind (run row17503Orientation.signs 1 0xa210)) = box17503_8_gram720_run40 := by decide +kernel

private theorem box17503_8_gram720_run : box17503_8_gram719_left.bind (run row17503Orientation.signs 41 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a3814381a0818031) = box17503_8_gram720_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a3814381a0818031 box17503_8_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198 box17503_8_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a1 box17503_8_gram720_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a251 box17503_8_gram720_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa2102176a28561948243725121a064806120 box17503_8_gram720_run32_eq (box17503_8_gram720_run40_eq)))))

def box17503_8_gram720 : Tree 11 := .close 41 0xa2102176a28561948243725121a064806120321042969276605292a142a16571a25172514251a041403121a0504397a175a154a14381a251a041403121a053a85198718387a184a140a1a3814381a0818031
private theorem box17503_8_gram720_checked : box17503_8_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram720_run (by decide +kernel)

private def box17503_8_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram719_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384823121a0a210a3814381a0818431))).map Grid.toRows)
private def box17503_8_gram721_run0 : Option (Grid 11) := box17503_8_gram721_run0Rows.map Grid.ofRows
private theorem box17503_8_gram721_run0_eq : (box17503_8_gram719_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384823121a0a210a3814381a0818431)) = box17503_8_gram721_run0 := by decide +kernel

private def box17503_8_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram721_run0.bind (run row17503Orientation.signs 4 0x321032a882a5a285))).map Grid.toRows)
private def box17503_8_gram721_run8 : Option (Grid 11) := box17503_8_gram721_run8Rows.map Grid.ofRows
private theorem box17503_8_gram721_run8_eq : (box17503_8_gram721_run0.bind (run row17503Orientation.signs 4 0x321032a882a5a285)) = box17503_8_gram721_run8 := by decide +kernel

private theorem box17503_8_gram721_run : box17503_8_gram719_right.bind (run row17503Orientation.signs 12 0x321032a882a5a285a384823121a0a210a3814381a0818431) = box17503_8_gram721_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321032a882a5a285a384823121a0a210a3814381a0818431 box17503_8_gram721_run0_eq (box17503_8_gram721_run8_eq)

def box17503_8_gram721 : Tree 11 := .close 12 0x321032a882a5a285a384823121a0a210a3814381a0818431
private theorem box17503_8_gram721_checked : box17503_8_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram719_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram721_run (by decide +kernel)

def box17503_8_gram719 : Tree 11 := .split 7 0xa0414031619464a995a8a94191a8 1 8 (185849149819938) box17503_8_gram720 box17503_8_gram721
private theorem box17503_8_gram719_checked : box17503_8_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram717_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram719_run box17503_8_gram719_left_eq box17503_8_gram719_right_eq box17503_8_gram720_checked box17503_8_gram721_checked

def box17503_8_gram717 : Tree 11 := .split 7 0x954353a854a14381a31051a884a1 8 10 (-134972278045934) box17503_8_gram718 box17503_8_gram719
private theorem box17503_8_gram717_checked : box17503_8_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram716_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram717_run box17503_8_gram717_left_eq box17503_8_gram717_right_eq box17503_8_gram718_checked box17503_8_gram719_checked

private def box17503_8_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram716_right.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a891a851a891a484a140a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram722_run0 : Option (Grid 11) := box17503_8_gram722_run0Rows.map Grid.ofRows
private theorem box17503_8_gram722_run0_eq : (box17503_8_gram716_right.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a891a851a891a484a140a1a381a081a941)) = box17503_8_gram722_run0 := by decide +kernel

private def box17503_8_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram722_run0.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a8))).map Grid.toRows)
private def box17503_8_gram722_run8 : Option (Grid 11) := box17503_8_gram722_run8Rows.map Grid.ofRows
private theorem box17503_8_gram722_run8_eq : (box17503_8_gram722_run0.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a8)) = box17503_8_gram722_run8 := by decide +kernel

private def box17503_8_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram722_run8.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a1))).map Grid.toRows)
private def box17503_8_gram722_run16 : Option (Grid 11) := box17503_8_gram722_run16Rows.map Grid.ofRows
private theorem box17503_8_gram722_run16_eq : (box17503_8_gram722_run8.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a1)) = box17503_8_gram722_run16 := by decide +kernel

private def box17503_8_gram722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram722_run16.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a9))).map Grid.toRows)
private def box17503_8_gram722_run24 : Option (Grid 11) := box17503_8_gram722_run24Rows.map Grid.ofRows
private theorem box17503_8_gram722_run24_eq : (box17503_8_gram722_run16.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a9)) = box17503_8_gram722_run24 := by decide +kernel

private def box17503_8_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram722_run24.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a251))).map Grid.toRows)
private def box17503_8_gram722_run32 : Option (Grid 11) := box17503_8_gram722_run32Rows.map Grid.ofRows
private theorem box17503_8_gram722_run32_eq : (box17503_8_gram722_run24.bind (run row17503Orientation.signs 8 0x80648692648260828462865292a142a1a251)) = box17503_8_gram722_run32 := by decide +kernel

private def box17503_8_gram722_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram722_run32.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_8_gram722_run40 : Option (Grid 11) := box17503_8_gram722_run40Rows.map Grid.ofRows
private theorem box17503_8_gram722_run40_eq : (box17503_8_gram722_run32.bind (run row17503Orientation.signs 1 0x8064)) = box17503_8_gram722_run40 := by decide +kernel

private theorem box17503_8_gram722_run : box17503_8_gram716_right.bind (run row17503Orientation.signs 41 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a891a851a891a484a140a1a381a081a941) = box17503_8_gram722_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a891a851a891a484a140a1a381a081a941 box17503_8_gram722_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a8 box17503_8_gram722_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a1 box17503_8_gram722_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a9 box17503_8_gram722_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x80648692648260828462865292a142a1a251 box17503_8_gram722_run32_eq (box17503_8_gram722_run40_eq)))))

def box17503_8_gram722 : Tree 11 := .close 41 0x80648692648260828462865292a142a1a25142518231403165212130321064a961a932a85198429682a5619495a354a192a193814381a94121a0a310a21064a953a891a851a891a484a140a1a381a081a941
private theorem box17503_8_gram722_checked : box17503_8_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram716_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram722_run (by decide +kernel)

def box17503_8_gram716 : Tree 11 := .split 4 0x938191a8a0818431 1 10 (109726581454583) box17503_8_gram717 box17503_8_gram722
private theorem box17503_8_gram716_checked : box17503_8_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram696_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram716_run box17503_8_gram716_left_eq box17503_8_gram716_right_eq box17503_8_gram717_checked box17503_8_gram722_checked

def box17503_8_gram696 : Tree 11 := .split 3 0x91a882a5a285 1 8 (173611780115567) box17503_8_gram697 box17503_8_gram716
theorem box17503_8_gram696_checked : box17503_8_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram695_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram696_run box17503_8_gram696_left_eq box17503_8_gram696_right_eq box17503_8_gram697_checked box17503_8_gram716_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
