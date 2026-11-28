module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram958_left.bind (run row17503Orientation.signs 4 0x938175a891a851a8))).map Grid.toRows)
private def box17503_11_gram959_run0 : Option (Grid 11) := box17503_11_gram959_run0Rows.map Grid.ofRows
private theorem box17503_11_gram959_run0_eq : (box17503_11_gram958_left.bind (run row17503Orientation.signs 4 0x938175a891a851a8)) = box17503_11_gram959_run0 := by decide +kernel

private theorem box17503_11_gram959_run : box17503_11_gram958_left.bind (run row17503Orientation.signs 4 0x938175a891a851a8) = box17503_11_gram959_run0 :=
  box17503_11_gram959_run0_eq

private def box17503_11_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram959_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram959_left : Option (Grid 11) := box17503_11_gram959_leftRows.map Grid.ofRows
private theorem box17503_11_gram959_left_eq : splitChild? row17503Orientation.signs box17503_11_gram959_run0 0 0 1 10 (112041907122222) false = box17503_11_gram959_left := by decide +kernel

private def box17503_11_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram959_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram959_right : Option (Grid 11) := box17503_11_gram959_rightRows.map Grid.ofRows
private theorem box17503_11_gram959_right_eq : splitChild? row17503Orientation.signs box17503_11_gram959_run0 0 0 1 10 (112041907122222) true = box17503_11_gram959_right := by decide +kernel

private def box17503_11_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram959_left.bind (run row17503Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box17503_11_gram960_run0 : Option (Grid 11) := box17503_11_gram960_run0Rows.map Grid.ofRows
private theorem box17503_11_gram960_run0_eq : (box17503_11_gram959_left.bind (run row17503Orientation.signs 2 0x75a1a941)) = box17503_11_gram960_run0 := by decide +kernel

private theorem box17503_11_gram960_run : box17503_11_gram959_left.bind (run row17503Orientation.signs 2 0x75a1a941) = box17503_11_gram960_run0 :=
  box17503_11_gram960_run0_eq

private def box17503_11_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram960_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram960_left : Option (Grid 11) := box17503_11_gram960_leftRows.map Grid.ofRows
private theorem box17503_11_gram960_left_eq : splitChild? row17503Orientation.signs box17503_11_gram960_run0 0 0 1 8 (163049309957412) false = box17503_11_gram960_left := by decide +kernel

private def box17503_11_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram960_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram960_right : Option (Grid 11) := box17503_11_gram960_rightRows.map Grid.ofRows
private theorem box17503_11_gram960_right_eq : splitChild? row17503Orientation.signs box17503_11_gram960_run0 0 0 1 8 (163049309957412) true = box17503_11_gram960_right := by decide +kernel

private def box17503_11_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram960_left.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a25153a851a887a3a083908384a1a3818031))).map Grid.toRows)
private def box17503_11_gram961_run0 : Option (Grid 11) := box17503_11_gram961_run0Rows.map Grid.ofRows
private theorem box17503_11_gram961_run0_eq : (box17503_11_gram960_left.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a25153a851a887a3a083908384a1a3818031)) = box17503_11_gram961_run0 := by decide +kernel

private def box17503_11_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram961_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a251))).map Grid.toRows)
private def box17503_11_gram961_run8 : Option (Grid 11) := box17503_11_gram961_run8Rows.map Grid.ofRows
private theorem box17503_11_gram961_run8_eq : (box17503_11_gram961_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a251)) = box17503_11_gram961_run8 := by decide +kernel

private def box17503_11_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram961_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a1))).map Grid.toRows)
private def box17503_11_gram961_run16 : Option (Grid 11) := box17503_11_gram961_run16Rows.map Grid.ofRows
private theorem box17503_11_gram961_run16_eq : (box17503_11_gram961_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a1)) = box17503_11_gram961_run16 := by decide +kernel

private def box17503_11_gram961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram961_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0))).map Grid.toRows)
private def box17503_11_gram961_run24 : Option (Grid 11) := box17503_11_gram961_run24Rows.map Grid.ofRows
private theorem box17503_11_gram961_run24_eq : (box17503_11_gram961_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0)) = box17503_11_gram961_run24 := by decide +kernel

private def box17503_11_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram961_run24.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a94172969543))).map Grid.toRows)
private def box17503_11_gram961_run32 : Option (Grid 11) := box17503_11_gram961_run32Rows.map Grid.ofRows
private theorem box17503_11_gram961_run32_eq : (box17503_11_gram961_run24.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a94172969543)) = box17503_11_gram961_run32 := by decide +kernel

private def box17503_11_gram961_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram961_run32.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980))).map Grid.toRows)
private def box17503_11_gram961_run40 : Option (Grid 11) := box17503_11_gram961_run40Rows.map Grid.ofRows
private theorem box17503_11_gram961_run40_eq : (box17503_11_gram961_run32.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a492a1a941a980)) = box17503_11_gram961_run40 := by decide +kernel

private def box17503_11_gram961_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram961_run40.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_11_gram961_run48 : Option (Grid 11) := box17503_11_gram961_run48Rows.map Grid.ofRows
private theorem box17503_11_gram961_run48_eq : (box17503_11_gram961_run40.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_11_gram961_run48 := by decide +kernel

private theorem box17503_11_gram961_run : box17503_11_gram960_left.bind (run row17503Orientation.signs 49 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a25153a851a887a3a083908384a1a3818031) = box17503_11_gram961_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a25153a851a887a3a083908384a1a3818031 box17503_11_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a251 box17503_11_gram961_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a1 box17503_11_gram961_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0 box17503_11_gram961_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a94172969543 box17503_11_gram961_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a721977296927697a491a492a1a941a980 box17503_11_gram961_run40_eq (box17503_11_gram961_run48_eq))))))

def box17503_11_gram961 : Tree 11 := .close 49 0x21a721977296927697a491a492a1a941a980918090a29762905292a1a9417296954391a2a94191a292a1a94191a2725121a0a28582a0a28582a0a98050a8908475a174a154a190a140a174814381a081a25153a851a887a3a083908384a1a3818031
private theorem box17503_11_gram961_checked : box17503_11_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram960_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram961_run (by decide +kernel)

private def box17503_11_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram960_right.bind (run row17503Orientation.signs 8 0x7451a251a041403151a85198954354a190a193814381a941a03153a891a851a8908384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram962_run0 : Option (Grid 11) := box17503_11_gram962_run0Rows.map Grid.ofRows
private theorem box17503_11_gram962_run0_eq : (box17503_11_gram960_right.bind (run row17503Orientation.signs 8 0x7451a251a041403151a85198954354a190a193814381a941a03153a891a851a8908384a1a381a0818031)) = box17503_11_gram962_run0 := by decide +kernel

private def box17503_11_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram962_run0.bind (run row17503Orientation.signs 8 0x7451a251a041403151a85198954354a190a193814381a941a031))).map Grid.toRows)
private def box17503_11_gram962_run8 : Option (Grid 11) := box17503_11_gram962_run8Rows.map Grid.ofRows
private theorem box17503_11_gram962_run8_eq : (box17503_11_gram962_run0.bind (run row17503Orientation.signs 8 0x7451a251a041403151a85198954354a190a193814381a941a031)) = box17503_11_gram962_run8 := by decide +kernel

private def box17503_11_gram962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram962_run8.bind (run row17503Orientation.signs 5 0x7451a251a041403151a8))).map Grid.toRows)
private def box17503_11_gram962_run16 : Option (Grid 11) := box17503_11_gram962_run16Rows.map Grid.ofRows
private theorem box17503_11_gram962_run16_eq : (box17503_11_gram962_run8.bind (run row17503Orientation.signs 5 0x7451a251a041403151a8)) = box17503_11_gram962_run16 := by decide +kernel

private theorem box17503_11_gram962_run : box17503_11_gram960_right.bind (run row17503Orientation.signs 21 0x7451a251a041403151a85198954354a190a193814381a941a03153a891a851a8908384a1a381a0818031) = box17503_11_gram962_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x7451a251a041403151a85198954354a190a193814381a941a03153a891a851a8908384a1a381a0818031 box17503_11_gram962_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x7451a251a041403151a85198954354a190a193814381a941a031 box17503_11_gram962_run8_eq (box17503_11_gram962_run16_eq))

private def box17503_11_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram962_run16 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram962_left : Option (Grid 11) := box17503_11_gram962_leftRows.map Grid.ofRows
private theorem box17503_11_gram962_left_eq : splitChild? row17503Orientation.signs box17503_11_gram962_run16 0 0 1 10 (105803749436502) false = box17503_11_gram962_left := by decide +kernel

private def box17503_11_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram962_run16 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram962_right : Option (Grid 11) := box17503_11_gram962_rightRows.map Grid.ofRows
private theorem box17503_11_gram962_right_eq : splitChild? row17503Orientation.signs box17503_11_gram962_run16 0 0 1 10 (105803749436502) true = box17503_11_gram962_right := by decide +kernel

private def box17503_11_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram962_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram963_run0 : Option (Grid 11) := box17503_11_gram963_run0Rows.map Grid.ofRows
private theorem box17503_11_gram963_run0_eq : (box17503_11_gram962_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a251a94121a0)) = box17503_11_gram963_run0 := by decide +kernel

private def box17503_11_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram963_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a0))).map Grid.toRows)
private def box17503_11_gram963_run8 : Option (Grid 11) := box17503_11_gram963_run8Rows.map Grid.ofRows
private theorem box17503_11_gram963_run8_eq : (box17503_11_gram963_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a0)) = box17503_11_gram963_run8 := by decide +kernel

private def box17503_11_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram963_run8.bind (run row17503Orientation.signs 7 0xa25121a05120a21021a9927697a1))).map Grid.toRows)
private def box17503_11_gram963_run16 : Option (Grid 11) := box17503_11_gram963_run16Rows.map Grid.ofRows
private theorem box17503_11_gram963_run16_eq : (box17503_11_gram963_run8.bind (run row17503Orientation.signs 7 0xa25121a05120a21021a9927697a1)) = box17503_11_gram963_run16 := by decide +kernel

private theorem box17503_11_gram963_run : box17503_11_gram962_left.bind (run row17503Orientation.signs 23 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a251a94121a0) = box17503_11_gram963_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a251a94121a0 box17503_11_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a0 box17503_11_gram963_run8_eq (box17503_11_gram963_run16_eq))

def box17503_11_gram963 : Tree 11 := .close 23 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a251a94121a0
private theorem box17503_11_gram963_checked : box17503_11_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram962_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram963_run (by decide +kernel)

private def box17503_11_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram962_right.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a850a891a4718387a184a1a381a081a031))).map Grid.toRows)
private def box17503_11_gram964_run0 : Option (Grid 11) := box17503_11_gram964_run0Rows.map Grid.ofRows
private theorem box17503_11_gram964_run0_eq : (box17503_11_gram962_right.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a850a891a4718387a184a1a381a081a031)) = box17503_11_gram964_run0 := by decide +kernel

private def box17503_11_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run0.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a8))).map Grid.toRows)
private def box17503_11_gram964_run8 : Option (Grid 11) := box17503_11_gram964_run8Rows.map Grid.ofRows
private theorem box17503_11_gram964_run8_eq : (box17503_11_gram964_run0.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a8)) = box17503_11_gram964_run8 := by decide +kernel

private def box17503_11_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run8.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1))).map Grid.toRows)
private def box17503_11_gram964_run16 : Option (Grid 11) := box17503_11_gram964_run16Rows.map Grid.ofRows
private theorem box17503_11_gram964_run16_eq : (box17503_11_gram964_run8.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1)) = box17503_11_gram964_run16 := by decide +kernel

private def box17503_11_gram964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run16.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251))).map Grid.toRows)
private def box17503_11_gram964_run24 : Option (Grid 11) := box17503_11_gram964_run24Rows.map Grid.ofRows
private theorem box17503_11_gram964_run24_eq : (box17503_11_gram964_run16.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251)) = box17503_11_gram964_run24 := by decide +kernel

private def box17503_11_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run24.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a251))).map Grid.toRows)
private def box17503_11_gram964_run32 : Option (Grid 11) := box17503_11_gram964_run32Rows.map Grid.ofRows
private theorem box17503_11_gram964_run32_eq : (box17503_11_gram964_run24.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a251)) = box17503_11_gram964_run32 := by decide +kernel

private def box17503_11_gram964_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run32.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a03210))).map Grid.toRows)
private def box17503_11_gram964_run40 : Option (Grid 11) := box17503_11_gram964_run40Rows.map Grid.ofRows
private theorem box17503_11_gram964_run40_eq : (box17503_11_gram964_run32.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a03210)) = box17503_11_gram964_run40 := by decide +kernel

private def box17503_11_gram964_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run40.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a285))).map Grid.toRows)
private def box17503_11_gram964_run48 : Option (Grid 11) := box17503_11_gram964_run48Rows.map Grid.ofRows
private theorem box17503_11_gram964_run48_eq : (box17503_11_gram964_run40.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a285)) = box17503_11_gram964_run48 := by decide +kernel

private def box17503_11_gram964_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run48.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a1))).map Grid.toRows)
private def box17503_11_gram964_run56 : Option (Grid 11) := box17503_11_gram964_run56Rows.map Grid.ofRows
private theorem box17503_11_gram964_run56_eq : (box17503_11_gram964_run48.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a1)) = box17503_11_gram964_run56 := by decide +kernel

private def box17503_11_gram964_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run56.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a091803210649772969276))).map Grid.toRows)
private def box17503_11_gram964_run64 : Option (Grid 11) := box17503_11_gram964_run64Rows.map Grid.ofRows
private theorem box17503_11_gram964_run64_eq : (box17503_11_gram964_run56.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a091803210649772969276)) = box17503_11_gram964_run64 := by decide +kernel

private def box17503_11_gram964_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run64.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a271))).map Grid.toRows)
private def box17503_11_gram964_run72 : Option (Grid 11) := box17503_11_gram964_run72Rows.map Grid.ofRows
private theorem box17503_11_gram964_run72_eq : (box17503_11_gram964_run64.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a271)) = box17503_11_gram964_run72 := by decide +kernel

private def box17503_11_gram964_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run72.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276))).map Grid.toRows)
private def box17503_11_gram964_run80 : Option (Grid 11) := box17503_11_gram964_run80Rows.map Grid.ofRows
private theorem box17503_11_gram964_run80_eq : (box17503_11_gram964_run72.bind (run row17503Orientation.signs 8 0xa852a291a251a941a241823191802130321021a932a89276)) = box17503_11_gram964_run80 := by decide +kernel

private def box17503_11_gram964_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram964_run80.bind (run row17503Orientation.signs 4 0xa852a291a251a941))).map Grid.toRows)
private def box17503_11_gram964_run88 : Option (Grid 11) := box17503_11_gram964_run88Rows.map Grid.ofRows
private theorem box17503_11_gram964_run88_eq : (box17503_11_gram964_run80.bind (run row17503Orientation.signs 4 0xa852a291a251a941)) = box17503_11_gram964_run88 := by decide +kernel

private theorem box17503_11_gram964_run : box17503_11_gram962_right.bind (run row17503Orientation.signs 92 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a850a891a4718387a184a1a381a081a031) = box17503_11_gram964_run88 :=
  run_from_eq row17503Orientation.signs 8 84 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a850a891a4718387a184a1a381a081a031 box17503_11_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 76 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a8 box17503_11_gram964_run8_eq (run_from_eq row17503Orientation.signs 8 68 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1 box17503_11_gram964_run16_eq (run_from_eq row17503Orientation.signs 8 60 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251 box17503_11_gram964_run24_eq (run_from_eq row17503Orientation.signs 8 52 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a251 box17503_11_gram964_run32_eq (run_from_eq row17503Orientation.signs 8 44 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a03210 box17503_11_gram964_run40_eq (run_from_eq row17503Orientation.signs 8 36 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a285 box17503_11_gram964_run48_eq (run_from_eq row17503Orientation.signs 8 28 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a1 box17503_11_gram964_run56_eq (run_from_eq row17503Orientation.signs 8 20 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a091803210649772969276 box17503_11_gram964_run64_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a271 box17503_11_gram964_run72_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a291a251a941a241823191802130321021a932a89276 box17503_11_gram964_run80_eq (box17503_11_gram964_run88_eq)))))))))))

def box17503_11_gram964 : Tree 11 := .close 92 0xa852a291a251a941a241823191802130321021a932a89276427682a5a2858243905292a142a1a2717251a94121a0918032106497729692764276a28582439762905297a175a192a142a1725121a03210729692764276a2857183824392a142a1a251725121a032107296427687a597a175a174a192a1a25121a0519872969276718392a1a2517251425121a064a995a887a5954397a175a1938143819081a251a94121a091a851a850a891a4718387a184a1a381a081a031
private theorem box17503_11_gram964_checked : box17503_11_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram962_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram964_run (by decide +kernel)

def box17503_11_gram962 : Tree 11 := .split 21 0x7451a251a041403151a85198954354a190a193814381a941a03153a891a851a8908384a1a381a0818031 1 10 (105803749436502) box17503_11_gram963 box17503_11_gram964
private theorem box17503_11_gram962_checked : box17503_11_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram960_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram962_run box17503_11_gram962_left_eq box17503_11_gram962_right_eq box17503_11_gram963_checked box17503_11_gram964_checked

def box17503_11_gram960 : Tree 11 := .split 2 0x75a1a941 1 8 (163049309957412) box17503_11_gram961 box17503_11_gram962
private theorem box17503_11_gram960_checked : box17503_11_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram959_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram960_run box17503_11_gram960_left_eq box17503_11_gram960_right_eq box17503_11_gram961_checked box17503_11_gram962_checked

private def box17503_11_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram959_right.bind (run row17503Orientation.signs 7 0x90a1a941903191a891a451a4a081))).map Grid.toRows)
private def box17503_11_gram965_run0 : Option (Grid 11) := box17503_11_gram965_run0Rows.map Grid.ofRows
private theorem box17503_11_gram965_run0_eq : (box17503_11_gram959_right.bind (run row17503Orientation.signs 7 0x90a1a941903191a891a451a4a081)) = box17503_11_gram965_run0 := by decide +kernel

private theorem box17503_11_gram965_run : box17503_11_gram959_right.bind (run row17503Orientation.signs 7 0x90a1a941903191a891a451a4a081) = box17503_11_gram965_run0 :=
  box17503_11_gram965_run0_eq

private def box17503_11_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram965_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram965_left : Option (Grid 11) := box17503_11_gram965_leftRows.map Grid.ofRows
private theorem box17503_11_gram965_left_eq : splitChild? row17503Orientation.signs box17503_11_gram965_run0 0 0 1 8 (163049309957412) false = box17503_11_gram965_left := by decide +kernel

private def box17503_11_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram965_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram965_right : Option (Grid 11) := box17503_11_gram965_rightRows.map Grid.ofRows
private theorem box17503_11_gram965_right_eq : splitChild? row17503Orientation.signs box17503_11_gram965_run0 0 0 1 8 (163049309957412) true = box17503_11_gram965_right := by decide +kernel

private def box17503_11_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram965_left.bind (run row17503Orientation.signs 8 0xa081a251a04151a85198954354a14381408153a8718387a184a1a38193818031))).map Grid.toRows)
private def box17503_11_gram966_run0 : Option (Grid 11) := box17503_11_gram966_run0Rows.map Grid.ofRows
private theorem box17503_11_gram966_run0_eq : (box17503_11_gram965_left.bind (run row17503Orientation.signs 8 0xa081a251a04151a85198954354a14381408153a8718387a184a1a38193818031)) = box17503_11_gram966_run0 := by decide +kernel

private def box17503_11_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram966_run0.bind (run row17503Orientation.signs 8 0xa081a251a04151a85198954354a14381))).map Grid.toRows)
private def box17503_11_gram966_run8 : Option (Grid 11) := box17503_11_gram966_run8Rows.map Grid.ofRows
private theorem box17503_11_gram966_run8_eq : (box17503_11_gram966_run0.bind (run row17503Orientation.signs 8 0xa081a251a04151a85198954354a14381)) = box17503_11_gram966_run8 := by decide +kernel

private theorem box17503_11_gram966_run : box17503_11_gram965_left.bind (run row17503Orientation.signs 16 0xa081a251a04151a85198954354a14381408153a8718387a184a1a38193818031) = box17503_11_gram966_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa081a251a04151a85198954354a14381408153a8718387a184a1a38193818031 box17503_11_gram966_run0_eq (box17503_11_gram966_run8_eq)

private def box17503_11_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram966_run8 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram966_left : Option (Grid 11) := box17503_11_gram966_leftRows.map Grid.ofRows
private theorem box17503_11_gram966_left_eq : splitChild? row17503Orientation.signs box17503_11_gram966_run8 0 0 1 10 (118280064807941) false = box17503_11_gram966_left := by decide +kernel

private def box17503_11_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram966_run8 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram966_right : Option (Grid 11) := box17503_11_gram966_rightRows.map Grid.ofRows
private theorem box17503_11_gram966_right_eq : splitChild? row17503Orientation.signs box17503_11_gram966_run8 0 0 1 10 (118280064807941) true = box17503_11_gram966_right := by decide +kernel

private def box17503_11_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram966_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a887a375a184a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram967_run0 : Option (Grid 11) := box17503_11_gram967_run0Rows.map Grid.ofRows
private theorem box17503_11_gram967_run0_eq : (box17503_11_gram966_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a887a375a184a1a381a081a251a94121a0)) = box17503_11_gram967_run0 := by decide +kernel

private def box17503_11_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram967_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a8))).map Grid.toRows)
private def box17503_11_gram967_run8 : Option (Grid 11) := box17503_11_gram967_run8Rows.map Grid.ofRows
private theorem box17503_11_gram967_run8_eq : (box17503_11_gram967_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a8)) = box17503_11_gram967_run8 := by decide +kernel

private def box17503_11_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram967_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a1))).map Grid.toRows)
private def box17503_11_gram967_run16 : Option (Grid 11) := box17503_11_gram967_run16Rows.map Grid.ofRows
private theorem box17503_11_gram967_run16_eq : (box17503_11_gram967_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a1)) = box17503_11_gram967_run16 := by decide +kernel

private def box17503_11_gram967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram967_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a032107296))).map Grid.toRows)
private def box17503_11_gram967_run24 : Option (Grid 11) := box17503_11_gram967_run24Rows.map Grid.ofRows
private theorem box17503_11_gram967_run24_eq : (box17503_11_gram967_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1725121a032107296)) = box17503_11_gram967_run24 := by decide +kernel

private def box17503_11_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram967_run24.bind (run row17503Orientation.signs 4 0x4296927664536592))).map Grid.toRows)
private def box17503_11_gram967_run32 : Option (Grid 11) := box17503_11_gram967_run32Rows.map Grid.ofRows
private theorem box17503_11_gram967_run32_eq : (box17503_11_gram967_run24.bind (run row17503Orientation.signs 4 0x4296927664536592)) = box17503_11_gram967_run32 := by decide +kernel

private theorem box17503_11_gram967_run : box17503_11_gram966_left.bind (run row17503Orientation.signs 36 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a887a375a184a1a381a081a251a94121a0) = box17503_11_gram967_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a887a375a184a1a381a081a251a94121a0 box17503_11_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a8 box17503_11_gram967_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a1 box17503_11_gram967_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x4296927664536592637297a192a142a1725121a032107296 box17503_11_gram967_run24_eq (box17503_11_gram967_run32_eq))))

def box17503_11_gram967 : Tree 11 := .close 36 0x4296927664536592637297a192a142a1725121a0321072969276a285718397a187a175a154a192a14381a2517251425182a021a053a851a887a375a184a1a381a081a251a94121a0
private theorem box17503_11_gram967_checked : box17503_11_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram966_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram967_run (by decide +kernel)

private def box17503_11_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram966_right.bind (run row17503Orientation.signs 8 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a851a891a4718387a175a1a081a25121a0))).map Grid.toRows)
private def box17503_11_gram968_run0 : Option (Grid 11) := box17503_11_gram968_run0Rows.map Grid.ofRows
private theorem box17503_11_gram968_run0_eq : (box17503_11_gram966_right.bind (run row17503Orientation.signs 8 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a851a891a4718387a175a1a081a25121a0)) = box17503_11_gram968_run0 := by decide +kernel

private def box17503_11_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram968_run0.bind (run row17503Orientation.signs 8 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_11_gram968_run8 : Option (Grid 11) := box17503_11_gram968_run8Rows.map Grid.ofRows
private theorem box17503_11_gram968_run8_eq : (box17503_11_gram968_run0.bind (run row17503Orientation.signs 8 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a8)) = box17503_11_gram968_run8 := by decide +kernel

private def box17503_11_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram968_run8.bind (run row17503Orientation.signs 8 0x321032a821977296927682a5976292a1a271a251725121a072969276))).map Grid.toRows)
private def box17503_11_gram968_run16 : Option (Grid 11) := box17503_11_gram968_run16Rows.map Grid.ofRows
private theorem box17503_11_gram968_run16_eq : (box17503_11_gram968_run8.bind (run row17503Orientation.signs 8 0x321032a821977296927682a5976292a1a271a251725121a072969276)) = box17503_11_gram968_run16 := by decide +kernel

private def box17503_11_gram968_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram968_run16.bind (run row17503Orientation.signs 6 0x321032a821977296927682a5))).map Grid.toRows)
private def box17503_11_gram968_run24 : Option (Grid 11) := box17503_11_gram968_run24Rows.map Grid.ofRows
private theorem box17503_11_gram968_run24_eq : (box17503_11_gram968_run16.bind (run row17503Orientation.signs 6 0x321032a821977296927682a5)) = box17503_11_gram968_run24 := by decide +kernel

private theorem box17503_11_gram968_run : box17503_11_gram966_right.bind (run row17503Orientation.signs 30 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a851a891a4718387a175a1a081a25121a0) = box17503_11_gram968_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a851a891a4718387a175a1a081a25121a0 box17503_11_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a8 box17503_11_gram968_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a821977296927682a5976292a1a271a251725121a072969276 box17503_11_gram968_run16_eq (box17503_11_gram968_run24_eq)))

def box17503_11_gram968 : Tree 11 := .close 30 0x321032a821977296927682a5976292a1a271a251725121a07296927697a175a192a1a2517251a94121a091a851a891a4718387a175a1a081a25121a0
private theorem box17503_11_gram968_checked : box17503_11_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram966_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram968_run (by decide +kernel)

def box17503_11_gram966 : Tree 11 := .split 16 0xa081a251a04151a85198954354a14381408153a8718387a184a1a38193818031 1 10 (118280064807941) box17503_11_gram967 box17503_11_gram968
private theorem box17503_11_gram966_checked : box17503_11_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram965_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram966_run box17503_11_gram966_left_eq box17503_11_gram966_right_eq box17503_11_gram967_checked box17503_11_gram968_checked

private def box17503_11_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram965_right.bind (run row17503Orientation.signs 8 0x5198403195a8954354a193814381a94153a891a884a1a381a081908184318031))).map Grid.toRows)
private def box17503_11_gram969_run0 : Option (Grid 11) := box17503_11_gram969_run0Rows.map Grid.ofRows
private theorem box17503_11_gram969_run0_eq : (box17503_11_gram965_right.bind (run row17503Orientation.signs 8 0x5198403195a8954354a193814381a94153a891a884a1a381a081908184318031)) = box17503_11_gram969_run0 := by decide +kernel

private def box17503_11_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram969_run0.bind (run row17503Orientation.signs 8 0x5198403195a8954354a193814381a941))).map Grid.toRows)
private def box17503_11_gram969_run8 : Option (Grid 11) := box17503_11_gram969_run8Rows.map Grid.ofRows
private theorem box17503_11_gram969_run8_eq : (box17503_11_gram969_run0.bind (run row17503Orientation.signs 8 0x5198403195a8954354a193814381a941)) = box17503_11_gram969_run8 := by decide +kernel

private theorem box17503_11_gram969_run : box17503_11_gram965_right.bind (run row17503Orientation.signs 16 0x5198403195a8954354a193814381a94153a891a884a1a381a081908184318031) = box17503_11_gram969_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x5198403195a8954354a193814381a94153a891a884a1a381a081908184318031 box17503_11_gram969_run0_eq (box17503_11_gram969_run8_eq)

private def box17503_11_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram969_run8 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram969_left : Option (Grid 11) := box17503_11_gram969_leftRows.map Grid.ofRows
private theorem box17503_11_gram969_left_eq : splitChild? row17503Orientation.signs box17503_11_gram969_run8 0 0 1 10 (118280064807941) false = box17503_11_gram969_left := by decide +kernel

private def box17503_11_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram969_run8 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram969_right : Option (Grid 11) := box17503_11_gram969_rightRows.map Grid.ofRows
private theorem box17503_11_gram969_right_eq : splitChild? row17503Orientation.signs box17503_11_gram969_run8 0 0 1 10 (118280064807941) true = box17503_11_gram969_right := by decide +kernel

private def box17503_11_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram969_left.bind (run row17503Orientation.signs 8 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a861a8718387a184a154a140a1a381a941))).map Grid.toRows)
private def box17503_11_gram970_run0 : Option (Grid 11) := box17503_11_gram970_run0Rows.map Grid.ofRows
private theorem box17503_11_gram970_run0_eq : (box17503_11_gram969_left.bind (run row17503Orientation.signs 8 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a861a8718387a184a154a140a1a381a941)) = box17503_11_gram970_run0 := by decide +kernel

private def box17503_11_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram970_run0.bind (run row17503Orientation.signs 8 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a8))).map Grid.toRows)
private def box17503_11_gram970_run8 : Option (Grid 11) := box17503_11_gram970_run8Rows.map Grid.ofRows
private theorem box17503_11_gram970_run8_eq : (box17503_11_gram970_run0.bind (run row17503Orientation.signs 8 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a8)) = box17503_11_gram970_run8 := by decide +kernel

private def box17503_11_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram970_run8.bind (run row17503Orientation.signs 8 0x864161808460861061946084605265718690648091806120509890766194605286716571648061206194605264805043605265714031215061945043))).map Grid.toRows)
private def box17503_11_gram970_run16 : Option (Grid 11) := box17503_11_gram970_run16Rows.map Grid.ofRows
private theorem box17503_11_gram970_run16_eq : (box17503_11_gram970_run8.bind (run row17503Orientation.signs 8 0x864161808460861061946084605265718690648091806120509890766194605286716571648061206194605264805043605265714031215061945043)) = box17503_11_gram970_run16 := by decide +kernel

private def box17503_11_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram970_run16.bind (run row17503Orientation.signs 8 0x8641618084608610619460846052657186906480918061205098907661946052867165716480612061946052))).map Grid.toRows)
private def box17503_11_gram970_run24 : Option (Grid 11) := box17503_11_gram970_run24Rows.map Grid.ofRows
private theorem box17503_11_gram970_run24_eq : (box17503_11_gram970_run16.bind (run row17503Orientation.signs 8 0x8641618084608610619460846052657186906480918061205098907661946052867165716480612061946052)) = box17503_11_gram970_run24 := by decide +kernel

private def box17503_11_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram970_run24.bind (run row17503Orientation.signs 8 0x86416180846086106194608460526571869064809180612050989076))).map Grid.toRows)
private def box17503_11_gram970_run32 : Option (Grid 11) := box17503_11_gram970_run32Rows.map Grid.ofRows
private theorem box17503_11_gram970_run32_eq : (box17503_11_gram970_run24.bind (run row17503Orientation.signs 8 0x86416180846086106194608460526571869064809180612050989076)) = box17503_11_gram970_run32 := by decide +kernel

private def box17503_11_gram970_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram970_run32.bind (run row17503Orientation.signs 6 0x864161808460861061946084))).map Grid.toRows)
private def box17503_11_gram970_run40 : Option (Grid 11) := box17503_11_gram970_run40Rows.map Grid.ofRows
private theorem box17503_11_gram970_run40_eq : (box17503_11_gram970_run32.bind (run row17503Orientation.signs 6 0x864161808460861061946084)) = box17503_11_gram970_run40 := by decide +kernel

private theorem box17503_11_gram970_run : box17503_11_gram969_left.bind (run row17503Orientation.signs 46 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a861a8718387a184a154a140a1a381a941) = box17503_11_gram970_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a861a8718387a184a154a140a1a381a941 box17503_11_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a8 box17503_11_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x864161808460861061946084605265718690648091806120509890766194605286716571648061206194605264805043605265714031215061945043 box17503_11_gram970_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8641618084608610619460846052657186906480918061205098907661946052867165716480612061946052 box17503_11_gram970_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x86416180846086106194608460526571869064809180612050989076 box17503_11_gram970_run32_eq (box17503_11_gram970_run40_eq)))))

def box17503_11_gram970 : Tree 11 := .close 46 0x86416180846086106194608460526571869064809180612050989076619460528671657164806120619460526480504360526571403121506194504397a175a170a19781438164a995a853a861a8718387a184a154a140a1a381a941
private theorem box17503_11_gram970_checked : box17503_11_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram969_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram970_run (by decide +kernel)

private def box17503_11_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram969_right.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8519891a4718387a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram971_run0 : Option (Grid 11) := box17503_11_gram971_run0Rows.map Grid.ofRows
private theorem box17503_11_gram971_run0_eq : (box17503_11_gram969_right.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8519891a4718387a140a1a381a081a941)) = box17503_11_gram971_run0 := by decide +kernel

private def box17503_11_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram971_run0.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8))).map Grid.toRows)
private def box17503_11_gram971_run8 : Option (Grid 11) := box17503_11_gram971_run8Rows.map Grid.ofRows
private theorem box17503_11_gram971_run8_eq : (box17503_11_gram971_run0.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8)) = box17503_11_gram971_run8 := by decide +kernel

private def box17503_11_gram971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram971_run8.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a961a995a8519861945043))).map Grid.toRows)
private def box17503_11_gram971_run16 : Option (Grid 11) := box17503_11_gram971_run16Rows.map Grid.ofRows
private theorem box17503_11_gram971_run16_eq : (box17503_11_gram971_run8.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a961a995a8519861945043)) = box17503_11_gram971_run16 := by decide +kernel

private def box17503_11_gram971_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram971_run16.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194))).map Grid.toRows)
private def box17503_11_gram971_run24 : Option (Grid 11) := box17503_11_gram971_run24Rows.map Grid.ofRows
private theorem box17503_11_gram971_run24_eq : (box17503_11_gram971_run16.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194)) = box17503_11_gram971_run24 := by decide +kernel

private theorem box17503_11_gram971_run : box17503_11_gram969_right.bind (run row17503Orientation.signs 32 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8519891a4718387a140a1a381a081a941) = box17503_11_gram971_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8519891a4718387a140a1a381a081a941 box17503_11_gram971_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8 box17503_11_gram971_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x506260816571869061205098907661946052657164a961a995a8519861945043 box17503_11_gram971_run16_eq (box17503_11_gram971_run24_eq)))

def box17503_11_gram971 : Tree 11 := .close 32 0x506260816571869061205098907661946052657164a961a995a851986194504397a175a154a170a1a94164a953a891a8519891a4718387a140a1a381a081a941
private theorem box17503_11_gram971_checked : box17503_11_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram969_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram971_run (by decide +kernel)

def box17503_11_gram969 : Tree 11 := .split 16 0x5198403195a8954354a193814381a94153a891a884a1a381a081908184318031 1 10 (118280064807941) box17503_11_gram970 box17503_11_gram971
private theorem box17503_11_gram969_checked : box17503_11_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram965_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram969_run box17503_11_gram969_left_eq box17503_11_gram969_right_eq box17503_11_gram970_checked box17503_11_gram971_checked

def box17503_11_gram965 : Tree 11 := .split 7 0x90a1a941903191a891a451a4a081 1 8 (163049309957412) box17503_11_gram966 box17503_11_gram969
private theorem box17503_11_gram965_checked : box17503_11_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram959_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram965_run box17503_11_gram965_left_eq box17503_11_gram965_right_eq box17503_11_gram966_checked box17503_11_gram969_checked

def box17503_11_gram959 : Tree 11 := .split 4 0x938175a891a851a8 1 10 (112041907122222) box17503_11_gram960 box17503_11_gram965
theorem box17503_11_gram959_checked : box17503_11_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram958_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram959_run box17503_11_gram959_left_eq box17503_11_gram959_right_eq box17503_11_gram960_checked box17503_11_gram965_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
