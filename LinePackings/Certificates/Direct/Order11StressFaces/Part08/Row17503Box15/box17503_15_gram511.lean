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
private def box17503_15_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram510_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram511_run0 : Option (Grid 11) := box17503_15_gram511_run0Rows.map Grid.ofRows
private theorem box17503_15_gram511_run0_eq : (box17503_15_gram510_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram511_run0 := by decide +kernel

private theorem box17503_15_gram511_run : box17503_15_gram510_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram511_run0 :=
  box17503_15_gram511_run0_eq

private def box17503_15_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram511_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram511_left : Option (Grid 11) := box17503_15_gram511_leftRows.map Grid.ofRows
private theorem box17503_15_gram511_left_eq : splitChild? row17503Orientation.signs box17503_15_gram511_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram511_left := by decide +kernel

private def box17503_15_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram511_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram511_right : Option (Grid 11) := box17503_15_gram511_rightRows.map Grid.ofRows
private theorem box17503_15_gram511_right_eq : splitChild? row17503Orientation.signs box17503_15_gram511_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram511_right := by decide +kernel

private def box17503_15_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram511_left.bind (run row17503Orientation.signs 5 0x904191a8a28540a1a081))).map Grid.toRows)
private def box17503_15_gram512_run0 : Option (Grid 11) := box17503_15_gram512_run0Rows.map Grid.ofRows
private theorem box17503_15_gram512_run0_eq : (box17503_15_gram511_left.bind (run row17503Orientation.signs 5 0x904191a8a28540a1a081)) = box17503_15_gram512_run0 := by decide +kernel

private theorem box17503_15_gram512_run : box17503_15_gram511_left.bind (run row17503Orientation.signs 5 0x904191a8a28540a1a081) = box17503_15_gram512_run0 :=
  box17503_15_gram512_run0_eq

private def box17503_15_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram512_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram512_left : Option (Grid 11) := box17503_15_gram512_leftRows.map Grid.ofRows
private theorem box17503_15_gram512_left_eq : splitChild? row17503Orientation.signs box17503_15_gram512_run0 0 0 1 8 (189161105121101) false = box17503_15_gram512_left := by decide +kernel

private def box17503_15_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram512_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram512_right : Option (Grid 11) := box17503_15_gram512_rightRows.map Grid.ofRows
private theorem box17503_15_gram512_right_eq : splitChild? row17503Orientation.signs box17503_15_gram512_run0 0 0 1 8 (189161105121101) true = box17503_15_gram512_right := by decide +kernel

private def box17503_15_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram512_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram513_run0 : Option (Grid 11) := box17503_15_gram513_run0Rows.map Grid.ofRows
private theorem box17503_15_gram513_run0_eq : (box17503_15_gram512_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram513_run0 := by decide +kernel

private theorem box17503_15_gram513_run : box17503_15_gram512_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram513_run0 :=
  box17503_15_gram513_run0_eq

private def box17503_15_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram513_run0 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram513_left : Option (Grid 11) := box17503_15_gram513_leftRows.map Grid.ofRows
private theorem box17503_15_gram513_left_eq : splitChild? row17503Orientation.signs box17503_15_gram513_run0 0 0 1 10 (84448490776068) false = box17503_15_gram513_left := by decide +kernel

private def box17503_15_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram513_run0 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram513_right : Option (Grid 11) := box17503_15_gram513_rightRows.map Grid.ofRows
private theorem box17503_15_gram513_right_eq : splitChild? row17503Orientation.signs box17503_15_gram513_run0 0 0 1 10 (84448490776068) true = box17503_15_gram513_right := by decide +kernel

private def box17503_15_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram513_left.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0512050a897a184a190a140a1a081a941))).map Grid.toRows)
private def box17503_15_gram514_run0 : Option (Grid 11) := box17503_15_gram514_run0Rows.map Grid.ofRows
private theorem box17503_15_gram514_run0_eq : (box17503_15_gram513_left.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0512050a897a184a190a140a1a081a941)) = box17503_15_gram514_run0 := by decide +kernel

private def box17503_15_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram514_run0.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0))).map Grid.toRows)
private def box17503_15_gram514_run8 : Option (Grid 11) := box17503_15_gram514_run8Rows.map Grid.ofRows
private theorem box17503_15_gram514_run8_eq : (box17503_15_gram514_run0.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0)) = box17503_15_gram514_run8 := by decide +kernel

private def box17503_15_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram514_run8.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1))).map Grid.toRows)
private def box17503_15_gram514_run16 : Option (Grid 11) := box17503_15_gram514_run16Rows.map Grid.ofRows
private theorem box17503_15_gram514_run16_eq : (box17503_15_gram514_run8.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1)) = box17503_15_gram514_run16 := by decide +kernel

private def box17503_15_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram514_run16.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a2517251))).map Grid.toRows)
private def box17503_15_gram514_run24 : Option (Grid 11) := box17503_15_gram514_run24Rows.map Grid.ofRows
private theorem box17503_15_gram514_run24_eq : (box17503_15_gram514_run16.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a2517251)) = box17503_15_gram514_run24 := by decide +kernel

private def box17503_15_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram514_run24.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a084909180321042984098))).map Grid.toRows)
private def box17503_15_gram514_run32 : Option (Grid 11) := box17503_15_gram514_run32Rows.map Grid.ofRows
private theorem box17503_15_gram514_run32_eq : (box17503_15_gram514_run24.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a084909180321042984098)) = box17503_15_gram514_run32 := by decide +kernel

private def box17503_15_gram514_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram514_run32.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a251))).map Grid.toRows)
private def box17503_15_gram514_run40 : Option (Grid 11) := box17503_15_gram514_run40Rows.map Grid.ofRows
private theorem box17503_15_gram514_run40_eq : (box17503_15_gram514_run32.bind (run row17503Orientation.signs 8 0x20989276829490844293824390a2934297a192a142a193814381a271a251)) = box17503_15_gram514_run40 := by decide +kernel

private def box17503_15_gram514_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram514_run40.bind (run row17503Orientation.signs 7 0x20989276829490844293824390a2))).map Grid.toRows)
private def box17503_15_gram514_run48 : Option (Grid 11) := box17503_15_gram514_run48Rows.map Grid.ofRows
private theorem box17503_15_gram514_run48_eq : (box17503_15_gram514_run40.bind (run row17503Orientation.signs 7 0x20989276829490844293824390a2)) = box17503_15_gram514_run48 := by decide +kernel

private theorem box17503_15_gram514_run : box17503_15_gram513_left.bind (run row17503Orientation.signs 55 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0512050a897a184a190a140a1a081a941) = box17503_15_gram514_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0512050a897a184a190a140a1a081a941 box17503_15_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0 box17503_15_gram514_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1 box17503_15_gram514_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a2517251 box17503_15_gram514_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a084909180321042984098 box17503_15_gram514_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x20989276829490844293824390a2934297a192a142a193814381a271a251 box17503_15_gram514_run40_eq (box17503_15_gram514_run48_eq))))))

def box17503_15_gram514 : Tree 11 := .close 55 0x20989276829490844293824390a2934297a192a142a193814381a271a2517251a94121a0849091803210429840987296927691a290a2905292a1a25172518231502121a032107296927682a592a1a251725142a021a075a1a25151a821a0512050a897a184a190a140a1a081a941
private theorem box17503_15_gram514_checked : box17503_15_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram513_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram514_run (by decide +kernel)

private def box17503_15_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram513_right.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381438153a891a851a851a484a1a381a081))).map Grid.toRows)
private def box17503_15_gram515_run0 : Option (Grid 11) := box17503_15_gram515_run0Rows.map Grid.ofRows
private theorem box17503_15_gram515_run0_eq : (box17503_15_gram513_right.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381438153a891a851a851a484a1a381a081)) = box17503_15_gram515_run0 := by decide +kernel

private def box17503_15_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram515_run0.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381))).map Grid.toRows)
private def box17503_15_gram515_run8 : Option (Grid 11) := box17503_15_gram515_run8Rows.map Grid.ofRows
private theorem box17503_15_gram515_run8_eq : (box17503_15_gram515_run0.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381)) = box17503_15_gram515_run8 := by decide +kernel

private def box17503_15_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram515_run8.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_15_gram515_run16 : Option (Grid 11) := box17503_15_gram515_run16Rows.map Grid.ofRows
private theorem box17503_15_gram515_run16_eq : (box17503_15_gram515_run8.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198)) = box17503_15_gram515_run16 := by decide +kernel

private def box17503_15_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram515_run16.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a851989543))).map Grid.toRows)
private def box17503_15_gram515_run24 : Option (Grid 11) := box17503_15_gram515_run24Rows.map Grid.ofRows
private theorem box17503_15_gram515_run24_eq : (box17503_15_gram515_run16.bind (run row17503Orientation.signs 8 0xa251425121a087a575a1a25151a851989543)) = box17503_15_gram515_run24 := by decide +kernel

private def box17503_15_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram515_run24.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram515_run32 : Option (Grid 11) := box17503_15_gram515_run32Rows.map Grid.ofRows
private theorem box17503_15_gram515_run32_eq : (box17503_15_gram515_run24.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram515_run32 := by decide +kernel

private theorem box17503_15_gram515_run : box17503_15_gram513_right.bind (run row17503Orientation.signs 33 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381438153a891a851a851a484a1a381a081) = box17503_15_gram515_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381438153a891a851a851a484a1a381a081 box17503_15_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381 box17503_15_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198 box17503_15_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa251425121a087a575a1a25151a851989543 box17503_15_gram515_run24_eq (box17503_15_gram515_run32_eq))))

private def box17503_15_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram515_run32 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram515_left : Option (Grid 11) := box17503_15_gram515_leftRows.map Grid.ofRows
private theorem box17503_15_gram515_left_eq : splitChild? row17503Orientation.signs box17503_15_gram515_run32 0 0 8 10 (-121284412105608) false = box17503_15_gram515_left := by decide +kernel

private def box17503_15_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram515_run32 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram515_right : Option (Grid 11) := box17503_15_gram515_rightRows.map Grid.ofRows
private theorem box17503_15_gram515_right_eq : splitChild? row17503Orientation.signs box17503_15_gram515_run32 0 0 8 10 (-121284412105608) true = box17503_15_gram515_right := by decide +kernel

private def box17503_15_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram515_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a891a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram516_run0 : Option (Grid 11) := box17503_15_gram516_run0Rows.map Grid.ofRows
private theorem box17503_15_gram516_run0_eq : (box17503_15_gram515_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a891a851a8718387a1a381a081a25121a0)) = box17503_15_gram516_run0 := by decide +kernel

private def box17503_15_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram516_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a8))).map Grid.toRows)
private def box17503_15_gram516_run8 : Option (Grid 11) := box17503_15_gram516_run8Rows.map Grid.ofRows
private theorem box17503_15_gram516_run8_eq : (box17503_15_gram516_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a8)) = box17503_15_gram516_run8 := by decide +kernel

private def box17503_15_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram516_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a1))).map Grid.toRows)
private def box17503_15_gram516_run16 : Option (Grid 11) := box17503_15_gram516_run16Rows.map Grid.ofRows
private theorem box17503_15_gram516_run16_eq : (box17503_15_gram516_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a1)) = box17503_15_gram516_run16 := by decide +kernel

private def box17503_15_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram516_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a2517251))).map Grid.toRows)
private def box17503_15_gram516_run24 : Option (Grid 11) := box17503_15_gram516_run24Rows.map Grid.ofRows
private theorem box17503_15_gram516_run24_eq : (box17503_15_gram516_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a14351a2517251)) = box17503_15_gram516_run24 := by decide +kernel

private def box17503_15_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram516_run24.bind (run row17503Orientation.signs 3 0x429692766453))).map Grid.toRows)
private def box17503_15_gram516_run32 : Option (Grid 11) := box17503_15_gram516_run32Rows.map Grid.ofRows
private theorem box17503_15_gram516_run32_eq : (box17503_15_gram516_run24.bind (run row17503Orientation.signs 3 0x429692766453)) = box17503_15_gram516_run32 := by decide +kernel

private theorem box17503_15_gram516_run : box17503_15_gram515_left.bind (run row17503Orientation.signs 35 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a891a851a8718387a1a381a081a25121a0) = box17503_15_gram516_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a891a851a8718387a1a381a081a25121a0 box17503_15_gram516_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a8 box17503_15_gram516_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a1 box17503_15_gram516_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x4296927664536592637297a192a142a14351a2517251 box17503_15_gram516_run24_eq (box17503_15_gram516_run32_eq))))

def box17503_15_gram516 : Tree 11 := .close 35 0x4296927664536592637297a192a142a14351a25172512130321072969276715397a175a154a192a1a25172513251a94121a095a853a891a851a8718387a1a381a081a25121a0
private theorem box17503_15_gram516_checked : box17503_15_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram515_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram516_run (by decide +kernel)

private def box17503_15_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram515_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a94121a095a853a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram517_run0 : Option (Grid 11) := box17503_15_gram517_run0Rows.map Grid.ofRows
private theorem box17503_15_gram517_run0_eq : (box17503_15_gram515_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a94121a095a853a851a8918484a1a381a081)) = box17503_15_gram517_run0 := by decide +kernel

private def box17503_15_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram517_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a941))).map Grid.toRows)
private def box17503_15_gram517_run8 : Option (Grid 11) := box17503_15_gram517_run8Rows.map Grid.ofRows
private theorem box17503_15_gram517_run8_eq : (box17503_15_gram517_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a941)) = box17503_15_gram517_run8 := by decide +kernel

private def box17503_15_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram517_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a251725132512130321072969276))).map Grid.toRows)
private def box17503_15_gram517_run16 : Option (Grid 11) := box17503_15_gram517_run16Rows.map Grid.ofRows
private theorem box17503_15_gram517_run16_eq : (box17503_15_gram517_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a251725132512130321072969276)) = box17503_15_gram517_run16 := by decide +kernel

private def box17503_15_gram517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram517_run16.bind (run row17503Orientation.signs 6 0x4296927664536592637292a1))).map Grid.toRows)
private def box17503_15_gram517_run24 : Option (Grid 11) := box17503_15_gram517_run24Rows.map Grid.ofRows
private theorem box17503_15_gram517_run24_eq : (box17503_15_gram517_run16.bind (run row17503Orientation.signs 6 0x4296927664536592637292a1)) = box17503_15_gram517_run24 := by decide +kernel

private theorem box17503_15_gram517_run : box17503_15_gram515_right.bind (run row17503Orientation.signs 30 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a94121a095a853a851a8918484a1a381a081) = box17503_15_gram517_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a94121a095a853a851a8918484a1a381a081 box17503_15_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a941 box17503_15_gram517_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927664536592637292a142a1a251725132512130321072969276 box17503_15_gram517_run16_eq (box17503_15_gram517_run24_eq)))

def box17503_15_gram517 : Tree 11 := .close 30 0x4296927664536592637292a142a1a25172513251213032107296927697a175a154a192a1a25172513251a94121a095a853a851a8918484a1a381a081
private theorem box17503_15_gram517_checked : box17503_15_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram515_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram517_run (by decide +kernel)

def box17503_15_gram515 : Tree 11 := .split 33 0xa251425121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a1a04140315198954354a19381438153a891a851a851a484a1a381a081 8 10 (-121284412105608) box17503_15_gram516 box17503_15_gram517
private theorem box17503_15_gram515_checked : box17503_15_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram513_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram515_run box17503_15_gram515_left_eq box17503_15_gram515_right_eq box17503_15_gram516_checked box17503_15_gram517_checked

def box17503_15_gram513 : Tree 11 := .split 1 0x8031 1 10 (84448490776068) box17503_15_gram514 box17503_15_gram515
private theorem box17503_15_gram513_checked : box17503_15_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram512_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram513_run box17503_15_gram513_left_eq box17503_15_gram513_right_eq box17503_15_gram514_checked box17503_15_gram515_checked

private def box17503_15_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram512_right.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a041403191a851a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_15_gram518_run0 : Option (Grid 11) := box17503_15_gram518_run0Rows.map Grid.ofRows
private theorem box17503_15_gram518_run0_eq : (box17503_15_gram512_right.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a041403191a851a884a1a3814381a08184318031)) = box17503_15_gram518_run0 := by decide +kernel

private def box17503_15_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a0414031))).map Grid.toRows)
private def box17503_15_gram518_run8 : Option (Grid 11) := box17503_15_gram518_run8Rows.map Grid.ofRows
private theorem box17503_15_gram518_run8_eq : (box17503_15_gram518_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a0414031)) = box17503_15_gram518_run8 := by decide +kernel

private def box17503_15_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031))).map Grid.toRows)
private def box17503_15_gram518_run16 : Option (Grid 11) := box17503_15_gram518_run16Rows.map Grid.ofRows
private theorem box17503_15_gram518_run16_eq : (box17503_15_gram518_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031)) = box17503_15_gram518_run16 := by decide +kernel

private def box17503_15_gram518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_run16.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a051989543))).map Grid.toRows)
private def box17503_15_gram518_run24 : Option (Grid 11) := box17503_15_gram518_run24Rows.map Grid.ofRows
private theorem box17503_15_gram518_run24_eq : (box17503_15_gram518_run16.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a051989543)) = box17503_15_gram518_run24 := by decide +kernel

private def box17503_15_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_run24.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a051989543))).map Grid.toRows)
private def box17503_15_gram518_run32 : Option (Grid 11) := box17503_15_gram518_run32Rows.map Grid.ofRows
private theorem box17503_15_gram518_run32_eq : (box17503_15_gram518_run24.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a051989543)) = box17503_15_gram518_run32 := by decide +kernel

private def box17503_15_gram518_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_run32.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210))).map Grid.toRows)
private def box17503_15_gram518_run40 : Option (Grid 11) := box17503_15_gram518_run40Rows.map Grid.ofRows
private theorem box17503_15_gram518_run40_eq : (box17503_15_gram518_run32.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210)) = box17503_15_gram518_run40 := by decide +kernel

private theorem box17503_15_gram518_run : box17503_15_gram512_right.bind (run row17503Orientation.signs 48 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a041403191a851a884a1a3814381a08184318031) = box17503_15_gram518_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a041403191a851a884a1a3814381a08184318031 box17503_15_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a0414031 box17503_15_gram518_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031 box17503_15_gram518_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a051989543 box17503_15_gram518_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a051989543 box17503_15_gram518_run32_eq (box17503_15_gram518_run40_eq)))))

private def box17503_15_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram518_run40 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram518_left : Option (Grid 11) := box17503_15_gram518_leftRows.map Grid.ofRows
private theorem box17503_15_gram518_left_eq : splitChild? row17503Orientation.signs box17503_15_gram518_run40 0 0 1 10 (84448490776068) false = box17503_15_gram518_left := by decide +kernel

private def box17503_15_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram518_run40 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram518_right : Option (Grid 11) := box17503_15_gram518_rightRows.map Grid.ofRows
private theorem box17503_15_gram518_right_eq : splitChild? row17503Orientation.signs box17503_15_gram518_run40 0 0 1 10 (84448490776068) true = box17503_15_gram518_right := by decide +kernel

private def box17503_15_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_left.bind (run row17503Orientation.signs 8 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a184a192a182a172a1a941a041823121a0))).map Grid.toRows)
private def box17503_15_gram519_run0 : Option (Grid 11) := box17503_15_gram519_run0Rows.map Grid.ofRows
private theorem box17503_15_gram519_run0_eq : (box17503_15_gram518_left.bind (run row17503Orientation.signs 8 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a184a192a182a172a1a941a041823121a0)) = box17503_15_gram519_run0 := by decide +kernel

private def box17503_15_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram519_run0.bind (run row17503Orientation.signs 8 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a1))).map Grid.toRows)
private def box17503_15_gram519_run8 : Option (Grid 11) := box17503_15_gram519_run8Rows.map Grid.ofRows
private theorem box17503_15_gram519_run8_eq : (box17503_15_gram519_run0.bind (run row17503Orientation.signs 8 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a1)) = box17503_15_gram519_run8 := by decide +kernel

private def box17503_15_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram519_run8.bind (run row17503Orientation.signs 8 0x934242a1a251325121a05120a2103210))).map Grid.toRows)
private def box17503_15_gram519_run16 : Option (Grid 11) := box17503_15_gram519_run16Rows.map Grid.ofRows
private theorem box17503_15_gram519_run16_eq : (box17503_15_gram519_run8.bind (run row17503Orientation.signs 8 0x934242a1a251325121a05120a2103210)) = box17503_15_gram519_run16 := by decide +kernel

private theorem box17503_15_gram519_run : box17503_15_gram518_left.bind (run row17503Orientation.signs 24 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a184a192a182a172a1a941a041823121a0) = box17503_15_gram519_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a184a192a182a172a1a941a041823121a0 box17503_15_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a1 box17503_15_gram519_run8_eq (box17503_15_gram519_run16_eq))

def box17503_15_gram519 : Tree 11 := .close 24 0x934242a1a251325121a05120a210321021a950a842989276a2859384918497a184a192a182a172a1a941a041823121a0
private theorem box17503_15_gram519_checked : box17503_15_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram518_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram519_run (by decide +kernel)

private def box17503_15_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram518_right.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a184a172a140a1a381a081a941823121a0))).map Grid.toRows)
private def box17503_15_gram520_run0 : Option (Grid 11) := box17503_15_gram520_run0Rows.map Grid.ofRows
private theorem box17503_15_gram520_run0_eq : (box17503_15_gram518_right.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a184a172a140a1a381a081a941823121a0)) = box17503_15_gram520_run0 := by decide +kernel

private def box17503_15_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram520_run0.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a1))).map Grid.toRows)
private def box17503_15_gram520_run8 : Option (Grid 11) := box17503_15_gram520_run8Rows.map Grid.ofRows
private theorem box17503_15_gram520_run8_eq : (box17503_15_gram520_run0.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a1)) = box17503_15_gram520_run8 := by decide +kernel

private def box17503_15_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram520_run8.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0))).map Grid.toRows)
private def box17503_15_gram520_run16 : Option (Grid 11) := box17503_15_gram520_run16Rows.map Grid.ofRows
private theorem box17503_15_gram520_run16_eq : (box17503_15_gram520_run8.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0)) = box17503_15_gram520_run16 := by decide +kernel

private def box17503_15_gram520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram520_run16.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a1))).map Grid.toRows)
private def box17503_15_gram520_run24 : Option (Grid 11) := box17503_15_gram520_run24Rows.map Grid.ofRows
private theorem box17503_15_gram520_run24_eq : (box17503_15_gram520_run16.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a1)) = box17503_15_gram520_run24 := by decide +kernel

private def box17503_15_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram520_run24.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a8))).map Grid.toRows)
private def box17503_15_gram520_run32 : Option (Grid 11) := box17503_15_gram520_run32Rows.map Grid.ofRows
private theorem box17503_15_gram520_run32_eq : (box17503_15_gram520_run24.bind (run row17503Orientation.signs 8 0x9852953292a18231329021309520321095a853a8)) = box17503_15_gram520_run32 := by decide +kernel

private def box17503_15_gram520_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram520_run32.bind (run row17503Orientation.signs 2 0x98529532))).map Grid.toRows)
private def box17503_15_gram520_run40 : Option (Grid 11) := box17503_15_gram520_run40Rows.map Grid.ofRows
private theorem box17503_15_gram520_run40_eq : (box17503_15_gram520_run32.bind (run row17503Orientation.signs 2 0x98529532)) = box17503_15_gram520_run40 := by decide +kernel

private theorem box17503_15_gram520_run : box17503_15_gram518_right.bind (run row17503Orientation.signs 42 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a184a172a140a1a381a081a941823121a0) = box17503_15_gram520_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a184a172a140a1a381a081a941823121a0 box17503_15_gram520_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a1 box17503_15_gram520_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0 box17503_15_gram520_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a1 box17503_15_gram520_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9852953292a18231329021309520321095a853a8 box17503_15_gram520_run32_eq (box17503_15_gram520_run40_eq)))))

def box17503_15_gram520 : Tree 11 := .close 42 0x9852953292a18231329021309520321095a853a832a8927682a5a285938490a2905297a192a172a14381a9418231a321502121a0a21091a850a89276a2859184908497a184a172a140a1a381a081a941823121a0
private theorem box17503_15_gram520_checked : box17503_15_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram518_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram520_run (by decide +kernel)

def box17503_15_gram518 : Tree 11 := .split 48 0xa2858231321021a0a285823121a03210a285823121a03210a25121a05198954354a1a25142a021a0a25121a05198954354a153a85198954354a1a341a0414031512053a850a893844381a341a041403191a851a884a1a3814381a08184318031 1 10 (84448490776068) box17503_15_gram519 box17503_15_gram520
private theorem box17503_15_gram518_checked : box17503_15_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram512_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram518_run box17503_15_gram518_left_eq box17503_15_gram518_right_eq box17503_15_gram519_checked box17503_15_gram520_checked

def box17503_15_gram512 : Tree 11 := .split 5 0x904191a8a28540a1a081 1 8 (189161105121101) box17503_15_gram513 box17503_15_gram518
private theorem box17503_15_gram512_checked : box17503_15_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram511_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram512_run box17503_15_gram512_left_eq box17503_15_gram512_right_eq box17503_15_gram513_checked box17503_15_gram518_checked

private theorem box17503_15_gram521_run : box17503_15_gram511_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram511_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram511_right

private def box17503_15_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram511_right 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram521_left : Option (Grid 11) := box17503_15_gram521_leftRows.map Grid.ofRows
private theorem box17503_15_gram521_left_eq : splitChild? row17503Orientation.signs box17503_15_gram511_right 0 0 1 8 (189161105121101) false = box17503_15_gram521_left := by decide +kernel

private def box17503_15_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram511_right 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram521_right : Option (Grid 11) := box17503_15_gram521_rightRows.map Grid.ofRows
private theorem box17503_15_gram521_right_eq : splitChild? row17503Orientation.signs box17503_15_gram511_right 0 0 1 8 (189161105121101) true = box17503_15_gram521_right := by decide +kernel

private def box17503_15_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram521_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25142a021a0a25151a8518353a840a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram522_run0 : Option (Grid 11) := box17503_15_gram522_run0Rows.map Grid.ofRows
private theorem box17503_15_gram522_run0_eq : (box17503_15_gram521_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25142a021a0a25151a8518353a840a1a381a0818031)) = box17503_15_gram522_run0 := by decide +kernel

private def box17503_15_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram522_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25142a021a0))).map Grid.toRows)
private def box17503_15_gram522_run8 : Option (Grid 11) := box17503_15_gram522_run8Rows.map Grid.ofRows
private theorem box17503_15_gram522_run8_eq : (box17503_15_gram522_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25142a021a0)) = box17503_15_gram522_run8 := by decide +kernel

private theorem box17503_15_gram522_run : box17503_15_gram521_left.bind (run row17503Orientation.signs 15 0xa25121a0a25121a0a25142a021a0a25151a8518353a840a1a381a0818031) = box17503_15_gram522_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25142a021a0a25151a8518353a840a1a381a0818031 box17503_15_gram522_run0_eq (box17503_15_gram522_run8_eq)

private def box17503_15_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram522_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram522_left : Option (Grid 11) := box17503_15_gram522_leftRows.map Grid.ofRows
private theorem box17503_15_gram522_left_eq : splitChild? row17503Orientation.signs box17503_15_gram522_run8 0 0 1 10 (84448490776068) false = box17503_15_gram522_left := by decide +kernel

private def box17503_15_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram522_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram522_right : Option (Grid 11) := box17503_15_gram522_rightRows.map Grid.ofRows
private theorem box17503_15_gram522_right_eq : splitChild? row17503Orientation.signs box17503_15_gram522_run8 0 0 1 10 (84448490776068) true = box17503_15_gram522_right := by decide +kernel

private def box17503_15_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram522_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram523_run0 : Option (Grid 11) := box17503_15_gram523_run0Rows.map Grid.ofRows
private theorem box17503_15_gram523_run0_eq : (box17503_15_gram522_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918475a184a1a081a25121a0)) = box17503_15_gram523_run0 := by decide +kernel

private def box17503_15_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram523_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941))).map Grid.toRows)
private def box17503_15_gram523_run8 : Option (Grid 11) := box17503_15_gram523_run8Rows.map Grid.ofRows
private theorem box17503_15_gram523_run8_eq : (box17503_15_gram523_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941)) = box17503_15_gram523_run8 := by decide +kernel

private theorem box17503_15_gram523_run : box17503_15_gram522_left.bind (run row17503Orientation.signs 14 0x927697a192a1a2517251a94121a051a8918475a184a1a081a25121a0) = box17503_15_gram523_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a1a2517251a94121a051a8918475a184a1a081a25121a0 box17503_15_gram523_run0_eq (box17503_15_gram523_run8_eq)

def box17503_15_gram523 : Tree 11 := .close 14 0x927697a192a1a2517251a94121a051a8918475a184a1a081a25121a0
private theorem box17503_15_gram523_checked : box17503_15_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram522_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram523_run (by decide +kernel)

private def box17503_15_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram522_right.bind (run row17503Orientation.signs 8 0x439242a1a271321021a972969276938497a192a14381a2517251a94121a091a851a8918475a184a1a081))).map Grid.toRows)
private def box17503_15_gram524_run0 : Option (Grid 11) := box17503_15_gram524_run0Rows.map Grid.ofRows
private theorem box17503_15_gram524_run0_eq : (box17503_15_gram522_right.bind (run row17503Orientation.signs 8 0x439242a1a271321021a972969276938497a192a14381a2517251a94121a091a851a8918475a184a1a081)) = box17503_15_gram524_run0 := by decide +kernel

private def box17503_15_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram524_run0.bind (run row17503Orientation.signs 8 0x439242a1a271321021a972969276938497a192a14381a2517251))).map Grid.toRows)
private def box17503_15_gram524_run8 : Option (Grid 11) := box17503_15_gram524_run8Rows.map Grid.ofRows
private theorem box17503_15_gram524_run8_eq : (box17503_15_gram524_run0.bind (run row17503Orientation.signs 8 0x439242a1a271321021a972969276938497a192a14381a2517251)) = box17503_15_gram524_run8 := by decide +kernel

private def box17503_15_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram524_run8.bind (run row17503Orientation.signs 5 0x439242a1a271321021a9))).map Grid.toRows)
private def box17503_15_gram524_run16 : Option (Grid 11) := box17503_15_gram524_run16Rows.map Grid.ofRows
private theorem box17503_15_gram524_run16_eq : (box17503_15_gram524_run8.bind (run row17503Orientation.signs 5 0x439242a1a271321021a9)) = box17503_15_gram524_run16 := by decide +kernel

private theorem box17503_15_gram524_run : box17503_15_gram522_right.bind (run row17503Orientation.signs 21 0x439242a1a271321021a972969276938497a192a14381a2517251a94121a091a851a8918475a184a1a081) = box17503_15_gram524_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x439242a1a271321021a972969276938497a192a14381a2517251a94121a091a851a8918475a184a1a081 box17503_15_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x439242a1a271321021a972969276938497a192a14381a2517251 box17503_15_gram524_run8_eq (box17503_15_gram524_run16_eq))

def box17503_15_gram524 : Tree 11 := .close 21 0x439242a1a271321021a972969276938497a192a14381a2517251a94121a091a851a8918475a184a1a081
private theorem box17503_15_gram524_checked : box17503_15_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram522_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram524_run (by decide +kernel)

def box17503_15_gram522 : Tree 11 := .split 15 0xa25121a0a25121a0a25142a021a0a25151a8518353a840a1a381a0818031 1 10 (84448490776068) box17503_15_gram523 box17503_15_gram524
private theorem box17503_15_gram522_checked : box17503_15_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram521_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram522_run box17503_15_gram522_left_eq box17503_15_gram522_right_eq box17503_15_gram523_checked box17503_15_gram524_checked

private def box17503_15_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram521_right.bind (run row17503Orientation.signs 8 0x4381a0419041403191a884a140a14381a08184318031))).map Grid.toRows)
private def box17503_15_gram525_run0 : Option (Grid 11) := box17503_15_gram525_run0Rows.map Grid.ofRows
private theorem box17503_15_gram525_run0_eq : (box17503_15_gram521_right.bind (run row17503Orientation.signs 8 0x4381a0419041403191a884a140a14381a08184318031)) = box17503_15_gram525_run0 := by decide +kernel

private def box17503_15_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram525_run0.bind (run row17503Orientation.signs 3 0x4381a0419041))).map Grid.toRows)
private def box17503_15_gram525_run8 : Option (Grid 11) := box17503_15_gram525_run8Rows.map Grid.ofRows
private theorem box17503_15_gram525_run8_eq : (box17503_15_gram525_run0.bind (run row17503Orientation.signs 3 0x4381a0419041)) = box17503_15_gram525_run8 := by decide +kernel

private theorem box17503_15_gram525_run : box17503_15_gram521_right.bind (run row17503Orientation.signs 11 0x4381a0419041403191a884a140a14381a08184318031) = box17503_15_gram525_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4381a0419041403191a884a140a14381a08184318031 box17503_15_gram525_run0_eq (box17503_15_gram525_run8_eq)

private def box17503_15_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram525_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram525_left : Option (Grid 11) := box17503_15_gram525_leftRows.map Grid.ofRows
private theorem box17503_15_gram525_left_eq : splitChild? row17503Orientation.signs box17503_15_gram525_run8 0 0 1 10 (84448490776068) false = box17503_15_gram525_left := by decide +kernel

private def box17503_15_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram525_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram525_right : Option (Grid 11) := box17503_15_gram525_rightRows.map Grid.ofRows
private theorem box17503_15_gram525_right_eq : splitChild? row17503Orientation.signs box17503_15_gram525_run8 0 0 1 10 (84448490776068) true = box17503_15_gram525_right := by decide +kernel

private def box17503_15_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram525_left.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a851a850a8938497a184a1a381a941a041))).map Grid.toRows)
private def box17503_15_gram526_run0 : Option (Grid 11) := box17503_15_gram526_run0Rows.map Grid.ofRows
private theorem box17503_15_gram526_run0_eq : (box17503_15_gram525_left.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a851a850a8938497a184a1a381a941a041)) = box17503_15_gram526_run0 := by decide +kernel

private def box17503_15_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run0.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a8))).map Grid.toRows)
private def box17503_15_gram526_run8 : Option (Grid 11) := box17503_15_gram526_run8Rows.map Grid.ofRows
private theorem box17503_15_gram526_run8_eq : (box17503_15_gram526_run0.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a8)) = box17503_15_gram526_run8 := by decide +kernel

private def box17503_15_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run8.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a04140315198))).map Grid.toRows)
private def box17503_15_gram526_run16 : Option (Grid 11) := box17503_15_gram526_run16Rows.map Grid.ofRows
private theorem box17503_15_gram526_run16_eq : (box17503_15_gram526_run8.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a04140315198)) = box17503_15_gram526_run16 := by decide +kernel

private def box17503_15_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run16.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a8))).map Grid.toRows)
private def box17503_15_gram526_run24 : Option (Grid 11) := box17503_15_gram526_run24Rows.map Grid.ofRows
private theorem box17503_15_gram526_run24_eq : (box17503_15_gram526_run16.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a8)) = box17503_15_gram526_run24 := by decide +kernel

private def box17503_15_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run24.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0))).map Grid.toRows)
private def box17503_15_gram526_run32 : Option (Grid 11) := box17503_15_gram526_run32Rows.map Grid.ofRows
private theorem box17503_15_gram526_run32_eq : (box17503_15_gram526_run24.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0)) = box17503_15_gram526_run32 := by decide +kernel

private def box17503_15_gram526_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run32.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a2))).map Grid.toRows)
private def box17503_15_gram526_run40 : Option (Grid 11) := box17503_15_gram526_run40Rows.map Grid.ofRows
private theorem box17503_15_gram526_run40_eq : (box17503_15_gram526_run32.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a2)) = box17503_15_gram526_run40 := by decide +kernel

private def box17503_15_gram526_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run40.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271))).map Grid.toRows)
private def box17503_15_gram526_run48 : Option (Grid 11) := box17503_15_gram526_run48Rows.map Grid.ofRows
private theorem box17503_15_gram526_run48_eq : (box17503_15_gram526_run40.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271)) = box17503_15_gram526_run48 := by decide +kernel

private def box17503_15_gram526_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run48.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a9413210))).map Grid.toRows)
private def box17503_15_gram526_run56 : Option (Grid 11) := box17503_15_gram526_run56Rows.map Grid.ofRows
private theorem box17503_15_gram526_run56_eq : (box17503_15_gram526_run48.bind (run row17503Orientation.signs 8 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a9413210)) = box17503_15_gram526_run56 := by decide +kernel

private def box17503_15_gram526_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run56.bind (run row17503Orientation.signs 8 0x321032a82198a285829491848254429382438490938092764276))).map Grid.toRows)
private def box17503_15_gram526_run64 : Option (Grid 11) := box17503_15_gram526_run64Rows.map Grid.ofRows
private theorem box17503_15_gram526_run64_eq : (box17503_15_gram526_run56.bind (run row17503Orientation.signs 8 0x321032a82198a285829491848254429382438490938092764276)) = box17503_15_gram526_run64 := by decide +kernel

private def box17503_15_gram526_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram526_run64.bind (run row17503Orientation.signs 5 0x321032a82198a2858294))).map Grid.toRows)
private def box17503_15_gram526_run72 : Option (Grid 11) := box17503_15_gram526_run72Rows.map Grid.ofRows
private theorem box17503_15_gram526_run72_eq : (box17503_15_gram526_run64.bind (run row17503Orientation.signs 5 0x321032a82198a2858294)) = box17503_15_gram526_run72 := by decide +kernel

private theorem box17503_15_gram526_run : box17503_15_gram525_left.bind (run row17503Orientation.signs 77 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a851a850a8938497a184a1a381a941a041) = box17503_15_gram526_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a851a850a8938497a184a1a381a941a041 box17503_15_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a8 box17503_15_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a04140315198 box17503_15_gram526_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a8 box17503_15_gram526_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0 box17503_15_gram526_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a2 box17503_15_gram526_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271 box17503_15_gram526_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a9413210 box17503_15_gram526_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a82198a285829491848254429382438490938092764276 box17503_15_gram526_run64_eq (box17503_15_gram526_run72_eq)))))))))

def box17503_15_gram526 : Tree 11 := .close 77 0x321032a82198a28582949184825442938243849093809276427690a2905297a192a142a1a271a941321064977296927691a2976297a192a1a271a2517251a941502121a07296927691a292a1a251725121a09276a251725121a0a25142a021a075a154a1a251215051a851989084954374a154a1a0414031519893847453954375a154a14381512053a851a850a8938497a184a1a381a941a041
private theorem box17503_15_gram526_checked : box17503_15_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram525_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram526_run (by decide +kernel)

private def box17503_15_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram525_right.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a891a851a850a8938484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram527_run0 : Option (Grid 11) := box17503_15_gram527_run0Rows.map Grid.ofRows
private theorem box17503_15_gram527_run0_eq : (box17503_15_gram525_right.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a891a851a850a8938484a140a1a381a081)) = box17503_15_gram527_run0 := by decide +kernel

private def box17503_15_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram527_run0.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a8))).map Grid.toRows)
private def box17503_15_gram527_run8 : Option (Grid 11) := box17503_15_gram527_run8Rows.map Grid.ofRows
private theorem box17503_15_gram527_run8_eq : (box17503_15_gram527_run0.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a8)) = box17503_15_gram527_run8 := by decide +kernel

private def box17503_15_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram527_run8.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a04140315198))).map Grid.toRows)
private def box17503_15_gram527_run16 : Option (Grid 11) := box17503_15_gram527_run16Rows.map Grid.ofRows
private theorem box17503_15_gram527_run16_eq : (box17503_15_gram527_run8.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a04140315198)) = box17503_15_gram527_run16 := by decide +kernel

private def box17503_15_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram527_run16.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8))).map Grid.toRows)
private def box17503_15_gram527_run24 : Option (Grid 11) := box17503_15_gram527_run24Rows.map Grid.ofRows
private theorem box17503_15_gram527_run24_eq : (box17503_15_gram527_run16.bind (run row17503Orientation.signs 8 0xa285823121a0a2858231321021a0a25142a021a0a25151a8)) = box17503_15_gram527_run24 := by decide +kernel

private def box17503_15_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram527_run24.bind (run row17503Orientation.signs 4 0xa285823121a0a285))).map Grid.toRows)
private def box17503_15_gram527_run32 : Option (Grid 11) := box17503_15_gram527_run32Rows.map Grid.ofRows
private theorem box17503_15_gram527_run32_eq : (box17503_15_gram527_run24.bind (run row17503Orientation.signs 4 0xa285823121a0a285)) = box17503_15_gram527_run32 := by decide +kernel

private theorem box17503_15_gram527_run : box17503_15_gram525_right.bind (run row17503Orientation.signs 36 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a891a851a850a8938484a140a1a381a081) = box17503_15_gram527_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a891a851a850a8938484a140a1a381a081 box17503_15_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a8 box17503_15_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a04140315198 box17503_15_gram527_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa285823121a0a2858231321021a0a25142a021a0a25151a8 box17503_15_gram527_run24_eq (box17503_15_gram527_run32_eq))))

private def box17503_15_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram527_run32 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram527_left : Option (Grid 11) := box17503_15_gram527_leftRows.map Grid.ofRows
private theorem box17503_15_gram527_left_eq : splitChild? row17503Orientation.signs box17503_15_gram527_run32 0 0 8 10 (-109005771662428) false = box17503_15_gram527_left := by decide +kernel

private def box17503_15_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram527_run32 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram527_right : Option (Grid 11) := box17503_15_gram527_rightRows.map Grid.ofRows
private theorem box17503_15_gram527_right_eq : splitChild? row17503Orientation.signs box17503_15_gram527_run32 0 0 8 10 (-109005771662428) true = box17503_15_gram527_right := by decide +kernel

private def box17503_15_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram527_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a891a851a8a285a381a081823121a03210))).map Grid.toRows)
private def box17503_15_gram528_run0 : Option (Grid 11) := box17503_15_gram528_run0Rows.map Grid.ofRows
private theorem box17503_15_gram528_run0_eq : (box17503_15_gram527_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a891a851a8a285a381a081823121a03210)) = box17503_15_gram528_run0 := by decide +kernel

private def box17503_15_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram528_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a8))).map Grid.toRows)
private def box17503_15_gram528_run8 : Option (Grid 11) := box17503_15_gram528_run8Rows.map Grid.ofRows
private theorem box17503_15_gram528_run8_eq : (box17503_15_gram528_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a8)) = box17503_15_gram528_run8 := by decide +kernel

private def box17503_15_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram528_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130))).map Grid.toRows)
private def box17503_15_gram528_run16 : Option (Grid 11) := box17503_15_gram528_run16Rows.map Grid.ofRows
private theorem box17503_15_gram528_run16_eq : (box17503_15_gram528_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130)) = box17503_15_gram528_run16 := by decide +kernel

private def box17503_15_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram528_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276))).map Grid.toRows)
private def box17503_15_gram528_run24 : Option (Grid 11) := box17503_15_gram528_run24Rows.map Grid.ofRows
private theorem box17503_15_gram528_run24_eq : (box17503_15_gram528_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a142a1a27132512130321072969276)) = box17503_15_gram528_run24 := by decide +kernel

private def box17503_15_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram528_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637292a1))).map Grid.toRows)
private def box17503_15_gram528_run32 : Option (Grid 11) := box17503_15_gram528_run32Rows.map Grid.ofRows
private theorem box17503_15_gram528_run32_eq : (box17503_15_gram528_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637292a1)) = box17503_15_gram528_run32 := by decide +kernel

private theorem box17503_15_gram528_run : box17503_15_gram527_left.bind (run row17503Orientation.signs 38 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a891a851a8a285a381a081823121a03210) = box17503_15_gram528_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a891a851a8a285a381a081823121a03210 box17503_15_gram528_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a8 box17503_15_gram528_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130 box17503_15_gram528_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927664536592637292a172a142a1a27132512130321072969276 box17503_15_gram528_run24_eq (box17503_15_gram528_run32_eq))))

def box17503_15_gram528 : Tree 11 := .close 38 0x4296927664536592637292a172a142a1a27132512130321072969276a28592a14351a2517251325182312130321095a875a154a13251a94121a053a891a851a8a285a381a081823121a03210
private theorem box17503_15_gram528_checked : box17503_15_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram527_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram528_run (by decide +kernel)

private def box17503_15_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram527_right.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a053a851a8a28584a1a381823121a03210))).map Grid.toRows)
private def box17503_15_gram529_run0 : Option (Grid 11) := box17503_15_gram529_run0Rows.map Grid.ofRows
private theorem box17503_15_gram529_run0_eq : (box17503_15_gram527_right.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a053a851a8a28584a1a381823121a03210)) = box17503_15_gram529_run0 := by decide +kernel

private def box17503_15_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram529_run0.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a0))).map Grid.toRows)
private def box17503_15_gram529_run8 : Option (Grid 11) := box17503_15_gram529_run8Rows.map Grid.ofRows
private theorem box17503_15_gram529_run8_eq : (box17503_15_gram529_run0.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a0)) = box17503_15_gram529_run8 := by decide +kernel

private def box17503_15_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram529_run8.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351))).map Grid.toRows)
private def box17503_15_gram529_run16 : Option (Grid 11) := box17503_15_gram529_run16Rows.map Grid.ofRows
private theorem box17503_15_gram529_run16_eq : (box17503_15_gram529_run8.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351)) = box17503_15_gram529_run16 := by decide +kernel

private def box17503_15_gram529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram529_run16.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251))).map Grid.toRows)
private def box17503_15_gram529_run24 : Option (Grid 11) := box17503_15_gram529_run24Rows.map Grid.ofRows
private theorem box17503_15_gram529_run24_eq : (box17503_15_gram529_run16.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251)) = box17503_15_gram529_run24 := by decide +kernel

private def box17503_15_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram529_run24.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276))).map Grid.toRows)
private def box17503_15_gram529_run32 : Option (Grid 11) := box17503_15_gram529_run32Rows.map Grid.ofRows
private theorem box17503_15_gram529_run32_eq : (box17503_15_gram529_run24.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276)) = box17503_15_gram529_run32 := by decide +kernel

private def box17503_15_gram529_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram529_run32.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a941))).map Grid.toRows)
private def box17503_15_gram529_run40 : Option (Grid 11) := box17503_15_gram529_run40Rows.map Grid.ofRows
private theorem box17503_15_gram529_run40_eq : (box17503_15_gram529_run32.bind (run row17503Orientation.signs 8 0x312032a8a397829482544293976292a142a1a251a941)) = box17503_15_gram529_run40 := by decide +kernel

private def box17503_15_gram529_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram529_run40.bind (run row17503Orientation.signs 3 0x312032a8a397))).map Grid.toRows)
private def box17503_15_gram529_run48 : Option (Grid 11) := box17503_15_gram529_run48Rows.map Grid.ofRows
private theorem box17503_15_gram529_run48_eq : (box17503_15_gram529_run40.bind (run row17503Orientation.signs 3 0x312032a8a397)) = box17503_15_gram529_run48 := by decide +kernel

private theorem box17503_15_gram529_run : box17503_15_gram527_right.bind (run row17503Orientation.signs 51 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a053a851a8a28584a1a381823121a03210) = box17503_15_gram529_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a053a851a8a28584a1a381823121a03210 box17503_15_gram529_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a0 box17503_15_gram529_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351 box17503_15_gram529_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251 box17503_15_gram529_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276 box17503_15_gram529_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a8a397829482544293976292a142a1a251a941 box17503_15_gram529_run40_eq (box17503_15_gram529_run48_eq))))))

def box17503_15_gram529 : Tree 11 := .close 51 0x312032a8a397829482544293976292a142a1a251a94184909380918021303210429872969276908490a2905292a182a1a25172513251a0418231403150212130321092764351725132512130321075a154a1325121a053a851a8a28584a1a381823121a03210
private theorem box17503_15_gram529_checked : box17503_15_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram527_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram529_run (by decide +kernel)

def box17503_15_gram527 : Tree 11 := .split 36 0xa285823121a0a2858231321021a0a25142a021a0a25151a8519821a095a8954354a1a041403151989384954397a154a14381a941512053a891a851a850a8938484a140a1a381a081 8 10 (-109005771662428) box17503_15_gram528 box17503_15_gram529
private theorem box17503_15_gram527_checked : box17503_15_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram525_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram527_run box17503_15_gram527_left_eq box17503_15_gram527_right_eq box17503_15_gram528_checked box17503_15_gram529_checked

def box17503_15_gram525 : Tree 11 := .split 11 0x4381a0419041403191a884a140a14381a08184318031 1 10 (84448490776068) box17503_15_gram526 box17503_15_gram527
private theorem box17503_15_gram525_checked : box17503_15_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram521_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram525_run box17503_15_gram525_left_eq box17503_15_gram525_right_eq box17503_15_gram526_checked box17503_15_gram527_checked

def box17503_15_gram521 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram522 box17503_15_gram525
private theorem box17503_15_gram521_checked : box17503_15_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram511_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram521_run box17503_15_gram521_left_eq box17503_15_gram521_right_eq box17503_15_gram522_checked box17503_15_gram525_checked

def box17503_15_gram511 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-115145091884018) box17503_15_gram512 box17503_15_gram521
theorem box17503_15_gram511_checked : box17503_15_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram510_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram511_run box17503_15_gram511_left_eq box17503_15_gram511_right_eq box17503_15_gram512_checked box17503_15_gram521_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
