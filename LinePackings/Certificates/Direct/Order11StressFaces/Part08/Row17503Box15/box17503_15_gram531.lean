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
private def box17503_15_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram530_left.bind (run row17503Orientation.signs 7 0xa0414031438191a8a28587a184a1))).map Grid.toRows)
private def box17503_15_gram531_run0 : Option (Grid 11) := box17503_15_gram531_run0Rows.map Grid.ofRows
private theorem box17503_15_gram531_run0_eq : (box17503_15_gram530_left.bind (run row17503Orientation.signs 7 0xa0414031438191a8a28587a184a1)) = box17503_15_gram531_run0 := by decide +kernel

private theorem box17503_15_gram531_run : box17503_15_gram530_left.bind (run row17503Orientation.signs 7 0xa0414031438191a8a28587a184a1) = box17503_15_gram531_run0 :=
  box17503_15_gram531_run0_eq

private def box17503_15_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram531_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram531_left : Option (Grid 11) := box17503_15_gram531_leftRows.map Grid.ofRows
private theorem box17503_15_gram531_left_eq : splitChild? row17503Orientation.signs box17503_15_gram531_run0 0 0 1 8 (189161105121101) false = box17503_15_gram531_left := by decide +kernel

private def box17503_15_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram531_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram531_right : Option (Grid 11) := box17503_15_gram531_rightRows.map Grid.ofRows
private theorem box17503_15_gram531_right_eq : splitChild? row17503Orientation.signs box17503_15_gram531_run0 0 0 1 8 (189161105121101) true = box17503_15_gram531_right := by decide +kernel

private def box17503_15_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram531_left.bind (run row17503Orientation.signs 8 0x7483438153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram532_run0 : Option (Grid 11) := box17503_15_gram532_run0Rows.map Grid.ofRows
private theorem box17503_15_gram532_run0_eq : (box17503_15_gram531_left.bind (run row17503Orientation.signs 8 0x7483438153a851a884a1a3819381a0818031)) = box17503_15_gram532_run0 := by decide +kernel

private def box17503_15_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram532_run0.bind (run row17503Orientation.signs 1 0x7483))).map Grid.toRows)
private def box17503_15_gram532_run8 : Option (Grid 11) := box17503_15_gram532_run8Rows.map Grid.ofRows
private theorem box17503_15_gram532_run8_eq : (box17503_15_gram532_run0.bind (run row17503Orientation.signs 1 0x7483)) = box17503_15_gram532_run8 := by decide +kernel

private theorem box17503_15_gram532_run : box17503_15_gram531_left.bind (run row17503Orientation.signs 9 0x7483438153a851a884a1a3819381a0818031) = box17503_15_gram532_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x7483438153a851a884a1a3819381a0818031 box17503_15_gram532_run0_eq (box17503_15_gram532_run8_eq)

private def box17503_15_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram532_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram532_left : Option (Grid 11) := box17503_15_gram532_leftRows.map Grid.ofRows
private theorem box17503_15_gram532_left_eq : splitChild? row17503Orientation.signs box17503_15_gram532_run8 0 0 1 10 (96727131219248) false = box17503_15_gram532_left := by decide +kernel

private def box17503_15_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram532_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram532_right : Option (Grid 11) := box17503_15_gram532_rightRows.map Grid.ofRows
private theorem box17503_15_gram532_right_eq : splitChild? row17503Orientation.signs box17503_15_gram532_run8 0 0 1 10 (96727131219248) true = box17503_15_gram532_right := by decide +kernel

private def box17503_15_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram532_left.bind (run row17503Orientation.signs 8 0xa25121a051a85198a041403195a8954354a1438153a851a85198954384a154a1a381a941))).map Grid.toRows)
private def box17503_15_gram533_run0 : Option (Grid 11) := box17503_15_gram533_run0Rows.map Grid.ofRows
private theorem box17503_15_gram533_run0_eq : (box17503_15_gram532_left.bind (run row17503Orientation.signs 8 0xa25121a051a85198a041403195a8954354a1438153a851a85198954384a154a1a381a941)) = box17503_15_gram533_run0 := by decide +kernel

private def box17503_15_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram533_run0.bind (run row17503Orientation.signs 8 0xa25121a051a85198a041403195a8954354a14381))).map Grid.toRows)
private def box17503_15_gram533_run8 : Option (Grid 11) := box17503_15_gram533_run8Rows.map Grid.ofRows
private theorem box17503_15_gram533_run8_eq : (box17503_15_gram533_run0.bind (run row17503Orientation.signs 8 0xa25121a051a85198a041403195a8954354a14381)) = box17503_15_gram533_run8 := by decide +kernel

private def box17503_15_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram533_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_15_gram533_run16 : Option (Grid 11) := box17503_15_gram533_run16Rows.map Grid.ofRows
private theorem box17503_15_gram533_run16_eq : (box17503_15_gram533_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_15_gram533_run16 := by decide +kernel

private theorem box17503_15_gram533_run : box17503_15_gram532_left.bind (run row17503Orientation.signs 18 0xa25121a051a85198a041403195a8954354a1438153a851a85198954384a154a1a381a941) = box17503_15_gram533_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a051a85198a041403195a8954354a1438153a851a85198954384a154a1a381a941 box17503_15_gram533_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a051a85198a041403195a8954354a14381 box17503_15_gram533_run8_eq (box17503_15_gram533_run16_eq))

private def box17503_15_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram533_run16 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram533_left : Option (Grid 11) := box17503_15_gram533_leftRows.map Grid.ofRows
private theorem box17503_15_gram533_left_eq : splitChild? row17503Orientation.signs box17503_15_gram533_run16 0 0 8 10 (-121284412105608) false = box17503_15_gram533_left := by decide +kernel

private def box17503_15_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram533_run16 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram533_right : Option (Grid 11) := box17503_15_gram533_rightRows.map Grid.ofRows
private theorem box17503_15_gram533_right_eq : splitChild? row17503Orientation.signs box17503_15_gram533_run16 0 0 8 10 (-121284412105608) true = box17503_15_gram533_right := by decide +kernel

private def box17503_15_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram533_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a891a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram534_run0 : Option (Grid 11) := box17503_15_gram534_run0Rows.map Grid.ofRows
private theorem box17503_15_gram534_run0_eq : (box17503_15_gram533_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a891a851a8718387a1a381a081a25121a0)) = box17503_15_gram534_run0 := by decide +kernel

private def box17503_15_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram534_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a8))).map Grid.toRows)
private def box17503_15_gram534_run8 : Option (Grid 11) := box17503_15_gram534_run8Rows.map Grid.ofRows
private theorem box17503_15_gram534_run8_eq : (box17503_15_gram534_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a8)) = box17503_15_gram534_run8 := by decide +kernel

private def box17503_15_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram534_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a25142513251823121303210))).map Grid.toRows)
private def box17503_15_gram534_run16 : Option (Grid 11) := box17503_15_gram534_run16Rows.map Grid.ofRows
private theorem box17503_15_gram534_run16_eq : (box17503_15_gram534_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a25142513251823121303210)) = box17503_15_gram534_run16 := by decide +kernel

private def box17503_15_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram534_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a2857183))).map Grid.toRows)
private def box17503_15_gram534_run24 : Option (Grid 11) := box17503_15_gram534_run24Rows.map Grid.ofRows
private theorem box17503_15_gram534_run24_eq : (box17503_15_gram534_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a172a142a1213032107296a2857183)) = box17503_15_gram534_run24 := by decide +kernel

private def box17503_15_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram534_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637297a1))).map Grid.toRows)
private def box17503_15_gram534_run32 : Option (Grid 11) := box17503_15_gram534_run32Rows.map Grid.ofRows
private theorem box17503_15_gram534_run32_eq : (box17503_15_gram534_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637297a1)) = box17503_15_gram534_run32 := by decide +kernel

private theorem box17503_15_gram534_run : box17503_15_gram533_left.bind (run row17503Orientation.signs 38 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a891a851a8718387a1a381a081a25121a0) = box17503_15_gram534_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a891a851a8718387a1a381a081a25121a0 box17503_15_gram534_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a8 box17503_15_gram534_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a25142513251823121303210 box17503_15_gram534_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927664536592637297a192a172a142a1213032107296a2857183 box17503_15_gram534_run24_eq (box17503_15_gram534_run32_eq))))

def box17503_15_gram534 : Tree 11 := .close 38 0x4296927664536592637297a192a172a142a1213032107296a285718392a14351a2514251325182312130321087a597a175a154a13251a94121a053a891a851a8718387a1a381a081a25121a0
private theorem box17503_15_gram534_checked : box17503_15_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram533_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram534_run (by decide +kernel)

private def box17503_15_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram533_right.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1325121a053a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram535_run0 : Option (Grid 11) := box17503_15_gram535_run0Rows.map Grid.ofRows
private theorem box17503_15_gram535_run0_eq : (box17503_15_gram533_right.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1325121a053a851a8a381a081a25121a0)) = box17503_15_gram535_run0 := by decide +kernel

private def box17503_15_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram535_run0.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1))).map Grid.toRows)
private def box17503_15_gram535_run8 : Option (Grid 11) := box17503_15_gram535_run8Rows.map Grid.ofRows
private theorem box17503_15_gram535_run8_eq : (box17503_15_gram535_run0.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1)) = box17503_15_gram535_run8 := by decide +kernel

private def box17503_15_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram535_run8.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351))).map Grid.toRows)
private def box17503_15_gram535_run16 : Option (Grid 11) := box17503_15_gram535_run16Rows.map Grid.ofRows
private theorem box17503_15_gram535_run16_eq : (box17503_15_gram535_run8.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351)) = box17503_15_gram535_run16 := by decide +kernel

private def box17503_15_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram535_run16.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a2517251))).map Grid.toRows)
private def box17503_15_gram535_run24 : Option (Grid 11) := box17503_15_gram535_run24Rows.map Grid.ofRows
private theorem box17503_15_gram535_run24_eq : (box17503_15_gram535_run16.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a2517251)) = box17503_15_gram535_run24 := by decide +kernel

private def box17503_15_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram535_run24.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a285))).map Grid.toRows)
private def box17503_15_gram535_run32 : Option (Grid 11) := box17503_15_gram535_run32Rows.map Grid.ofRows
private theorem box17503_15_gram535_run32_eq : (box17503_15_gram535_run24.bind (run row17503Orientation.signs 8 0x426363726342643272a142a1a2713251213032104298649772969276a285)) = box17503_15_gram535_run32 := by decide +kernel

private def box17503_15_gram535_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram535_run32.bind (run row17503Orientation.signs 7 0x426363726342643272a142a1a271))).map Grid.toRows)
private def box17503_15_gram535_run40 : Option (Grid 11) := box17503_15_gram535_run40Rows.map Grid.ofRows
private theorem box17503_15_gram535_run40_eq : (box17503_15_gram535_run32.bind (run row17503Orientation.signs 7 0x426363726342643272a142a1a271)) = box17503_15_gram535_run40 := by decide +kernel

private theorem box17503_15_gram535_run : box17503_15_gram533_right.bind (run row17503Orientation.signs 47 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1325121a053a851a8a381a081a25121a0) = box17503_15_gram535_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1325121a053a851a8a381a081a25121a0 box17503_15_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1 box17503_15_gram535_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351 box17503_15_gram535_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a2517251 box17503_15_gram535_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x426363726342643272a142a1a2713251213032104298649772969276a285 box17503_15_gram535_run32_eq (box17503_15_gram535_run40_eq)))))

def box17503_15_gram535 : Tree 11 := .close 47 0x426363726342643272a142a1a2713251213032104298649772969276a2856372976297a174a192a182a1a251725132518231213032107296718392a14351a251425132512130321087a575a154a1325121a053a851a8a381a081a25121a0
private theorem box17503_15_gram535_checked : box17503_15_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram533_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram535_run (by decide +kernel)

def box17503_15_gram533 : Tree 11 := .split 18 0xa25121a051a85198a041403195a8954354a1438153a851a85198954384a154a1a381a941 8 10 (-121284412105608) box17503_15_gram534 box17503_15_gram535
private theorem box17503_15_gram533_checked : box17503_15_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram533_run box17503_15_gram533_left_eq box17503_15_gram533_right_eq box17503_15_gram534_checked box17503_15_gram535_checked

private def box17503_15_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram532_right.bind (run row17503Orientation.signs 8 0xa251425121a05198a341a041403195a8954393814381a94191a484a154a1a081))).map Grid.toRows)
private def box17503_15_gram536_run0 : Option (Grid 11) := box17503_15_gram536_run0Rows.map Grid.ofRows
private theorem box17503_15_gram536_run0_eq : (box17503_15_gram532_right.bind (run row17503Orientation.signs 8 0xa251425121a05198a341a041403195a8954393814381a94191a484a154a1a081)) = box17503_15_gram536_run0 := by decide +kernel

private def box17503_15_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram536_run0.bind (run row17503Orientation.signs 8 0xa251425121a05198a341a041403195a8))).map Grid.toRows)
private def box17503_15_gram536_run8 : Option (Grid 11) := box17503_15_gram536_run8Rows.map Grid.ofRows
private theorem box17503_15_gram536_run8_eq : (box17503_15_gram536_run0.bind (run row17503Orientation.signs 8 0xa251425121a05198a341a041403195a8)) = box17503_15_gram536_run8 := by decide +kernel

private theorem box17503_15_gram536_run : box17503_15_gram532_right.bind (run row17503Orientation.signs 16 0xa251425121a05198a341a041403195a8954393814381a94191a484a154a1a081) = box17503_15_gram536_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251425121a05198a341a041403195a8954393814381a94191a484a154a1a081 box17503_15_gram536_run0_eq (box17503_15_gram536_run8_eq)

private def box17503_15_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram536_run8 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram536_left : Option (Grid 11) := box17503_15_gram536_leftRows.map Grid.ofRows
private theorem box17503_15_gram536_left_eq : splitChild? row17503Orientation.signs box17503_15_gram536_run8 0 0 8 10 (-121284412105608) false = box17503_15_gram536_left := by decide +kernel

private def box17503_15_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram536_run8 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram536_right : Option (Grid 11) := box17503_15_gram536_rightRows.map Grid.ofRows
private theorem box17503_15_gram536_right_eq : splitChild? row17503Orientation.signs box17503_15_gram536_run8 0 0 8 10 (-121284412105608) true = box17503_15_gram536_right := by decide +kernel

private def box17503_15_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram536_left.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a891a851a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram537_run0 : Option (Grid 11) := box17503_15_gram537_run0Rows.map Grid.ofRows
private theorem box17503_15_gram537_run0_eq : (box17503_15_gram536_left.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a891a851a8718387a1a381a081a25121a0)) = box17503_15_gram537_run0 := by decide +kernel

private def box17503_15_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram537_run0.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a8))).map Grid.toRows)
private def box17503_15_gram537_run8 : Option (Grid 11) := box17503_15_gram537_run8Rows.map Grid.ofRows
private theorem box17503_15_gram537_run8_eq : (box17503_15_gram537_run0.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a8)) = box17503_15_gram537_run8 := by decide +kernel

private def box17503_15_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram537_run8.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a1))).map Grid.toRows)
private def box17503_15_gram537_run16 : Option (Grid 11) := box17503_15_gram537_run16Rows.map Grid.ofRows
private theorem box17503_15_gram537_run16_eq : (box17503_15_gram537_run8.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a1)) = box17503_15_gram537_run16 := by decide +kernel

private def box17503_15_gram537_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram537_run16.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a251725132518231))).map Grid.toRows)
private def box17503_15_gram537_run24 : Option (Grid 11) := box17503_15_gram537_run24Rows.map Grid.ofRows
private theorem box17503_15_gram537_run24_eq : (box17503_15_gram537_run16.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a251725132518231)) = box17503_15_gram537_run24 := by decide +kernel

private def box17503_15_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram537_run24.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a972969276))).map Grid.toRows)
private def box17503_15_gram537_run32 : Option (Grid 11) := box17503_15_gram537_run32Rows.map Grid.ofRows
private theorem box17503_15_gram537_run32_eq : (box17503_15_gram537_run24.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a972969276)) = box17503_15_gram537_run32 := by decide +kernel

private def box17503_15_gram537_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram537_run32.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251))).map Grid.toRows)
private def box17503_15_gram537_run40 : Option (Grid 11) := box17503_15_gram537_run40Rows.map Grid.ofRows
private theorem box17503_15_gram537_run40_eq : (box17503_15_gram537_run32.bind (run row17503Orientation.signs 8 0x3264325442636492648263726342643292a172a142a143513251)) = box17503_15_gram537_run40 := by decide +kernel

private def box17503_15_gram537_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram537_run40.bind (run row17503Orientation.signs 5 0x32643254426364926482))).map Grid.toRows)
private def box17503_15_gram537_run48 : Option (Grid 11) := box17503_15_gram537_run48Rows.map Grid.ofRows
private theorem box17503_15_gram537_run48_eq : (box17503_15_gram537_run40.bind (run row17503Orientation.signs 5 0x32643254426364926482)) = box17503_15_gram537_run48 := by decide +kernel

private theorem box17503_15_gram537_run : box17503_15_gram536_left.bind (run row17503Orientation.signs 53 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a891a851a8718387a1a381a081a25121a0) = box17503_15_gram537_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a891a851a8718387a1a381a081a25121a0 box17503_15_gram537_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a8 box17503_15_gram537_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a1 box17503_15_gram537_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a251725132518231 box17503_15_gram537_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a972969276 box17503_15_gram537_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x3264325442636492648263726342643292a172a142a143513251 box17503_15_gram537_run40_eq (box17503_15_gram537_run48_eq))))))

def box17503_15_gram537 : Tree 11 := .close 53 0x3264325442636492648263726342643292a172a142a143513251a241823153212130321082a9729692764276a28554a192a1a2517251325182312130321064a95198729682a597a175a174a192a13251a94121a0a21095a853a891a851a8718387a1a381a081a25121a0
private theorem box17503_15_gram537_checked : box17503_15_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram536_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram537_run (by decide +kernel)

private def box17503_15_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram536_right.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a13251a941321053a891a851a8a38121a0))).map Grid.toRows)
private def box17503_15_gram538_run0 : Option (Grid 11) := box17503_15_gram538_run0Rows.map Grid.ofRows
private theorem box17503_15_gram538_run0_eq : (box17503_15_gram536_right.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a13251a941321053a891a851a8a38121a0)) = box17503_15_gram538_run0 := by decide +kernel

private def box17503_15_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram538_run0.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a1))).map Grid.toRows)
private def box17503_15_gram538_run8 : Option (Grid 11) := box17503_15_gram538_run8Rows.map Grid.ofRows
private theorem box17503_15_gram538_run8_eq : (box17503_15_gram538_run0.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a1)) = box17503_15_gram538_run8 := by decide +kernel

private def box17503_15_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram538_run8.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a25172513251823121303210))).map Grid.toRows)
private def box17503_15_gram538_run16 : Option (Grid 11) := box17503_15_gram538_run16Rows.map Grid.ofRows
private theorem box17503_15_gram538_run16_eq : (box17503_15_gram538_run8.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a25172513251823121303210)) = box17503_15_gram538_run16 := by decide +kernel

private def box17503_15_gram538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram538_run16.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a1))).map Grid.toRows)
private def box17503_15_gram538_run24 : Option (Grid 11) := box17503_15_gram538_run24Rows.map Grid.ofRows
private theorem box17503_15_gram538_run24_eq : (box17503_15_gram538_run16.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a1)) = box17503_15_gram538_run24 := by decide +kernel

private def box17503_15_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram538_run24.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a18231))).map Grid.toRows)
private def box17503_15_gram538_run32 : Option (Grid 11) := box17503_15_gram538_run32Rows.map Grid.ofRows
private theorem box17503_15_gram538_run32_eq : (box17503_15_gram538_run24.bind (run row17503Orientation.signs 8 0x217661946482645282a172a142a18231)) = box17503_15_gram538_run32 := by decide +kernel

private theorem box17503_15_gram538_run : box17503_15_gram536_right.bind (run row17503Orientation.signs 40 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a13251a941321053a891a851a8a38121a0) = box17503_15_gram538_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a13251a941321053a891a851a8a38121a0 box17503_15_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a1 box17503_15_gram538_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a25172513251823121303210 box17503_15_gram538_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x217661946482645282a172a142a182316521213032104276a2858692659274a1 box17503_15_gram538_run24_eq (box17503_15_gram538_run32_eq))))

def box17503_15_gram538 : Tree 11 := .close 40 0x217661946482645282a172a142a182316521213032104276a2858692659274a192a182a1a251725132518231213032107296619492a1a2513251213064a975a13251a941321053a891a851a8a38121a0
private theorem box17503_15_gram538_checked : box17503_15_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram536_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram538_run (by decide +kernel)

def box17503_15_gram536 : Tree 11 := .split 16 0xa251425121a05198a341a041403195a8954393814381a94191a484a154a1a081 8 10 (-121284412105608) box17503_15_gram537 box17503_15_gram538
private theorem box17503_15_gram536_checked : box17503_15_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram532_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram536_run box17503_15_gram536_left_eq box17503_15_gram536_right_eq box17503_15_gram537_checked box17503_15_gram538_checked

def box17503_15_gram532 : Tree 11 := .split 9 0x7483438153a851a884a1a3819381a0818031 1 10 (96727131219248) box17503_15_gram533 box17503_15_gram536
private theorem box17503_15_gram532_checked : box17503_15_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram531_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram532_run box17503_15_gram532_left_eq box17503_15_gram532_right_eq box17503_15_gram533_checked box17503_15_gram536_checked

private def box17503_15_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram531_right.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a210421091a884a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_15_gram539_run0 : Option (Grid 11) := box17503_15_gram539_run0Rows.map Grid.ofRows
private theorem box17503_15_gram539_run0_eq : (box17503_15_gram531_right.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a210421091a884a140a1a3814381a08184318031)) = box17503_15_gram539_run0 := by decide +kernel

private def box17503_15_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram539_run0.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a2104210))).map Grid.toRows)
private def box17503_15_gram539_run8 : Option (Grid 11) := box17503_15_gram539_run8Rows.map Grid.ofRows
private theorem box17503_15_gram539_run8_eq : (box17503_15_gram539_run0.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a2104210)) = box17503_15_gram539_run8 := by decide +kernel

private def box17503_15_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram539_run8.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a5))).map Grid.toRows)
private def box17503_15_gram539_run16 : Option (Grid 11) := box17503_15_gram539_run16Rows.map Grid.ofRows
private theorem box17503_15_gram539_run16_eq : (box17503_15_gram539_run8.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a5)) = box17503_15_gram539_run16 := by decide +kernel

private def box17503_15_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram539_run16.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8))).map Grid.toRows)
private def box17503_15_gram539_run24 : Option (Grid 11) := box17503_15_gram539_run24Rows.map Grid.ofRows
private theorem box17503_15_gram539_run24_eq : (box17503_15_gram539_run16.bind (run row17503Orientation.signs 8 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8)) = box17503_15_gram539_run24 := by decide +kernel

private def box17503_15_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram539_run24.bind (run row17503Orientation.signs 8 0x217661946482643272a142a13280823021303210))).map Grid.toRows)
private def box17503_15_gram539_run32 : Option (Grid 11) := box17503_15_gram539_run32Rows.map Grid.ofRows
private theorem box17503_15_gram539_run32_eq : (box17503_15_gram539_run24.bind (run row17503Orientation.signs 8 0x217661946482643272a142a13280823021303210)) = box17503_15_gram539_run32 := by decide +kernel

private def box17503_15_gram539_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram539_run32.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_15_gram539_run40 : Option (Grid 11) := box17503_15_gram539_run40Rows.map Grid.ofRows
private theorem box17503_15_gram539_run40_eq : (box17503_15_gram539_run32.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_15_gram539_run40 := by decide +kernel

private theorem box17503_15_gram539_run : box17503_15_gram531_right.bind (run row17503Orientation.signs 42 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a210421091a884a140a1a3814381a08184318031) = box17503_15_gram539_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a210421091a884a140a1a3814381a08184318031 box17503_15_gram539_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a2104210 box17503_15_gram539_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a5 box17503_15_gram539_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8 box17503_15_gram539_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x217661946482643272a142a13280823021303210 box17503_15_gram539_run32_eq (box17503_15_gram539_run40_eq)))))

def box17503_15_gram539 : Tree 11 := .close 42 0x217661946482643272a142a1328082302130321032a8a285869292a182312130321032a8a285823142a021a0321064a932a882a54381a941a341a041403121a0a210421091a884a140a1a3814381a08184318031
private theorem box17503_15_gram539_checked : box17503_15_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram531_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram539_run (by decide +kernel)

def box17503_15_gram531 : Tree 11 := .split 7 0xa0414031438191a8a28587a184a1 1 8 (189161105121101) box17503_15_gram532 box17503_15_gram539
theorem box17503_15_gram531_checked : box17503_15_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram530_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram531_run box17503_15_gram531_left_eq box17503_15_gram531_right_eq box17503_15_gram532_checked box17503_15_gram539_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
