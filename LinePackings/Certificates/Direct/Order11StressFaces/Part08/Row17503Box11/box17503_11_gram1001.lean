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
private def box17503_11_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram991_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_11_gram1001_run0 : Option (Grid 11) := box17503_11_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1001_run0_eq : (box17503_11_gram991_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_11_gram1001_run0 := by decide +kernel

private theorem box17503_11_gram1001_run : box17503_11_gram991_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_11_gram1001_run0 :=
  box17503_11_gram1001_run0_eq

private def box17503_11_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1001_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1001_left : Option (Grid 11) := box17503_11_gram1001_leftRows.map Grid.ofRows
private theorem box17503_11_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1001_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1001_left := by decide +kernel

private def box17503_11_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1001_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1001_right : Option (Grid 11) := box17503_11_gram1001_rightRows.map Grid.ofRows
private theorem box17503_11_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1001_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1001_right := by decide +kernel

private def box17503_11_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1001_left.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_11_gram1002_run0 : Option (Grid 11) := box17503_11_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1002_run0_eq : (box17503_11_gram1001_left.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_11_gram1002_run0 := by decide +kernel

private theorem box17503_11_gram1002_run : box17503_11_gram1001_left.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_11_gram1002_run0 :=
  box17503_11_gram1002_run0_eq

private def box17503_11_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1002_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1002_left : Option (Grid 11) := box17503_11_gram1002_leftRows.map Grid.ofRows
private theorem box17503_11_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1002_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1002_left := by decide +kernel

private def box17503_11_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1002_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1002_right : Option (Grid 11) := box17503_11_gram1002_rightRows.map Grid.ofRows
private theorem box17503_11_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1002_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1002_right := by decide +kernel

private def box17503_11_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1002_left.bind (run row17503Orientation.signs 8 0xa041403151989543438153a884a1a38193818031))).map Grid.toRows)
private def box17503_11_gram1003_run0 : Option (Grid 11) := box17503_11_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1003_run0_eq : (box17503_11_gram1002_left.bind (run row17503Orientation.signs 8 0xa041403151989543438153a884a1a38193818031)) = box17503_11_gram1003_run0 := by decide +kernel

private def box17503_11_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1003_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_11_gram1003_run8 : Option (Grid 11) := box17503_11_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1003_run8_eq : (box17503_11_gram1003_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_11_gram1003_run8 := by decide +kernel

private theorem box17503_11_gram1003_run : box17503_11_gram1002_left.bind (run row17503Orientation.signs 10 0xa041403151989543438153a884a1a38193818031) = box17503_11_gram1003_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403151989543438153a884a1a38193818031 box17503_11_gram1003_run0_eq (box17503_11_gram1003_run8_eq)

private def box17503_11_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1003_run8 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram1003_left : Option (Grid 11) := box17503_11_gram1003_leftRows.map Grid.ofRows
private theorem box17503_11_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1003_run8 0 0 8 10 (-105803749436503) false = box17503_11_gram1003_left := by decide +kernel

private def box17503_11_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1003_run8 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram1003_right : Option (Grid 11) := box17503_11_gram1003_rightRows.map Grid.ofRows
private theorem box17503_11_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1003_run8 0 0 8 10 (-105803749436503) true = box17503_11_gram1003_right := by decide +kernel

private def box17503_11_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1003_left.bind (run row17503Orientation.signs 5 0xa0414031438151a884a1))).map Grid.toRows)
private def box17503_11_gram1004_run0 : Option (Grid 11) := box17503_11_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1004_run0_eq : (box17503_11_gram1003_left.bind (run row17503Orientation.signs 5 0xa0414031438151a884a1)) = box17503_11_gram1004_run0 := by decide +kernel

private theorem box17503_11_gram1004_run : box17503_11_gram1003_left.bind (run row17503Orientation.signs 5 0xa0414031438151a884a1) = box17503_11_gram1004_run0 :=
  box17503_11_gram1004_run0_eq

private def box17503_11_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1004_run0 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1004_left : Option (Grid 11) := box17503_11_gram1004_leftRows.map Grid.ofRows
private theorem box17503_11_gram1004_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1004_run0 0 0 1 10 (105803749436502) false = box17503_11_gram1004_left := by decide +kernel

private def box17503_11_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1004_run0 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1004_right : Option (Grid 11) := box17503_11_gram1004_rightRows.map Grid.ofRows
private theorem box17503_11_gram1004_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1004_run0 0 0 1 10 (105803749436502) true = box17503_11_gram1004_right := by decide +kernel

private def box17503_11_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1004_left.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a851a897a175a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_11_gram1005_run0 : Option (Grid 11) := box17503_11_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1005_run0_eq : (box17503_11_gram1004_left.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a851a897a175a184a1a381a081a251a941)) = box17503_11_gram1005_run0 := by decide +kernel

private def box17503_11_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1005_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a8))).map Grid.toRows)
private def box17503_11_gram1005_run8 : Option (Grid 11) := box17503_11_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1005_run8_eq : (box17503_11_gram1005_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a8)) = box17503_11_gram1005_run8 := by decide +kernel

private def box17503_11_gram1005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1005_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a1))).map Grid.toRows)
private def box17503_11_gram1005_run16 : Option (Grid 11) := box17503_11_gram1005_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1005_run16_eq : (box17503_11_gram1005_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a1)) = box17503_11_gram1005_run16 := by decide +kernel

private def box17503_11_gram1005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1005_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1))).map Grid.toRows)
private def box17503_11_gram1005_run24 : Option (Grid 11) := box17503_11_gram1005_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1005_run24_eq : (box17503_11_gram1005_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1)) = box17503_11_gram1005_run24 := by decide +kernel

private theorem box17503_11_gram1005_run : box17503_11_gram1004_left.bind (run row17503Orientation.signs 32 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a851a897a175a184a1a381a081a251a941) = box17503_11_gram1005_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a851a897a175a184a1a381a081a251a941 box17503_11_gram1005_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a8 box17503_11_gram1005_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645391a265926372615292a1a25172513251213032107296927675a1 box17503_11_gram1005_run16_eq (box17503_11_gram1005_run24_eq)))

def box17503_11_gram1005 : Tree 11 := .close 32 0x21766194645391a265926372615292a1a25172513251213032107296927675a154a192a14381a2517251325121a053a851a897a175a184a1a381a081a251a941
private theorem box17503_11_gram1005_checked : box17503_11_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1004_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1005_run (by decide +kernel)

private def box17503_11_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1004_right.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a053a891a851a891a487a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1006_run0 : Option (Grid 11) := box17503_11_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1006_run0_eq : (box17503_11_gram1004_right.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a053a891a851a891a487a1a381a081a251)) = box17503_11_gram1006_run0 := by decide +kernel

private def box17503_11_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1006_run0.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a0))).map Grid.toRows)
private def box17503_11_gram1006_run8 : Option (Grid 11) := box17503_11_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1006_run8_eq : (box17503_11_gram1006_run0.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a0)) = box17503_11_gram1006_run8 := by decide +kernel

private def box17503_11_gram1006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1006_run8.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1a2517251325121303210829571833251))).map Grid.toRows)
private def box17503_11_gram1006_run16 : Option (Grid 11) := box17503_11_gram1006_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1006_run16_eq : (box17503_11_gram1006_run8.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1a2517251325121303210829571833251)) = box17503_11_gram1006_run16 := by decide +kernel

private def box17503_11_gram1006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1006_run16.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1))).map Grid.toRows)
private def box17503_11_gram1006_run24 : Option (Grid 11) := box17503_11_gram1006_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1006_run24_eq : (box17503_11_gram1006_run16.bind (run row17503Orientation.signs 8 0x83212130321082a921a9927697a192a1)) = box17503_11_gram1006_run24 := by decide +kernel

private theorem box17503_11_gram1006_run : box17503_11_gram1004_right.bind (run row17503Orientation.signs 32 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a053a891a851a891a487a1a381a081a251) = box17503_11_gram1006_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a053a891a851a891a487a1a381a081a251 box17503_11_gram1006_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a0 box17503_11_gram1006_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x83212130321082a921a9927697a192a1a2517251325121303210829571833251 box17503_11_gram1006_run16_eq (box17503_11_gram1006_run24_eq)))

def box17503_11_gram1006 : Tree 11 := .close 32 0x83212130321082a921a9927697a192a1a251725132512130321082957183325121a095a887a575a192a1a251a94121a053a891a851a891a487a1a381a081a251
private theorem box17503_11_gram1006_checked : box17503_11_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1004_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1006_run (by decide +kernel)

def box17503_11_gram1004 : Tree 11 := .split 5 0xa0414031438151a884a1 1 10 (105803749436502) box17503_11_gram1005 box17503_11_gram1006
private theorem box17503_11_gram1004_checked : box17503_11_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1003_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1004_run box17503_11_gram1004_left_eq box17503_11_gram1004_right_eq box17503_11_gram1005_checked box17503_11_gram1006_checked

private def box17503_11_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1003_right.bind (run row17503Orientation.signs 8 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a25121a075a1a25153a891a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram1007_run0 : Option (Grid 11) := box17503_11_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1007_run0_eq : (box17503_11_gram1003_right.bind (run row17503Orientation.signs 8 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a25121a075a1a25153a891a851a8a381a081)) = box17503_11_gram1007_run0 := by decide +kernel

private def box17503_11_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1007_run0.bind (run row17503Orientation.signs 8 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a251))).map Grid.toRows)
private def box17503_11_gram1007_run8 : Option (Grid 11) := box17503_11_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1007_run8_eq : (box17503_11_gram1007_run0.bind (run row17503Orientation.signs 8 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a251)) = box17503_11_gram1007_run8 := by decide +kernel

private def box17503_11_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1007_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032103251213032103251))).map Grid.toRows)
private def box17503_11_gram1007_run16 : Option (Grid 11) := box17503_11_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1007_run16_eq : (box17503_11_gram1007_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032103251213032103251)) = box17503_11_gram1007_run16 := by decide +kernel

private def box17503_11_gram1007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1007_run16.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130))).map Grid.toRows)
private def box17503_11_gram1007_run24 : Option (Grid 11) := box17503_11_gram1007_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1007_run24_eq : (box17503_11_gram1007_run16.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130)) = box17503_11_gram1007_run24 := by decide +kernel

private def box17503_11_gram1007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1007_run24.bind (run row17503Orientation.signs 3 0x325121303210))).map Grid.toRows)
private def box17503_11_gram1007_run32 : Option (Grid 11) := box17503_11_gram1007_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1007_run32_eq : (box17503_11_gram1007_run24.bind (run row17503Orientation.signs 3 0x325121303210)) = box17503_11_gram1007_run32 := by decide +kernel

private theorem box17503_11_gram1007_run : box17503_11_gram1003_right.bind (run row17503Orientation.signs 35 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a25121a075a1a25153a891a851a8a381a081) = box17503_11_gram1007_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a25121a075a1a25153a891a851a8a381a081 box17503_11_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a251 box17503_11_gram1007_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x3251213032103251213032103251213032103251213032103251213032103251213032103251 box17503_11_gram1007_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x32512130321032512130321032512130321032512130 box17503_11_gram1007_run24_eq (box17503_11_gram1007_run32_eq))))

private def box17503_11_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1007_run32 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1007_left : Option (Grid 11) := box17503_11_gram1007_leftRows.map Grid.ofRows
private theorem box17503_11_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1007_run32 0 0 1 10 (105803749436502) false = box17503_11_gram1007_left := by decide +kernel

private def box17503_11_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1007_run32 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1007_right : Option (Grid 11) := box17503_11_gram1007_rightRows.map Grid.ofRows
private theorem box17503_11_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1007_run32 0 0 1 10 (105803749436502) true = box17503_11_gram1007_right := by decide +kernel

private def box17503_11_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1007_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285918497a184a1a3817251a941823121303210))).map Grid.toRows)
private def box17503_11_gram1008_run0 : Option (Grid 11) := box17503_11_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1008_run0_eq : (box17503_11_gram1007_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285918497a184a1a3817251a941823121303210)) = box17503_11_gram1008_run0 := by decide +kernel

private def box17503_11_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1008_run0.bind (run row17503Orientation.signs 7 0x312032a921a993a89276a2859184))).map Grid.toRows)
private def box17503_11_gram1008_run8 : Option (Grid 11) := box17503_11_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1008_run8_eq : (box17503_11_gram1008_run0.bind (run row17503Orientation.signs 7 0x312032a921a993a89276a2859184)) = box17503_11_gram1008_run8 := by decide +kernel

private theorem box17503_11_gram1008_run : box17503_11_gram1007_left.bind (run row17503Orientation.signs 15 0x312032a921a993a89276a285918497a184a1a3817251a941823121303210) = box17503_11_gram1008_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a89276a285918497a184a1a3817251a941823121303210 box17503_11_gram1008_run0_eq (box17503_11_gram1008_run8_eq)

def box17503_11_gram1008 : Tree 11 := .close 15 0x312032a921a993a89276a285918497a184a1a3817251a941823121303210
private theorem box17503_11_gram1008_checked : box17503_11_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1007_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1008_run (by decide +kernel)

private def box17503_11_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1007_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a17251a941823191a851a891a4a381))).map Grid.toRows)
private def box17503_11_gram1009_run0 : Option (Grid 11) := box17503_11_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1009_run0_eq : (box17503_11_gram1007_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a28597a17251a941823191a851a891a4a381)) = box17503_11_gram1009_run0 := by decide +kernel

private def box17503_11_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1009_run0.bind (run row17503Orientation.signs 6 0x312032a921a993a89276a285))).map Grid.toRows)
private def box17503_11_gram1009_run8 : Option (Grid 11) := box17503_11_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1009_run8_eq : (box17503_11_gram1009_run0.bind (run row17503Orientation.signs 6 0x312032a921a993a89276a285)) = box17503_11_gram1009_run8 := by decide +kernel

private theorem box17503_11_gram1009_run : box17503_11_gram1007_right.bind (run row17503Orientation.signs 14 0x312032a921a993a89276a28597a17251a941823191a851a891a4a381) = box17503_11_gram1009_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a89276a28597a17251a941823191a851a891a4a381 box17503_11_gram1009_run0_eq (box17503_11_gram1009_run8_eq)

def box17503_11_gram1009 : Tree 11 := .close 14 0x312032a921a993a89276a28597a17251a941823191a851a891a4a381
private theorem box17503_11_gram1009_checked : box17503_11_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1007_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1009_run (by decide +kernel)

def box17503_11_gram1007 : Tree 11 := .split 35 0x325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121303210325121a0a25121a075a1a25153a891a851a8a381a081 1 10 (105803749436502) box17503_11_gram1008 box17503_11_gram1009
private theorem box17503_11_gram1007_checked : box17503_11_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1003_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1007_run box17503_11_gram1007_left_eq box17503_11_gram1007_right_eq box17503_11_gram1008_checked box17503_11_gram1009_checked

def box17503_11_gram1003 : Tree 11 := .split 10 0xa041403151989543438153a884a1a38193818031 8 10 (-105803749436503) box17503_11_gram1004 box17503_11_gram1007
private theorem box17503_11_gram1003_checked : box17503_11_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1002_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1003_run box17503_11_gram1003_left_eq box17503_11_gram1003_right_eq box17503_11_gram1004_checked box17503_11_gram1007_checked

private def box17503_11_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1002_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a193814381745153a891a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_11_gram1010_run0 : Option (Grid 11) := box17503_11_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1010_run0_eq : (box17503_11_gram1002_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a193814381745153a891a851a884a1a381a08184318031)) = box17503_11_gram1010_run0 := by decide +kernel

private def box17503_11_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1010_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a1938143817451))).map Grid.toRows)
private def box17503_11_gram1010_run8 : Option (Grid 11) := box17503_11_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1010_run8_eq : (box17503_11_gram1010_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a1938143817451)) = box17503_11_gram1010_run8 := by decide +kernel

private def box17503_11_gram1010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1010_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a341))).map Grid.toRows)
private def box17503_11_gram1010_run16 : Option (Grid 11) := box17503_11_gram1010_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1010_run16_eq : (box17503_11_gram1010_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a341)) = box17503_11_gram1010_run16 := by decide +kernel

private def box17503_11_gram1010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1010_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_11_gram1010_run24 : Option (Grid 11) := box17503_11_gram1010_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1010_run24_eq : (box17503_11_gram1010_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_11_gram1010_run24 := by decide +kernel

private theorem box17503_11_gram1010_run : box17503_11_gram1002_right.bind (run row17503Orientation.signs 25 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a193814381745153a891a851a884a1a381a08184318031) = box17503_11_gram1010_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a193814381745153a891a851a884a1a381a08184318031 box17503_11_gram1010_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a1938143817451 box17503_11_gram1010_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a0a25121a0a341 box17503_11_gram1010_run16_eq (box17503_11_gram1010_run24_eq)))

private def box17503_11_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1010_run24 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram1010_left : Option (Grid 11) := box17503_11_gram1010_leftRows.map Grid.ofRows
private theorem box17503_11_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1010_run24 0 0 8 10 (-105803749436503) false = box17503_11_gram1010_left := by decide +kernel

private def box17503_11_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1010_run24 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram1010_right : Option (Grid 11) := box17503_11_gram1010_rightRows.map Grid.ofRows
private theorem box17503_11_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1010_run24 0 0 8 10 (-105803749436503) true = box17503_11_gram1010_right := by decide +kernel

private def box17503_11_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1010_left.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1011_run0 : Option (Grid 11) := box17503_11_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run0_eq : (box17503_11_gram1010_left.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0)) = box17503_11_gram1011_run0 := by decide +kernel

private def box17503_11_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1011_run0.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a8))).map Grid.toRows)
private def box17503_11_gram1011_run8 : Option (Grid 11) := box17503_11_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run8_eq : (box17503_11_gram1011_run0.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a8)) = box17503_11_gram1011_run8 := by decide +kernel

private def box17503_11_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1011_run8.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a8))).map Grid.toRows)
private def box17503_11_gram1011_run16 : Option (Grid 11) := box17503_11_gram1011_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run16_eq : (box17503_11_gram1011_run8.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a8)) = box17503_11_gram1011_run16 := by decide +kernel

private def box17503_11_gram1011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1011_run16.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251))).map Grid.toRows)
private def box17503_11_gram1011_run24 : Option (Grid 11) := box17503_11_gram1011_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run24_eq : (box17503_11_gram1011_run16.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251)) = box17503_11_gram1011_run24 := by decide +kernel

private def box17503_11_gram1011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1011_run24.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130))).map Grid.toRows)
private def box17503_11_gram1011_run32 : Option (Grid 11) := box17503_11_gram1011_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run32_eq : (box17503_11_gram1011_run24.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130)) = box17503_11_gram1011_run32 := by decide +kernel

private def box17503_11_gram1011_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1011_run32.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a285))).map Grid.toRows)
private def box17503_11_gram1011_run40 : Option (Grid 11) := box17503_11_gram1011_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run40_eq : (box17503_11_gram1011_run32.bind (run row17503Orientation.signs 8 0x8462643242a182318490648032802130321082a932a84298a285)) = box17503_11_gram1011_run40 := by decide +kernel

private def box17503_11_gram1011_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1011_run40.bind (run row17503Orientation.signs 5 0x8462643242a182318490))).map Grid.toRows)
private def box17503_11_gram1011_run48 : Option (Grid 11) := box17503_11_gram1011_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1011_run48_eq : (box17503_11_gram1011_run40.bind (run row17503Orientation.signs 5 0x8462643242a182318490)) = box17503_11_gram1011_run48 := by decide +kernel

private theorem box17503_11_gram1011_run : box17503_11_gram1010_left.bind (run row17503Orientation.signs 53 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0) = box17503_11_gram1011_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0 box17503_11_gram1011_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a8 box17503_11_gram1011_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a8 box17503_11_gram1011_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251 box17503_11_gram1011_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130 box17503_11_gram1011_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8462643242a182318490648032802130321082a932a84298a285 box17503_11_gram1011_run40_eq (box17503_11_gram1011_run48_eq))))))

def box17503_11_gram1011 : Tree 11 := .close 53 0x8462643242a182318490648032802130321082a932a84298a2858692905292a1a2518231a32150212130321032a85098a2859084905292a1a251a3418231403150212130321095a832a882a550434381a251a94121a0a21053a891a851a884a140a1a381a081a25121a0
private theorem box17503_11_gram1011_checked : box17503_11_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1010_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1011_run (by decide +kernel)

private def box17503_11_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1010_right.bind (run row17503Orientation.signs 2 0x91a851a8))).map Grid.toRows)
private def box17503_11_gram1012_run0 : Option (Grid 11) := box17503_11_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1012_run0_eq : (box17503_11_gram1010_right.bind (run row17503Orientation.signs 2 0x91a851a8)) = box17503_11_gram1012_run0 := by decide +kernel

private theorem box17503_11_gram1012_run : box17503_11_gram1010_right.bind (run row17503Orientation.signs 2 0x91a851a8) = box17503_11_gram1012_run0 :=
  box17503_11_gram1012_run0_eq

private def box17503_11_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1012_run0 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1012_left : Option (Grid 11) := box17503_11_gram1012_leftRows.map Grid.ofRows
private theorem box17503_11_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1012_run0 0 0 1 10 (105803749436502) false = box17503_11_gram1012_left := by decide +kernel

private def box17503_11_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1012_run0 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1012_right : Option (Grid 11) := box17503_11_gram1012_rightRows.map Grid.ofRows
private theorem box17503_11_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1012_run0 0 0 1 10 (105803749436502) true = box17503_11_gram1012_right := by decide +kernel

private def box17503_11_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1012_left.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a170a140a1a381a251a941a04121a0a210))).map Grid.toRows)
private def box17503_11_gram1013_run0 : Option (Grid 11) := box17503_11_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run0_eq : (box17503_11_gram1012_left.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a170a140a1a381a251a941a04121a0a210)) = box17503_11_gram1013_run0 := by decide +kernel

private def box17503_11_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run0.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a1))).map Grid.toRows)
private def box17503_11_gram1013_run8 : Option (Grid 11) := box17503_11_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run8_eq : (box17503_11_gram1013_run0.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a1)) = box17503_11_gram1013_run8 := by decide +kernel

private def box17503_11_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run8.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a9))).map Grid.toRows)
private def box17503_11_gram1013_run16 : Option (Grid 11) := box17503_11_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run16_eq : (box17503_11_gram1013_run8.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a9)) = box17503_11_gram1013_run16 := by decide +kernel

private def box17503_11_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run16.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295))).map Grid.toRows)
private def box17503_11_gram1013_run24 : Option (Grid 11) := box17503_11_gram1013_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run24_eq : (box17503_11_gram1013_run16.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295)) = box17503_11_gram1013_run24 := by decide +kernel

private def box17503_11_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run24.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a25172513251823140312130))).map Grid.toRows)
private def box17503_11_gram1013_run32 : Option (Grid 11) := box17503_11_gram1013_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run32_eq : (box17503_11_gram1013_run24.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a25172513251823140312130)) = box17503_11_gram1013_run32 := by decide +kernel

private def box17503_11_gram1013_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run32.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043))).map Grid.toRows)
private def box17503_11_gram1013_run40 : Option (Grid 11) := box17503_11_gram1013_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run40_eq : (box17503_11_gram1013_run32.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043)) = box17503_11_gram1013_run40 := by decide +kernel

private def box17503_11_gram1013_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run40.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120))).map Grid.toRows)
private def box17503_11_gram1013_run48 : Option (Grid 11) := box17503_11_gram1013_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run48_eq : (box17503_11_gram1013_run40.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120)) = box17503_11_gram1013_run48 := by decide +kernel

private def box17503_11_gram1013_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run48.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1))).map Grid.toRows)
private def box17503_11_gram1013_run56 : Option (Grid 11) := box17503_11_gram1013_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run56_eq : (box17503_11_gram1013_run48.bind (run row17503Orientation.signs 8 0x806486928492609260826072865290526542643292a142a1)) = box17503_11_gram1013_run56 := by decide +kernel

private def box17503_11_gram1013_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1013_run56.bind (run row17503Orientation.signs 4 0x8064869284926092))).map Grid.toRows)
private def box17503_11_gram1013_run64 : Option (Grid 11) := box17503_11_gram1013_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1013_run64_eq : (box17503_11_gram1013_run56.bind (run row17503Orientation.signs 4 0x8064869284926092)) = box17503_11_gram1013_run64 := by decide +kernel

private theorem box17503_11_gram1013_run : box17503_11_gram1012_left.bind (run row17503Orientation.signs 68 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a170a140a1a381a251a941a04121a0a210) = box17503_11_gram1013_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a170a140a1a381a251a941a04121a0a210 box17503_11_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a1 box17503_11_gram1013_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a9 box17503_11_gram1013_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295 box17503_11_gram1013_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a25172513251823140312130 box17503_11_gram1013_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043 box17503_11_gram1013_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120 box17503_11_gram1013_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x806486928492609260826072865290526542643292a142a1 box17503_11_gram1013_run56_eq (box17503_11_gram1013_run64_eq))))))))

def box17503_11_gram1013 : Tree 11 := .close 68 0x806486928492609260826072865290526542643292a142a1a2716451a25132518231652121306120321082a9729692764276a28590845043659292a1a251725132518231403121303210729692a14351a251325121a08295619475a154a192a1a251425121a064a995a853a851a8708397a187a184a174a170a140a1a381a251a941a04121a0a210
private theorem box17503_11_gram1013_checked : box17503_11_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1013_run (by decide +kernel)

private def box17503_11_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1012_right.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8519891a484a174a154a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1014_run0 : Option (Grid 11) := box17503_11_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1014_run0_eq : (box17503_11_gram1012_right.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8519891a484a174a154a1a381a081a941)) = box17503_11_gram1014_run0 := by decide +kernel

private def box17503_11_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1014_run0.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8))).map Grid.toRows)
private def box17503_11_gram1014_run8 : Option (Grid 11) := box17503_11_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1014_run8_eq : (box17503_11_gram1014_run0.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8)) = box17503_11_gram1014_run8 := by decide +kernel

private def box17503_11_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1014_run8.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251))).map Grid.toRows)
private def box17503_11_gram1014_run16 : Option (Grid 11) := box17503_11_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1014_run16_eq : (box17503_11_gram1014_run8.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251)) = box17503_11_gram1014_run16 := by decide +kernel

private def box17503_11_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1014_run16.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5))).map Grid.toRows)
private def box17503_11_gram1014_run24 : Option (Grid 11) := box17503_11_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1014_run24_eq : (box17503_11_gram1014_run16.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5)) = box17503_11_gram1014_run24 := by decide +kernel

private def box17503_11_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1014_run24.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231))).map Grid.toRows)
private def box17503_11_gram1014_run32 : Option (Grid 11) := box17503_11_gram1014_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1014_run32_eq : (box17503_11_gram1014_run24.bind (run row17503Orientation.signs 8 0x842082a992764276a285726172518231)) = box17503_11_gram1014_run32 := by decide +kernel

private theorem box17503_11_gram1014_run : box17503_11_gram1012_right.bind (run row17503Orientation.signs 40 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8519891a484a174a154a1a381a081a941) = box17503_11_gram1014_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8519891a484a174a154a1a381a081a941 box17503_11_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8 box17503_11_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251 box17503_11_gram1014_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x842082a992764276a285726172518231403142802130321064a932a8729682a5 box17503_11_gram1014_run24_eq (box17503_11_gram1014_run32_eq))))

def box17503_11_gram1014 : Tree 11 := .close 40 0x842082a992764276a285726172518231403142802130321064a932a8729682a5619497a175a192a142a14351a2514251a94121a0a21064a953a891a861a851a8519891a484a174a154a1a381a081a941
private theorem box17503_11_gram1014_checked : box17503_11_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1014_run (by decide +kernel)

def box17503_11_gram1012 : Tree 11 := .split 2 0x91a851a8 1 10 (105803749436502) box17503_11_gram1013 box17503_11_gram1014
private theorem box17503_11_gram1012_checked : box17503_11_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1010_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1012_run box17503_11_gram1012_left_eq box17503_11_gram1012_right_eq box17503_11_gram1013_checked box17503_11_gram1014_checked

def box17503_11_gram1010 : Tree 11 := .split 25 0xa25121a0a25121a0a25121a0a25121a0a341a04140315198954354a193814381745153a891a851a884a1a381a08184318031 8 10 (-105803749436503) box17503_11_gram1011 box17503_11_gram1012
private theorem box17503_11_gram1010_checked : box17503_11_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1002_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1010_run box17503_11_gram1010_left_eq box17503_11_gram1010_right_eq box17503_11_gram1011_checked box17503_11_gram1012_checked

def box17503_11_gram1002 : Tree 11 := .split 2 0x54a151a8 1 8 (187267179800668) box17503_11_gram1003 box17503_11_gram1010
private theorem box17503_11_gram1002_checked : box17503_11_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1001_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1002_run box17503_11_gram1002_left_eq box17503_11_gram1002_right_eq box17503_11_gram1003_checked box17503_11_gram1010_checked

private def box17503_11_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1001_right.bind (run row17503Orientation.signs 8 0x95a8954354a193814381a94153a891a851a891a484a1a381))).map Grid.toRows)
private def box17503_11_gram1015_run0 : Option (Grid 11) := box17503_11_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1015_run0_eq : (box17503_11_gram1001_right.bind (run row17503Orientation.signs 8 0x95a8954354a193814381a94153a891a851a891a484a1a381)) = box17503_11_gram1015_run0 := by decide +kernel

private def box17503_11_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1015_run0.bind (run row17503Orientation.signs 4 0x95a8954354a19381))).map Grid.toRows)
private def box17503_11_gram1015_run8 : Option (Grid 11) := box17503_11_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1015_run8_eq : (box17503_11_gram1015_run0.bind (run row17503Orientation.signs 4 0x95a8954354a19381)) = box17503_11_gram1015_run8 := by decide +kernel

private theorem box17503_11_gram1015_run : box17503_11_gram1001_right.bind (run row17503Orientation.signs 12 0x95a8954354a193814381a94153a891a851a891a484a1a381) = box17503_11_gram1015_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x95a8954354a193814381a94153a891a851a891a484a1a381 box17503_11_gram1015_run0_eq (box17503_11_gram1015_run8_eq)

private def box17503_11_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1015_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1015_left : Option (Grid 11) := box17503_11_gram1015_leftRows.map Grid.ofRows
private theorem box17503_11_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1015_run8 0 0 1 8 (187267179800668) false = box17503_11_gram1015_left := by decide +kernel

private def box17503_11_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1015_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1015_right : Option (Grid 11) := box17503_11_gram1015_rightRows.map Grid.ofRows
private theorem box17503_11_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1015_run8 0 0 1 8 (187267179800668) true = box17503_11_gram1015_right := by decide +kernel

private def box17503_11_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1015_left.bind (run row17503Orientation.signs 3 0x5198a0818031))).map Grid.toRows)
private def box17503_11_gram1016_run0 : Option (Grid 11) := box17503_11_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1016_run0_eq : (box17503_11_gram1015_left.bind (run row17503Orientation.signs 3 0x5198a0818031)) = box17503_11_gram1016_run0 := by decide +kernel

private theorem box17503_11_gram1016_run : box17503_11_gram1015_left.bind (run row17503Orientation.signs 3 0x5198a0818031) = box17503_11_gram1016_run0 :=
  box17503_11_gram1016_run0_eq

private def box17503_11_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1016_run0 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram1016_left : Option (Grid 11) := box17503_11_gram1016_leftRows.map Grid.ofRows
private theorem box17503_11_gram1016_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1016_run0 0 0 8 10 (-105803749436503) false = box17503_11_gram1016_left := by decide +kernel

private def box17503_11_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1016_run0 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram1016_right : Option (Grid 11) := box17503_11_gram1016_rightRows.map Grid.ofRows
private theorem box17503_11_gram1016_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1016_run0 0 0 8 10 (-105803749436503) true = box17503_11_gram1016_right := by decide +kernel

private def box17503_11_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1016_left.bind (run row17503Orientation.signs 8 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a861a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1017_run0 : Option (Grid 11) := box17503_11_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1017_run0_eq : (box17503_11_gram1016_left.bind (run row17503Orientation.signs 8 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a861a851a8718387a184a140a1a381a081)) = box17503_11_gram1017_run0 := by decide +kernel

private def box17503_11_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1017_run0.bind (run row17503Orientation.signs 8 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a8))).map Grid.toRows)
private def box17503_11_gram1017_run8 : Option (Grid 11) := box17503_11_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1017_run8_eq : (box17503_11_gram1017_run0.bind (run row17503Orientation.signs 8 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a8)) = box17503_11_gram1017_run8 := by decide +kernel

private def box17503_11_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1017_run8.bind (run row17503Orientation.signs 8 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351))).map Grid.toRows)
private def box17503_11_gram1017_run16 : Option (Grid 11) := box17503_11_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1017_run16_eq : (box17503_11_gram1017_run8.bind (run row17503Orientation.signs 8 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351)) = box17503_11_gram1017_run16 := by decide +kernel

private def box17503_11_gram1017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1017_run16.bind (run row17503Orientation.signs 8 0x86408630631040868694619460846052657164806120869461946480))).map Grid.toRows)
private def box17503_11_gram1017_run24 : Option (Grid 11) := box17503_11_gram1017_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1017_run24_eq : (box17503_11_gram1017_run16.bind (run row17503Orientation.signs 8 0x86408630631040868694619460846052657164806120869461946480)) = box17503_11_gram1017_run24 := by decide +kernel

private def box17503_11_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1017_run24.bind (run row17503Orientation.signs 6 0x864086306310408686946194))).map Grid.toRows)
private def box17503_11_gram1017_run32 : Option (Grid 11) := box17503_11_gram1017_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1017_run32_eq : (box17503_11_gram1017_run24.bind (run row17503Orientation.signs 6 0x864086306310408686946194)) = box17503_11_gram1017_run32 := by decide +kernel

private theorem box17503_11_gram1017_run : box17503_11_gram1016_left.bind (run row17503Orientation.signs 38 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a861a851a8718387a184a140a1a381a081) = box17503_11_gram1017_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a861a851a8718387a184a140a1a381a081 box17503_11_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a8 box17503_11_gram1017_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351 box17503_11_gram1017_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x86408630631040868694619460846052657164806120869461946480 box17503_11_gram1017_run24_eq (box17503_11_gram1017_run32_eq))))

def box17503_11_gram1017 : Tree 11 := .close 38 0x8640863063104086869461946084605265716480612086946194648021506052867165714031619450434351403164a975a154a14351a94153a891a861a851a8718387a184a140a1a381a081
private theorem box17503_11_gram1017_checked : box17503_11_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1016_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1017_run (by decide +kernel)

private def box17503_11_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1016_right.bind (run row17503Orientation.signs 7 0x4031435154a153a891a851a8a381))).map Grid.toRows)
private def box17503_11_gram1018_run0 : Option (Grid 11) := box17503_11_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1018_run0_eq : (box17503_11_gram1016_right.bind (run row17503Orientation.signs 7 0x4031435154a153a891a851a8a381)) = box17503_11_gram1018_run0 := by decide +kernel

private theorem box17503_11_gram1018_run : box17503_11_gram1016_right.bind (run row17503Orientation.signs 7 0x4031435154a153a891a851a8a381) = box17503_11_gram1018_run0 :=
  box17503_11_gram1018_run0_eq

private def box17503_11_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1018_run0 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1018_left : Option (Grid 11) := box17503_11_gram1018_leftRows.map Grid.ofRows
private theorem box17503_11_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1018_run0 0 0 1 10 (118280064807941) false = box17503_11_gram1018_left := by decide +kernel

private def box17503_11_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1018_run0 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1018_right : Option (Grid 11) := box17503_11_gram1018_rightRows.map Grid.ofRows
private theorem box17503_11_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1018_run0 0 0 1 10 (118280064807941) true = box17503_11_gram1018_right := by decide +kernel

private def box17503_11_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1018_left.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031215064a995a853a851a85043a381a941))).map Grid.toRows)
private def box17503_11_gram1019_run0 : Option (Grid 11) := box17503_11_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1019_run0_eq : (box17503_11_gram1018_left.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031215064a995a853a851a85043a381a941)) = box17503_11_gram1019_run0 := by decide +kernel

private def box17503_11_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1019_run0.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031))).map Grid.toRows)
private def box17503_11_gram1019_run8 : Option (Grid 11) := box17503_11_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1019_run8_eq : (box17503_11_gram1019_run0.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031)) = box17503_11_gram1019_run8 := by decide +kernel

private def box17503_11_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1019_run8.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a0414031))).map Grid.toRows)
private def box17503_11_gram1019_run16 : Option (Grid 11) := box17503_11_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1019_run16_eq : (box17503_11_gram1019_run8.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a0414031)) = box17503_11_gram1019_run16 := by decide +kernel

private def box17503_11_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1019_run16.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a8))).map Grid.toRows)
private def box17503_11_gram1019_run24 : Option (Grid 11) := box17503_11_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1019_run24_eq : (box17503_11_gram1019_run16.bind (run row17503Orientation.signs 8 0x2176619464537251652121306120321032512130321075a1325121a032a8)) = box17503_11_gram1019_run24 := by decide +kernel

private def box17503_11_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1019_run24.bind (run row17503Orientation.signs 7 0x2176619464537251652121306120))).map Grid.toRows)
private def box17503_11_gram1019_run32 : Option (Grid 11) := box17503_11_gram1019_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1019_run32_eq : (box17503_11_gram1019_run24.bind (run row17503Orientation.signs 7 0x2176619464537251652121306120)) = box17503_11_gram1019_run32 := by decide +kernel

private theorem box17503_11_gram1019_run : box17503_11_gram1018_left.bind (run row17503Orientation.signs 39 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031215064a995a853a851a85043a381a941) = box17503_11_gram1019_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031215064a995a853a851a85043a381a941 box17503_11_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031 box17503_11_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a0414031 box17503_11_gram1019_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619464537251652121306120321032512130321075a1325121a032a8 box17503_11_gram1019_run24_eq (box17503_11_gram1019_run32_eq))))

def box17503_11_gram1019 : Tree 11 := .close 39 0x2176619464537251652121306120321032512130321075a1325121a032a88295a285605292a1a081a251a041403121a082956194504392a14351a251a031215064a995a853a851a85043a381a941
private theorem box17503_11_gram1019_checked : box17503_11_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1018_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1019_run (by decide +kernel)

private def box17503_11_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1018_right.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a8519891a47183504387a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1020_run0 : Option (Grid 11) := box17503_11_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run0_eq : (box17503_11_gram1018_right.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a8519891a47183504387a140a1a381a081a941)) = box17503_11_gram1020_run0 := by decide +kernel

private def box17503_11_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1020_run0.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a85198))).map Grid.toRows)
private def box17503_11_gram1020_run8 : Option (Grid 11) := box17503_11_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run8_eq : (box17503_11_gram1020_run0.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a85198)) = box17503_11_gram1020_run8 := by decide +kernel

private def box17503_11_gram1020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1020_run8.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941))).map Grid.toRows)
private def box17503_11_gram1020_run16 : Option (Grid 11) := box17503_11_gram1020_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run16_eq : (box17503_11_gram1020_run8.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941)) = box17503_11_gram1020_run16 := by decide +kernel

private def box17503_11_gram1020_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1020_run16.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a88295))).map Grid.toRows)
private def box17503_11_gram1020_run24 : Option (Grid 11) := box17503_11_gram1020_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run24_eq : (box17503_11_gram1020_run16.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a88295)) = box17503_11_gram1020_run24 := by decide +kernel

private def box17503_11_gram1020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1020_run24.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a1))).map Grid.toRows)
private def box17503_11_gram1020_run32 : Option (Grid 11) := box17503_11_gram1020_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run32_eq : (box17503_11_gram1020_run24.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a1)) = box17503_11_gram1020_run32 := by decide +kernel

private def box17503_11_gram1020_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1020_run32.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a2517251325165212130))).map Grid.toRows)
private def box17503_11_gram1020_run40 : Option (Grid 11) := box17503_11_gram1020_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run40_eq : (box17503_11_gram1020_run32.bind (run row17503Orientation.signs 8 0x615454a3a3726172a2717261a2517251325165212130)) = box17503_11_gram1020_run40 := by decide +kernel

private def box17503_11_gram1020_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1020_run40.bind (run row17503Orientation.signs 3 0x615454a3a372))).map Grid.toRows)
private def box17503_11_gram1020_run48 : Option (Grid 11) := box17503_11_gram1020_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1020_run48_eq : (box17503_11_gram1020_run40.bind (run row17503Orientation.signs 3 0x615454a3a372)) = box17503_11_gram1020_run48 := by decide +kernel

private theorem box17503_11_gram1020_run : box17503_11_gram1018_right.bind (run row17503Orientation.signs 51 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a8519891a47183504387a140a1a381a081a941) = box17503_11_gram1020_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a8519891a47183504387a140a1a381a081a941 box17503_11_gram1020_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a85198 box17503_11_gram1020_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941 box17503_11_gram1020_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a88295 box17503_11_gram1020_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a1 box17503_11_gram1020_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x615454a3a3726172a2717261a2517251325165212130 box17503_11_gram1020_run40_eq (box17503_11_gram1020_run48_eq))))))

def box17503_11_gram1020 : Tree 11 := .close 51 0x615454a3a3726172a2717261a25172513251652121306120321032a88295a2856194605292a165714351a2512130321064a995a882953295619475a154a192a19381a251a941215064a995a853a891a861a851a8519891a47183504387a140a1a381a081a941
private theorem box17503_11_gram1020_checked : box17503_11_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1018_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1020_run (by decide +kernel)

def box17503_11_gram1018 : Tree 11 := .split 7 0x4031435154a153a891a851a8a381 1 10 (118280064807941) box17503_11_gram1019 box17503_11_gram1020
private theorem box17503_11_gram1018_checked : box17503_11_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1016_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1018_run box17503_11_gram1018_left_eq box17503_11_gram1018_right_eq box17503_11_gram1019_checked box17503_11_gram1020_checked

def box17503_11_gram1016 : Tree 11 := .split 3 0x5198a0818031 8 10 (-105803749436503) box17503_11_gram1017 box17503_11_gram1018
private theorem box17503_11_gram1016_checked : box17503_11_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1015_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1016_run box17503_11_gram1016_left_eq box17503_11_gram1016_right_eq box17503_11_gram1017_checked box17503_11_gram1018_checked

private def box17503_11_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1015_right.bind (run row17503Orientation.signs 8 0xa9212130321032a8a28592a1a25182312130321032a882a5a251a94121a0a21091a85198a381a081))).map Grid.toRows)
private def box17503_11_gram1021_run0 : Option (Grid 11) := box17503_11_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1021_run0_eq : (box17503_11_gram1015_right.bind (run row17503Orientation.signs 8 0xa9212130321032a8a28592a1a25182312130321032a882a5a251a94121a0a21091a85198a381a081)) = box17503_11_gram1021_run0 := by decide +kernel

private def box17503_11_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1021_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a8a28592a1a25182312130321032a882a5))).map Grid.toRows)
private def box17503_11_gram1021_run8 : Option (Grid 11) := box17503_11_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1021_run8_eq : (box17503_11_gram1021_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a8a28592a1a25182312130321032a882a5)) = box17503_11_gram1021_run8 := by decide +kernel

private def box17503_11_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1021_run8.bind (run row17503Orientation.signs 4 0xa9212130321032a8))).map Grid.toRows)
private def box17503_11_gram1021_run16 : Option (Grid 11) := box17503_11_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1021_run16_eq : (box17503_11_gram1021_run8.bind (run row17503Orientation.signs 4 0xa9212130321032a8)) = box17503_11_gram1021_run16 := by decide +kernel

private theorem box17503_11_gram1021_run : box17503_11_gram1015_right.bind (run row17503Orientation.signs 20 0xa9212130321032a8a28592a1a25182312130321032a882a5a251a94121a0a21091a85198a381a081) = box17503_11_gram1021_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa9212130321032a8a28592a1a25182312130321032a882a5a251a94121a0a21091a85198a381a081 box17503_11_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa9212130321032a8a28592a1a25182312130321032a882a5 box17503_11_gram1021_run8_eq (box17503_11_gram1021_run16_eq))

def box17503_11_gram1021 : Tree 11 := .close 20 0xa9212130321032a8a28592a1a25182312130321032a882a5a251a94121a0a21091a85198a381a081
private theorem box17503_11_gram1021_checked : box17503_11_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1015_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1021_run (by decide +kernel)

def box17503_11_gram1015 : Tree 11 := .split 12 0x95a8954354a193814381a94153a891a851a891a484a1a381 1 8 (187267179800668) box17503_11_gram1016 box17503_11_gram1021
private theorem box17503_11_gram1015_checked : box17503_11_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1001_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1015_run box17503_11_gram1015_left_eq box17503_11_gram1015_right_eq box17503_11_gram1016_checked box17503_11_gram1021_checked

def box17503_11_gram1001 : Tree 11 := .split 1 0x75a8 1 10 (112041907122222) box17503_11_gram1002 box17503_11_gram1015
theorem box17503_11_gram1001_checked : box17503_11_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram991_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1001_run box17503_11_gram1001_left_eq box17503_11_gram1001_right_eq box17503_11_gram1002_checked box17503_11_gram1015_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
