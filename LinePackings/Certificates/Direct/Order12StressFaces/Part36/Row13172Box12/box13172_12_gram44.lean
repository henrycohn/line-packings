module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram28_right.bind (run row13172Orientation.signs 1 0xa031))).map Grid.toRows)
private def box13172_12_gram44_run0 : Option (Grid 12) := box13172_12_gram44_run0Rows.map Grid.ofRows
private theorem box13172_12_gram44_run0_eq : (box13172_12_gram28_right.bind (run row13172Orientation.signs 1 0xa031)) = box13172_12_gram44_run0 := by decide +kernel

private theorem box13172_12_gram44_run : box13172_12_gram28_right.bind (run row13172Orientation.signs 1 0xa031) = box13172_12_gram44_run0 :=
  box13172_12_gram44_run0_eq

private def box13172_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram44_run0 0 0 3 4 (88910495337416) false).map Grid.toRows)
private def box13172_12_gram44_left : Option (Grid 12) := box13172_12_gram44_leftRows.map Grid.ofRows
private theorem box13172_12_gram44_left_eq : splitChild? row13172Orientation.signs box13172_12_gram44_run0 0 0 3 4 (88910495337416) false = box13172_12_gram44_left := by decide +kernel

private def box13172_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram44_run0 0 0 3 4 (88910495337416) true).map Grid.toRows)
private def box13172_12_gram44_right : Option (Grid 12) := box13172_12_gram44_rightRows.map Grid.ofRows
private theorem box13172_12_gram44_right_eq : splitChild? row13172Orientation.signs box13172_12_gram44_run0 0 0 3 4 (88910495337416) true = box13172_12_gram44_right := by decide +kernel

private def box13172_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram44_left.bind (run row13172Orientation.signs 6 0xb3a7b740b0a4a07370434031))).map Grid.toRows)
private def box13172_12_gram45_run0 : Option (Grid 12) := box13172_12_gram45_run0Rows.map Grid.ofRows
private theorem box13172_12_gram45_run0_eq : (box13172_12_gram44_left.bind (run row13172Orientation.signs 6 0xb3a7b740b0a4a07370434031)) = box13172_12_gram45_run0 := by decide +kernel

private theorem box13172_12_gram45_run : box13172_12_gram44_left.bind (run row13172Orientation.signs 6 0xb3a7b740b0a4a07370434031) = box13172_12_gram45_run0 :=
  box13172_12_gram45_run0_eq

private def box13172_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram45_run0 0 0 3 10 (-94010343105806) false).map Grid.toRows)
private def box13172_12_gram45_left : Option (Grid 12) := box13172_12_gram45_leftRows.map Grid.ofRows
private theorem box13172_12_gram45_left_eq : splitChild? row13172Orientation.signs box13172_12_gram45_run0 0 0 3 10 (-94010343105806) false = box13172_12_gram45_left := by decide +kernel

private def box13172_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram45_run0 0 0 3 10 (-94010343105806) true).map Grid.toRows)
private def box13172_12_gram45_right : Option (Grid 12) := box13172_12_gram45_rightRows.map Grid.ofRows
private theorem box13172_12_gram45_right_eq : splitChild? row13172Orientation.signs box13172_12_gram45_run0 0 0 3 10 (-94010343105806) true = box13172_12_gram45_right := by decide +kernel

private def box13172_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram45_left.bind (run row13172Orientation.signs 4 0xb4a3b341b130b3a4))).map Grid.toRows)
private def box13172_12_gram46_run0 : Option (Grid 12) := box13172_12_gram46_run0Rows.map Grid.ofRows
private theorem box13172_12_gram46_run0_eq : (box13172_12_gram45_left.bind (run row13172Orientation.signs 4 0xb4a3b341b130b3a4)) = box13172_12_gram46_run0 := by decide +kernel

private theorem box13172_12_gram46_run : box13172_12_gram45_left.bind (run row13172Orientation.signs 4 0xb4a3b341b130b3a4) = box13172_12_gram46_run0 :=
  box13172_12_gram46_run0_eq

def box13172_12_gram46 : Tree 12 := .close 4 0xb4a3b341b130b3a4
private theorem box13172_12_gram46_checked : box13172_12_gram46.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram46_run (by decide +kernel)

private def box13172_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram45_right.bind (run row13172Orientation.signs 2 0xa073a043))).map Grid.toRows)
private def box13172_12_gram47_run0 : Option (Grid 12) := box13172_12_gram47_run0Rows.map Grid.ofRows
private theorem box13172_12_gram47_run0_eq : (box13172_12_gram45_right.bind (run row13172Orientation.signs 2 0xa073a043)) = box13172_12_gram47_run0 := by decide +kernel

private theorem box13172_12_gram47_run : box13172_12_gram45_right.bind (run row13172Orientation.signs 2 0xa073a043) = box13172_12_gram47_run0 :=
  box13172_12_gram47_run0_eq

def box13172_12_gram47 : Tree 12 := .close 2 0xa073a043
private theorem box13172_12_gram47_checked : box13172_12_gram47.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram47_run (by decide +kernel)

def box13172_12_gram45 : Tree 12 := .split 6 0xb3a7b740b0a4a07370434031 3 10 (-94010343105806) box13172_12_gram46 box13172_12_gram47
private theorem box13172_12_gram45_checked : box13172_12_gram45.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram45_run box13172_12_gram45_left_eq box13172_12_gram45_right_eq box13172_12_gram46_checked box13172_12_gram47_checked

private def box13172_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram44_right.bind (run row13172Orientation.signs 9 0xa0b4b341b14090b860b8b0a4704390414031))).map Grid.toRows)
private def box13172_12_gram48_run0 : Option (Grid 12) := box13172_12_gram48_run0Rows.map Grid.ofRows
private theorem box13172_12_gram48_run0_eq : (box13172_12_gram44_right.bind (run row13172Orientation.signs 9 0xa0b4b341b14090b860b8b0a4704390414031)) = box13172_12_gram48_run0 := by decide +kernel

private theorem box13172_12_gram48_run : box13172_12_gram44_right.bind (run row13172Orientation.signs 9 0xa0b4b341b14090b860b8b0a4704390414031) = box13172_12_gram48_run0 :=
  box13172_12_gram48_run0_eq

private def box13172_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram48_run0 0 0 3 10 (-94010343105806) false).map Grid.toRows)
private def box13172_12_gram48_left : Option (Grid 12) := box13172_12_gram48_leftRows.map Grid.ofRows
private theorem box13172_12_gram48_left_eq : splitChild? row13172Orientation.signs box13172_12_gram48_run0 0 0 3 10 (-94010343105806) false = box13172_12_gram48_left := by decide +kernel

private def box13172_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram48_run0 0 0 3 10 (-94010343105806) true).map Grid.toRows)
private def box13172_12_gram48_right : Option (Grid 12) := box13172_12_gram48_rightRows.map Grid.ofRows
private theorem box13172_12_gram48_right_eq : splitChild? row13172Orientation.signs box13172_12_gram48_run0 0 0 3 10 (-94010343105806) true = box13172_12_gram48_right := by decide +kernel

private def box13172_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram48_left.bind (run row13172Orientation.signs 16 0xb3a7b741b14063b8b043b3a7b741b140a873b0438740b3a7b741b0a471a3a031))).map Grid.toRows)
private def box13172_12_gram49_run0 : Option (Grid 12) := box13172_12_gram49_run0Rows.map Grid.ofRows
private theorem box13172_12_gram49_run0_eq : (box13172_12_gram48_left.bind (run row13172Orientation.signs 16 0xb3a7b741b14063b8b043b3a7b741b140a873b0438740b3a7b741b0a471a3a031)) = box13172_12_gram49_run0 := by decide +kernel

private theorem box13172_12_gram49_run : box13172_12_gram48_left.bind (run row13172Orientation.signs 16 0xb3a7b741b14063b8b043b3a7b741b140a873b0438740b3a7b741b0a471a3a031) = box13172_12_gram49_run0 :=
  box13172_12_gram49_run0_eq

private def box13172_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram49_run0 0 0 3 4 (99242105152580) false).map Grid.toRows)
private def box13172_12_gram49_left : Option (Grid 12) := box13172_12_gram49_leftRows.map Grid.ofRows
private theorem box13172_12_gram49_left_eq : splitChild? row13172Orientation.signs box13172_12_gram49_run0 0 0 3 4 (99242105152580) false = box13172_12_gram49_left := by decide +kernel

private def box13172_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram49_run0 0 0 3 4 (99242105152580) true).map Grid.toRows)
private def box13172_12_gram49_right : Option (Grid 12) := box13172_12_gram49_rightRows.map Grid.ofRows
private theorem box13172_12_gram49_right_eq : splitChild? row13172Orientation.signs box13172_12_gram49_run0 0 0 3 4 (99242105152580) true = box13172_12_gram49_right := by decide +kernel

private def box13172_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram49_left.bind (run row13172Orientation.signs 32 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0213093b8b3a742a6b296a27676a3a87384739243b341423163a032a0b7408740b140213063b993b860a842a6a276a8b384b376a3a073b0437043b341403132a0))).map Grid.toRows)
private def box13172_12_gram50_run0 : Option (Grid 12) := box13172_12_gram50_run0Rows.map Grid.ofRows
private theorem box13172_12_gram50_run0_eq : (box13172_12_gram49_left.bind (run row13172Orientation.signs 32 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0213093b8b3a742a6b296a27676a3a87384739243b341423163a032a0b7408740b140213063b993b860a842a6a276a8b384b376a3a073b0437043b341403132a0)) = box13172_12_gram50_run0 := by decide +kernel

private def box13172_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram50_run0.bind (run row13172Orientation.signs 32 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0))).map Grid.toRows)
private def box13172_12_gram50_run32 : Option (Grid 12) := box13172_12_gram50_run32Rows.map Grid.ofRows
private theorem box13172_12_gram50_run32_eq : (box13172_12_gram50_run0.bind (run row13172Orientation.signs 32 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0)) = box13172_12_gram50_run32 := by decide +kernel

private def box13172_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram50_run32.bind (run row13172Orientation.signs 32 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a0869243804390624231849032402130))).map Grid.toRows)
private def box13172_12_gram50_run64 : Option (Grid 12) := box13172_12_gram50_run64Rows.map Grid.ofRows
private theorem box13172_12_gram50_run64_eq : (box13172_12_gram50_run32.bind (run row13172Orientation.signs 32 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a0869243804390624231849032402130)) = box13172_12_gram50_run64 := by decide +kernel

private def box13172_12_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram50_run64.bind (run row13172Orientation.signs 4 0x321032a721a7a296))).map Grid.toRows)
private def box13172_12_gram50_run96 : Option (Grid 12) := box13172_12_gram50_run96Rows.map Grid.ofRows
private theorem box13172_12_gram50_run96_eq : (box13172_12_gram50_run64.bind (run row13172Orientation.signs 4 0x321032a721a7a296)) = box13172_12_gram50_run96 := by decide +kernel

private theorem box13172_12_gram50_run : box13172_12_gram49_left.bind (run row13172Orientation.signs 100 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0213093b8b3a742a6b296a27676a3a87384739243b341423163a032a0b7408740b140213063b993b860a842a6a276a8b384b376a3a073b0437043b341403132a0) = box13172_12_gram50_run96 :=
  run_from_eq row13172Orientation.signs 32 68 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0213093b8b3a742a6b296a27676a3a87384739243b341423163a032a0b7408740b140213063b993b860a842a6a276a8b384b376a3a073b0437043b341403132a0 box13172_12_gram50_run0_eq (run_from_eq row13172Orientation.signs 32 36 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0 box13172_12_gram50_run32_eq (run_from_eq row13172Orientation.signs 32 4 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a0869243804390624231849032402130 box13172_12_gram50_run64_eq (box13172_12_gram50_run96_eq)))

def box13172_12_gram50 : Tree 12 := .close 100 0x321032a721a7a2967285827592a4a98482a372a371838743824381438490a980a940a8403240a296a0868043906242318490a980a9402130a086924380439062423184903240213042b59243906242313240213060a8b29642b592438043423132402130b29642b5a8b384b39243423132a02130b3a7b296a29642b5a9b3b7a392439043423132a0213093b8b3a742a6b296a27676a3a87384739243b341423163a032a0b7408740b140213063b993b860a842a6a276a8b384b376a3a073b0437043b341403132a0
private theorem box13172_12_gram50_checked : box13172_12_gram50.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram50_run (by decide +kernel)

private def box13172_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram49_right.bind (run row13172Orientation.signs 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783847391437143b0439043b341403187409340431093b8b3a790a6a0b4a9b384b3b143b04390437043b741b341403132a0b140431093b860a8a8b3b043b3414031))).map Grid.toRows)
private def box13172_12_gram51_run0 : Option (Grid 12) := box13172_12_gram51_run0Rows.map Grid.ofRows
private theorem box13172_12_gram51_run0_eq : (box13172_12_gram49_right.bind (run row13172Orientation.signs 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783847391437143b0439043b341403187409340431093b8b3a790a6a0b4a9b384b3b143b04390437043b741b341403132a0b140431093b860a8a8b3b043b3414031)) = box13172_12_gram51_run0 := by decide +kernel

private def box13172_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram51_run0.bind (run row13172Orientation.signs 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783))).map Grid.toRows)
private def box13172_12_gram51_run32 : Option (Grid 12) := box13172_12_gram51_run32Rows.map Grid.ofRows
private theorem box13172_12_gram51_run32_eq : (box13172_12_gram51_run0.bind (run row13172Orientation.signs 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783)) = box13172_12_gram51_run32 := by decide +kernel

private def box13172_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram51_run32.bind (run row13172Orientation.signs 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860))).map Grid.toRows)
private def box13172_12_gram51_run64 : Option (Grid 12) := box13172_12_gram51_run64Rows.map Grid.ofRows
private theorem box13172_12_gram51_run64_eq : (box13172_12_gram51_run32.bind (run row13172Orientation.signs 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860)) = box13172_12_gram51_run64 := by decide +kernel

private theorem box13172_12_gram51_run : box13172_12_gram49_right.bind (run row13172Orientation.signs 96 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783847391437143b0439043b341403187409340431093b8b3a790a6a0b4a9b384b3b143b04390437043b741b341403132a0b140431093b860a8a8b3b043b3414031) = box13172_12_gram51_run64 :=
  run_from_eq row13172Orientation.signs 32 64 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783847391437143b0439043b341403187409340431093b8b3a790a6a0b4a9b384b3b143b04390437043b741b341403132a0b140431093b860a8a8b3b043b3414031 box13172_12_gram51_run0_eq (run_from_eq row13172Orientation.signs 32 32 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783 box13172_12_gram51_run32_eq (box13172_12_gram51_run64_eq))

def box13172_12_gram51 : Tree 12 := .close 96 0xa086a094a984804390629231403186a084a032a08490a84093402130431086b993b860a890a6a086a0b4b9a421a39143b0438043b341403132a08490a980a860a9409340431093b860a890a6a296a086a0b4a8738473b043904380439271b34140318490a94097402130431060b993b890a697b4a0b4a9b3a8b3b7a387a39783847391437143b0439043b341403187409340431093b8b3a790a6a0b4a9b384b3b143b04390437043b741b341403132a0b140431093b860a8a8b3b043b3414031
private theorem box13172_12_gram51_checked : box13172_12_gram51.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram51_run (by decide +kernel)

def box13172_12_gram49 : Tree 12 := .split 16 0xb3a7b741b14063b8b043b3a7b741b140a873b0438740b3a7b741b0a471a3a031 3 4 (99242105152580) box13172_12_gram50 box13172_12_gram51
private theorem box13172_12_gram49_checked : box13172_12_gram49.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram49_run box13172_12_gram49_left_eq box13172_12_gram49_right_eq box13172_12_gram50_checked box13172_12_gram51_checked

private def box13172_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram48_right.bind (run row13172Orientation.signs 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3a263b741b341423163a02130642063b993b8b3a7b1a742a621a360a3a263b341423163a032a0b740b140a230213063b8b3a7b0a471a321a370a3a073a03132a0))).map Grid.toRows)
private def box13172_12_gram52_run0 : Option (Grid 12) := box13172_12_gram52_run0Rows.map Grid.ofRows
private theorem box13172_12_gram52_run0_eq : (box13172_12_gram48_right.bind (run row13172Orientation.signs 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3a263b741b341423163a02130642063b993b8b3a7b1a742a621a360a3a263b341423163a032a0b740b140a230213063b8b3a7b0a471a321a370a3a073a03132a0)) = box13172_12_gram52_run0 := by decide +kernel

private def box13172_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram52_run0.bind (run row13172Orientation.signs 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3))).map Grid.toRows)
private def box13172_12_gram52_run32 : Option (Grid 12) := box13172_12_gram52_run32Rows.map Grid.ofRows
private theorem box13172_12_gram52_run32_eq : (box13172_12_gram52_run0.bind (run row13172Orientation.signs 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3)) = box13172_12_gram52_run32 := by decide +kernel

private def box13172_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram52_run32.bind (run row13172Orientation.signs 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5))).map Grid.toRows)
private def box13172_12_gram52_run64 : Option (Grid 12) := box13172_12_gram52_run64Rows.map Grid.ofRows
private theorem box13172_12_gram52_run64_eq : (box13172_12_gram52_run32.bind (run row13172Orientation.signs 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5)) = box13172_12_gram52_run64 := by decide +kernel

private theorem box13172_12_gram52_run : box13172_12_gram48_right.bind (run row13172Orientation.signs 96 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3a263b741b341423163a02130642063b993b8b3a7b1a742a621a360a3a263b341423163a032a0b740b140a230213063b8b3a7b0a471a321a370a3a073a03132a0) = box13172_12_gram52_run64 :=
  run_from_eq row13172Orientation.signs 32 64 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3a263b741b341423163a02130642063b993b8b3a7b1a742a621a360a3a263b341423163a032a0b740b140a230213063b8b3a7b0a471a321a370a3a073a03132a0 box13172_12_gram52_run0_eq (run_from_eq row13172Orientation.signs 32 32 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3 box13172_12_gram52_run32_eq (box13172_12_gram52_run64_eq))

def box13172_12_gram52 : Tree 12 := .close 96 0x312032a621a3a2312130321063b993b8a29621a39243423163a021303210a29642b5a9b321a360a39243b341423132402130321093b8b3a7b1a7b296a29642b5a9b321a39243b741b3414231324021303210b1a742a6b296a296a9b321a3a2639243b741b341423163a0324021306420321063b993b8b3a7b1a742a621a360a3a263b741b341423163a02130642063b993b8b3a7b1a742a621a360a3a263b341423163a032a0b740b140a230213063b8b3a7b0a471a321a370a3a073a03132a0
private theorem box13172_12_gram52_checked : box13172_12_gram52.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram52_run (by decide +kernel)

def box13172_12_gram48 : Tree 12 := .split 9 0xa0b4b341b14090b860b8b0a4704390414031 3 10 (-94010343105806) box13172_12_gram49 box13172_12_gram52
private theorem box13172_12_gram48_checked : box13172_12_gram48.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram48_run box13172_12_gram48_left_eq box13172_12_gram48_right_eq box13172_12_gram49_checked box13172_12_gram52_checked

def box13172_12_gram44 : Tree 12 := .split 1 0xa031 3 4 (88910495337416) box13172_12_gram45 box13172_12_gram48
theorem box13172_12_gram44_checked : box13172_12_gram44.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram44_run box13172_12_gram44_left_eq box13172_12_gram44_right_eq box13172_12_gram45_checked box13172_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
