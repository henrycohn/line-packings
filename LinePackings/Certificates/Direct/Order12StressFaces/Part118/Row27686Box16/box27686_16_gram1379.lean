module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram1379_run : box27686_16_gram1355_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1355_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1355_right

private def box27686_16_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1355_right 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram1379_left : Option (Grid 12) := box27686_16_gram1379_leftRows.map Grid.ofRows
private theorem box27686_16_gram1379_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1355_right 0 0 3 7 (99490919982621) false = box27686_16_gram1379_left := by decide +kernel

private def box27686_16_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1355_right 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram1379_right : Option (Grid 12) := box27686_16_gram1379_rightRows.map Grid.ofRows
private theorem box27686_16_gram1379_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1355_right 0 0 3 7 (99490919982621) true = box27686_16_gram1379_right := by decide +kernel

private def box27686_16_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1379_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_16_gram1380_run0 : Option (Grid 12) := box27686_16_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1380_run0_eq : (box27686_16_gram1379_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_16_gram1380_run0 := by decide +kernel

private theorem box27686_16_gram1380_run : box27686_16_gram1379_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_16_gram1380_run0 :=
  box27686_16_gram1380_run0_eq

private def box27686_16_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1380_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1380_left : Option (Grid 12) := box27686_16_gram1380_leftRows.map Grid.ofRows
private theorem box27686_16_gram1380_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1380_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1380_left := by decide +kernel

private def box27686_16_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1380_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1380_right : Option (Grid 12) := box27686_16_gram1380_rightRows.map Grid.ofRows
private theorem box27686_16_gram1380_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1380_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1380_right := by decide +kernel

private def box27686_16_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1380_left.bind (run row27686Orientation.signs 18 0x2130503132705371705197419541403132a7a27380735073914375a15471a37143717031))).map Grid.toRows)
private def box27686_16_gram1381_run0 : Option (Grid 12) := box27686_16_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1381_run0_eq : (box27686_16_gram1380_left.bind (run row27686Orientation.signs 18 0x2130503132705371705197419541403132a7a27380735073914375a15471a37143717031)) = box27686_16_gram1381_run0 := by decide +kernel

private theorem box27686_16_gram1381_run : box27686_16_gram1380_left.bind (run row27686Orientation.signs 18 0x2130503132705371705197419541403132a7a27380735073914375a15471a37143717031) = box27686_16_gram1381_run0 :=
  box27686_16_gram1381_run0_eq

private def box27686_16_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1381_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram1381_left : Option (Grid 12) := box27686_16_gram1381_leftRows.map Grid.ofRows
private theorem box27686_16_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1381_run0 0 0 1 10 (149210258988269) false = box27686_16_gram1381_left := by decide +kernel

private def box27686_16_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1381_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram1381_right : Option (Grid 12) := box27686_16_gram1381_rightRows.map Grid.ofRows
private theorem box27686_16_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1381_run0 0 0 1 10 (149210258988269) true = box27686_16_gram1381_right := by decide +kernel

private def box27686_16_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1381_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a273807370a2a351a0515031a621327098402130632061a584939543914354715371705154314031a62198a084a032a0a94084a743a761a587a375a1a471a371a271a051))).map Grid.toRows)
private def box27686_16_gram1382_run0 : Option (Grid 12) := box27686_16_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1382_run0_eq : (box27686_16_gram1381_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a273807370a2a351a0515031a621327098402130632061a584939543914354715371705154314031a62198a084a032a0a94084a743a761a587a375a1a471a371a271a051)) = box27686_16_gram1382_run0 := by decide +kernel

private def box27686_16_gram1382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1382_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a2738073))).map Grid.toRows)
private def box27686_16_gram1382_run32 : Option (Grid 12) := box27686_16_gram1382_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1382_run32_eq : (box27686_16_gram1382_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a2738073)) = box27686_16_gram1382_run32 := by decide +kernel

private def box27686_16_gram1382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1382_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b66375))).map Grid.toRows)
private def box27686_16_gram1382_run64 : Option (Grid 12) := box27686_16_gram1382_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1382_run64_eq : (box27686_16_gram1382_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b66375)) = box27686_16_gram1382_run64 := by decide +kernel

private theorem box27686_16_gram1382_run : box27686_16_gram1381_left.bind (run row27686Orientation.signs 68 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a273807370a2a351a0515031a621327098402130632061a584939543914354715371705154314031a62198a084a032a0a94084a743a761a587a375a1a471a371a271a051) = box27686_16_gram1382_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a273807370a2a351a0515031a621327098402130632061a584939543914354715371705154314031a62198a084a032a0a94084a743a761a587a375a1a471a371a271a051 box27686_16_gram1382_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a2738073 box27686_16_gram1382_run32_eq (box27686_16_gram1382_run64_eq))

def box27686_16_gram1382 : Tree 12 := .close 68 0x63b8b39898b6637596718621762182a09840213086b998b661a59675807370a2a6719571a27182618621762198a084a082a03270a9409740213082a732a761a587a38193a273807370a2a351a0515031a621327098402130632061a584939543914354715371705154314031a62198a084a032a0a94084a743a761a587a375a1a471a371a271a051
private theorem box27686_16_gram1382_checked : box27686_16_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1381_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1382_run (by decide +kernel)

private def box27686_16_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1381_right.bind (run row27686Orientation.signs 32 0x409884a798b69675867587a385a380a38573a0739543a472a372a271427140317621a32143212130321061a5217442714231a6219840213084a742a732a761a587a175a154a1a471a271a351))).map Grid.toRows)
private def box27686_16_gram1383_run0 : Option (Grid 12) := box27686_16_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1383_run0_eq : (box27686_16_gram1381_right.bind (run row27686Orientation.signs 32 0x409884a798b69675867587a385a380a38573a0739543a472a372a271427140317621a32143212130321061a5217442714231a6219840213084a742a732a761a587a175a154a1a471a271a351)) = box27686_16_gram1383_run0 := by decide +kernel

private def box27686_16_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1383_run0.bind (run row27686Orientation.signs 6 0x409884a798b69675867587a3))).map Grid.toRows)
private def box27686_16_gram1383_run32 : Option (Grid 12) := box27686_16_gram1383_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1383_run32_eq : (box27686_16_gram1383_run0.bind (run row27686Orientation.signs 6 0x409884a798b69675867587a3)) = box27686_16_gram1383_run32 := by decide +kernel

private theorem box27686_16_gram1383_run : box27686_16_gram1381_right.bind (run row27686Orientation.signs 38 0x409884a798b69675867587a385a380a38573a0739543a472a372a271427140317621a32143212130321061a5217442714231a6219840213084a742a732a761a587a175a154a1a471a271a351) = box27686_16_gram1383_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409884a798b69675867587a385a380a38573a0739543a472a372a271427140317621a32143212130321061a5217442714231a6219840213084a742a732a761a587a175a154a1a471a271a351 box27686_16_gram1383_run0_eq (box27686_16_gram1383_run32_eq)

def box27686_16_gram1383 : Tree 12 := .close 38 0x409884a798b69675867587a385a380a38573a0739543a472a372a271427140317621a32143212130321061a5217442714231a6219840213084a742a732a761a587a175a154a1a471a271a351
private theorem box27686_16_gram1383_checked : box27686_16_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1381_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1383_run (by decide +kernel)

def box27686_16_gram1381 : Tree 12 := .split 18 0x2130503132705371705197419541403132a7a27380735073914375a15471a37143717031 1 10 (149210258988269) box27686_16_gram1382 box27686_16_gram1383
private theorem box27686_16_gram1381_checked : box27686_16_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1380_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1381_run box27686_16_gram1381_left_eq box27686_16_gram1381_right_eq box27686_16_gram1382_checked box27686_16_gram1383_checked

private def box27686_16_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1380_right.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a273a372a2713270213032a7a273a3717031))).map Grid.toRows)
private def box27686_16_gram1384_run0 : Option (Grid 12) := box27686_16_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1384_run0_eq : (box27686_16_gram1380_right.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a273a372a2713270213032a7a273a3717031)) = box27686_16_gram1384_run0 := by decide +kernel

private theorem box27686_16_gram1384_run : box27686_16_gram1380_right.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a273a372a2713270213032a7a273a3717031) = box27686_16_gram1384_run0 :=
  box27686_16_gram1384_run0_eq

def box27686_16_gram1384 : Tree 12 := .close 24 0x321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a273a372a2713270213032a7a273a3717031
private theorem box27686_16_gram1384_checked : box27686_16_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1380_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1384_run (by decide +kernel)

def box27686_16_gram1380 : Tree 12 := .split 2 0x32707031 1 7 (-56861732013596) box27686_16_gram1381 box27686_16_gram1384
private theorem box27686_16_gram1380_checked : box27686_16_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1379_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1380_run box27686_16_gram1380_left_eq box27686_16_gram1380_right_eq box27686_16_gram1381_checked box27686_16_gram1384_checked

private def box27686_16_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1379_right.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a273a371))).map Grid.toRows)
private def box27686_16_gram1385_run0 : Option (Grid 12) := box27686_16_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1385_run0_eq : (box27686_16_gram1379_right.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a273a371)) = box27686_16_gram1385_run0 := by decide +kernel

private theorem box27686_16_gram1385_run : box27686_16_gram1379_right.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a273a371) = box27686_16_gram1385_run0 :=
  box27686_16_gram1385_run0_eq

private def box27686_16_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1385_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1385_left : Option (Grid 12) := box27686_16_gram1385_leftRows.map Grid.ofRows
private theorem box27686_16_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1385_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1385_left := by decide +kernel

private def box27686_16_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1385_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1385_right : Option (Grid 12) := box27686_16_gram1385_rightRows.map Grid.ofRows
private theorem box27686_16_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1385_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1385_right := by decide +kernel

private def box27686_16_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1385_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_16_gram1386_run0 : Option (Grid 12) := box27686_16_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1386_run0_eq : (box27686_16_gram1385_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_16_gram1386_run0 := by decide +kernel

private theorem box27686_16_gram1386_run : box27686_16_gram1385_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_16_gram1386_run0 :=
  box27686_16_gram1386_run0_eq

def box27686_16_gram1386 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_16_gram1386_checked : box27686_16_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1385_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1386_run (by decide +kernel)

private def box27686_16_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1385_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_16_gram1387_run0 : Option (Grid 12) := box27686_16_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1387_run0_eq : (box27686_16_gram1385_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271)) = box27686_16_gram1387_run0 := by decide +kernel

private theorem box27686_16_gram1387_run : box27686_16_gram1385_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271) = box27686_16_gram1387_run0 :=
  box27686_16_gram1387_run0_eq

def box27686_16_gram1387 : Tree 12 := .close 11 0x321021a7a273a37232712130321032a721a7a371a271
private theorem box27686_16_gram1387_checked : box27686_16_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1385_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1387_run (by decide +kernel)

def box27686_16_gram1385 : Tree 12 := .split 8 0x2130321021303210213032a7a273a371 1 7 (-56861732013596) box27686_16_gram1386 box27686_16_gram1387
private theorem box27686_16_gram1385_checked : box27686_16_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1379_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1385_run box27686_16_gram1385_left_eq box27686_16_gram1385_right_eq box27686_16_gram1386_checked box27686_16_gram1387_checked

def box27686_16_gram1379 : Tree 12 := .split 0 0x0 3 7 (99490919982621) box27686_16_gram1380 box27686_16_gram1385
theorem box27686_16_gram1379_checked : box27686_16_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1355_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1379_run box27686_16_gram1379_left_eq box27686_16_gram1379_right_eq box27686_16_gram1380_checked box27686_16_gram1385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
