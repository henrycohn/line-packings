module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram19_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_13_gram20_run0 : Option (Grid 12) := box27029_13_gram20_run0Rows.map Grid.ofRows
private theorem box27029_13_gram20_run0_eq : (box27029_13_gram19_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_13_gram20_run0 := by decide +kernel

private theorem box27029_13_gram20_run : box27029_13_gram19_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_13_gram20_run0 :=
  box27029_13_gram20_run0_eq

private def box27029_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram20_run0 0 0 1 11 (106077981028176) false).map Grid.toRows)
private def box27029_13_gram20_left : Option (Grid 12) := box27029_13_gram20_leftRows.map Grid.ofRows
private theorem box27029_13_gram20_left_eq : splitChild? row27029Orientation.signs box27029_13_gram20_run0 0 0 1 11 (106077981028176) false = box27029_13_gram20_left := by decide +kernel

private def box27029_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram20_run0 0 0 1 11 (106077981028176) true).map Grid.toRows)
private def box27029_13_gram20_right : Option (Grid 12) := box27029_13_gram20_rightRows.map Grid.ofRows
private theorem box27029_13_gram20_right_eq : splitChild? row27029Orientation.signs box27029_13_gram20_run0 0 0 1 11 (106077981028176) true = box27029_13_gram20_right := by decide +kernel

private def box27029_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram20_left.bind (run row27029Orientation.signs 5 0x5410a0515021a1b521b5))).map Grid.toRows)
private def box27029_13_gram21_run0 : Option (Grid 12) := box27029_13_gram21_run0Rows.map Grid.ofRows
private theorem box27029_13_gram21_run0_eq : (box27029_13_gram20_left.bind (run row27029Orientation.signs 5 0x5410a0515021a1b521b5)) = box27029_13_gram21_run0 := by decide +kernel

private theorem box27029_13_gram21_run : box27029_13_gram20_left.bind (run row27029Orientation.signs 5 0x5410a0515021a1b521b5) = box27029_13_gram21_run0 :=
  box27029_13_gram21_run0_eq

private def box27029_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram21_run0 0 0 3 11 (-79262193222309) false).map Grid.toRows)
private def box27029_13_gram21_left : Option (Grid 12) := box27029_13_gram21_leftRows.map Grid.ofRows
private theorem box27029_13_gram21_left_eq : splitChild? row27029Orientation.signs box27029_13_gram21_run0 0 0 3 11 (-79262193222309) false = box27029_13_gram21_left := by decide +kernel

private def box27029_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram21_run0 0 0 3 11 (-79262193222309) true).map Grid.toRows)
private def box27029_13_gram21_right : Option (Grid 12) := box27029_13_gram21_rightRows.map Grid.ofRows
private theorem box27029_13_gram21_right_eq : splitChild? row27029Orientation.signs box27029_13_gram21_run0 0 0 3 11 (-79262193222309) true = box27029_13_gram21_right := by decide +kernel

private def box27029_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram21_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_13_gram22_run0 : Option (Grid 12) := box27029_13_gram22_run0Rows.map Grid.ofRows
private theorem box27029_13_gram22_run0_eq : (box27029_13_gram21_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_13_gram22_run0 := by decide +kernel

private theorem box27029_13_gram22_run : box27029_13_gram21_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_13_gram22_run0 :=
  box27029_13_gram22_run0_eq

private def box27029_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram22_run0 0 0 1 11 (95789780547436) false).map Grid.toRows)
private def box27029_13_gram22_left : Option (Grid 12) := box27029_13_gram22_leftRows.map Grid.ofRows
private theorem box27029_13_gram22_left_eq : splitChild? row27029Orientation.signs box27029_13_gram22_run0 0 0 1 11 (95789780547436) false = box27029_13_gram22_left := by decide +kernel

private def box27029_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram22_run0 0 0 1 11 (95789780547436) true).map Grid.toRows)
private def box27029_13_gram22_right : Option (Grid 12) := box27029_13_gram22_rightRows.map Grid.ofRows
private theorem box27029_13_gram22_right_eq : splitChild? row27029Orientation.signs box27029_13_gram22_run0 0 0 1 11 (95789780547436) true = box27029_13_gram22_right := by decide +kernel

private def box27029_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram22_left.bind (run row27029Orientation.signs 30 0xb7a3b783ba43b43173a5a3b4b3a4b4a3a341a431a3b873b8ba75a175a4b3b751b431a4b0b4a071b5a0b1b781b451b051543181b3a05353b1b431b031))).map Grid.toRows)
private def box27029_13_gram23_run0 : Option (Grid 12) := box27029_13_gram23_run0Rows.map Grid.ofRows
private theorem box27029_13_gram23_run0_eq : (box27029_13_gram22_left.bind (run row27029Orientation.signs 30 0xb7a3b783ba43b43173a5a3b4b3a4b4a3a341a431a3b873b8ba75a175a4b3b751b431a4b0b4a071b5a0b1b781b451b051543181b3a05353b1b431b031)) = box27029_13_gram23_run0 := by decide +kernel

private theorem box27029_13_gram23_run : box27029_13_gram22_left.bind (run row27029Orientation.signs 30 0xb7a3b783ba43b43173a5a3b4b3a4b4a3a341a431a3b873b8ba75a175a4b3b751b431a4b0b4a071b5a0b1b781b451b051543181b3a05353b1b431b031) = box27029_13_gram23_run0 :=
  box27029_13_gram23_run0_eq

def box27029_13_gram23 : Tree 12 := .close 30 0xb7a3b783ba43b43173a5a3b4b3a4b4a3a341a431a3b873b8ba75a175a4b3b751b431a4b0b4a071b5a0b1b781b451b051543181b3a05353b1b431b031
private theorem box27029_13_gram23_checked : box27029_13_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram23_run (by decide +kernel)

private def box27029_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram22_right.bind (run row27029Orientation.signs 4 0xa0b150b1b051b031))).map Grid.toRows)
private def box27029_13_gram24_run0 : Option (Grid 12) := box27029_13_gram24_run0Rows.map Grid.ofRows
private theorem box27029_13_gram24_run0_eq : (box27029_13_gram22_right.bind (run row27029Orientation.signs 4 0xa0b150b1b051b031)) = box27029_13_gram24_run0 := by decide +kernel

private theorem box27029_13_gram24_run : box27029_13_gram22_right.bind (run row27029Orientation.signs 4 0xa0b150b1b051b031) = box27029_13_gram24_run0 :=
  box27029_13_gram24_run0_eq

private def box27029_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram24_run0 0 0 3 11 (-87858843408972) false).map Grid.toRows)
private def box27029_13_gram24_left : Option (Grid 12) := box27029_13_gram24_leftRows.map Grid.ofRows
private theorem box27029_13_gram24_left_eq : splitChild? row27029Orientation.signs box27029_13_gram24_run0 0 0 3 11 (-87858843408972) false = box27029_13_gram24_left := by decide +kernel

private def box27029_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram24_run0 0 0 3 11 (-87858843408972) true).map Grid.toRows)
private def box27029_13_gram24_right : Option (Grid 12) := box27029_13_gram24_rightRows.map Grid.ofRows
private theorem box27029_13_gram24_right_eq : splitChild? row27029Orientation.signs box27029_13_gram24_run0 0 0 3 11 (-87858843408972) true = box27029_13_gram24_right := by decide +kernel

private def box27029_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram24_left.bind (run row27029Orientation.signs 16 0xba83ba43a341a431b4a0a3b8a1b5a053ba43a341a4b0b4a0a3b8b483b043b431))).map Grid.toRows)
private def box27029_13_gram25_run0 : Option (Grid 12) := box27029_13_gram25_run0Rows.map Grid.ofRows
private theorem box27029_13_gram25_run0_eq : (box27029_13_gram24_left.bind (run row27029Orientation.signs 16 0xba83ba43a341a431b4a0a3b8a1b5a053ba43a341a4b0b4a0a3b8b483b043b431)) = box27029_13_gram25_run0 := by decide +kernel

private theorem box27029_13_gram25_run : box27029_13_gram24_left.bind (run row27029Orientation.signs 16 0xba83ba43a341a431b4a0a3b8a1b5a053ba43a341a4b0b4a0a3b8b483b043b431) = box27029_13_gram25_run0 :=
  box27029_13_gram25_run0_eq

def box27029_13_gram25 : Tree 12 := .close 16 0xba83ba43a341a431b4a0a3b8a1b5a053ba43a341a4b0b4a0a3b8b483b043b431
private theorem box27029_13_gram25_checked : box27029_13_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram25_run (by decide +kernel)

private def box27029_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram24_right.bind (run row27029Orientation.signs 19 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b410a3b8b053a05353b1b431))).map Grid.toRows)
private def box27029_13_gram26_run0 : Option (Grid 12) := box27029_13_gram26_run0Rows.map Grid.ofRows
private theorem box27029_13_gram26_run0_eq : (box27029_13_gram24_right.bind (run row27029Orientation.signs 19 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b410a3b8b053a05353b1b431)) = box27029_13_gram26_run0 := by decide +kernel

private theorem box27029_13_gram26_run : box27029_13_gram24_right.bind (run row27029Orientation.signs 19 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b410a3b8b053a05353b1b431) = box27029_13_gram26_run0 :=
  box27029_13_gram26_run0_eq

def box27029_13_gram26 : Tree 12 := .close 19 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b410a3b8b053a05353b1b431
private theorem box27029_13_gram26_checked : box27029_13_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram26_run (by decide +kernel)

def box27029_13_gram24 : Tree 12 := .split 4 0xa0b150b1b051b031 3 11 (-87858843408972) box27029_13_gram25 box27029_13_gram26
private theorem box27029_13_gram24_checked : box27029_13_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram24_run box27029_13_gram24_left_eq box27029_13_gram24_right_eq box27029_13_gram25_checked box27029_13_gram26_checked

def box27029_13_gram22 : Tree 12 := .split 2 0xa053a3b8 1 11 (95789780547436) box27029_13_gram23 box27029_13_gram24
private theorem box27029_13_gram22_checked : box27029_13_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram22_run box27029_13_gram22_left_eq box27029_13_gram22_right_eq box27029_13_gram23_checked box27029_13_gram24_checked

private def box27029_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram21_right.bind (run row27029Orientation.signs 3 0xb451543153b1))).map Grid.toRows)
private def box27029_13_gram27_run0 : Option (Grid 12) := box27029_13_gram27_run0Rows.map Grid.ofRows
private theorem box27029_13_gram27_run0_eq : (box27029_13_gram21_right.bind (run row27029Orientation.signs 3 0xb451543153b1)) = box27029_13_gram27_run0 := by decide +kernel

private theorem box27029_13_gram27_run : box27029_13_gram21_right.bind (run row27029Orientation.signs 3 0xb451543153b1) = box27029_13_gram27_run0 :=
  box27029_13_gram27_run0_eq

private def box27029_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram27_run0 0 0 1 11 (95789780547436) false).map Grid.toRows)
private def box27029_13_gram27_left : Option (Grid 12) := box27029_13_gram27_leftRows.map Grid.ofRows
private theorem box27029_13_gram27_left_eq : splitChild? row27029Orientation.signs box27029_13_gram27_run0 0 0 1 11 (95789780547436) false = box27029_13_gram27_left := by decide +kernel

private def box27029_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram27_run0 0 0 1 11 (95789780547436) true).map Grid.toRows)
private def box27029_13_gram27_right : Option (Grid 12) := box27029_13_gram27_rightRows.map Grid.ofRows
private theorem box27029_13_gram27_right_eq : splitChild? row27029Orientation.signs box27029_13_gram27_run0 0 0 1 11 (95789780547436) true = box27029_13_gram27_right := by decide +kernel

private def box27029_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram27_left.bind (run row27029Orientation.signs 32 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b7514231321095baa3b871b5ba7593b463b4b95392539043a3b1b7814251a34121b0541095ba64a9a4b8a1b8ba7593b484b381b3b253605254b153b150b1b781b751b431b031))).map Grid.toRows)
private def box27029_13_gram28_run0 : Option (Grid 12) := box27029_13_gram28_run0Rows.map Grid.ofRows
private theorem box27029_13_gram28_run0_eq : (box27029_13_gram27_left.bind (run row27029Orientation.signs 32 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b7514231321095baa3b871b5ba7593b463b4b95392539043a3b1b7814251a34121b0541095ba64a9a4b8a1b8ba7593b484b381b3b253605254b153b150b1b781b751b431b031)) = box27029_13_gram28_run0 := by decide +kernel

private def box27029_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram28_run0.bind (run row27029Orientation.signs 32 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b75142313210))).map Grid.toRows)
private def box27029_13_gram28_run32 : Option (Grid 12) := box27029_13_gram28_run32Rows.map Grid.ofRows
private theorem box27029_13_gram28_run32_eq : (box27029_13_gram28_run0.bind (run row27029Orientation.signs 32 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b75142313210)) = box27029_13_gram28_run32 := by decide +kernel

private def box27029_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram28_run32.bind (run row27029Orientation.signs 5 0x54a0a490541090b6a094))).map Grid.toRows)
private def box27029_13_gram28_run64 : Option (Grid 12) := box27029_13_gram28_run64Rows.map Grid.ofRows
private theorem box27029_13_gram28_run64_eq : (box27029_13_gram28_run32.bind (run row27029Orientation.signs 5 0x54a0a490541090b6a094)) = box27029_13_gram28_run64 := by decide +kernel

private theorem box27029_13_gram28_run : box27029_13_gram27_left.bind (run row27029Orientation.signs 69 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b7514231321095baa3b871b5ba7593b463b4b95392539043a3b1b7814251a34121b0541095ba64a9a4b8a1b8ba7593b484b381b3b253605254b153b150b1b781b751b431b031) = box27029_13_gram28_run64 :=
  run_from_eq row27029Orientation.signs 32 37 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b7514231321095baa3b871b5ba7593b463b4b95392539043a3b1b7814251a34121b0541095ba64a9a4b8a1b8ba7593b484b381b3b253605254b153b150b1b781b751b431b031 box27029_13_gram28_run0_eq (run_from_eq row27029Orientation.signs 32 5 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b75142313210 box27029_13_gram28_run32_eq (box27029_13_gram28_run64_eq))

def box27029_13_gram28 : Tree 12 := .close 69 0x54a0a490541090b6a094a4b3b94360b2906293523210b296a3b460b49054b9a395a3b95392539352a0b1a341502121b064a9a3b8b296ba75a17593549254a6b3b9a395a3b7514231321095baa3b871b5ba7593b463b4b95392539043a3b1b7814251a34121b0541095ba64a9a4b8a1b8ba7593b484b381b3b253605254b153b150b1b781b751b431b031
private theorem box27029_13_gram28_checked : box27029_13_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram28_run (by decide +kernel)

private def box27029_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram27_right.bind (run row27029Orientation.signs 32 0x73b873a5a3b463b4ba75b75364a973a5a3b4ba75b75373a5a3b4ba7591a4a4b3b75373a5ba75a3b4b781a34195baa4b8a3b885b771b5ba75b78181b3814384b3b43150b1b4515431b03153b1b051))).map Grid.toRows)
private def box27029_13_gram29_run0 : Option (Grid 12) := box27029_13_gram29_run0Rows.map Grid.ofRows
private theorem box27029_13_gram29_run0_eq : (box27029_13_gram27_right.bind (run row27029Orientation.signs 32 0x73b873a5a3b463b4ba75b75364a973a5a3b4ba75b75373a5a3b4ba7591a4a4b3b75373a5ba75a3b4b781a34195baa4b8a3b885b771b5ba75b78181b3814384b3b43150b1b4515431b03153b1b051)) = box27029_13_gram29_run0 := by decide +kernel

private def box27029_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram29_run0.bind (run row27029Orientation.signs 7 0x73b873a5a3b463b4ba75b75364a9))).map Grid.toRows)
private def box27029_13_gram29_run32 : Option (Grid 12) := box27029_13_gram29_run32Rows.map Grid.ofRows
private theorem box27029_13_gram29_run32_eq : (box27029_13_gram29_run0.bind (run row27029Orientation.signs 7 0x73b873a5a3b463b4ba75b75364a9)) = box27029_13_gram29_run32 := by decide +kernel

private theorem box27029_13_gram29_run : box27029_13_gram27_right.bind (run row27029Orientation.signs 39 0x73b873a5a3b463b4ba75b75364a973a5a3b4ba75b75373a5a3b4ba7591a4a4b3b75373a5ba75a3b4b781a34195baa4b8a3b885b771b5ba75b78181b3814384b3b43150b1b4515431b03153b1b051) = box27029_13_gram29_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x73b873a5a3b463b4ba75b75364a973a5a3b4ba75b75373a5a3b4ba7591a4a4b3b75373a5ba75a3b4b781a34195baa4b8a3b885b771b5ba75b78181b3814384b3b43150b1b4515431b03153b1b051 box27029_13_gram29_run0_eq (box27029_13_gram29_run32_eq)

private def box27029_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram29_run32 0 0 3 11 (-70665543035646) false).map Grid.toRows)
private def box27029_13_gram29_left : Option (Grid 12) := box27029_13_gram29_leftRows.map Grid.ofRows
private theorem box27029_13_gram29_left_eq : splitChild? row27029Orientation.signs box27029_13_gram29_run32 0 0 3 11 (-70665543035646) false = box27029_13_gram29_left := by decide +kernel

private def box27029_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram29_run32 0 0 3 11 (-70665543035646) true).map Grid.toRows)
private def box27029_13_gram29_right : Option (Grid 12) := box27029_13_gram29_rightRows.map Grid.ofRows
private theorem box27029_13_gram29_right_eq : splitChild? row27029Orientation.signs box27029_13_gram29_run32 0 0 3 11 (-70665543035646) true = box27029_13_gram29_right := by decide +kernel

private def box27029_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram29_left.bind (run row27029Orientation.signs 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431))).map Grid.toRows)
private def box27029_13_gram30_run0 : Option (Grid 12) := box27029_13_gram30_run0Rows.map Grid.ofRows
private theorem box27029_13_gram30_run0_eq : (box27029_13_gram29_left.bind (run row27029Orientation.signs 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431)) = box27029_13_gram30_run0 := by decide +kernel

private theorem box27029_13_gram30_run : box27029_13_gram29_left.bind (run row27029Orientation.signs 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431) = box27029_13_gram30_run0 :=
  box27029_13_gram30_run0_eq

def box27029_13_gram30 : Tree 12 := .close 11 0xba43a3b8ba75a875a3b4a8b385b3b783b75353b1b431
private theorem box27029_13_gram30_checked : box27029_13_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram30_run (by decide +kernel)

private def box27029_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram29_right.bind (run row27029Orientation.signs 25 0x954090b660b49054b9a395a354a3ba5364a9a4b8a3b8ba75a875a3b493b4a6b385b384b354b3b78354b153b19051b431b031))).map Grid.toRows)
private def box27029_13_gram31_run0 : Option (Grid 12) := box27029_13_gram31_run0Rows.map Grid.ofRows
private theorem box27029_13_gram31_run0_eq : (box27029_13_gram29_right.bind (run row27029Orientation.signs 25 0x954090b660b49054b9a395a354a3ba5364a9a4b8a3b8ba75a875a3b493b4a6b385b384b354b3b78354b153b19051b431b031)) = box27029_13_gram31_run0 := by decide +kernel

private theorem box27029_13_gram31_run : box27029_13_gram29_right.bind (run row27029Orientation.signs 25 0x954090b660b49054b9a395a354a3ba5364a9a4b8a3b8ba75a875a3b493b4a6b385b384b354b3b78354b153b19051b431b031) = box27029_13_gram31_run0 :=
  box27029_13_gram31_run0_eq

def box27029_13_gram31 : Tree 12 := .close 25 0x954090b660b49054b9a395a354a3ba5364a9a4b8a3b8ba75a875a3b493b4a6b385b384b354b3b78354b153b19051b431b031
private theorem box27029_13_gram31_checked : box27029_13_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram31_run (by decide +kernel)

def box27029_13_gram29 : Tree 12 := .split 39 0x73b873a5a3b463b4ba75b75364a973a5a3b4ba75b75373a5a3b4ba7591a4a4b3b75373a5ba75a3b4b781a34195baa4b8a3b885b771b5ba75b78181b3814384b3b43150b1b4515431b03153b1b051 3 11 (-70665543035646) box27029_13_gram30 box27029_13_gram31
private theorem box27029_13_gram29_checked : box27029_13_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram29_run box27029_13_gram29_left_eq box27029_13_gram29_right_eq box27029_13_gram30_checked box27029_13_gram31_checked

def box27029_13_gram27 : Tree 12 := .split 3 0xb451543153b1 1 11 (95789780547436) box27029_13_gram28 box27029_13_gram29
private theorem box27029_13_gram27_checked : box27029_13_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram27_run box27029_13_gram27_left_eq box27029_13_gram27_right_eq box27029_13_gram28_checked box27029_13_gram29_checked

def box27029_13_gram21 : Tree 12 := .split 5 0x5410a0515021a1b521b5 3 11 (-79262193222309) box27029_13_gram22 box27029_13_gram27
private theorem box27029_13_gram21_checked : box27029_13_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram21_run box27029_13_gram21_left_eq box27029_13_gram21_right_eq box27029_13_gram22_checked box27029_13_gram27_checked

private def box27029_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram20_right.bind (run row27029Orientation.signs 4 0xa05173b8b781b051))).map Grid.toRows)
private def box27029_13_gram32_run0 : Option (Grid 12) := box27029_13_gram32_run0Rows.map Grid.ofRows
private theorem box27029_13_gram32_run0_eq : (box27029_13_gram20_right.bind (run row27029Orientation.signs 4 0xa05173b8b781b051)) = box27029_13_gram32_run0 := by decide +kernel

private theorem box27029_13_gram32_run : box27029_13_gram20_right.bind (run row27029Orientation.signs 4 0xa05173b8b781b051) = box27029_13_gram32_run0 :=
  box27029_13_gram32_run0_eq

private def box27029_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram32_run0 0 0 3 11 (-79262193222309) false).map Grid.toRows)
private def box27029_13_gram32_left : Option (Grid 12) := box27029_13_gram32_leftRows.map Grid.ofRows
private theorem box27029_13_gram32_left_eq : splitChild? row27029Orientation.signs box27029_13_gram32_run0 0 0 3 11 (-79262193222309) false = box27029_13_gram32_left := by decide +kernel

private def box27029_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram32_run0 0 0 3 11 (-79262193222309) true).map Grid.toRows)
private def box27029_13_gram32_right : Option (Grid 12) := box27029_13_gram32_rightRows.map Grid.ofRows
private theorem box27029_13_gram32_right_eq : splitChild? row27029Orientation.signs box27029_13_gram32_run0 0 0 3 11 (-79262193222309) true = box27029_13_gram32_right := by decide +kernel

private def box27029_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram32_left.bind (run row27029Orientation.signs 13 0xa4b0b4a0a0b4a053b451a051a4b05410a3b8b04350b1b431b031))).map Grid.toRows)
private def box27029_13_gram33_run0 : Option (Grid 12) := box27029_13_gram33_run0Rows.map Grid.ofRows
private theorem box27029_13_gram33_run0_eq : (box27029_13_gram32_left.bind (run row27029Orientation.signs 13 0xa4b0b4a0a0b4a053b451a051a4b05410a3b8b04350b1b431b031)) = box27029_13_gram33_run0 := by decide +kernel

private theorem box27029_13_gram33_run : box27029_13_gram32_left.bind (run row27029Orientation.signs 13 0xa4b0b4a0a0b4a053b451a051a4b05410a3b8b04350b1b431b031) = box27029_13_gram33_run0 :=
  box27029_13_gram33_run0_eq

private def box27029_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram33_run0 0 0 1 11 (116366181508916) false).map Grid.toRows)
private def box27029_13_gram33_left : Option (Grid 12) := box27029_13_gram33_leftRows.map Grid.ofRows
private theorem box27029_13_gram33_left_eq : splitChild? row27029Orientation.signs box27029_13_gram33_run0 0 0 1 11 (116366181508916) false = box27029_13_gram33_left := by decide +kernel

private def box27029_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram33_run0 0 0 1 11 (116366181508916) true).map Grid.toRows)
private def box27029_13_gram33_right : Option (Grid 12) := box27029_13_gram33_rightRows.map Grid.ofRows
private theorem box27029_13_gram33_right_eq : splitChild? row27029Orientation.signs box27029_13_gram33_run0 0 0 1 11 (116366181508916) true = box27029_13_gram33_right := by decide +kernel

private def box27029_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram33_left.bind (run row27029Orientation.signs 4 0xa341a4b0b4a0b031))).map Grid.toRows)
private def box27029_13_gram34_run0 : Option (Grid 12) := box27029_13_gram34_run0Rows.map Grid.ofRows
private theorem box27029_13_gram34_run0_eq : (box27029_13_gram33_left.bind (run row27029Orientation.signs 4 0xa341a4b0b4a0b031)) = box27029_13_gram34_run0 := by decide +kernel

private theorem box27029_13_gram34_run : box27029_13_gram33_left.bind (run row27029Orientation.signs 4 0xa341a4b0b4a0b031) = box27029_13_gram34_run0 :=
  box27029_13_gram34_run0_eq

private def box27029_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram34_run0 0 0 3 11 (-87858843408972) false).map Grid.toRows)
private def box27029_13_gram34_left : Option (Grid 12) := box27029_13_gram34_leftRows.map Grid.ofRows
private theorem box27029_13_gram34_left_eq : splitChild? row27029Orientation.signs box27029_13_gram34_run0 0 0 3 11 (-87858843408972) false = box27029_13_gram34_left := by decide +kernel

private def box27029_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram34_run0 0 0 3 11 (-87858843408972) true).map Grid.toRows)
private def box27029_13_gram34_right : Option (Grid 12) := box27029_13_gram34_rightRows.map Grid.ofRows
private theorem box27029_13_gram34_right_eq : splitChild? row27029Orientation.signs box27029_13_gram34_run0 0 0 3 11 (-87858843408972) true = box27029_13_gram34_right := by decide +kernel

private def box27029_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram34_left.bind (run row27029Orientation.signs 9 0xba43a341a4b0b4a0a140a3b8a0b4b431b031))).map Grid.toRows)
private def box27029_13_gram35_run0 : Option (Grid 12) := box27029_13_gram35_run0Rows.map Grid.ofRows
private theorem box27029_13_gram35_run0_eq : (box27029_13_gram34_left.bind (run row27029Orientation.signs 9 0xba43a341a4b0b4a0a140a3b8a0b4b431b031)) = box27029_13_gram35_run0 := by decide +kernel

private theorem box27029_13_gram35_run : box27029_13_gram34_left.bind (run row27029Orientation.signs 9 0xba43a341a4b0b4a0a140a3b8a0b4b431b031) = box27029_13_gram35_run0 :=
  box27029_13_gram35_run0_eq

def box27029_13_gram35 : Tree 12 := .close 9 0xba43a341a4b0b4a0a140a3b8a0b4b431b031
private theorem box27029_13_gram35_checked : box27029_13_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram35_run (by decide +kernel)

private def box27029_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram34_right.bind (run row27029Orientation.signs 7 0xa143a341a431a3b8a1b5ba43b431))).map Grid.toRows)
private def box27029_13_gram36_run0 : Option (Grid 12) := box27029_13_gram36_run0Rows.map Grid.ofRows
private theorem box27029_13_gram36_run0_eq : (box27029_13_gram34_right.bind (run row27029Orientation.signs 7 0xa143a341a431a3b8a1b5ba43b431)) = box27029_13_gram36_run0 := by decide +kernel

private theorem box27029_13_gram36_run : box27029_13_gram34_right.bind (run row27029Orientation.signs 7 0xa143a341a431a3b8a1b5ba43b431) = box27029_13_gram36_run0 :=
  box27029_13_gram36_run0_eq

def box27029_13_gram36 : Tree 12 := .close 7 0xa143a341a431a3b8a1b5ba43b431
private theorem box27029_13_gram36_checked : box27029_13_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram36_run (by decide +kernel)

def box27029_13_gram34 : Tree 12 := .split 4 0xa341a4b0b4a0b031 3 11 (-87858843408972) box27029_13_gram35 box27029_13_gram36
private theorem box27029_13_gram34_checked : box27029_13_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram34_run box27029_13_gram34_left_eq box27029_13_gram34_right_eq box27029_13_gram35_checked box27029_13_gram36_checked

private def box27029_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram33_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031))).map Grid.toRows)
private def box27029_13_gram37_run0 : Option (Grid 12) := box27029_13_gram37_run0Rows.map Grid.ofRows
private theorem box27029_13_gram37_run0_eq : (box27029_13_gram33_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031)) = box27029_13_gram37_run0 := by decide +kernel

private theorem box27029_13_gram37_run : box27029_13_gram33_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031) = box27029_13_gram37_run0 :=
  box27029_13_gram37_run0_eq

def box27029_13_gram37 : Tree 12 := .close 8 0xba43a341a4b0b4a0a140a0b4b431b031
private theorem box27029_13_gram37_checked : box27029_13_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram37_run (by decide +kernel)

def box27029_13_gram33 : Tree 12 := .split 13 0xa4b0b4a0a0b4a053b451a051a4b05410a3b8b04350b1b431b031 1 11 (116366181508916) box27029_13_gram34 box27029_13_gram37
private theorem box27029_13_gram33_checked : box27029_13_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram33_run box27029_13_gram33_left_eq box27029_13_gram33_right_eq box27029_13_gram34_checked box27029_13_gram37_checked

private theorem box27029_13_gram38_run : box27029_13_gram32_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram32_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram32_right

private def box27029_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram32_right 0 0 1 11 (116366181508916) false).map Grid.toRows)
private def box27029_13_gram38_left : Option (Grid 12) := box27029_13_gram38_leftRows.map Grid.ofRows
private theorem box27029_13_gram38_left_eq : splitChild? row27029Orientation.signs box27029_13_gram32_right 0 0 1 11 (116366181508916) false = box27029_13_gram38_left := by decide +kernel

private def box27029_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram32_right 0 0 1 11 (116366181508916) true).map Grid.toRows)
private def box27029_13_gram38_right : Option (Grid 12) := box27029_13_gram38_rightRows.map Grid.ofRows
private theorem box27029_13_gram38_right_eq : splitChild? row27029Orientation.signs box27029_13_gram32_right 0 0 1 11 (116366181508916) true = box27029_13_gram38_right := by decide +kernel

private def box27029_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram38_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b031b05350b1b451b031))).map Grid.toRows)
private def box27029_13_gram39_run0 : Option (Grid 12) := box27029_13_gram39_run0Rows.map Grid.ofRows
private theorem box27029_13_gram39_run0_eq : (box27029_13_gram38_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b031b05350b1b451b031)) = box27029_13_gram39_run0 := by decide +kernel

private theorem box27029_13_gram39_run : box27029_13_gram38_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b031b05350b1b451b031) = box27029_13_gram39_run0 :=
  box27029_13_gram39_run0_eq

private def box27029_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram39_run0 0 0 3 11 (-70665543035646) false).map Grid.toRows)
private def box27029_13_gram39_left : Option (Grid 12) := box27029_13_gram39_leftRows.map Grid.ofRows
private theorem box27029_13_gram39_left_eq : splitChild? row27029Orientation.signs box27029_13_gram39_run0 0 0 3 11 (-70665543035646) false = box27029_13_gram39_left := by decide +kernel

private def box27029_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram39_run0 0 0 3 11 (-70665543035646) true).map Grid.toRows)
private def box27029_13_gram39_right : Option (Grid 12) := box27029_13_gram39_rightRows.map Grid.ofRows
private theorem box27029_13_gram39_right_eq : splitChild? row27029Orientation.signs box27029_13_gram39_run0 0 0 3 11 (-70665543035646) true = box27029_13_gram39_right := by decide +kernel

private def box27029_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram39_left.bind (run row27029Orientation.signs 9 0xba84a4b384b3b4a3ba83a3b8a3b4a4b3b431))).map Grid.toRows)
private def box27029_13_gram40_run0 : Option (Grid 12) := box27029_13_gram40_run0Rows.map Grid.ofRows
private theorem box27029_13_gram40_run0_eq : (box27029_13_gram39_left.bind (run row27029Orientation.signs 9 0xba84a4b384b3b4a3ba83a3b8a3b4a4b3b431)) = box27029_13_gram40_run0 := by decide +kernel

private theorem box27029_13_gram40_run : box27029_13_gram39_left.bind (run row27029Orientation.signs 9 0xba84a4b384b3b4a3ba83a3b8a3b4a4b3b431) = box27029_13_gram40_run0 :=
  box27029_13_gram40_run0_eq

def box27029_13_gram40 : Tree 12 := .close 9 0xba84a4b384b3b4a3ba83a3b8a3b4a4b3b431
private theorem box27029_13_gram40_checked : box27029_13_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram40_run (by decide +kernel)

private def box27029_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram39_right.bind (run row27029Orientation.signs 23 0xba7474b3b7a3b4a3b783ba4374baa3b873b873a5ba75a875a3b485b374b385a3b783ba53b75373a5a3b453b1b431))).map Grid.toRows)
private def box27029_13_gram41_run0 : Option (Grid 12) := box27029_13_gram41_run0Rows.map Grid.ofRows
private theorem box27029_13_gram41_run0_eq : (box27029_13_gram39_right.bind (run row27029Orientation.signs 23 0xba7474b3b7a3b4a3b783ba4374baa3b873b873a5ba75a875a3b485b374b385a3b783ba53b75373a5a3b453b1b431)) = box27029_13_gram41_run0 := by decide +kernel

private theorem box27029_13_gram41_run : box27029_13_gram39_right.bind (run row27029Orientation.signs 23 0xba7474b3b7a3b4a3b783ba4374baa3b873b873a5ba75a875a3b485b374b385a3b783ba53b75373a5a3b453b1b431) = box27029_13_gram41_run0 :=
  box27029_13_gram41_run0_eq

def box27029_13_gram41 : Tree 12 := .close 23 0xba7474b3b7a3b4a3b783ba4374baa3b873b873a5ba75a875a3b485b374b385a3b783ba53b75373a5a3b453b1b431
private theorem box27029_13_gram41_checked : box27029_13_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram41_run (by decide +kernel)

def box27029_13_gram39 : Tree 12 := .split 10 0xa341a4b884b3b431b410b031b05350b1b451b031 3 11 (-70665543035646) box27029_13_gram40 box27029_13_gram41
private theorem box27029_13_gram39_checked : box27029_13_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram39_run box27029_13_gram39_left_eq box27029_13_gram39_right_eq box27029_13_gram40_checked box27029_13_gram41_checked

private def box27029_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram38_right.bind (run row27029Orientation.signs 7 0xb4515410a4b0b05350b1b431b031))).map Grid.toRows)
private def box27029_13_gram42_run0 : Option (Grid 12) := box27029_13_gram42_run0Rows.map Grid.ofRows
private theorem box27029_13_gram42_run0_eq : (box27029_13_gram38_right.bind (run row27029Orientation.signs 7 0xb4515410a4b0b05350b1b431b031)) = box27029_13_gram42_run0 := by decide +kernel

private theorem box27029_13_gram42_run : box27029_13_gram38_right.bind (run row27029Orientation.signs 7 0xb4515410a4b0b05350b1b431b031) = box27029_13_gram42_run0 :=
  box27029_13_gram42_run0_eq

private def box27029_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram42_run0 0 0 3 11 (-70665543035646) false).map Grid.toRows)
private def box27029_13_gram42_left : Option (Grid 12) := box27029_13_gram42_leftRows.map Grid.ofRows
private theorem box27029_13_gram42_left_eq : splitChild? row27029Orientation.signs box27029_13_gram42_run0 0 0 3 11 (-70665543035646) false = box27029_13_gram42_left := by decide +kernel

private def box27029_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram42_run0 0 0 3 11 (-70665543035646) true).map Grid.toRows)
private def box27029_13_gram42_right : Option (Grid 12) := box27029_13_gram42_rightRows.map Grid.ofRows
private theorem box27029_13_gram42_right_eq : splitChild? row27029Orientation.signs box27029_13_gram42_run0 0 0 3 11 (-70665543035646) true = box27029_13_gram42_right := by decide +kernel

private def box27029_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram42_left.bind (run row27029Orientation.signs 22 0xba83ba43b451a3b4a4b354b1a341a1405410a4b3a05350b1b451a3505410a3b8a0b4b053b04350b1b431b031))).map Grid.toRows)
private def box27029_13_gram43_run0 : Option (Grid 12) := box27029_13_gram43_run0Rows.map Grid.ofRows
private theorem box27029_13_gram43_run0_eq : (box27029_13_gram42_left.bind (run row27029Orientation.signs 22 0xba83ba43b451a3b4a4b354b1a341a1405410a4b3a05350b1b451a3505410a3b8a0b4b053b04350b1b431b031)) = box27029_13_gram43_run0 := by decide +kernel

private theorem box27029_13_gram43_run : box27029_13_gram42_left.bind (run row27029Orientation.signs 22 0xba83ba43b451a3b4a4b354b1a341a1405410a4b3a05350b1b451a3505410a3b8a0b4b053b04350b1b431b031) = box27029_13_gram43_run0 :=
  box27029_13_gram43_run0_eq

def box27029_13_gram43 : Tree 12 := .close 22 0xba83ba43b451a3b4a4b354b1a341a1405410a4b3a05350b1b451a3505410a3b8a0b4b053b04350b1b431b031
private theorem box27029_13_gram43_checked : box27029_13_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram43_run (by decide +kernel)

private def box27029_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram42_right.bind (run row27029Orientation.signs 16 0xba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3b431b410b031a3b8b05353b1))).map Grid.toRows)
private def box27029_13_gram44_run0 : Option (Grid 12) := box27029_13_gram44_run0Rows.map Grid.ofRows
private theorem box27029_13_gram44_run0_eq : (box27029_13_gram42_right.bind (run row27029Orientation.signs 16 0xba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3b431b410b031a3b8b05353b1)) = box27029_13_gram44_run0 := by decide +kernel

private theorem box27029_13_gram44_run : box27029_13_gram42_right.bind (run row27029Orientation.signs 16 0xba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3b431b410b031a3b8b05353b1) = box27029_13_gram44_run0 :=
  box27029_13_gram44_run0_eq

def box27029_13_gram44 : Tree 12 := .close 16 0xba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3b431b410b031a3b8b05353b1
private theorem box27029_13_gram44_checked : box27029_13_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram44_run (by decide +kernel)

def box27029_13_gram42 : Tree 12 := .split 7 0xb4515410a4b0b05350b1b431b031 3 11 (-70665543035646) box27029_13_gram43 box27029_13_gram44
private theorem box27029_13_gram42_checked : box27029_13_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram42_run box27029_13_gram42_left_eq box27029_13_gram42_right_eq box27029_13_gram43_checked box27029_13_gram44_checked

def box27029_13_gram38 : Tree 12 := .split 0 0x0 1 11 (116366181508916) box27029_13_gram39 box27029_13_gram42
private theorem box27029_13_gram38_checked : box27029_13_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram38_run box27029_13_gram38_left_eq box27029_13_gram38_right_eq box27029_13_gram39_checked box27029_13_gram42_checked

def box27029_13_gram32 : Tree 12 := .split 4 0xa05173b8b781b051 3 11 (-79262193222309) box27029_13_gram33 box27029_13_gram38
private theorem box27029_13_gram32_checked : box27029_13_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram32_run box27029_13_gram32_left_eq box27029_13_gram32_right_eq box27029_13_gram33_checked box27029_13_gram38_checked

def box27029_13_gram20 : Tree 12 := .split 2 0xa053a3b8 1 11 (106077981028176) box27029_13_gram21 box27029_13_gram32
theorem box27029_13_gram20_checked : box27029_13_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram20_run box27029_13_gram20_left_eq box27029_13_gram20_right_eq box27029_13_gram21_checked box27029_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
