module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.Bounds

/-! # Gram checks for row 23069 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23069_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram0_right.bind (run row23069Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_11_gram34_run0 : Option (Grid 12) := box23069_11_gram34_run0Rows.map Grid.ofRows
private theorem box23069_11_gram34_run0_eq : (box23069_11_gram0_right.bind (run row23069Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box23069_11_gram34_run0 := by decide +kernel

private theorem box23069_11_gram34_run : box23069_11_gram0_right.bind (run row23069Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box23069_11_gram34_run0 :=
  box23069_11_gram34_run0_eq

private def box23069_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram34_run0 0 0 9 10 (75285104820730) false).map Grid.toRows)
private def box23069_11_gram34_left : Option (Grid 12) := box23069_11_gram34_leftRows.map Grid.ofRows
private theorem box23069_11_gram34_left_eq : splitChild? row23069Orientation.signs box23069_11_gram34_run0 0 0 9 10 (75285104820730) false = box23069_11_gram34_left := by decide +kernel

private def box23069_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram34_run0 0 0 9 10 (75285104820730) true).map Grid.toRows)
private def box23069_11_gram34_right : Option (Grid 12) := box23069_11_gram34_rightRows.map Grid.ofRows
private theorem box23069_11_gram34_right_eq : splitChild? row23069Orientation.signs box23069_11_gram34_run0 0 0 9 10 (75285104820730) true = box23069_11_gram34_right := by decide +kernel

private def box23069_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram34_left.bind (run row23069Orientation.signs 32 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8b487a9749874956284ba87a9b4a974a96597a9749874956276a974a992a7b487a97474a992a676a4a97487a974a9a9749874958374a9b9a865b7a974987474a9))).map Grid.toRows)
private def box23069_11_gram35_run0 : Option (Grid 12) := box23069_11_gram35_run0Rows.map Grid.ofRows
private theorem box23069_11_gram35_run0_eq : (box23069_11_gram34_left.bind (run row23069Orientation.signs 32 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8b487a9749874956284ba87a9b4a974a96597a9749874956276a974a992a7b487a97474a992a676a4a97487a974a9a9749874958374a9b9a865b7a974987474a9)) = box23069_11_gram35_run0 := by decide +kernel

private def box23069_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram35_run0.bind (run row23069Orientation.signs 32 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8))).map Grid.toRows)
private def box23069_11_gram35_run32 : Option (Grid 12) := box23069_11_gram35_run32Rows.map Grid.ofRows
private theorem box23069_11_gram35_run32_eq : (box23069_11_gram35_run0.bind (run row23069Orientation.signs 32 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8)) = box23069_11_gram35_run32 := by decide +kernel

private def box23069_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram35_run32.bind (run row23069Orientation.signs 30 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba))).map Grid.toRows)
private def box23069_11_gram35_run64 : Option (Grid 12) := box23069_11_gram35_run64Rows.map Grid.ofRows
private theorem box23069_11_gram35_run64_eq : (box23069_11_gram35_run32.bind (run row23069Orientation.signs 30 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba)) = box23069_11_gram35_run64 := by decide +kernel

private theorem box23069_11_gram35_run : box23069_11_gram34_left.bind (run row23069Orientation.signs 94 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8b487a9749874956284ba87a9b4a974a96597a9749874956276a974a992a7b487a97474a992a676a4a97487a974a9a9749874958374a9b9a865b7a974987474a9) = box23069_11_gram35_run64 :=
  run_from_eq row23069Orientation.signs 32 62 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8b487a9749874956284ba87a9b4a974a96597a9749874956276a974a992a7b487a97474a992a676a4a97487a974a9a9749874958374a9b9a865b7a974987474a9 box23069_11_gram35_run0_eq (run_from_eq row23069Orientation.signs 32 30 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8 box23069_11_gram35_run32_eq (box23069_11_gram35_run64_eq))

private def box23069_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram35_run64 0 0 8 9 (134937188136396) false).map Grid.toRows)
private def box23069_11_gram35_left : Option (Grid 12) := box23069_11_gram35_leftRows.map Grid.ofRows
private theorem box23069_11_gram35_left_eq : splitChild? row23069Orientation.signs box23069_11_gram35_run64 0 0 8 9 (134937188136396) false = box23069_11_gram35_left := by decide +kernel

private def box23069_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram35_run64 0 0 8 9 (134937188136396) true).map Grid.toRows)
private def box23069_11_gram35_right : Option (Grid 12) := box23069_11_gram35_rightRows.map Grid.ofRows
private theorem box23069_11_gram35_right_eq : splitChild? row23069Orientation.signs box23069_11_gram35_run64 0 0 8 9 (134937188136396) true = box23069_11_gram35_right := by decide +kernel

private def box23069_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram35_left.bind (run row23069Orientation.signs 32 0x875185baa5b8a5977184a97487548193958375625481857195ba85ba84baa5b987a976a9b4a974a9b9a8a597b487548771858175958491847184a974819375628571))).map Grid.toRows)
private def box23069_11_gram36_run0 : Option (Grid 12) := box23069_11_gram36_run0Rows.map Grid.ofRows
private theorem box23069_11_gram36_run0_eq : (box23069_11_gram35_left.bind (run row23069Orientation.signs 32 0x875185baa5b8a5977184a97487548193958375625481857195ba85ba84baa5b987a976a9b4a974a9b9a8a597b487548771858175958491847184a974819375628571)) = box23069_11_gram36_run0 := by decide +kernel

private def box23069_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram36_run0.bind (run row23069Orientation.signs 1 0x8751))).map Grid.toRows)
private def box23069_11_gram36_run32 : Option (Grid 12) := box23069_11_gram36_run32Rows.map Grid.ofRows
private theorem box23069_11_gram36_run32_eq : (box23069_11_gram36_run0.bind (run row23069Orientation.signs 1 0x8751)) = box23069_11_gram36_run32 := by decide +kernel

private theorem box23069_11_gram36_run : box23069_11_gram35_left.bind (run row23069Orientation.signs 33 0x875185baa5b8a5977184a97487548193958375625481857195ba85ba84baa5b987a976a9b4a974a9b9a8a597b487548771858175958491847184a974819375628571) = box23069_11_gram36_run32 :=
  run_from_eq row23069Orientation.signs 32 1 0x875185baa5b8a5977184a97487548193958375625481857195ba85ba84baa5b987a976a9b4a974a9b9a8a597b487548771858175958491847184a974819375628571 box23069_11_gram36_run0_eq (box23069_11_gram36_run32_eq)

def box23069_11_gram36 : Tree 12 := .close 33 0x875185baa5b8a5977184a97487548193958375625481857195ba85ba84baa5b987a976a9b4a974a9b9a8a597b487548771858175958491847184a974819375628571
private theorem box23069_11_gram36_checked : box23069_11_gram36.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram36_run (by decide +kernel)

private def box23069_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram35_right.bind (run row23069Orientation.signs 12 0xa1b5b185817587948594a194918471849154819395835481))).map Grid.toRows)
private def box23069_11_gram37_run0 : Option (Grid 12) := box23069_11_gram37_run0Rows.map Grid.ofRows
private theorem box23069_11_gram37_run0_eq : (box23069_11_gram35_right.bind (run row23069Orientation.signs 12 0xa1b5b185817587948594a194918471849154819395835481)) = box23069_11_gram37_run0 := by decide +kernel

private theorem box23069_11_gram37_run : box23069_11_gram35_right.bind (run row23069Orientation.signs 12 0xa1b5b185817587948594a194918471849154819395835481) = box23069_11_gram37_run0 :=
  box23069_11_gram37_run0_eq

def box23069_11_gram37 : Tree 12 := .close 12 0xa1b5b185817587948594a194918471849154819395835481
private theorem box23069_11_gram37_checked : box23069_11_gram37.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram37_run (by decide +kernel)

def box23069_11_gram35 : Tree 12 := .split 94 0x84ba87a976a9b4a974a9b9a8817591847184a9749874819384ba87a9b4a974a9b9a8a597b4875487b1878175958491847184a97498748193756284ba87a976a9b4a974a9a974987484bab4a974a9b9a86597b48754879184a9749874756284ba87a9b4a974a9b9a86597b487a9749874756284ba87a9b4a974a9b9a8b487a9749874956284ba87a9b4a974a96597a9749874956276a974a992a7b487a97474a992a676a4a97487a974a9a9749874958374a9b9a865b7a974987474a9 8 9 (134937188136396) box23069_11_gram36 box23069_11_gram37
private theorem box23069_11_gram35_checked : box23069_11_gram35.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram35_run box23069_11_gram35_left_eq box23069_11_gram35_right_eq box23069_11_gram36_checked box23069_11_gram37_checked

private def box23069_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram34_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7))).map Grid.toRows)
private def box23069_11_gram38_run0 : Option (Grid 12) := box23069_11_gram38_run0Rows.map Grid.ofRows
private theorem box23069_11_gram38_run0_eq : (box23069_11_gram34_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7)) = box23069_11_gram38_run0 := by decide +kernel

private theorem box23069_11_gram38_run : box23069_11_gram34_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7) = box23069_11_gram38_run0 :=
  box23069_11_gram38_run0_eq

private def box23069_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram38_run0 0 0 8 9 (145637230876919) false).map Grid.toRows)
private def box23069_11_gram38_left : Option (Grid 12) := box23069_11_gram38_leftRows.map Grid.ofRows
private theorem box23069_11_gram38_left_eq : splitChild? row23069Orientation.signs box23069_11_gram38_run0 0 0 8 9 (145637230876919) false = box23069_11_gram38_left := by decide +kernel

private def box23069_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram38_run0 0 0 8 9 (145637230876919) true).map Grid.toRows)
private def box23069_11_gram38_right : Option (Grid 12) := box23069_11_gram38_rightRows.map Grid.ofRows
private theorem box23069_11_gram38_right_eq : splitChild? row23069Orientation.signs box23069_11_gram38_run0 0 0 8 9 (145637230876919) true = box23069_11_gram38_right := by decide +kernel

private def box23069_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram38_left.bind (run row23069Orientation.signs 1 0xb9a8))).map Grid.toRows)
private def box23069_11_gram39_run0 : Option (Grid 12) := box23069_11_gram39_run0Rows.map Grid.ofRows
private theorem box23069_11_gram39_run0_eq : (box23069_11_gram38_left.bind (run row23069Orientation.signs 1 0xb9a8)) = box23069_11_gram39_run0 := by decide +kernel

private theorem box23069_11_gram39_run : box23069_11_gram38_left.bind (run row23069Orientation.signs 1 0xb9a8) = box23069_11_gram39_run0 :=
  box23069_11_gram39_run0_eq

private def box23069_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram39_run0 0 0 8 9 (130771736696610) false).map Grid.toRows)
private def box23069_11_gram39_left : Option (Grid 12) := box23069_11_gram39_leftRows.map Grid.ofRows
private theorem box23069_11_gram39_left_eq : splitChild? row23069Orientation.signs box23069_11_gram39_run0 0 0 8 9 (130771736696610) false = box23069_11_gram39_left := by decide +kernel

private def box23069_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram39_run0 0 0 8 9 (130771736696610) true).map Grid.toRows)
private def box23069_11_gram39_right : Option (Grid 12) := box23069_11_gram39_rightRows.map Grid.ofRows
private theorem box23069_11_gram39_right_eq : splitChild? row23069Orientation.signs box23069_11_gram39_run0 0 0 8 9 (130771736696610) true = box23069_11_gram39_right := by decide +kernel

private def box23069_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram39_left.bind (run row23069Orientation.signs 11 0xa597956292b6b25365b2b398b253b9a8a598b398a398))).map Grid.toRows)
private def box23069_11_gram40_run0 : Option (Grid 12) := box23069_11_gram40_run0Rows.map Grid.ofRows
private theorem box23069_11_gram40_run0_eq : (box23069_11_gram39_left.bind (run row23069Orientation.signs 11 0xa597956292b6b25365b2b398b253b9a8a598b398a398)) = box23069_11_gram40_run0 := by decide +kernel

private theorem box23069_11_gram40_run : box23069_11_gram39_left.bind (run row23069Orientation.signs 11 0xa597956292b6b25365b2b398b253b9a8a598b398a398) = box23069_11_gram40_run0 :=
  box23069_11_gram40_run0_eq

private def box23069_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram40_run0 0 0 9 10 (87149998887251) false).map Grid.toRows)
private def box23069_11_gram40_left : Option (Grid 12) := box23069_11_gram40_leftRows.map Grid.ofRows
private theorem box23069_11_gram40_left_eq : splitChild? row23069Orientation.signs box23069_11_gram40_run0 0 0 9 10 (87149998887251) false = box23069_11_gram40_left := by decide +kernel

private def box23069_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram40_run0 0 0 9 10 (87149998887251) true).map Grid.toRows)
private def box23069_11_gram40_right : Option (Grid 12) := box23069_11_gram40_rightRows.map Grid.ofRows
private theorem box23069_11_gram40_right_eq : splitChild? row23069Orientation.signs box23069_11_gram40_run0 0 0 9 10 (87149998887251) true = box23069_11_gram40_right := by decide +kernel

private def box23069_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram40_left.bind (run row23069Orientation.signs 14 0x8193918484bab48784bab48784ba4297b48787a9b4a974a963a943a9))).map Grid.toRows)
private def box23069_11_gram41_run0 : Option (Grid 12) := box23069_11_gram41_run0Rows.map Grid.ofRows
private theorem box23069_11_gram41_run0_eq : (box23069_11_gram40_left.bind (run row23069Orientation.signs 14 0x8193918484bab48784bab48784ba4297b48787a9b4a974a963a943a9)) = box23069_11_gram41_run0 := by decide +kernel

private theorem box23069_11_gram41_run : box23069_11_gram40_left.bind (run row23069Orientation.signs 14 0x8193918484bab48784bab48784ba4297b48787a9b4a974a963a943a9) = box23069_11_gram41_run0 :=
  box23069_11_gram41_run0_eq

private def box23069_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram41_run0 0 0 8 9 (123338989606455) false).map Grid.toRows)
private def box23069_11_gram41_left : Option (Grid 12) := box23069_11_gram41_leftRows.map Grid.ofRows
private theorem box23069_11_gram41_left_eq : splitChild? row23069Orientation.signs box23069_11_gram41_run0 0 0 8 9 (123338989606455) false = box23069_11_gram41_left := by decide +kernel

private def box23069_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram41_run0 0 0 8 9 (123338989606455) true).map Grid.toRows)
private def box23069_11_gram41_right : Option (Grid 12) := box23069_11_gram41_rightRows.map Grid.ofRows
private theorem box23069_11_gram41_right_eq : splitChild? row23069Orientation.signs box23069_11_gram41_run0 0 0 8 9 (123338989606455) true = box23069_11_gram41_right := by decide +kernel

private def box23069_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram41_left.bind (run row23069Orientation.signs 32 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b4324281534143212130321076a982a992a7a297429792b62184a2b38193b25382537632428121303210b3984287a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296))).map Grid.toRows)
private def box23069_11_gram42_run0 : Option (Grid 12) := box23069_11_gram42_run0Rows.map Grid.ofRows
private theorem box23069_11_gram42_run0_eq : (box23069_11_gram41_left.bind (run row23069Orientation.signs 32 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b4324281534143212130321076a982a992a7a297429792b62184a2b38193b25382537632428121303210b3984287a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296)) = box23069_11_gram42_run0 := by decide +kernel

private def box23069_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram42_run0.bind (run row23069Orientation.signs 30 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b432428153414321))).map Grid.toRows)
private def box23069_11_gram42_run32 : Option (Grid 12) := box23069_11_gram42_run32Rows.map Grid.ofRows
private theorem box23069_11_gram42_run32_eq : (box23069_11_gram42_run0.bind (run row23069Orientation.signs 30 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b432428153414321)) = box23069_11_gram42_run32 := by decide +kernel

private theorem box23069_11_gram42_run : box23069_11_gram41_left.bind (run row23069Orientation.signs 62 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b4324281534143212130321076a982a992a7a297429792b62184a2b38193b25382537632428121303210b3984287a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296) = box23069_11_gram42_run32 :=
  run_from_eq row23069Orientation.signs 32 30 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b4324281534143212130321076a982a992a7a297429792b62184a2b38193b25382537632428121303210b3984287a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296 box23069_11_gram42_run0_eq (box23069_11_gram42_run32_eq)

def box23069_11_gram42 : Tree 12 := .close 62 0x8452843254814281824143212130321085ba84ba82baa597a297429792b62184a5b3a2b38193b25382539143a382438295627562b4324281534143212130321076a982a992a7a297429792b62184a2b38193b25382537632428121303210b3984287a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296
private theorem box23069_11_gram42_checked : box23069_11_gram42.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram42_run (by decide +kernel)

private def box23069_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram41_right.bind (run row23069Orientation.signs 12 0xa29792b6b253a253a5b9a9b8b9a895a8b398a398a5979583))).map Grid.toRows)
private def box23069_11_gram43_run0 : Option (Grid 12) := box23069_11_gram43_run0Rows.map Grid.ofRows
private theorem box23069_11_gram43_run0_eq : (box23069_11_gram41_right.bind (run row23069Orientation.signs 12 0xa29792b6b253a253a5b9a9b8b9a895a8b398a398a5979583)) = box23069_11_gram43_run0 := by decide +kernel

private theorem box23069_11_gram43_run : box23069_11_gram41_right.bind (run row23069Orientation.signs 12 0xa29792b6b253a253a5b9a9b8b9a895a8b398a398a5979583) = box23069_11_gram43_run0 :=
  box23069_11_gram43_run0_eq

def box23069_11_gram43 : Tree 12 := .close 12 0xa29792b6b253a253a5b9a9b8b9a895a8b398a398a5979583
private theorem box23069_11_gram43_checked : box23069_11_gram43.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram43_run (by decide +kernel)

def box23069_11_gram41 : Tree 12 := .split 14 0x8193918484bab48784bab48784ba4297b48787a9b4a974a963a943a9 8 9 (123338989606455) box23069_11_gram42 box23069_11_gram43
private theorem box23069_11_gram41_checked : box23069_11_gram41.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram41_run box23069_11_gram41_left_eq box23069_11_gram41_right_eq box23069_11_gram42_checked box23069_11_gram43_checked

private def box23069_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram40_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_11_gram44_run0 : Option (Grid 12) := box23069_11_gram44_run0Rows.map Grid.ofRows
private theorem box23069_11_gram44_run0_eq : (box23069_11_gram40_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_11_gram44_run0 := by decide +kernel

private theorem box23069_11_gram44_run : box23069_11_gram40_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_11_gram44_run0 :=
  box23069_11_gram44_run0_eq

def box23069_11_gram44 : Tree 12 := .close 1 0xa098
private theorem box23069_11_gram44_checked : box23069_11_gram44.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram44_run (by decide +kernel)

def box23069_11_gram40 : Tree 12 := .split 11 0xa597956292b6b25365b2b398b253b9a8a598b398a398 9 10 (87149998887251) box23069_11_gram41 box23069_11_gram44
private theorem box23069_11_gram40_checked : box23069_11_gram40.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram40_run box23069_11_gram40_left_eq box23069_11_gram40_right_eq box23069_11_gram41_checked box23069_11_gram44_checked

private def box23069_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram39_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_11_gram45_run0 : Option (Grid 12) := box23069_11_gram45_run0Rows.map Grid.ofRows
private theorem box23069_11_gram45_run0_eq : (box23069_11_gram39_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_11_gram45_run0 := by decide +kernel

private theorem box23069_11_gram45_run : box23069_11_gram39_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_11_gram45_run0 :=
  box23069_11_gram45_run0_eq

def box23069_11_gram45 : Tree 12 := .close 1 0xa098
private theorem box23069_11_gram45_checked : box23069_11_gram45.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram45_run (by decide +kernel)

def box23069_11_gram39 : Tree 12 := .split 1 0xb9a8 8 9 (130771736696610) box23069_11_gram40 box23069_11_gram45
private theorem box23069_11_gram39_checked : box23069_11_gram39.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram39_run box23069_11_gram39_left_eq box23069_11_gram39_right_eq box23069_11_gram40_checked box23069_11_gram45_checked

private def box23069_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram38_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_11_gram46_run0 : Option (Grid 12) := box23069_11_gram46_run0Rows.map Grid.ofRows
private theorem box23069_11_gram46_run0_eq : (box23069_11_gram38_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_11_gram46_run0 := by decide +kernel

private theorem box23069_11_gram46_run : box23069_11_gram38_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_11_gram46_run0 :=
  box23069_11_gram46_run0_eq

def box23069_11_gram46 : Tree 12 := .close 1 0xa098
private theorem box23069_11_gram46_checked : box23069_11_gram46.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram46_run (by decide +kernel)

def box23069_11_gram38 : Tree 12 := .split 6 0x958398ba86a9a9b8b9a892a7 8 9 (145637230876919) box23069_11_gram39 box23069_11_gram46
private theorem box23069_11_gram38_checked : box23069_11_gram38.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram38_run box23069_11_gram38_left_eq box23069_11_gram38_right_eq box23069_11_gram39_checked box23069_11_gram46_checked

def box23069_11_gram34 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 9 10 (75285104820730) box23069_11_gram35 box23069_11_gram38
theorem box23069_11_gram34_checked : box23069_11_gram34.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram34_run box23069_11_gram34_left_eq box23069_11_gram34_right_eq box23069_11_gram35_checked box23069_11_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
