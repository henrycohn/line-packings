module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1410_left.bind (run row27686Orientation.signs 5 0x849397839830807387a1))).map Grid.toRows)
private def box27686_28_gram1411_run0 : Option (Grid 12) := box27686_28_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1411_run0_eq : (box27686_28_gram1410_left.bind (run row27686Orientation.signs 5 0x849397839830807387a1)) = box27686_28_gram1411_run0 := by decide +kernel

private theorem box27686_28_gram1411_run : box27686_28_gram1410_left.bind (run row27686Orientation.signs 5 0x849397839830807387a1) = box27686_28_gram1411_run0 :=
  box27686_28_gram1411_run0_eq

private def box27686_28_gram1411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1411_run0 0 0 1 7 (-50995752594271) false).map Grid.toRows)
private def box27686_28_gram1411_left : Option (Grid 12) := box27686_28_gram1411_leftRows.map Grid.ofRows
private theorem box27686_28_gram1411_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1411_run0 0 0 1 7 (-50995752594271) false = box27686_28_gram1411_left := by decide +kernel

private def box27686_28_gram1411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1411_run0 0 0 1 7 (-50995752594271) true).map Grid.toRows)
private def box27686_28_gram1411_right : Option (Grid 12) := box27686_28_gram1411_rightRows.map Grid.ofRows
private theorem box27686_28_gram1411_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1411_run0 0 0 1 7 (-50995752594271) true = box27686_28_gram1411_right := by decide +kernel

private def box27686_28_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1411_left.bind (run row27686Orientation.signs 17 0x8174817387a1849081934081847184909180983084a791748173807387a1a4717031))).map Grid.toRows)
private def box27686_28_gram1412_run0 : Option (Grid 12) := box27686_28_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1412_run0_eq : (box27686_28_gram1411_left.bind (run row27686Orientation.signs 17 0x8174817387a1849081934081847184909180983084a791748173807387a1a4717031)) = box27686_28_gram1412_run0 := by decide +kernel

private theorem box27686_28_gram1412_run : box27686_28_gram1411_left.bind (run row27686Orientation.signs 17 0x8174817387a1849081934081847184909180983084a791748173807387a1a4717031) = box27686_28_gram1412_run0 :=
  box27686_28_gram1412_run0_eq

def box27686_28_gram1412 : Tree 12 := .close 17 0x8174817387a1849081934081847184909180983084a791748173807387a1a4717031
private theorem box27686_28_gram1412_checked : box27686_28_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1411_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1412_run (by decide +kernel)

private def box27686_28_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1411_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_28_gram1413_run0 : Option (Grid 12) := box27686_28_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1413_run0_eq : (box27686_28_gram1411_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_28_gram1413_run0 := by decide +kernel

private theorem box27686_28_gram1413_run : box27686_28_gram1411_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_28_gram1413_run0 :=
  box27686_28_gram1413_run0_eq

private def box27686_28_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1413_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1413_left : Option (Grid 12) := box27686_28_gram1413_leftRows.map Grid.ofRows
private theorem box27686_28_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1413_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1413_left := by decide +kernel

private def box27686_28_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1413_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1413_right : Option (Grid 12) := box27686_28_gram1413_rightRows.map Grid.ofRows
private theorem box27686_28_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1413_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1413_right := by decide +kernel

private def box27686_28_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1413_left.bind (run row27686Orientation.signs 6 0x637232707653637270313270))).map Grid.toRows)
private def box27686_28_gram1414_run0 : Option (Grid 12) := box27686_28_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1414_run0_eq : (box27686_28_gram1413_left.bind (run row27686Orientation.signs 6 0x637232707653637270313270)) = box27686_28_gram1414_run0 := by decide +kernel

private theorem box27686_28_gram1414_run : box27686_28_gram1413_left.bind (run row27686Orientation.signs 6 0x637232707653637270313270) = box27686_28_gram1414_run0 :=
  box27686_28_gram1414_run0_eq

private def box27686_28_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1414_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1414_left : Option (Grid 12) := box27686_28_gram1414_leftRows.map Grid.ofRows
private theorem box27686_28_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1414_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1414_left := by decide +kernel

private def box27686_28_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1414_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1414_right : Option (Grid 12) := box27686_28_gram1414_rightRows.map Grid.ofRows
private theorem box27686_28_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1414_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1414_right := by decide +kernel

private def box27686_28_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1414_left.bind (run row27686Orientation.signs 19 0x408184909840978384a140818173807387a184a18490983084a78173807387a175a1a471a451))).map Grid.toRows)
private def box27686_28_gram1415_run0 : Option (Grid 12) := box27686_28_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1415_run0_eq : (box27686_28_gram1414_left.bind (run row27686Orientation.signs 19 0x408184909840978384a140818173807387a184a18490983084a78173807387a175a1a471a451)) = box27686_28_gram1415_run0 := by decide +kernel

private theorem box27686_28_gram1415_run : box27686_28_gram1414_left.bind (run row27686Orientation.signs 19 0x408184909840978384a140818173807387a184a18490983084a78173807387a175a1a471a451) = box27686_28_gram1415_run0 :=
  box27686_28_gram1415_run0_eq

private def box27686_28_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1415_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1415_left : Option (Grid 12) := box27686_28_gram1415_leftRows.map Grid.ofRows
private theorem box27686_28_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1415_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1415_left := by decide +kernel

private def box27686_28_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1415_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1415_right : Option (Grid 12) := box27686_28_gram1415_rightRows.map Grid.ofRows
private theorem box27686_28_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1415_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1415_right := by decide +kernel

private def box27686_28_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1415_left.bind (run row27686Orientation.signs 17 0x81748493817387a1439143714387719491748174978391839173817387a184a1a471))).map Grid.toRows)
private def box27686_28_gram1416_run0 : Option (Grid 12) := box27686_28_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1416_run0_eq : (box27686_28_gram1415_left.bind (run row27686Orientation.signs 17 0x81748493817387a1439143714387719491748174978391839173817387a184a1a471)) = box27686_28_gram1416_run0 := by decide +kernel

private theorem box27686_28_gram1416_run : box27686_28_gram1415_left.bind (run row27686Orientation.signs 17 0x81748493817387a1439143714387719491748174978391839173817387a184a1a471) = box27686_28_gram1416_run0 :=
  box27686_28_gram1416_run0_eq

def box27686_28_gram1416 : Tree 12 := .close 17 0x81748493817387a1439143714387719491748174978391839173817387a184a1a471
private theorem box27686_28_gram1416_checked : box27686_28_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1415_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1416_run (by decide +kernel)

private def box27686_28_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1415_right.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b08385738273527381738073a653765387a184a140815371a45175418490867063703270b3a86087817380737653607287a175a154a1a471a3716371537175417031))).map Grid.toRows)
private def box27686_28_gram1417_run0 : Option (Grid 12) := box27686_28_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1417_run0_eq : (box27686_28_gram1415_right.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b08385738273527381738073a653765387a184a140815371a45175418490867063703270b3a86087817380737653607287a175a154a1a471a3716371537175417031)) = box27686_28_gram1417_run0 := by decide +kernel

private def box27686_28_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1417_run0.bind (run row27686Orientation.signs 30 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b083))).map Grid.toRows)
private def box27686_28_gram1417_run32 : Option (Grid 12) := box27686_28_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1417_run32_eq : (box27686_28_gram1417_run0.bind (run row27686Orientation.signs 30 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b083)) = box27686_28_gram1417_run32 := by decide +kernel

private theorem box27686_28_gram1417_run : box27686_28_gram1415_right.bind (run row27686Orientation.signs 62 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b08385738273527381738073a653765387a184a140815371a45175418490867063703270b3a86087817380737653607287a175a154a1a471a3716371537175417031) = box27686_28_gram1417_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b08385738273527381738073a653765387a184a140815371a45175418490867063703270b3a86087817380737653607287a175a154a1a471a3716371537175417031 box27686_28_gram1417_run0_eq (box27686_28_gram1417_run32_eq)

def box27686_28_gram1417 : Tree 12 := .close 62 0xb490b48080b990b8b09880738072b06284909840608782b6b285b253763287a184a14081b3986387b586763285418490984086406387608764a5b08385738273527381738073a653765387a184a140815371a45175418490867063703270b3a86087817380737653607287a175a154a1a471a3716371537175417031
private theorem box27686_28_gram1417_checked : box27686_28_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1415_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1417_run (by decide +kernel)

def box27686_28_gram1415 : Tree 12 := .split 19 0x408184909840978384a140818173807387a184a18490983084a78173807387a175a1a471a451 1 7 (-39887057426491) box27686_28_gram1416 box27686_28_gram1417
private theorem box27686_28_gram1415_checked : box27686_28_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1414_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1415_run box27686_28_gram1415_left_eq box27686_28_gram1415_right_eq box27686_28_gram1416_checked box27686_28_gram1417_checked

private def box27686_28_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1414_right.bind (run row27686Orientation.signs 4 0x97839830807375a1))).map Grid.toRows)
private def box27686_28_gram1418_run0 : Option (Grid 12) := box27686_28_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1418_run0_eq : (box27686_28_gram1414_right.bind (run row27686Orientation.signs 4 0x97839830807375a1)) = box27686_28_gram1418_run0 := by decide +kernel

private theorem box27686_28_gram1418_run : box27686_28_gram1414_right.bind (run row27686Orientation.signs 4 0x97839830807375a1) = box27686_28_gram1418_run0 :=
  box27686_28_gram1418_run0_eq

private def box27686_28_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1418_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1418_left : Option (Grid 12) := box27686_28_gram1418_leftRows.map Grid.ofRows
private theorem box27686_28_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1418_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1418_left := by decide +kernel

private def box27686_28_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1418_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1418_right : Option (Grid 12) := box27686_28_gram1418_rightRows.map Grid.ofRows
private theorem box27686_28_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1418_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1418_right := by decide +kernel

private def box27686_28_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1418_left.bind (run row27686Orientation.signs 13 0x917497839183817387a198718193817387a19871973191749173))).map Grid.toRows)
private def box27686_28_gram1419_run0 : Option (Grid 12) := box27686_28_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1419_run0_eq : (box27686_28_gram1418_left.bind (run row27686Orientation.signs 13 0x917497839183817387a198718193817387a19871973191749173)) = box27686_28_gram1419_run0 := by decide +kernel

private theorem box27686_28_gram1419_run : box27686_28_gram1418_left.bind (run row27686Orientation.signs 13 0x917497839183817387a198718193817387a19871973191749173) = box27686_28_gram1419_run0 :=
  box27686_28_gram1419_run0_eq

def box27686_28_gram1419 : Tree 12 := .close 13 0x917497839183817387a198718193817387a19871973191749173
private theorem box27686_28_gram1419_checked : box27686_28_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1418_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1419_run (by decide +kernel)

private def box27686_28_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1418_right.bind (run row27686Orientation.signs 16 0x87a184a1847563758573847381737653607287a175a154a1a471537140717031))).map Grid.toRows)
private def box27686_28_gram1420_run0 : Option (Grid 12) := box27686_28_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1420_run0_eq : (box27686_28_gram1418_right.bind (run row27686Orientation.signs 16 0x87a184a1847563758573847381737653607287a175a154a1a471537140717031)) = box27686_28_gram1420_run0 := by decide +kernel

private theorem box27686_28_gram1420_run : box27686_28_gram1418_right.bind (run row27686Orientation.signs 16 0x87a184a1847563758573847381737653607287a175a154a1a471537140717031) = box27686_28_gram1420_run0 :=
  box27686_28_gram1420_run0_eq

private def box27686_28_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1420_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram1420_left : Option (Grid 12) := box27686_28_gram1420_leftRows.map Grid.ofRows
private theorem box27686_28_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1420_run0 0 0 3 7 (73883828969325) false = box27686_28_gram1420_left := by decide +kernel

private def box27686_28_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1420_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram1420_right : Option (Grid 12) := box27686_28_gram1420_rightRows.map Grid.ofRows
private theorem box27686_28_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1420_run0 0 0 3 7 (73883828969325) true = box27686_28_gram1420_right := by decide +kernel

private def box27686_28_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1420_left.bind (run row27686Orientation.signs 32 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b083867385738273a6537632408184906370984063876087527381738073763287a184a140818490637032708640b3a8608764a581738073a65376536072a371537170316370))).map Grid.toRows)
private def box27686_28_gram1421_run0 : Option (Grid 12) := box27686_28_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1421_run0_eq : (box27686_28_gram1420_left.bind (run row27686Orientation.signs 32 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b083867385738273a6537632408184906370984063876087527381738073763287a184a140818490637032708640b3a8608764a581738073a65376536072a371537170316370)) = box27686_28_gram1421_run0 := by decide +kernel

private def box27686_28_gram1421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1421_run0.bind (run row27686Orientation.signs 24 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b08386738573))).map Grid.toRows)
private def box27686_28_gram1421_run32 : Option (Grid 12) := box27686_28_gram1421_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1421_run32_eq : (box27686_28_gram1421_run0.bind (run row27686Orientation.signs 24 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b08386738573)) = box27686_28_gram1421_run32 := by decide +kernel

private theorem box27686_28_gram1421_run : box27686_28_gram1420_left.bind (run row27686Orientation.signs 56 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b083867385738273a6537632408184906370984063876087527381738073763287a184a140818490637032708640b3a8608764a581738073a65376536072a371537170316370) = box27686_28_gram1421_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b083867385738273a6537632408184906370984063876087527381738073763287a184a140818490637032708640b3a8608764a581738073a65376536072a371537170316370 box27686_28_gram1421_run0_eq (box27686_28_gram1421_run32_eq)

def box27686_28_gram1421 : Tree 12 := .close 56 0xb490b480b098807370828072b062608782b6b285b253763287a185a198408640648763876087b58664a5b083867385738273a6537632408184906370984063876087527381738073763287a184a140818490637032708640b3a8608764a581738073a65376536072a371537170316370
private theorem box27686_28_gram1421_checked : box27686_28_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1420_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1421_run (by decide +kernel)

private def box27686_28_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1420_right.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573827381737632637063876087763287a185a18490637032708640b3a9b3a8608764a56375a974a9838573527381738073a65376536072a3715371703163703270))).map Grid.toRows)
private def box27686_28_gram1422_run0 : Option (Grid 12) := box27686_28_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1422_run0_eq : (box27686_28_gram1420_right.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573827381737632637063876087763287a185a18490637032708640b3a9b3a8608764a56375a974a9838573527381738073a65376536072a3715371703163703270)) = box27686_28_gram1422_run0 := by decide +kernel

private def box27686_28_gram1422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1422_run0.bind (run row27686Orientation.signs 22 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573))).map Grid.toRows)
private def box27686_28_gram1422_run32 : Option (Grid 12) := box27686_28_gram1422_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1422_run32_eq : (box27686_28_gram1422_run0.bind (run row27686Orientation.signs 22 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573)) = box27686_28_gram1422_run32 := by decide +kernel

private theorem box27686_28_gram1422_run : box27686_28_gram1420_right.bind (run row27686Orientation.signs 54 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573827381737632637063876087763287a185a18490637032708640b3a9b3a8608764a56375a974a9838573527381738073a65376536072a3715371703163703270) = box27686_28_gram1422_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573827381737632637063876087763287a185a18490637032708640b3a9b3a8608764a56375a974a9838573527381738073a65376536072a3715371703163703270 box27686_28_gram1422_run0_eq (box27686_28_gram1422_run32_eq)

def box27686_28_gram1422 : Tree 12 := .close 54 0xb490b48080b990b8b0988072b0629840608782b6b2858573b253763287a184a140816387b586b08386738573827381737632637063876087763287a185a18490637032708640b3a9b3a8608764a56375a974a9838573527381738073a65376536072a3715371703163703270
private theorem box27686_28_gram1422_checked : box27686_28_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1420_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1422_run (by decide +kernel)

def box27686_28_gram1420 : Tree 12 := .split 16 0x87a184a1847563758573847381737653607287a175a154a1a471537140717031 3 7 (73883828969325) box27686_28_gram1421 box27686_28_gram1422
private theorem box27686_28_gram1420_checked : box27686_28_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1418_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1420_run box27686_28_gram1420_left_eq box27686_28_gram1420_right_eq box27686_28_gram1421_checked box27686_28_gram1422_checked

def box27686_28_gram1418 : Tree 12 := .split 4 0x97839830807375a1 1 7 (-39887057426491) box27686_28_gram1419 box27686_28_gram1420
private theorem box27686_28_gram1418_checked : box27686_28_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1414_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1418_run box27686_28_gram1418_left_eq box27686_28_gram1418_right_eq box27686_28_gram1419_checked box27686_28_gram1420_checked

def box27686_28_gram1414 : Tree 12 := .split 6 0x637232707653637270313270 1 10 (40051258604355) box27686_28_gram1415 box27686_28_gram1418
private theorem box27686_28_gram1414_checked : box27686_28_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1413_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1414_run box27686_28_gram1414_left_eq box27686_28_gram1414_right_eq box27686_28_gram1415_checked box27686_28_gram1418_checked

private def box27686_28_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1413_right.bind (run row27686Orientation.signs 3 0x917370313270))).map Grid.toRows)
private def box27686_28_gram1423_run0 : Option (Grid 12) := box27686_28_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1423_run0_eq : (box27686_28_gram1413_right.bind (run row27686Orientation.signs 3 0x917370313270)) = box27686_28_gram1423_run0 := by decide +kernel

private theorem box27686_28_gram1423_run : box27686_28_gram1413_right.bind (run row27686Orientation.signs 3 0x917370313270) = box27686_28_gram1423_run0 :=
  box27686_28_gram1423_run0_eq

private def box27686_28_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1423_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1423_left : Option (Grid 12) := box27686_28_gram1423_leftRows.map Grid.ofRows
private theorem box27686_28_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1423_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1423_left := by decide +kernel

private def box27686_28_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1423_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1423_right : Option (Grid 12) := box27686_28_gram1423_rightRows.map Grid.ofRows
private theorem box27686_28_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1423_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1423_right := by decide +kernel

private def box27686_28_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1423_left.bind (run row27686Orientation.signs 27 0x978391839840408184909840b08384a1408181738073637287a184a1a4518490b3a884a781738073765387a175a154a1a471a371a451))).map Grid.toRows)
private def box27686_28_gram1424_run0 : Option (Grid 12) := box27686_28_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1424_run0_eq : (box27686_28_gram1423_left.bind (run row27686Orientation.signs 27 0x978391839840408184909840b08384a1408181738073637287a184a1a4518490b3a884a781738073765387a175a154a1a471a371a451)) = box27686_28_gram1424_run0 := by decide +kernel

private theorem box27686_28_gram1424_run : box27686_28_gram1423_left.bind (run row27686Orientation.signs 27 0x978391839840408184909840b08384a1408181738073637287a184a1a4518490b3a884a781738073765387a175a154a1a471a371a451) = box27686_28_gram1424_run0 :=
  box27686_28_gram1424_run0_eq

private def box27686_28_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1424_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1424_left : Option (Grid 12) := box27686_28_gram1424_leftRows.map Grid.ofRows
private theorem box27686_28_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1424_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1424_left := by decide +kernel

private def box27686_28_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1424_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1424_right : Option (Grid 12) := box27686_28_gram1424_rightRows.map Grid.ofRows
private theorem box27686_28_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1424_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1424_right := by decide +kernel

private def box27686_28_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1424_left.bind (run row27686Orientation.signs 11 0x879197417194917481749183817387a184a1a4719741))).map Grid.toRows)
private def box27686_28_gram1425_run0 : Option (Grid 12) := box27686_28_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1425_run0_eq : (box27686_28_gram1424_left.bind (run row27686Orientation.signs 11 0x879197417194917481749183817387a184a1a4719741)) = box27686_28_gram1425_run0 := by decide +kernel

private theorem box27686_28_gram1425_run : box27686_28_gram1424_left.bind (run row27686Orientation.signs 11 0x879197417194917481749183817387a184a1a4719741) = box27686_28_gram1425_run0 :=
  box27686_28_gram1425_run0_eq

def box27686_28_gram1425 : Tree 12 := .close 11 0x879197417194917481749183817387a184a1a4719741
private theorem box27686_28_gram1425_checked : box27686_28_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1424_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1425_run (by decide +kernel)

private def box27686_28_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1424_right.bind (run row27686Orientation.signs 32 0x908498b0b062b2858593b253b5868640b098608764a59574857382735273a65376535371954185417541849063703270b3a8608780737653607287a175a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_28_gram1426_run0 : Option (Grid 12) := box27686_28_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1426_run0_eq : (box27686_28_gram1424_right.bind (run row27686Orientation.signs 32 0x908498b0b062b2858593b253b5868640b098608764a59574857382735273a65376535371954185417541849063703270b3a8608780737653607287a175a1a4715471a371537175417031)) = box27686_28_gram1426_run0 := by decide +kernel

private def box27686_28_gram1426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1426_run0.bind (run row27686Orientation.signs 5 0x908498b0b062b2858593))).map Grid.toRows)
private def box27686_28_gram1426_run32 : Option (Grid 12) := box27686_28_gram1426_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1426_run32_eq : (box27686_28_gram1426_run0.bind (run row27686Orientation.signs 5 0x908498b0b062b2858593)) = box27686_28_gram1426_run32 := by decide +kernel

private theorem box27686_28_gram1426_run : box27686_28_gram1424_right.bind (run row27686Orientation.signs 37 0x908498b0b062b2858593b253b5868640b098608764a59574857382735273a65376535371954185417541849063703270b3a8608780737653607287a175a1a4715471a371537175417031) = box27686_28_gram1426_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x908498b0b062b2858593b253b5868640b098608764a59574857382735273a65376535371954185417541849063703270b3a8608780737653607287a175a1a4715471a371537175417031 box27686_28_gram1426_run0_eq (box27686_28_gram1426_run32_eq)

def box27686_28_gram1426 : Tree 12 := .close 37 0x908498b0b062b2858593b253b5868640b098608764a59574857382735273a65376535371954185417541849063703270b3a8608780737653607287a175a1a4715471a371537175417031
private theorem box27686_28_gram1426_checked : box27686_28_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1424_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1426_run (by decide +kernel)

def box27686_28_gram1424 : Tree 12 := .split 27 0x978391839840408184909840b08384a1408181738073637287a184a1a4518490b3a884a781738073765387a175a154a1a471a371a451 1 7 (-39887057426491) box27686_28_gram1425 box27686_28_gram1426
private theorem box27686_28_gram1424_checked : box27686_28_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1423_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1424_run box27686_28_gram1424_left_eq box27686_28_gram1424_right_eq box27686_28_gram1425_checked box27686_28_gram1426_checked

private def box27686_28_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1423_right.bind (run row27686Orientation.signs 9 0x9783847381736372983080737653637287a1))).map Grid.toRows)
private def box27686_28_gram1427_run0 : Option (Grid 12) := box27686_28_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1427_run0_eq : (box27686_28_gram1423_right.bind (run row27686Orientation.signs 9 0x9783847381736372983080737653637287a1)) = box27686_28_gram1427_run0 := by decide +kernel

private theorem box27686_28_gram1427_run : box27686_28_gram1423_right.bind (run row27686Orientation.signs 9 0x9783847381736372983080737653637287a1) = box27686_28_gram1427_run0 :=
  box27686_28_gram1427_run0_eq

private def box27686_28_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1427_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1427_left : Option (Grid 12) := box27686_28_gram1427_leftRows.map Grid.ofRows
private theorem box27686_28_gram1427_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1427_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1427_left := by decide +kernel

private def box27686_28_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1427_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1427_right : Option (Grid 12) := box27686_28_gram1427_rightRows.map Grid.ofRows
private theorem box27686_28_gram1427_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1427_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1427_right := by decide +kernel

private def box27686_28_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1427_left.bind (run row27686Orientation.signs 16 0x8174817387a1849098408193408190318490917491839173817387a184a1a471))).map Grid.toRows)
private def box27686_28_gram1428_run0 : Option (Grid 12) := box27686_28_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1428_run0_eq : (box27686_28_gram1427_left.bind (run row27686Orientation.signs 16 0x8174817387a1849098408193408190318490917491839173817387a184a1a471)) = box27686_28_gram1428_run0 := by decide +kernel

private theorem box27686_28_gram1428_run : box27686_28_gram1427_left.bind (run row27686Orientation.signs 16 0x8174817387a1849098408193408190318490917491839173817387a184a1a471) = box27686_28_gram1428_run0 :=
  box27686_28_gram1428_run0_eq

def box27686_28_gram1428 : Tree 12 := .close 16 0x8174817387a1849098408193408190318490917491839173817387a184a1a471
private theorem box27686_28_gram1428_checked : box27686_28_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1427_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1428_run (by decide +kernel)

private def box27686_28_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1427_right.bind (run row27686Orientation.signs 12 0x917384a1547163756175847387a175a1a471437140717031))).map Grid.toRows)
private def box27686_28_gram1429_run0 : Option (Grid 12) := box27686_28_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1429_run0_eq : (box27686_28_gram1427_right.bind (run row27686Orientation.signs 12 0x917384a1547163756175847387a175a1a471437140717031)) = box27686_28_gram1429_run0 := by decide +kernel

private theorem box27686_28_gram1429_run : box27686_28_gram1427_right.bind (run row27686Orientation.signs 12 0x917384a1547163756175847387a175a1a471437140717031) = box27686_28_gram1429_run0 :=
  box27686_28_gram1429_run0_eq

private def box27686_28_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1429_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram1429_left : Option (Grid 12) := box27686_28_gram1429_leftRows.map Grid.ofRows
private theorem box27686_28_gram1429_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1429_run0 0 0 3 7 (85645644171039) false = box27686_28_gram1429_left := by decide +kernel

private def box27686_28_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1429_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram1429_right : Option (Grid 12) := box27686_28_gram1429_rightRows.map Grid.ofRows
private theorem box27686_28_gram1429_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1429_run0 0 0 3 7 (85645644171039) true = box27686_28_gram1429_right := by decide +kernel

private def box27686_28_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1429_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5b0838573827381738073a653763287a184a14081a6718490637086409830608764a5527381738073a653763287a163703270b3a8817376536072a37153717031))).map Grid.toRows)
private def box27686_28_gram1430_run0 : Option (Grid 12) := box27686_28_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1430_run0_eq : (box27686_28_gram1429_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5b0838573827381738073a653763287a184a14081a6718490637086409830608764a5527381738073a653763287a163703270b3a8817376536072a37153717031)) = box27686_28_gram1430_run0 := by decide +kernel

private def box27686_28_gram1430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1430_run0.bind (run row27686Orientation.signs 24 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5))).map Grid.toRows)
private def box27686_28_gram1430_run32 : Option (Grid 12) := box27686_28_gram1430_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1430_run32_eq : (box27686_28_gram1430_run0.bind (run row27686Orientation.signs 24 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5)) = box27686_28_gram1430_run32 := by decide +kernel

private theorem box27686_28_gram1430_run : box27686_28_gram1429_left.bind (run row27686Orientation.signs 56 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5b0838573827381738073a653763287a184a14081a6718490637086409830608764a5527381738073a653763287a163703270b3a8817376536072a37153717031) = box27686_28_gram1430_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5b0838573827381738073a653763287a184a14081a6718490637086409830608764a5527381738073a653763287a163703270b3a8817376536072a37153717031 box27686_28_gram1430_run0_eq (box27686_28_gram1430_run32_eq)

def box27686_28_gram1430 : Tree 12 := .close 56 0xb490b48080b990b8b0988073b06298406087b285b25376326387b586763287a185a184a14081849086406387608764a5b0838573827381738073a653763287a184a14081a6718490637086409830608764a5527381738073a653763287a163703270b3a8817376536072a37153717031
private theorem box27686_28_gram1430_checked : box27686_28_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1429_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1430_run (by decide +kernel)

private def box27686_28_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1429_right.bind (run row27686Orientation.signs 32 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031849063708640608764a59183b0835273817361738073a653763287a184a14081a67185718490637032709830b3a881738073607376536072a371637153717031))).map Grid.toRows)
private def box27686_28_gram1431_run0 : Option (Grid 12) := box27686_28_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1431_run0_eq : (box27686_28_gram1429_right.bind (run row27686Orientation.signs 32 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031849063708640608764a59183b0835273817361738073a653763287a184a14081a67185718490637032709830b3a881738073607376536072a371637153717031)) = box27686_28_gram1431_run0 := by decide +kernel

private def box27686_28_gram1431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1431_run0.bind (run row27686Orientation.signs 32 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031))).map Grid.toRows)
private def box27686_28_gram1431_run32 : Option (Grid 12) := box27686_28_gram1431_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1431_run32_eq : (box27686_28_gram1431_run0.bind (run row27686Orientation.signs 32 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031)) = box27686_28_gram1431_run32 := by decide +kernel

private def box27686_28_gram1431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1431_run32.bind (run row27686Orientation.signs 24 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a14081))).map Grid.toRows)
private def box27686_28_gram1431_run64 : Option (Grid 12) := box27686_28_gram1431_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1431_run64_eq : (box27686_28_gram1431_run32.bind (run row27686Orientation.signs 24 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a14081)) = box27686_28_gram1431_run64 := by decide +kernel

private theorem box27686_28_gram1431_run : box27686_28_gram1429_right.bind (run row27686Orientation.signs 88 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031849063708640608764a59183b0835273817361738073a653763287a184a14081a67185718490637032709830b3a881738073607376536072a371637153717031) = box27686_28_gram1431_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031849063708640608764a59183b0835273817361738073a653763287a184a14081a67185718490637032709830b3a881738073607376536072a371637153717031 box27686_28_gram1431_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031 box27686_28_gram1431_run32_eq (box27686_28_gram1431_run64_eq))

def box27686_28_gram1431 : Tree 12 := .close 88 0x98b0b09880737082b062608782b6b285763287a185a1983186406387608782b68573827381738073b253763287a1408184906490864096b863876087b58685738173763287a185a184a14081983190318490864063a8608764a5918381738073a653763287a184a14081a67198319031849063708640608764a59183b0835273817361738073a653763287a184a14081a67185718490637032709830b3a881738073607376536072a371637153717031
private theorem box27686_28_gram1431_checked : box27686_28_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1429_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1431_run (by decide +kernel)

def box27686_28_gram1429 : Tree 12 := .split 12 0x917384a1547163756175847387a175a1a471437140717031 3 7 (85645644171039) box27686_28_gram1430 box27686_28_gram1431
private theorem box27686_28_gram1429_checked : box27686_28_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1427_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1429_run box27686_28_gram1429_left_eq box27686_28_gram1429_right_eq box27686_28_gram1430_checked box27686_28_gram1431_checked

def box27686_28_gram1427 : Tree 12 := .split 9 0x9783847381736372983080737653637287a1 1 7 (-39887057426491) box27686_28_gram1428 box27686_28_gram1429
private theorem box27686_28_gram1427_checked : box27686_28_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1423_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1427_run box27686_28_gram1427_left_eq box27686_28_gram1427_right_eq box27686_28_gram1428_checked box27686_28_gram1429_checked

def box27686_28_gram1423 : Tree 12 := .split 3 0x917370313270 1 10 (40051258604355) box27686_28_gram1424 box27686_28_gram1427
private theorem box27686_28_gram1423_checked : box27686_28_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1413_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1423_run box27686_28_gram1423_left_eq box27686_28_gram1423_right_eq box27686_28_gram1424_checked box27686_28_gram1427_checked

def box27686_28_gram1413 : Tree 12 := .split 2 0x75a17031 3 7 (79764736570182) box27686_28_gram1414 box27686_28_gram1423
private theorem box27686_28_gram1413_checked : box27686_28_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1411_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1413_run box27686_28_gram1413_left_eq box27686_28_gram1413_right_eq box27686_28_gram1414_checked box27686_28_gram1423_checked

def box27686_28_gram1411 : Tree 12 := .split 5 0x849397839830807387a1 1 7 (-50995752594271) box27686_28_gram1412 box27686_28_gram1413
theorem box27686_28_gram1411_checked : box27686_28_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1410_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1411_run box27686_28_gram1411_left_eq box27686_28_gram1411_right_eq box27686_28_gram1412_checked box27686_28_gram1413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
