module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram215_left.bind (run row27686Orientation.signs 4 0x3270437575a37031))).map Grid.toRows)
private def box27686_5_gram216_run0 : Option (Grid 12) := box27686_5_gram216_run0Rows.map Grid.ofRows
private theorem box27686_5_gram216_run0_eq : (box27686_5_gram215_left.bind (run row27686Orientation.signs 4 0x3270437575a37031)) = box27686_5_gram216_run0 := by decide +kernel

private theorem box27686_5_gram216_run : box27686_5_gram215_left.bind (run row27686Orientation.signs 4 0x3270437575a37031) = box27686_5_gram216_run0 :=
  box27686_5_gram216_run0_eq

private def box27686_5_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram216_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram216_left : Option (Grid 12) := box27686_5_gram216_leftRows.map Grid.ofRows
private theorem box27686_5_gram216_left_eq : splitChild? row27686Orientation.signs box27686_5_gram216_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram216_left := by decide +kernel

private def box27686_5_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram216_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram216_right : Option (Grid 12) := box27686_5_gram216_rightRows.map Grid.ofRows
private theorem box27686_5_gram216_right_eq : splitChild? row27686Orientation.signs box27686_5_gram216_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram216_right := by decide +kernel

private def box27686_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram216_left.bind (run row27686Orientation.signs 12 0x917380919740914097417031403132709143437173417031))).map Grid.toRows)
private def box27686_5_gram217_run0 : Option (Grid 12) := box27686_5_gram217_run0Rows.map Grid.ofRows
private theorem box27686_5_gram217_run0_eq : (box27686_5_gram216_left.bind (run row27686Orientation.signs 12 0x917380919740914097417031403132709143437173417031)) = box27686_5_gram217_run0 := by decide +kernel

private theorem box27686_5_gram217_run : box27686_5_gram216_left.bind (run row27686Orientation.signs 12 0x917380919740914097417031403132709143437173417031) = box27686_5_gram217_run0 :=
  box27686_5_gram217_run0_eq

private def box27686_5_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram217_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram217_left : Option (Grid 12) := box27686_5_gram217_leftRows.map Grid.ofRows
private theorem box27686_5_gram217_left_eq : splitChild? row27686Orientation.signs box27686_5_gram217_run0 0 0 1 10 (134169114948800) false = box27686_5_gram217_left := by decide +kernel

private def box27686_5_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram217_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram217_right : Option (Grid 12) := box27686_5_gram217_rightRows.map Grid.ofRows
private theorem box27686_5_gram217_right_eq : splitChild? row27686Orientation.signs box27686_5_gram217_run0 0 0 1 10 (134169114948800) true = box27686_5_gram217_right := by decide +kernel

private def box27686_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram217_left.bind (run row27686Orientation.signs 14 0x984084939840847187a380a3879384939871a341a04187a3a471a371))).map Grid.toRows)
private def box27686_5_gram218_run0 : Option (Grid 12) := box27686_5_gram218_run0Rows.map Grid.ofRows
private theorem box27686_5_gram218_run0_eq : (box27686_5_gram217_left.bind (run row27686Orientation.signs 14 0x984084939840847187a380a3879384939871a341a04187a3a471a371)) = box27686_5_gram218_run0 := by decide +kernel

private theorem box27686_5_gram218_run : box27686_5_gram217_left.bind (run row27686Orientation.signs 14 0x984084939840847187a380a3879384939871a341a04187a3a471a371) = box27686_5_gram218_run0 :=
  box27686_5_gram218_run0_eq

private def box27686_5_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram218_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram218_left : Option (Grid 12) := box27686_5_gram218_leftRows.map Grid.ofRows
private theorem box27686_5_gram218_left_eq : splitChild? row27686Orientation.signs box27686_5_gram218_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram218_left := by decide +kernel

private def box27686_5_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram218_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram218_right : Option (Grid 12) := box27686_5_gram218_rightRows.map Grid.ofRows
private theorem box27686_5_gram218_right_eq : splitChild? row27686Orientation.signs box27686_5_gram218_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram218_right := by decide +kernel

private def box27686_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram218_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a983a083a471a37143717341))).map Grid.toRows)
private def box27686_5_gram219_run0 : Option (Grid 12) := box27686_5_gram219_run0Rows.map Grid.ofRows
private theorem box27686_5_gram219_run0_eq : (box27686_5_gram218_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a983a083a471a37143717341)) = box27686_5_gram219_run0 := by decide +kernel

private theorem box27686_5_gram219_run : box27686_5_gram218_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a983a083a471a37143717341) = box27686_5_gram219_run0 :=
  box27686_5_gram219_run0_eq

def box27686_5_gram219 : Tree 12 := .close 11 0x40a880a4a09480a38493a983a083a471a37143717341
private theorem box27686_5_gram219_checked : box27686_5_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram219_run (by decide +kernel)

private def box27686_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram218_right.bind (run row27686Orientation.signs 26 0xa983a371a94073a8a387a094a08487938493a98398718471a04180414031974087a380a38493a0739871a471a371437173417031))).map Grid.toRows)
private def box27686_5_gram220_run0 : Option (Grid 12) := box27686_5_gram220_run0Rows.map Grid.ofRows
private theorem box27686_5_gram220_run0_eq : (box27686_5_gram218_right.bind (run row27686Orientation.signs 26 0xa983a371a94073a8a387a094a08487938493a98398718471a04180414031974087a380a38493a0739871a471a371437173417031)) = box27686_5_gram220_run0 := by decide +kernel

private theorem box27686_5_gram220_run : box27686_5_gram218_right.bind (run row27686Orientation.signs 26 0xa983a371a94073a8a387a094a08487938493a98398718471a04180414031974087a380a38493a0739871a471a371437173417031) = box27686_5_gram220_run0 :=
  box27686_5_gram220_run0_eq

def box27686_5_gram220 : Tree 12 := .close 26 0xa983a371a94073a8a387a094a08487938493a98398718471a04180414031974087a380a38493a0739871a471a371437173417031
private theorem box27686_5_gram220_checked : box27686_5_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram220_run (by decide +kernel)

def box27686_5_gram218 : Tree 12 := .split 14 0x984084939840847187a380a3879384939871a341a04187a3a471a371 1 7 (-98805576993545) box27686_5_gram219 box27686_5_gram220
private theorem box27686_5_gram218_checked : box27686_5_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram218_run box27686_5_gram218_left_eq box27686_5_gram218_right_eq box27686_5_gram219_checked box27686_5_gram220_checked

private def box27686_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram217_right.bind (run row27686Orientation.signs 3 0x987187a3a371))).map Grid.toRows)
private def box27686_5_gram221_run0 : Option (Grid 12) := box27686_5_gram221_run0Rows.map Grid.ofRows
private theorem box27686_5_gram221_run0_eq : (box27686_5_gram217_right.bind (run row27686Orientation.signs 3 0x987187a3a371)) = box27686_5_gram221_run0 := by decide +kernel

private theorem box27686_5_gram221_run : box27686_5_gram217_right.bind (run row27686Orientation.signs 3 0x987187a3a371) = box27686_5_gram221_run0 :=
  box27686_5_gram221_run0_eq

private def box27686_5_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram221_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram221_left : Option (Grid 12) := box27686_5_gram221_leftRows.map Grid.ofRows
private theorem box27686_5_gram221_left_eq : splitChild? row27686Orientation.signs box27686_5_gram221_run0 0 0 1 10 (145956960933885) false = box27686_5_gram221_left := by decide +kernel

private def box27686_5_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram221_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram221_right : Option (Grid 12) := box27686_5_gram221_rightRows.map Grid.ofRows
private theorem box27686_5_gram221_right_eq : splitChild? row27686Orientation.signs box27686_5_gram221_run0 0 0 1 10 (145956960933885) true = box27686_5_gram221_right := by decide +kernel

private def box27686_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram221_left.bind (run row27686Orientation.signs 12 0x984087a380a38471a0518741a341a0415041849354a1a471))).map Grid.toRows)
private def box27686_5_gram222_run0 : Option (Grid 12) := box27686_5_gram222_run0Rows.map Grid.ofRows
private theorem box27686_5_gram222_run0_eq : (box27686_5_gram221_left.bind (run row27686Orientation.signs 12 0x984087a380a38471a0518741a341a0415041849354a1a471)) = box27686_5_gram222_run0 := by decide +kernel

private theorem box27686_5_gram222_run : box27686_5_gram221_left.bind (run row27686Orientation.signs 12 0x984087a380a38471a0518741a341a0415041849354a1a471) = box27686_5_gram222_run0 :=
  box27686_5_gram222_run0_eq

private def box27686_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram222_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram222_left : Option (Grid 12) := box27686_5_gram222_leftRows.map Grid.ofRows
private theorem box27686_5_gram222_left_eq : splitChild? row27686Orientation.signs box27686_5_gram222_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram222_left := by decide +kernel

private def box27686_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram222_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram222_right : Option (Grid 12) := box27686_5_gram222_rightRows.map Grid.ofRows
private theorem box27686_5_gram222_right_eq : splitChild? row27686Orientation.signs box27686_5_gram222_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram222_right := by decide +kernel

private def box27686_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram222_left.bind (run row27686Orientation.signs 15 0xa983a341a490a940a094a08480a38493a9839043a4718471a37143717341))).map Grid.toRows)
private def box27686_5_gram223_run0 : Option (Grid 12) := box27686_5_gram223_run0Rows.map Grid.ofRows
private theorem box27686_5_gram223_run0_eq : (box27686_5_gram222_left.bind (run row27686Orientation.signs 15 0xa983a341a490a940a094a08480a38493a9839043a4718471a37143717341)) = box27686_5_gram223_run0 := by decide +kernel

private theorem box27686_5_gram223_run : box27686_5_gram222_left.bind (run row27686Orientation.signs 15 0xa983a341a490a940a094a08480a38493a9839043a4718471a37143717341) = box27686_5_gram223_run0 :=
  box27686_5_gram223_run0_eq

def box27686_5_gram223 : Tree 12 := .close 15 0xa983a341a490a940a094a08480a38493a9839043a4718471a37143717341
private theorem box27686_5_gram223_checked : box27686_5_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram222_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram223_run (by decide +kernel)

private def box27686_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram222_right.bind (run row27686Orientation.signs 32 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7b79497a3a9839873a27392735273817321736052a0518741a341a041503140313270a94087a38493a9835273a073904375a1a471a37153714371734197317031))).map Grid.toRows)
private def box27686_5_gram224_run0 : Option (Grid 12) := box27686_5_gram224_run0Rows.map Grid.ofRows
private theorem box27686_5_gram224_run0_eq : (box27686_5_gram222_right.bind (run row27686Orientation.signs 32 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7b79497a3a9839873a27392735273817321736052a0518741a341a041503140313270a94087a38493a9835273a073904375a1a471a37153714371734197317031)) = box27686_5_gram224_run0 := by decide +kernel

private def box27686_5_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram224_run0.bind (run row27686Orientation.signs 18 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7))).map Grid.toRows)
private def box27686_5_gram224_run32 : Option (Grid 12) := box27686_5_gram224_run32Rows.map Grid.ofRows
private theorem box27686_5_gram224_run32_eq : (box27686_5_gram224_run0.bind (run row27686Orientation.signs 18 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7)) = box27686_5_gram224_run32 := by decide +kernel

private theorem box27686_5_gram224_run : box27686_5_gram222_right.bind (run row27686Orientation.signs 50 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7b79497a3a9839873a27392735273817321736052a0518741a341a041503140313270a94087a38493a9835273a073904375a1a471a37153714371734197317031) = box27686_5_gram224_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7b79497a3a9839873a27392735273817321736052a0518741a341a041503140313270a94087a38493a9835273a073904375a1a471a37153714371734197317031 box27686_5_gram224_run0_eq (box27686_5_gram224_run32_eq)

def box27686_5_gram224 : Tree 12 := .close 50 0xb783b763b75376537692967263525371874192a0a94097406320321063b9b3a9b39884a7b79497a3a9839873a27392735273817321736052a0518741a341a041503140313270a94087a38493a9835273a073904375a1a471a37153714371734197317031
private theorem box27686_5_gram224_checked : box27686_5_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram224_run (by decide +kernel)

def box27686_5_gram222 : Tree 12 := .split 12 0x984087a380a38471a0518741a341a0415041849354a1a471 1 7 (-98805576993545) box27686_5_gram223 box27686_5_gram224
private theorem box27686_5_gram222_checked : box27686_5_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram221_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram222_run box27686_5_gram222_left_eq box27686_5_gram222_right_eq box27686_5_gram223_checked box27686_5_gram224_checked

private def box27686_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram221_right.bind (run row27686Orientation.signs 10 0x984087a380a384718741a341a041849375a1a471))).map Grid.toRows)
private def box27686_5_gram225_run0 : Option (Grid 12) := box27686_5_gram225_run0Rows.map Grid.ofRows
private theorem box27686_5_gram225_run0_eq : (box27686_5_gram221_right.bind (run row27686Orientation.signs 10 0x984087a380a384718741a341a041849375a1a471)) = box27686_5_gram225_run0 := by decide +kernel

private theorem box27686_5_gram225_run : box27686_5_gram221_right.bind (run row27686Orientation.signs 10 0x984087a380a384718741a341a041849375a1a471) = box27686_5_gram225_run0 :=
  box27686_5_gram225_run0_eq

private def box27686_5_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram225_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram225_left : Option (Grid 12) := box27686_5_gram225_leftRows.map Grid.ofRows
private theorem box27686_5_gram225_left_eq : splitChild? row27686Orientation.signs box27686_5_gram225_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram225_left := by decide +kernel

private def box27686_5_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram225_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram225_right : Option (Grid 12) := box27686_5_gram225_rightRows.map Grid.ofRows
private theorem box27686_5_gram225_right_eq : splitChild? row27686Orientation.signs box27686_5_gram225_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram225_right := by decide +kernel

private def box27686_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram225_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a273527353713270b398b794b783978398738741a3417031974087a375a1a471a37173417031))).map Grid.toRows)
private def box27686_5_gram226_run0 : Option (Grid 12) := box27686_5_gram226_run0Rows.map Grid.ofRows
private theorem box27686_5_gram226_run0_eq : (box27686_5_gram225_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a273527353713270b398b794b783978398738741a3417031974087a375a1a471a37173417031)) = box27686_5_gram226_run0 := by decide +kernel

private theorem box27686_5_gram226_run : box27686_5_gram225_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a273527353713270b398b794b783978398738741a3417031974087a375a1a471a37173417031) = box27686_5_gram226_run0 :=
  box27686_5_gram226_run0_eq

def box27686_5_gram226 : Tree 12 := .close 22 0x52b6b2a3b573a273527353713270b398b794b783978398738741a3417031974087a375a1a471a37173417031
private theorem box27686_5_gram226_checked : box27686_5_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram226_run (by decide +kernel)

private def box27686_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram225_right.bind (run row27686Orientation.signs 32 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273527332a09740b398b7839873a273a0518741a041504170315031403132709740b398b79487a3849398739143904375a154a1a471a37153714371734197317031))).map Grid.toRows)
private def box27686_5_gram227_run0 : Option (Grid 12) := box27686_5_gram227_run0Rows.map Grid.ofRows
private theorem box27686_5_gram227_run0_eq : (box27686_5_gram225_right.bind (run row27686Orientation.signs 32 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273527332a09740b398b7839873a273a0518741a041504170315031403132709740b398b79487a3849398739143904375a154a1a471a37153714371734197317031)) = box27686_5_gram227_run0 := by decide +kernel

private def box27686_5_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram227_run0.bind (run row27686Orientation.signs 18 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273))).map Grid.toRows)
private def box27686_5_gram227_run32 : Option (Grid 12) := box27686_5_gram227_run32Rows.map Grid.ofRows
private theorem box27686_5_gram227_run32_eq : (box27686_5_gram227_run0.bind (run row27686Orientation.signs 18 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273)) = box27686_5_gram227_run32 := by decide +kernel

private theorem box27686_5_gram227_run : box27686_5_gram225_right.bind (run row27686Orientation.signs 50 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273527332a09740b398b7839873a273a0518741a041504170315031403132709740b398b79487a3849398739143904375a154a1a471a37153714371734197317031) = box27686_5_gram227_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273527332a09740b398b7839873a273a0518741a041504170315031403132709740b398b79487a3849398739143904375a154a1a471a37153714371734197317031 box27686_5_gram227_run0_eq (box27686_5_gram227_run32_eq)

def box27686_5_gram227 : Tree 12 := .close 50 0xb783b753b562b352b732b5327532b78132a0b398b19852b6b265b2a3b1939873b573a273527332a09740b398b7839873a273a0518741a041504170315031403132709740b398b79487a3849398739143904375a154a1a471a37153714371734197317031
private theorem box27686_5_gram227_checked : box27686_5_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram227_run (by decide +kernel)

def box27686_5_gram225 : Tree 12 := .split 10 0x984087a380a384718741a341a041849375a1a471 1 7 (-98805576993545) box27686_5_gram226 box27686_5_gram227
private theorem box27686_5_gram225_checked : box27686_5_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram221_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram225_run box27686_5_gram225_left_eq box27686_5_gram225_right_eq box27686_5_gram226_checked box27686_5_gram227_checked

def box27686_5_gram221 : Tree 12 := .split 3 0x987187a3a371 1 10 (145956960933885) box27686_5_gram222 box27686_5_gram225
private theorem box27686_5_gram221_checked : box27686_5_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram221_run box27686_5_gram221_left_eq box27686_5_gram221_right_eq box27686_5_gram222_checked box27686_5_gram225_checked

def box27686_5_gram217 : Tree 12 := .split 12 0x917380919740914097417031403132709143437173417031 1 10 (134169114948800) box27686_5_gram218 box27686_5_gram221
private theorem box27686_5_gram217_checked : box27686_5_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram217_run box27686_5_gram217_left_eq box27686_5_gram217_right_eq box27686_5_gram218_checked box27686_5_gram221_checked

private def box27686_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram216_right.bind (run row27686Orientation.signs 21 0x217321303210849321739741983197315031914032102173403192302130a9749143a471537143719731))).map Grid.toRows)
private def box27686_5_gram228_run0 : Option (Grid 12) := box27686_5_gram228_run0Rows.map Grid.ofRows
private theorem box27686_5_gram228_run0_eq : (box27686_5_gram216_right.bind (run row27686Orientation.signs 21 0x217321303210849321739741983197315031914032102173403192302130a9749143a471537143719731)) = box27686_5_gram228_run0 := by decide +kernel

private theorem box27686_5_gram228_run : box27686_5_gram216_right.bind (run row27686Orientation.signs 21 0x217321303210849321739741983197315031914032102173403192302130a9749143a471537143719731) = box27686_5_gram228_run0 :=
  box27686_5_gram228_run0_eq

private def box27686_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram228_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram228_left : Option (Grid 12) := box27686_5_gram228_leftRows.map Grid.ofRows
private theorem box27686_5_gram228_left_eq : splitChild? row27686Orientation.signs box27686_5_gram228_run0 0 0 1 10 (134169114948800) false = box27686_5_gram228_left := by decide +kernel

private def box27686_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram228_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram228_right : Option (Grid 12) := box27686_5_gram228_rightRows.map Grid.ofRows
private theorem box27686_5_gram228_right_eq : splitChild? row27686Orientation.signs box27686_5_gram228_run0 0 0 1 10 (134169114948800) true = box27686_5_gram228_right := by decide +kernel

private def box27686_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram228_left.bind (run row27686Orientation.signs 14 0x213063203210217360525371504132105273217375a1a47121303210))).map Grid.toRows)
private def box27686_5_gram229_run0 : Option (Grid 12) := box27686_5_gram229_run0Rows.map Grid.ofRows
private theorem box27686_5_gram229_run0_eq : (box27686_5_gram228_left.bind (run row27686Orientation.signs 14 0x213063203210217360525371504132105273217375a1a47121303210)) = box27686_5_gram229_run0 := by decide +kernel

private theorem box27686_5_gram229_run : box27686_5_gram228_left.bind (run row27686Orientation.signs 14 0x213063203210217360525371504132105273217375a1a47121303210) = box27686_5_gram229_run0 :=
  box27686_5_gram229_run0_eq

private def box27686_5_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram229_run0 0 0 3 7 (-24814362619218) false).map Grid.toRows)
private def box27686_5_gram229_left : Option (Grid 12) := box27686_5_gram229_leftRows.map Grid.ofRows
private theorem box27686_5_gram229_left_eq : splitChild? row27686Orientation.signs box27686_5_gram229_run0 0 0 3 7 (-24814362619218) false = box27686_5_gram229_left := by decide +kernel

private def box27686_5_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram229_run0 0 0 3 7 (-24814362619218) true).map Grid.toRows)
private def box27686_5_gram229_right : Option (Grid 12) := box27686_5_gram229_rightRows.map Grid.ofRows
private theorem box27686_5_gram229_right_eq : splitChild? row27686Orientation.signs box27686_5_gram229_run0 0 0 3 7 (-24814362619218) true = box27686_5_gram229_right := by decide +kernel

private def box27686_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram229_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_5_gram230_run0 : Option (Grid 12) := box27686_5_gram230_run0Rows.map Grid.ofRows
private theorem box27686_5_gram230_run0_eq : (box27686_5_gram229_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_5_gram230_run0 := by decide +kernel

private theorem box27686_5_gram230_run : box27686_5_gram229_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_5_gram230_run0 :=
  box27686_5_gram230_run0_eq

def box27686_5_gram230 : Tree 12 := .close 1 0x3174
private theorem box27686_5_gram230_checked : box27686_5_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram229_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram230_run (by decide +kernel)

private def box27686_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram229_right.bind (run row27686Orientation.signs 30 0x61a5217376a27032a621a0212130321061a5a273217332102173213032102173a62121303210a2732173635261522130321087a352732173a073a371))).map Grid.toRows)
private def box27686_5_gram231_run0 : Option (Grid 12) := box27686_5_gram231_run0Rows.map Grid.ofRows
private theorem box27686_5_gram231_run0_eq : (box27686_5_gram229_right.bind (run row27686Orientation.signs 30 0x61a5217376a27032a621a0212130321061a5a273217332102173213032102173a62121303210a2732173635261522130321087a352732173a073a371)) = box27686_5_gram231_run0 := by decide +kernel

private theorem box27686_5_gram231_run : box27686_5_gram229_right.bind (run row27686Orientation.signs 30 0x61a5217376a27032a621a0212130321061a5a273217332102173213032102173a62121303210a2732173635261522130321087a352732173a073a371) = box27686_5_gram231_run0 :=
  box27686_5_gram231_run0_eq

private def box27686_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram231_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram231_left : Option (Grid 12) := box27686_5_gram231_leftRows.map Grid.ofRows
private theorem box27686_5_gram231_left_eq : splitChild? row27686Orientation.signs box27686_5_gram231_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram231_left := by decide +kernel

private def box27686_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram231_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram231_right : Option (Grid 12) := box27686_5_gram231_rightRows.map Grid.ofRows
private theorem box27686_5_gram231_right_eq : splitChild? row27686Orientation.signs box27686_5_gram231_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram231_right := by decide +kernel

private def box27686_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram231_left.bind (run row27686Orientation.signs 29 0x7693967376926372976276919731632197409140961061a592a3a983a2739143904376329871a3714371974197317031a6216021a94021303210))).map Grid.toRows)
private def box27686_5_gram232_run0 : Option (Grid 12) := box27686_5_gram232_run0Rows.map Grid.ofRows
private theorem box27686_5_gram232_run0_eq : (box27686_5_gram231_left.bind (run row27686Orientation.signs 29 0x7693967376926372976276919731632197409140961061a592a3a983a2739143904376329871a3714371974197317031a6216021a94021303210)) = box27686_5_gram232_run0 := by decide +kernel

private theorem box27686_5_gram232_run : box27686_5_gram231_left.bind (run row27686Orientation.signs 29 0x7693967376926372976276919731632197409140961061a592a3a983a2739143904376329871a3714371974197317031a6216021a94021303210) = box27686_5_gram232_run0 :=
  box27686_5_gram232_run0_eq

def box27686_5_gram232 : Tree 12 := .close 29 0x7693967376926372976276919731632197409140961061a592a3a983a2739143904376329871a3714371974197317031a6216021a94021303210
private theorem box27686_5_gram232_checked : box27686_5_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram232_run (by decide +kernel)

private def box27686_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram231_right.bind (run row27686Orientation.signs 24 0x7196917661a5a6937693a98376329671976197419831973176216321a940213032102173a07391439671a471a3714371))).map Grid.toRows)
private def box27686_5_gram233_run0 : Option (Grid 12) := box27686_5_gram233_run0Rows.map Grid.ofRows
private theorem box27686_5_gram233_run0_eq : (box27686_5_gram231_right.bind (run row27686Orientation.signs 24 0x7196917661a5a6937693a98376329671976197419831973176216321a940213032102173a07391439671a471a3714371)) = box27686_5_gram233_run0 := by decide +kernel

private theorem box27686_5_gram233_run : box27686_5_gram231_right.bind (run row27686Orientation.signs 24 0x7196917661a5a6937693a98376329671976197419831973176216321a940213032102173a07391439671a471a3714371) = box27686_5_gram233_run0 :=
  box27686_5_gram233_run0_eq

def box27686_5_gram233 : Tree 12 := .close 24 0x7196917661a5a6937693a98376329671976197419831973176216321a940213032102173a07391439671a471a3714371
private theorem box27686_5_gram233_checked : box27686_5_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram233_run (by decide +kernel)

def box27686_5_gram231 : Tree 12 := .split 30 0x61a5217376a27032a621a0212130321061a5a273217332102173213032102173a62121303210a2732173635261522130321087a352732173a073a371 1 7 (-75229885023375) box27686_5_gram232 box27686_5_gram233
private theorem box27686_5_gram231_checked : box27686_5_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram229_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram231_run box27686_5_gram231_left_eq box27686_5_gram231_right_eq box27686_5_gram232_checked box27686_5_gram233_checked

def box27686_5_gram229 : Tree 12 := .split 14 0x213063203210217360525371504132105273217375a1a47121303210 3 7 (-24814362619218) box27686_5_gram230 box27686_5_gram231
private theorem box27686_5_gram229_checked : box27686_5_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram229_run box27686_5_gram229_left_eq box27686_5_gram229_right_eq box27686_5_gram230_checked box27686_5_gram231_checked

private def box27686_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram228_right.bind (run row27686Orientation.signs 32 0x2130321061a52173a6212130321061a5a2732173a6212130321061a52173a6536352213063203210a273217360525371213032105273217387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_5_gram234_run0 : Option (Grid 12) := box27686_5_gram234_run0Rows.map Grid.ofRows
private theorem box27686_5_gram234_run0_eq : (box27686_5_gram228_right.bind (run row27686Orientation.signs 32 0x2130321061a52173a6212130321061a5a2732173a6212130321061a52173a6536352213063203210a273217360525371213032105273217387a175a1a471a37121303210)) = box27686_5_gram234_run0 := by decide +kernel

private def box27686_5_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram234_run0.bind (run row27686Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box27686_5_gram234_run32 : Option (Grid 12) := box27686_5_gram234_run32Rows.map Grid.ofRows
private theorem box27686_5_gram234_run32_eq : (box27686_5_gram234_run0.bind (run row27686Orientation.signs 2 0x21303210)) = box27686_5_gram234_run32 := by decide +kernel

private theorem box27686_5_gram234_run : box27686_5_gram228_right.bind (run row27686Orientation.signs 34 0x2130321061a52173a6212130321061a5a2732173a6212130321061a52173a6536352213063203210a273217360525371213032105273217387a175a1a471a37121303210) = box27686_5_gram234_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x2130321061a52173a6212130321061a5a2732173a6212130321061a52173a6536352213063203210a273217360525371213032105273217387a175a1a471a37121303210 box27686_5_gram234_run0_eq (box27686_5_gram234_run32_eq)

private def box27686_5_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram234_run32 0 0 3 7 (-24814362619218) false).map Grid.toRows)
private def box27686_5_gram234_left : Option (Grid 12) := box27686_5_gram234_leftRows.map Grid.ofRows
private theorem box27686_5_gram234_left_eq : splitChild? row27686Orientation.signs box27686_5_gram234_run32 0 0 3 7 (-24814362619218) false = box27686_5_gram234_left := by decide +kernel

private def box27686_5_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram234_run32 0 0 3 7 (-24814362619218) true).map Grid.toRows)
private def box27686_5_gram234_right : Option (Grid 12) := box27686_5_gram234_rightRows.map Grid.ofRows
private theorem box27686_5_gram234_right_eq : splitChild? row27686Orientation.signs box27686_5_gram234_run32 0 0 3 7 (-24814362619218) true = box27686_5_gram234_right := by decide +kernel

private def box27686_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram234_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_5_gram235_run0 : Option (Grid 12) := box27686_5_gram235_run0Rows.map Grid.ofRows
private theorem box27686_5_gram235_run0_eq : (box27686_5_gram234_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_5_gram235_run0 := by decide +kernel

private theorem box27686_5_gram235_run : box27686_5_gram234_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_5_gram235_run0 :=
  box27686_5_gram235_run0_eq

def box27686_5_gram235 : Tree 12 := .close 1 0x3174
private theorem box27686_5_gram235_checked : box27686_5_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram235_run (by decide +kernel)

private def box27686_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram234_right.bind (run row27686Orientation.signs 32 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a58273217380736372607284327032967182616451a0514231a6218621762160212130321061a5a27382732173507376a2763270325471a62163212130321087a375a3a2732173a073a3717031))).map Grid.toRows)
private def box27686_5_gram236_run0 : Option (Grid 12) := box27686_5_gram236_run0Rows.map Grid.ofRows
private theorem box27686_5_gram236_run0_eq : (box27686_5_gram234_right.bind (run row27686Orientation.signs 32 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a58273217380736372607284327032967182616451a0514231a6218621762160212130321061a5a27382732173507376a2763270325471a62163212130321087a375a3a2732173a073a3717031)) = box27686_5_gram236_run0 := by decide +kernel

private def box27686_5_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram236_run0.bind (run row27686Orientation.signs 32 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a5827321738073637260728432))).map Grid.toRows)
private def box27686_5_gram236_run32 : Option (Grid 12) := box27686_5_gram236_run32Rows.map Grid.ofRows
private theorem box27686_5_gram236_run32_eq : (box27686_5_gram236_run0.bind (run row27686Orientation.signs 32 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a5827321738073637260728432)) = box27686_5_gram236_run32 := by decide +kernel

private def box27686_5_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram236_run32.bind (run row27686Orientation.signs 3 0x769497a396a3))).map Grid.toRows)
private def box27686_5_gram236_run64 : Option (Grid 12) := box27686_5_gram236_run64Rows.map Grid.ofRows
private theorem box27686_5_gram236_run64_eq : (box27686_5_gram236_run32.bind (run row27686Orientation.signs 3 0x769497a396a3)) = box27686_5_gram236_run64 := by decide +kernel

private theorem box27686_5_gram236_run : box27686_5_gram234_right.bind (run row27686Orientation.signs 67 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a58273217380736372607284327032967182616451a0514231a6218621762160212130321061a5a27382732173507376a2763270325471a62163212130321087a375a3a2732173a073a3717031) = box27686_5_gram236_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a58273217380736372607284327032967182616451a0514231a6218621762160212130321061a5a27382732173507376a2763270325471a62163212130321087a375a3a2732173a073a3717031 box27686_5_gram236_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a5827321738073637260728432 box27686_5_gram236_run32_eq (box27686_5_gram236_run64_eq))

def box27686_5_gram236 : Tree 12 := .close 67 0x769497a396a3a963a653a382763282616431632186b963b9b39898b661a5a693a983a273827386216321a940984021309610321086b998b661a58273217380736372607284327032967182616451a0514231a6218621762160212130321061a5a27382732173507376a2763270325471a62163212130321087a375a3a2732173a073a3717031
private theorem box27686_5_gram236_checked : box27686_5_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram236_run (by decide +kernel)

def box27686_5_gram234 : Tree 12 := .split 34 0x2130321061a52173a6212130321061a5a2732173a6212130321061a52173a6536352213063203210a273217360525371213032105273217387a175a1a471a37121303210 3 7 (-24814362619218) box27686_5_gram235 box27686_5_gram236
private theorem box27686_5_gram234_checked : box27686_5_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram234_run box27686_5_gram234_left_eq box27686_5_gram234_right_eq box27686_5_gram235_checked box27686_5_gram236_checked

def box27686_5_gram228 : Tree 12 := .split 21 0x217321303210849321739741983197315031914032102173403192302130a9749143a471537143719731 1 10 (134169114948800) box27686_5_gram229 box27686_5_gram234
private theorem box27686_5_gram228_checked : box27686_5_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram228_run box27686_5_gram228_left_eq box27686_5_gram228_right_eq box27686_5_gram229_checked box27686_5_gram234_checked

def box27686_5_gram216 : Tree 12 := .split 4 0x3270437575a37031 1 7 (-87017731008460) box27686_5_gram217 box27686_5_gram228
theorem box27686_5_gram216_checked : box27686_5_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram215_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram216_run box27686_5_gram216_left_eq box27686_5_gram216_right_eq box27686_5_gram217_checked box27686_5_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
