module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram211_left.bind (run row27686Orientation.signs 4 0x3270437575a37031))).map Grid.toRows)
private def box27686_3_gram212_run0 : Option (Grid 12) := box27686_3_gram212_run0Rows.map Grid.ofRows
private theorem box27686_3_gram212_run0_eq : (box27686_3_gram211_left.bind (run row27686Orientation.signs 4 0x3270437575a37031)) = box27686_3_gram212_run0 := by decide +kernel

private theorem box27686_3_gram212_run : box27686_3_gram211_left.bind (run row27686Orientation.signs 4 0x3270437575a37031) = box27686_3_gram212_run0 :=
  box27686_3_gram212_run0_eq

private def box27686_3_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram212_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram212_left : Option (Grid 12) := box27686_3_gram212_leftRows.map Grid.ofRows
private theorem box27686_3_gram212_left_eq : splitChild? row27686Orientation.signs box27686_3_gram212_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram212_left := by decide +kernel

private def box27686_3_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram212_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram212_right : Option (Grid 12) := box27686_3_gram212_rightRows.map Grid.ofRows
private theorem box27686_3_gram212_right_eq : splitChild? row27686Orientation.signs box27686_3_gram212_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram212_right := by decide +kernel

private def box27686_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram212_left.bind (run row27686Orientation.signs 12 0x874197408493809197419831703140313270914343717341))).map Grid.toRows)
private def box27686_3_gram213_run0 : Option (Grid 12) := box27686_3_gram213_run0Rows.map Grid.ofRows
private theorem box27686_3_gram213_run0_eq : (box27686_3_gram212_left.bind (run row27686Orientation.signs 12 0x874197408493809197419831703140313270914343717341)) = box27686_3_gram213_run0 := by decide +kernel

private theorem box27686_3_gram213_run : box27686_3_gram212_left.bind (run row27686Orientation.signs 12 0x874197408493809197419831703140313270914343717341) = box27686_3_gram213_run0 :=
  box27686_3_gram213_run0_eq

private def box27686_3_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram213_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram213_left : Option (Grid 12) := box27686_3_gram213_leftRows.map Grid.ofRows
private theorem box27686_3_gram213_left_eq : splitChild? row27686Orientation.signs box27686_3_gram213_run0 0 0 1 10 (133535555458154) false = box27686_3_gram213_left := by decide +kernel

private def box27686_3_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram213_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram213_right : Option (Grid 12) := box27686_3_gram213_rightRows.map Grid.ofRows
private theorem box27686_3_gram213_right_eq : splitChild? row27686Orientation.signs box27686_3_gram213_run0 0 0 1 10 (133535555458154) true = box27686_3_gram213_right := by decide +kernel

private def box27686_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram213_left.bind (run row27686Orientation.signs 15 0x984084939840849398408493847187a380a39871a341a04187a3a471a371))).map Grid.toRows)
private def box27686_3_gram214_run0 : Option (Grid 12) := box27686_3_gram214_run0Rows.map Grid.ofRows
private theorem box27686_3_gram214_run0_eq : (box27686_3_gram213_left.bind (run row27686Orientation.signs 15 0x984084939840849398408493847187a380a39871a341a04187a3a471a371)) = box27686_3_gram214_run0 := by decide +kernel

private theorem box27686_3_gram214_run : box27686_3_gram213_left.bind (run row27686Orientation.signs 15 0x984084939840849398408493847187a380a39871a341a04187a3a471a371) = box27686_3_gram214_run0 :=
  box27686_3_gram214_run0_eq

private def box27686_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram214_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram214_left : Option (Grid 12) := box27686_3_gram214_leftRows.map Grid.ofRows
private theorem box27686_3_gram214_left_eq : splitChild? row27686Orientation.signs box27686_3_gram214_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram214_left := by decide +kernel

private def box27686_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram214_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram214_right : Option (Grid 12) := box27686_3_gram214_rightRows.map Grid.ofRows
private theorem box27686_3_gram214_right_eq : splitChild? row27686Orientation.signs box27686_3_gram214_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram214_right := by decide +kernel

private def box27686_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram214_left.bind (run row27686Orientation.signs 14 0xa094a08480a38493a983a0838073a4718471a3714371874173417031))).map Grid.toRows)
private def box27686_3_gram215_run0 : Option (Grid 12) := box27686_3_gram215_run0Rows.map Grid.ofRows
private theorem box27686_3_gram215_run0_eq : (box27686_3_gram214_left.bind (run row27686Orientation.signs 14 0xa094a08480a38493a983a0838073a4718471a3714371874173417031)) = box27686_3_gram215_run0 := by decide +kernel

private theorem box27686_3_gram215_run : box27686_3_gram214_left.bind (run row27686Orientation.signs 14 0xa094a08480a38493a983a0838073a4718471a3714371874173417031) = box27686_3_gram215_run0 :=
  box27686_3_gram215_run0_eq

def box27686_3_gram215 : Tree 12 := .close 14 0xa094a08480a38493a983a0838073a4718471a3714371874173417031
private theorem box27686_3_gram215_checked : box27686_3_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram214_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram215_run (by decide +kernel)

private def box27686_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram214_right.bind (run row27686Orientation.signs 7 0x73a88793987387a1a37173419731))).map Grid.toRows)
private def box27686_3_gram216_run0 : Option (Grid 12) := box27686_3_gram216_run0Rows.map Grid.ofRows
private theorem box27686_3_gram216_run0_eq : (box27686_3_gram214_right.bind (run row27686Orientation.signs 7 0x73a88793987387a1a37173419731)) = box27686_3_gram216_run0 := by decide +kernel

private theorem box27686_3_gram216_run : box27686_3_gram214_right.bind (run row27686Orientation.signs 7 0x73a88793987387a1a37173419731) = box27686_3_gram216_run0 :=
  box27686_3_gram216_run0_eq

def box27686_3_gram216 : Tree 12 := .close 7 0x73a88793987387a1a37173419731
private theorem box27686_3_gram216_checked : box27686_3_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram216_run (by decide +kernel)

def box27686_3_gram214 : Tree 12 := .split 15 0x984084939840849398408493847187a380a39871a341a04187a3a471a371 1 7 (-98039955711044) box27686_3_gram215 box27686_3_gram216
private theorem box27686_3_gram214_checked : box27686_3_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram214_run box27686_3_gram214_left_eq box27686_3_gram214_right_eq box27686_3_gram215_checked box27686_3_gram216_checked

private def box27686_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram213_right.bind (run row27686Orientation.signs 12 0x87418041849398408493984080a38471a04187a3a471a371))).map Grid.toRows)
private def box27686_3_gram217_run0 : Option (Grid 12) := box27686_3_gram217_run0Rows.map Grid.ofRows
private theorem box27686_3_gram217_run0_eq : (box27686_3_gram213_right.bind (run row27686Orientation.signs 12 0x87418041849398408493984080a38471a04187a3a471a371)) = box27686_3_gram217_run0 := by decide +kernel

private theorem box27686_3_gram217_run : box27686_3_gram213_right.bind (run row27686Orientation.signs 12 0x87418041849398408493984080a38471a04187a3a471a371) = box27686_3_gram217_run0 :=
  box27686_3_gram217_run0_eq

private def box27686_3_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram217_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram217_left : Option (Grid 12) := box27686_3_gram217_leftRows.map Grid.ofRows
private theorem box27686_3_gram217_left_eq : splitChild? row27686Orientation.signs box27686_3_gram217_run0 0 0 1 10 (145367422040525) false = box27686_3_gram217_left := by decide +kernel

private def box27686_3_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram217_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram217_right : Option (Grid 12) := box27686_3_gram217_rightRows.map Grid.ofRows
private theorem box27686_3_gram217_right_eq : splitChild? row27686Orientation.signs box27686_3_gram217_run0 0 0 1 10 (145367422040525) true = box27686_3_gram217_right := by decide +kernel

private def box27686_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram217_left.bind (run row27686Orientation.signs 32 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a49090a3a9839873a341a490a94087a390a3a983a341a490b79497a390a3a983a051a3415031a490a9405371a051503175a3a9835371a341a0415041984054a1a471))).map Grid.toRows)
private def box27686_3_gram218_run0 : Option (Grid 12) := box27686_3_gram218_run0Rows.map Grid.ofRows
private theorem box27686_3_gram218_run0_eq : (box27686_3_gram217_left.bind (run row27686Orientation.signs 32 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a49090a3a9839873a341a490a94087a390a3a983a341a490b79497a390a3a983a051a3415031a490a9405371a051503175a3a9835371a341a0415041984054a1a471)) = box27686_3_gram218_run0 := by decide +kernel

private def box27686_3_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram218_run0.bind (run row27686Orientation.signs 17 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a490))).map Grid.toRows)
private def box27686_3_gram218_run32 : Option (Grid 12) := box27686_3_gram218_run32Rows.map Grid.ofRows
private theorem box27686_3_gram218_run32_eq : (box27686_3_gram218_run0.bind (run row27686Orientation.signs 17 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a490)) = box27686_3_gram218_run32 := by decide +kernel

private theorem box27686_3_gram218_run : box27686_3_gram217_left.bind (run row27686Orientation.signs 49 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a49090a3a9839873a341a490a94087a390a3a983a341a490b79497a390a3a983a051a3415031a490a9405371a051503175a3a9835371a341a0415041984054a1a471) = box27686_3_gram218_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a49090a3a9839873a341a490a94087a390a3a983a341a490b79497a390a3a983a051a3415031a490a9405371a051503175a3a9835371a341a0415041984054a1a471 box27686_3_gram218_run0_eq (box27686_3_gram218_run32_eq)

private def box27686_3_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram218_run32 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram218_left : Option (Grid 12) := box27686_3_gram218_leftRows.map Grid.ofRows
private theorem box27686_3_gram218_left_eq : splitChild? row27686Orientation.signs box27686_3_gram218_run32 0 0 1 7 (-98039955711044) false = box27686_3_gram218_left := by decide +kernel

private def box27686_3_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram218_run32 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram218_right : Option (Grid 12) := box27686_3_gram218_rightRows.map Grid.ofRows
private theorem box27686_3_gram218_right_eq : splitChild? row27686Orientation.signs box27686_3_gram218_run32 0 0 1 7 (-98039955711044) true = box27686_3_gram218_right := by decide +kernel

private def box27686_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram218_left.bind (run row27686Orientation.signs 9 0xa094a08480a38493a983a4718471a3717341))).map Grid.toRows)
private def box27686_3_gram219_run0 : Option (Grid 12) := box27686_3_gram219_run0Rows.map Grid.ofRows
private theorem box27686_3_gram219_run0_eq : (box27686_3_gram218_left.bind (run row27686Orientation.signs 9 0xa094a08480a38493a983a4718471a3717341)) = box27686_3_gram219_run0 := by decide +kernel

private theorem box27686_3_gram219_run : box27686_3_gram218_left.bind (run row27686Orientation.signs 9 0xa094a08480a38493a983a4718471a3717341) = box27686_3_gram219_run0 :=
  box27686_3_gram219_run0_eq

def box27686_3_gram219 : Tree 12 := .close 9 0xa094a08480a38493a983a4718471a3717341
private theorem box27686_3_gram219_checked : box27686_3_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram219_run (by decide +kernel)

private def box27686_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram218_right.bind (run row27686Orientation.signs 30 0xba73b753b732b78187413270b3a9b398b19884a7b265b794817497a387a38493b193a9839873b5735273914375a1a471a3715371437173417031a940))).map Grid.toRows)
private def box27686_3_gram220_run0 : Option (Grid 12) := box27686_3_gram220_run0Rows.map Grid.ofRows
private theorem box27686_3_gram220_run0_eq : (box27686_3_gram218_right.bind (run row27686Orientation.signs 30 0xba73b753b732b78187413270b3a9b398b19884a7b265b794817497a387a38493b193a9839873b5735273914375a1a471a3715371437173417031a940)) = box27686_3_gram220_run0 := by decide +kernel

private theorem box27686_3_gram220_run : box27686_3_gram218_right.bind (run row27686Orientation.signs 30 0xba73b753b732b78187413270b3a9b398b19884a7b265b794817497a387a38493b193a9839873b5735273914375a1a471a3715371437173417031a940) = box27686_3_gram220_run0 :=
  box27686_3_gram220_run0_eq

def box27686_3_gram220 : Tree 12 := .close 30 0xba73b753b732b78187413270b3a9b398b19884a7b265b794817497a387a38493b193a9839873b5735273914375a1a471a3715371437173417031a940
private theorem box27686_3_gram220_checked : box27686_3_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram220_run (by decide +kernel)

def box27686_3_gram218 : Tree 12 := .split 49 0xb398b7839873b39887a39873a341a49087a390a3a983a341a49090a3a983a341a49090a3a9839873a341a490a94087a390a3a983a341a490b79497a390a3a983a051a3415031a490a9405371a051503175a3a9835371a341a0415041984054a1a471 1 7 (-98039955711044) box27686_3_gram219 box27686_3_gram220
private theorem box27686_3_gram218_checked : box27686_3_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram218_run box27686_3_gram218_left_eq box27686_3_gram218_right_eq box27686_3_gram219_checked box27686_3_gram220_checked

private def box27686_3_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram217_right.bind (run row27686Orientation.signs 15 0x914090839873973187a3a051a341a0415041984080a375a154a1a471a041))).map Grid.toRows)
private def box27686_3_gram221_run0 : Option (Grid 12) := box27686_3_gram221_run0Rows.map Grid.ofRows
private theorem box27686_3_gram221_run0_eq : (box27686_3_gram217_right.bind (run row27686Orientation.signs 15 0x914090839873973187a3a051a341a0415041984080a375a154a1a471a041)) = box27686_3_gram221_run0 := by decide +kernel

private theorem box27686_3_gram221_run : box27686_3_gram217_right.bind (run row27686Orientation.signs 15 0x914090839873973187a3a051a341a0415041984080a375a154a1a471a041) = box27686_3_gram221_run0 :=
  box27686_3_gram221_run0_eq

private def box27686_3_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram221_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram221_left : Option (Grid 12) := box27686_3_gram221_leftRows.map Grid.ofRows
private theorem box27686_3_gram221_left_eq : splitChild? row27686Orientation.signs box27686_3_gram221_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram221_left := by decide +kernel

private def box27686_3_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram221_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram221_right : Option (Grid 12) := box27686_3_gram221_rightRows.map Grid.ofRows
private theorem box27686_3_gram221_right_eq : splitChild? row27686Orientation.signs box27686_3_gram221_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram221_right := by decide +kernel

private def box27686_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram221_left.bind (run row27686Orientation.signs 32 0xba73b753b732b532ba81b78153713270b3a9b398b198b26575a38793b193a9839873b573527391735371a34170313270a9409740b398b79487a375a3a983b7839873904375a1a471a371537143718741734197317031))).map Grid.toRows)
private def box27686_3_gram222_run0 : Option (Grid 12) := box27686_3_gram222_run0Rows.map Grid.ofRows
private theorem box27686_3_gram222_run0_eq : (box27686_3_gram221_left.bind (run row27686Orientation.signs 32 0xba73b753b732b532ba81b78153713270b3a9b398b198b26575a38793b193a9839873b573527391735371a34170313270a9409740b398b79487a375a3a983b7839873904375a1a471a371537143718741734197317031)) = box27686_3_gram222_run0 := by decide +kernel

private def box27686_3_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram222_run0.bind (run row27686Orientation.signs 11 0xba73b753b732b532ba81b78153713270b3a9b398b198))).map Grid.toRows)
private def box27686_3_gram222_run32 : Option (Grid 12) := box27686_3_gram222_run32Rows.map Grid.ofRows
private theorem box27686_3_gram222_run32_eq : (box27686_3_gram222_run0.bind (run row27686Orientation.signs 11 0xba73b753b732b532ba81b78153713270b3a9b398b198)) = box27686_3_gram222_run32 := by decide +kernel

private theorem box27686_3_gram222_run : box27686_3_gram221_left.bind (run row27686Orientation.signs 43 0xba73b753b732b532ba81b78153713270b3a9b398b198b26575a38793b193a9839873b573527391735371a34170313270a9409740b398b79487a375a3a983b7839873904375a1a471a371537143718741734197317031) = box27686_3_gram222_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xba73b753b732b532ba81b78153713270b3a9b398b198b26575a38793b193a9839873b573527391735371a34170313270a9409740b398b79487a375a3a983b7839873904375a1a471a371537143718741734197317031 box27686_3_gram222_run0_eq (box27686_3_gram222_run32_eq)

def box27686_3_gram222 : Tree 12 := .close 43 0xba73b753b732b532ba81b78153713270b3a9b398b198b26575a38793b193a9839873b573527391735371a34170313270a9409740b398b79487a375a3a983b7839873904375a1a471a371537143718741734197317031
private theorem box27686_3_gram222_checked : box27686_3_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram222_run (by decide +kernel)

private def box27686_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram221_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b794b783987352733270974087a3a3715371734197317031))).map Grid.toRows)
private def box27686_3_gram223_run0 : Option (Grid 12) := box27686_3_gram223_run0Rows.map Grid.ofRows
private theorem box27686_3_gram223_run0_eq : (box27686_3_gram221_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b794b783987352733270974087a3a3715371734197317031)) = box27686_3_gram223_run0 := by decide +kernel

private theorem box27686_3_gram223_run : box27686_3_gram221_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b794b783987352733270974087a3a3715371734197317031) = box27686_3_gram223_run0 :=
  box27686_3_gram223_run0_eq

def box27686_3_gram223 : Tree 12 := .close 17 0x52b6b2a3b573a273b398b794b783987352733270974087a3a3715371734197317031
private theorem box27686_3_gram223_checked : box27686_3_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram223_run (by decide +kernel)

def box27686_3_gram221 : Tree 12 := .split 15 0x914090839873973187a3a051a341a0415041984080a375a154a1a471a041 1 7 (-98039955711044) box27686_3_gram222 box27686_3_gram223
private theorem box27686_3_gram221_checked : box27686_3_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram221_run box27686_3_gram221_left_eq box27686_3_gram221_right_eq box27686_3_gram222_checked box27686_3_gram223_checked

def box27686_3_gram217 : Tree 12 := .split 12 0x87418041849398408493984080a38471a04187a3a471a371 1 10 (145367422040525) box27686_3_gram218 box27686_3_gram221
private theorem box27686_3_gram217_checked : box27686_3_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram213_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram217_run box27686_3_gram217_left_eq box27686_3_gram217_right_eq box27686_3_gram218_checked box27686_3_gram221_checked

def box27686_3_gram213 : Tree 12 := .split 12 0x874197408493809197419831703140313270914343717341 1 10 (133535555458154) box27686_3_gram214 box27686_3_gram217
private theorem box27686_3_gram213_checked : box27686_3_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram213_run box27686_3_gram213_left_eq box27686_3_gram213_right_eq box27686_3_gram214_checked box27686_3_gram217_checked

private def box27686_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram212_right.bind (run row27686Orientation.signs 24 0x2173213032102173213032102173213032108493217380919831403121303210a97487a321739143a471a37143719731))).map Grid.toRows)
private def box27686_3_gram224_run0 : Option (Grid 12) := box27686_3_gram224_run0Rows.map Grid.ofRows
private theorem box27686_3_gram224_run0_eq : (box27686_3_gram212_right.bind (run row27686Orientation.signs 24 0x2173213032102173213032102173213032108493217380919831403121303210a97487a321739143a471a37143719731)) = box27686_3_gram224_run0 := by decide +kernel

private theorem box27686_3_gram224_run : box27686_3_gram212_right.bind (run row27686Orientation.signs 24 0x2173213032102173213032102173213032108493217380919831403121303210a97487a321739143a471a37143719731) = box27686_3_gram224_run0 :=
  box27686_3_gram224_run0_eq

private def box27686_3_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram224_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram224_left : Option (Grid 12) := box27686_3_gram224_leftRows.map Grid.ofRows
private theorem box27686_3_gram224_left_eq : splitChild? row27686Orientation.signs box27686_3_gram224_run0 0 0 1 10 (133535555458154) false = box27686_3_gram224_left := by decide +kernel

private def box27686_3_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram224_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram224_right : Option (Grid 12) := box27686_3_gram224_rightRows.map Grid.ofRows
private theorem box27686_3_gram224_right_eq : splitChild? row27686Orientation.signs box27686_3_gram224_run0 0 0 1 10 (133535555458154) true = box27686_3_gram224_right := by decide +kernel

private def box27686_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram224_left.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a5a62161a5a62161a5a273a621213032102173615221303210a27352732173537187a175a1a47121303210))).map Grid.toRows)
private def box27686_3_gram225_run0 : Option (Grid 12) := box27686_3_gram225_run0Rows.map Grid.ofRows
private theorem box27686_3_gram225_run0_eq : (box27686_3_gram224_left.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a5a62161a5a62161a5a273a621213032102173615221303210a27352732173537187a175a1a47121303210)) = box27686_3_gram225_run0 := by decide +kernel

private theorem box27686_3_gram225_run : box27686_3_gram224_left.bind (run row27686Orientation.signs 26 0x61a5a62161a5a62161a5a62161a5a62161a5a273a621213032102173615221303210a27352732173537187a175a1a47121303210) = box27686_3_gram225_run0 :=
  box27686_3_gram225_run0_eq

private def box27686_3_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram225_run0 0 0 3 7 (-25694478668519) false).map Grid.toRows)
private def box27686_3_gram225_left : Option (Grid 12) := box27686_3_gram225_leftRows.map Grid.ofRows
private theorem box27686_3_gram225_left_eq : splitChild? row27686Orientation.signs box27686_3_gram225_run0 0 0 3 7 (-25694478668519) false = box27686_3_gram225_left := by decide +kernel

private def box27686_3_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram225_run0 0 0 3 7 (-25694478668519) true).map Grid.toRows)
private def box27686_3_gram225_right : Option (Grid 12) := box27686_3_gram225_rightRows.map Grid.ofRows
private theorem box27686_3_gram225_right_eq : splitChild? row27686Orientation.signs box27686_3_gram225_run0 0 0 3 7 (-25694478668519) true = box27686_3_gram225_right := by decide +kernel

private def box27686_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram225_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_3_gram226_run0 : Option (Grid 12) := box27686_3_gram226_run0Rows.map Grid.ofRows
private theorem box27686_3_gram226_run0_eq : (box27686_3_gram225_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_3_gram226_run0 := by decide +kernel

private theorem box27686_3_gram226_run : box27686_3_gram225_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_3_gram226_run0 :=
  box27686_3_gram226_run0_eq

def box27686_3_gram226 : Tree 12 := .close 1 0x3174
private theorem box27686_3_gram226_checked : box27686_3_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram226_run (by decide +kernel)

private def box27686_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram225_right.bind (run row27686Orientation.signs 32 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021984021309610321098b661a5a27382732173a073807376a2843270324231a6218621602121309610321061a5a27382732173a621602121303210a2732173a371))).map Grid.toRows)
private def box27686_3_gram227_run0 : Option (Grid 12) := box27686_3_gram227_run0Rows.map Grid.ofRows
private theorem box27686_3_gram227_run0_eq : (box27686_3_gram225_right.bind (run row27686Orientation.signs 32 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021984021309610321098b661a5a27382732173a073807376a2843270324231a6218621602121309610321061a5a27382732173a621602121303210a2732173a371)) = box27686_3_gram227_run0 := by decide +kernel

private def box27686_3_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram227_run0.bind (run row27686Orientation.signs 32 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021))).map Grid.toRows)
private def box27686_3_gram227_run32 : Option (Grid 12) := box27686_3_gram227_run32Rows.map Grid.ofRows
private theorem box27686_3_gram227_run32_eq : (box27686_3_gram227_run0.bind (run row27686Orientation.signs 32 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021)) = box27686_3_gram227_run32 := by decide +kernel

private def box27686_3_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram227_run32.bind (run row27686Orientation.signs 12 0x90616031602161909160213096b863b8b39898b661a59174))).map Grid.toRows)
private def box27686_3_gram227_run64 : Option (Grid 12) := box27686_3_gram227_run64Rows.map Grid.ofRows
private theorem box27686_3_gram227_run64_eq : (box27686_3_gram227_run32.bind (run row27686Orientation.signs 12 0x90616031602161909160213096b863b8b39898b661a59174)) = box27686_3_gram227_run64 := by decide +kernel

private theorem box27686_3_gram227_run : box27686_3_gram225_right.bind (run row27686Orientation.signs 76 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021984021309610321098b661a5a27382732173a073807376a2843270324231a6218621602121309610321061a5a27382732173a621602121303210a2732173a371) = box27686_3_gram227_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021984021309610321098b661a5a27382732173a073807376a2843270324231a6218621602121309610321061a5a27382732173a621602121303210a2732173a371 box27686_3_gram227_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021 box27686_3_gram227_run32_eq (box27686_3_gram227_run64_eq))

def box27686_3_gram227 : Tree 12 := .close 76 0x90616031602161909160213096b863b8b39898b661a5917497a390a3a693a9832173a073a3828261862163216021a94098409610321086b998b661a5a27382732173637260728432809182614231a62186217621a0216021984021309610321098b661a5a27382732173a073807376a2843270324231a6218621602121309610321061a5a27382732173a621602121303210a2732173a371
private theorem box27686_3_gram227_checked : box27686_3_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram227_run (by decide +kernel)

def box27686_3_gram225 : Tree 12 := .split 26 0x61a5a62161a5a62161a5a62161a5a62161a5a273a621213032102173615221303210a27352732173537187a175a1a47121303210 3 7 (-25694478668519) box27686_3_gram226 box27686_3_gram227
private theorem box27686_3_gram225_checked : box27686_3_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram225_run box27686_3_gram225_left_eq box27686_3_gram225_right_eq box27686_3_gram226_checked box27686_3_gram227_checked

private def box27686_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram224_right.bind (run row27686Orientation.signs 32 0x961082618621602161a58273a62161a5a273a6212130321061a5a621635252732173615253712130321087a3a273527321736372703287a175a1a471a37121303210))).map Grid.toRows)
private def box27686_3_gram228_run0 : Option (Grid 12) := box27686_3_gram228_run0Rows.map Grid.ofRows
private theorem box27686_3_gram228_run0_eq : (box27686_3_gram224_right.bind (run row27686Orientation.signs 32 0x961082618621602161a58273a62161a5a273a6212130321061a5a621635252732173615253712130321087a3a273527321736372703287a175a1a471a37121303210)) = box27686_3_gram228_run0 := by decide +kernel

private def box27686_3_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram228_run0.bind (run row27686Orientation.signs 1 0x9610))).map Grid.toRows)
private def box27686_3_gram228_run32 : Option (Grid 12) := box27686_3_gram228_run32Rows.map Grid.ofRows
private theorem box27686_3_gram228_run32_eq : (box27686_3_gram228_run0.bind (run row27686Orientation.signs 1 0x9610)) = box27686_3_gram228_run32 := by decide +kernel

private theorem box27686_3_gram228_run : box27686_3_gram224_right.bind (run row27686Orientation.signs 33 0x961082618621602161a58273a62161a5a273a6212130321061a5a621635252732173615253712130321087a3a273527321736372703287a175a1a471a37121303210) = box27686_3_gram228_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x961082618621602161a58273a62161a5a273a6212130321061a5a621635252732173615253712130321087a3a273527321736372703287a175a1a471a37121303210 box27686_3_gram228_run0_eq (box27686_3_gram228_run32_eq)

private def box27686_3_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram228_run32 0 0 3 7 (-25694478668519) false).map Grid.toRows)
private def box27686_3_gram228_left : Option (Grid 12) := box27686_3_gram228_leftRows.map Grid.ofRows
private theorem box27686_3_gram228_left_eq : splitChild? row27686Orientation.signs box27686_3_gram228_run32 0 0 3 7 (-25694478668519) false = box27686_3_gram228_left := by decide +kernel

private def box27686_3_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram228_run32 0 0 3 7 (-25694478668519) true).map Grid.toRows)
private def box27686_3_gram228_right : Option (Grid 12) := box27686_3_gram228_rightRows.map Grid.ofRows
private theorem box27686_3_gram228_right_eq : splitChild? row27686Orientation.signs box27686_3_gram228_run32 0 0 3 7 (-25694478668519) true = box27686_3_gram228_right := by decide +kernel

private def box27686_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram228_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_3_gram229_run0 : Option (Grid 12) := box27686_3_gram229_run0Rows.map Grid.ofRows
private theorem box27686_3_gram229_run0_eq : (box27686_3_gram228_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_3_gram229_run0 := by decide +kernel

private theorem box27686_3_gram229_run : box27686_3_gram228_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_3_gram229_run0 :=
  box27686_3_gram229_run0_eq

def box27686_3_gram229 : Tree 12 := .close 1 0x3174
private theorem box27686_3_gram229_checked : box27686_3_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram229_run (by decide +kernel)

private def box27686_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram228_right.bind (run row27686Orientation.signs 32 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940984021309610321086b998b661a582732173807376a276328432703254718261a0514231a6218621632160212130321087a3a27382732173a0735073a3717031))).map Grid.toRows)
private def box27686_3_gram230_run0 : Option (Grid 12) := box27686_3_gram230_run0Rows.map Grid.ofRows
private theorem box27686_3_gram230_run0_eq : (box27686_3_gram228_right.bind (run row27686Orientation.signs 32 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940984021309610321086b998b661a582732173807376a276328432703254718261a0514231a6218621632160212130321087a3a27382732173a0735073a3717031)) = box27686_3_gram230_run0 := by decide +kernel

private def box27686_3_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram230_run0.bind (run row27686Orientation.signs 19 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940))).map Grid.toRows)
private def box27686_3_gram230_run32 : Option (Grid 12) := box27686_3_gram230_run32Rows.map Grid.ofRows
private theorem box27686_3_gram230_run32_eq : (box27686_3_gram230_run0.bind (run row27686Orientation.signs 19 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940)) = box27686_3_gram230_run32 := by decide +kernel

private theorem box27686_3_gram230_run : box27686_3_gram228_right.bind (run row27686Orientation.signs 51 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940984021309610321086b998b661a582732173807376a276328432703254718261a0514231a6218621632160212130321087a3a27382732173a0735073a3717031) = box27686_3_gram230_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940984021309610321086b998b661a582732173807376a276328432703254718261a0514231a6218621632160212130321087a3a27382732173a0735073a3717031 box27686_3_gram230_run0_eq (box27686_3_gram230_run32_eq)

def box27686_3_gram230 : Tree 12 := .close 51 0x9061903160216190916096b898b661a56094a693a9836372647164518621762163216021a940984021309610321086b998b661a582732173807376a276328432703254718261a0514231a6218621632160212130321087a3a27382732173a0735073a3717031
private theorem box27686_3_gram230_checked : box27686_3_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram230_run (by decide +kernel)

def box27686_3_gram228 : Tree 12 := .split 33 0x961082618621602161a58273a62161a5a273a6212130321061a5a621635252732173615253712130321087a3a273527321736372703287a175a1a471a37121303210 3 7 (-25694478668519) box27686_3_gram229 box27686_3_gram230
private theorem box27686_3_gram228_checked : box27686_3_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram228_run box27686_3_gram228_left_eq box27686_3_gram228_right_eq box27686_3_gram229_checked box27686_3_gram230_checked

def box27686_3_gram224 : Tree 12 := .split 24 0x2173213032102173213032102173213032108493217380919831403121303210a97487a321739143a471a37143719731 1 10 (133535555458154) box27686_3_gram225 box27686_3_gram228
private theorem box27686_3_gram224_checked : box27686_3_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram224_run box27686_3_gram224_left_eq box27686_3_gram224_right_eq box27686_3_gram225_checked box27686_3_gram228_checked

def box27686_3_gram212 : Tree 12 := .split 4 0x3270437575a37031 1 7 (-86208089128673) box27686_3_gram213 box27686_3_gram224
theorem box27686_3_gram212_checked : box27686_3_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram212_run box27686_3_gram212_left_eq box27686_3_gram212_right_eq box27686_3_gram213_checked box27686_3_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
