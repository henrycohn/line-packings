module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram216_left.bind (run row27686Orientation.signs 9 0x87a380a3a341a04197409574a47197417031))).map Grid.toRows)
private def box27686_31_gram217_run0 : Option (Grid 12) := box27686_31_gram217_run0Rows.map Grid.ofRows
private theorem box27686_31_gram217_run0_eq : (box27686_31_gram216_left.bind (run row27686Orientation.signs 9 0x87a380a3a341a04197409574a47197417031)) = box27686_31_gram217_run0 := by decide +kernel

private theorem box27686_31_gram217_run : box27686_31_gram216_left.bind (run row27686Orientation.signs 9 0x87a380a3a341a04197409574a47197417031) = box27686_31_gram217_run0 :=
  box27686_31_gram217_run0_eq

private def box27686_31_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram217_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram217_left : Option (Grid 12) := box27686_31_gram217_leftRows.map Grid.ofRows
private theorem box27686_31_gram217_left_eq : splitChild? row27686Orientation.signs box27686_31_gram217_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram217_left := by decide +kernel

private def box27686_31_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram217_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram217_right : Option (Grid 12) := box27686_31_gram217_rightRows.map Grid.ofRows
private theorem box27686_31_gram217_right_eq : splitChild? row27686Orientation.signs box27686_31_gram217_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram217_right := by decide +kernel

private def box27686_31_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram217_left.bind (run row27686Orientation.signs 15 0x87939173907398709740879340319870974087a390738073507343717031))).map Grid.toRows)
private def box27686_31_gram218_run0 : Option (Grid 12) := box27686_31_gram218_run0Rows.map Grid.ofRows
private theorem box27686_31_gram218_run0_eq : (box27686_31_gram217_left.bind (run row27686Orientation.signs 15 0x87939173907398709740879340319870974087a390738073507343717031)) = box27686_31_gram218_run0 := by decide +kernel

private theorem box27686_31_gram218_run : box27686_31_gram217_left.bind (run row27686Orientation.signs 15 0x87939173907398709740879340319870974087a390738073507343717031) = box27686_31_gram218_run0 :=
  box27686_31_gram218_run0_eq

private def box27686_31_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram218_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram218_left : Option (Grid 12) := box27686_31_gram218_leftRows.map Grid.ofRows
private theorem box27686_31_gram218_left_eq : splitChild? row27686Orientation.signs box27686_31_gram218_run0 0 0 1 10 (153676122173985) false = box27686_31_gram218_left := by decide +kernel

private def box27686_31_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram218_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram218_right : Option (Grid 12) := box27686_31_gram218_rightRows.map Grid.ofRows
private theorem box27686_31_gram218_right_eq : splitChild? row27686Orientation.signs box27686_31_gram218_run0 0 0 1 10 (153676122173985) true = box27686_31_gram218_right := by decide +kernel

private def box27686_31_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram218_left.bind (run row27686Orientation.signs 7 0xb398987387a3a341a041a471a051))).map Grid.toRows)
private def box27686_31_gram219_run0 : Option (Grid 12) := box27686_31_gram219_run0Rows.map Grid.ofRows
private theorem box27686_31_gram219_run0_eq : (box27686_31_gram218_left.bind (run row27686Orientation.signs 7 0xb398987387a3a341a041a471a051)) = box27686_31_gram219_run0 := by decide +kernel

private theorem box27686_31_gram219_run : box27686_31_gram218_left.bind (run row27686Orientation.signs 7 0xb398987387a3a341a041a471a051) = box27686_31_gram219_run0 :=
  box27686_31_gram219_run0_eq

private def box27686_31_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram219_run0 0 0 1 7 (-149208029405667) false).map Grid.toRows)
private def box27686_31_gram219_left : Option (Grid 12) := box27686_31_gram219_leftRows.map Grid.ofRows
private theorem box27686_31_gram219_left_eq : splitChild? row27686Orientation.signs box27686_31_gram219_run0 0 0 1 7 (-149208029405667) false = box27686_31_gram219_left := by decide +kernel

private def box27686_31_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram219_run0 0 0 1 7 (-149208029405667) true).map Grid.toRows)
private def box27686_31_gram219_right : Option (Grid 12) := box27686_31_gram219_rightRows.map Grid.ofRows
private theorem box27686_31_gram219_right_eq : splitChild? row27686Orientation.signs box27686_31_gram219_run0 0 0 1 7 (-149208029405667) true = box27686_31_gram219_right := by decide +kernel

private def box27686_31_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram219_left.bind (run row27686Orientation.signs 11 0x40a9a9b8ba81a940b198b193987391739740a4717031))).map Grid.toRows)
private def box27686_31_gram220_run0 : Option (Grid 12) := box27686_31_gram220_run0Rows.map Grid.ofRows
private theorem box27686_31_gram220_run0_eq : (box27686_31_gram219_left.bind (run row27686Orientation.signs 11 0x40a9a9b8ba81a940b198b193987391739740a4717031)) = box27686_31_gram220_run0 := by decide +kernel

private theorem box27686_31_gram220_run : box27686_31_gram219_left.bind (run row27686Orientation.signs 11 0x40a9a9b8ba81a940b198b193987391739740a4717031) = box27686_31_gram220_run0 :=
  box27686_31_gram220_run0_eq

def box27686_31_gram220 : Tree 12 := .close 11 0x40a9a9b8ba81a940b198b193987391739740a4717031
private theorem box27686_31_gram220_checked : box27686_31_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram220_run (by decide +kernel)

private def box27686_31_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram219_right.bind (run row27686Orientation.signs 32 0xb753b7919740914040a9a9b8b1a597a3b7839873b5739073ba819740b3a9a9b8b7a8b1988793987391738173ba81b7815371a0414031a9409740b19887a3b19391738173907375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram221_run0 : Option (Grid 12) := box27686_31_gram221_run0Rows.map Grid.ofRows
private theorem box27686_31_gram221_run0_eq : (box27686_31_gram219_right.bind (run row27686Orientation.signs 32 0xb753b7919740914040a9a9b8b1a597a3b7839873b5739073ba819740b3a9a9b8b7a8b1988793987391738173ba81b7815371a0414031a9409740b19887a3b19391738173907375a1a471a37143717031)) = box27686_31_gram221_run0 := by decide +kernel

private def box27686_31_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram221_run0.bind (run row27686Orientation.signs 8 0xb753b7919740914040a9a9b8b1a597a3))).map Grid.toRows)
private def box27686_31_gram221_run32 : Option (Grid 12) := box27686_31_gram221_run32Rows.map Grid.ofRows
private theorem box27686_31_gram221_run32_eq : (box27686_31_gram221_run0.bind (run row27686Orientation.signs 8 0xb753b7919740914040a9a9b8b1a597a3)) = box27686_31_gram221_run32 := by decide +kernel

private theorem box27686_31_gram221_run : box27686_31_gram219_right.bind (run row27686Orientation.signs 40 0xb753b7919740914040a9a9b8b1a597a3b7839873b5739073ba819740b3a9a9b8b7a8b1988793987391738173ba81b7815371a0414031a9409740b19887a3b19391738173907375a1a471a37143717031) = box27686_31_gram221_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b7919740914040a9a9b8b1a597a3b7839873b5739073ba819740b3a9a9b8b7a8b1988793987391738173ba81b7815371a0414031a9409740b19887a3b19391738173907375a1a471a37143717031 box27686_31_gram221_run0_eq (box27686_31_gram221_run32_eq)

def box27686_31_gram221 : Tree 12 := .close 40 0xb753b7919740914040a9a9b8b1a597a3b7839873b5739073ba819740b3a9a9b8b7a8b1988793987391738173ba81b7815371a0414031a9409740b19887a3b19391738173907375a1a471a37143717031
private theorem box27686_31_gram221_checked : box27686_31_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram221_run (by decide +kernel)

def box27686_31_gram219 : Tree 12 := .split 7 0xb398987387a3a341a041a471a051 1 7 (-149208029405667) box27686_31_gram220 box27686_31_gram221
private theorem box27686_31_gram219_checked : box27686_31_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram218_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram219_run box27686_31_gram219_left_eq box27686_31_gram219_right_eq box27686_31_gram220_checked box27686_31_gram221_checked

private def box27686_31_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram218_right.bind (run row27686Orientation.signs 32 0x91749783917398b1b197b1a5917497a387a3b783b573a341a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram222_run0 : Option (Grid 12) := box27686_31_gram222_run0Rows.map Grid.ofRows
private theorem box27686_31_gram222_run0_eq : (box27686_31_gram218_right.bind (run row27686Orientation.signs 32 0x91749783917398b1b197b1a5917497a387a3b783b573a341a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341)) = box27686_31_gram222_run0 := by decide +kernel

private def box27686_31_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram222_run0.bind (run row27686Orientation.signs 2 0x91749783))).map Grid.toRows)
private def box27686_31_gram222_run32 : Option (Grid 12) := box27686_31_gram222_run32Rows.map Grid.ofRows
private theorem box27686_31_gram222_run32_eq : (box27686_31_gram222_run0.bind (run row27686Orientation.signs 2 0x91749783)) = box27686_31_gram222_run32 := by decide +kernel

private theorem box27686_31_gram222_run : box27686_31_gram218_right.bind (run row27686Orientation.signs 34 0x91749783917398b1b197b1a5917497a387a3b783b573a341a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341) = box27686_31_gram222_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x91749783917398b1b197b1a5917497a387a3b783b573a341a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341 box27686_31_gram222_run0_eq (box27686_31_gram222_run32_eq)

def box27686_31_gram222 : Tree 12 := .close 34 0x91749783917398b1b197b1a5917497a387a3b783b573a341a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341
private theorem box27686_31_gram222_checked : box27686_31_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram222_run (by decide +kernel)

def box27686_31_gram218 : Tree 12 := .split 15 0x87939173907398709740879340319870974087a390738073507343717031 1 10 (153676122173985) box27686_31_gram219 box27686_31_gram222
private theorem box27686_31_gram218_checked : box27686_31_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram218_run box27686_31_gram218_left_eq box27686_31_gram218_right_eq box27686_31_gram219_checked box27686_31_gram222_checked

private def box27686_31_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram217_right.bind (run row27686Orientation.signs 17 0x879398739740879340319870974087a3879391739073807350734371753170319870))).map Grid.toRows)
private def box27686_31_gram223_run0 : Option (Grid 12) := box27686_31_gram223_run0Rows.map Grid.ofRows
private theorem box27686_31_gram223_run0_eq : (box27686_31_gram217_right.bind (run row27686Orientation.signs 17 0x879398739740879340319870974087a3879391739073807350734371753170319870)) = box27686_31_gram223_run0 := by decide +kernel

private theorem box27686_31_gram223_run : box27686_31_gram217_right.bind (run row27686Orientation.signs 17 0x879398739740879340319870974087a3879391739073807350734371753170319870) = box27686_31_gram223_run0 :=
  box27686_31_gram223_run0_eq

private def box27686_31_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram223_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram223_left : Option (Grid 12) := box27686_31_gram223_leftRows.map Grid.ofRows
private theorem box27686_31_gram223_left_eq : splitChild? row27686Orientation.signs box27686_31_gram223_run0 0 0 1 10 (153676122173985) false = box27686_31_gram223_left := by decide +kernel

private def box27686_31_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram223_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram223_right : Option (Grid 12) := box27686_31_gram223_rightRows.map Grid.ofRows
private theorem box27686_31_gram223_right_eq : splitChild? row27686Orientation.signs box27686_31_gram223_run0 0 0 1 10 (153676122173985) true = box27686_31_gram223_right := by decide +kernel

private def box27686_31_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram223_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051))).map Grid.toRows)
private def box27686_31_gram224_run0 : Option (Grid 12) := box27686_31_gram224_run0Rows.map Grid.ofRows
private theorem box27686_31_gram224_run0_eq : (box27686_31_gram223_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051)) = box27686_31_gram224_run0 := by decide +kernel

private theorem box27686_31_gram224_run : box27686_31_gram223_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051) = box27686_31_gram224_run0 :=
  box27686_31_gram224_run0_eq

private def box27686_31_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram224_run0 0 0 1 7 (-149208029405667) false).map Grid.toRows)
private def box27686_31_gram224_left : Option (Grid 12) := box27686_31_gram224_leftRows.map Grid.ofRows
private theorem box27686_31_gram224_left_eq : splitChild? row27686Orientation.signs box27686_31_gram224_run0 0 0 1 7 (-149208029405667) false = box27686_31_gram224_left := by decide +kernel

private def box27686_31_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram224_run0 0 0 1 7 (-149208029405667) true).map Grid.toRows)
private def box27686_31_gram224_right : Option (Grid 12) := box27686_31_gram224_rightRows.map Grid.ofRows
private theorem box27686_31_gram224_right_eq : splitChild? row27686Orientation.signs box27686_31_gram224_run0 0 0 1 7 (-149208029405667) true = box27686_31_gram224_right := by decide +kernel

private def box27686_31_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram224_left.bind (run row27686Orientation.signs 22 0xa9b8ba98a9839873ba81a9409740b19887a3b193819398739173a341a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_31_gram225_run0 : Option (Grid 12) := box27686_31_gram225_run0Rows.map Grid.ofRows
private theorem box27686_31_gram225_run0_eq : (box27686_31_gram224_left.bind (run row27686Orientation.signs 22 0xa9b8ba98a9839873ba81a9409740b19887a3b193819398739173a341a0414031974087a3a471a37143717031)) = box27686_31_gram225_run0 := by decide +kernel

private theorem box27686_31_gram225_run : box27686_31_gram224_left.bind (run row27686Orientation.signs 22 0xa9b8ba98a9839873ba81a9409740b19887a3b193819398739173a341a0414031974087a3a471a37143717031) = box27686_31_gram225_run0 :=
  box27686_31_gram225_run0_eq

def box27686_31_gram225 : Tree 12 := .close 22 0xa9b8ba98a9839873ba81a9409740b19887a3b193819398739173a341a0414031974087a3a471a37143717031
private theorem box27686_31_gram225_checked : box27686_31_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram225_run (by decide +kernel)

private def box27686_31_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram224_right.bind (run row27686Orientation.signs 15 0x40a9a9b8ba81a940b198b1938193987391739740a0414031a47143717031))).map Grid.toRows)
private def box27686_31_gram226_run0 : Option (Grid 12) := box27686_31_gram226_run0Rows.map Grid.ofRows
private theorem box27686_31_gram226_run0_eq : (box27686_31_gram224_right.bind (run row27686Orientation.signs 15 0x40a9a9b8ba81a940b198b1938193987391739740a0414031a47143717031)) = box27686_31_gram226_run0 := by decide +kernel

private theorem box27686_31_gram226_run : box27686_31_gram224_right.bind (run row27686Orientation.signs 15 0x40a9a9b8ba81a940b198b1938193987391739740a0414031a47143717031) = box27686_31_gram226_run0 :=
  box27686_31_gram226_run0_eq

def box27686_31_gram226 : Tree 12 := .close 15 0x40a9a9b8ba81a940b198b1938193987391739740a0414031a47143717031
private theorem box27686_31_gram226_checked : box27686_31_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram226_run (by decide +kernel)

def box27686_31_gram224 : Tree 12 := .split 6 0xb398987387a3a341a471a051 1 7 (-149208029405667) box27686_31_gram225 box27686_31_gram226
private theorem box27686_31_gram224_checked : box27686_31_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram224_run box27686_31_gram224_left_eq box27686_31_gram224_right_eq box27686_31_gram225_checked box27686_31_gram226_checked

private def box27686_31_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram223_right.bind (run row27686Orientation.signs 32 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a34197a0a490b3a9a9b8b7a8ba81b198b1a5b573b7a8b3988193b7839873ba8191a587a3b1938193a351a940b39891a5987395735371a041a94087a375a1a051a341))).map Grid.toRows)
private def box27686_31_gram227_run0 : Option (Grid 12) := box27686_31_gram227_run0Rows.map Grid.ofRows
private theorem box27686_31_gram227_run0_eq : (box27686_31_gram223_right.bind (run row27686Orientation.signs 32 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a34197a0a490b3a9a9b8b7a8ba81b198b1a5b573b7a8b3988193b7839873ba8191a587a3b1938193a351a940b39891a5987395735371a041a94087a375a1a051a341)) = box27686_31_gram227_run0 := by decide +kernel

private def box27686_31_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram227_run0.bind (run row27686Orientation.signs 26 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a341))).map Grid.toRows)
private def box27686_31_gram227_run32 : Option (Grid 12) := box27686_31_gram227_run32Rows.map Grid.ofRows
private theorem box27686_31_gram227_run32_eq : (box27686_31_gram227_run0.bind (run row27686Orientation.signs 26 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a341)) = box27686_31_gram227_run32 := by decide +kernel

private theorem box27686_31_gram227_run : box27686_31_gram223_right.bind (run row27686Orientation.signs 58 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a34197a0a490b3a9a9b8b7a8ba81b198b1a5b573b7a8b3988193b7839873ba8191a587a3b1938193a351a940b39891a5987395735371a041a94087a375a1a051a341) = box27686_31_gram227_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a34197a0a490b3a9a9b8b7a8ba81b198b1a5b573b7a8b3988193b7839873ba8191a587a3b1938193a351a940b39891a5987395735371a041a94087a375a1a051a341 box27686_31_gram227_run0_eq (box27686_31_gram227_run32_eq)

def box27686_31_gram227 : Tree 12 := .close 58 0x81b9b1a5917497a381939873b5739173b753b781a3419731a490b7a8b198b397917497a387a38193b783b5739173a0739073a34197a0a490b3a9a9b8b7a8ba81b198b1a5b573b7a8b3988193b7839873ba8191a587a3b1938193a351a940b39891a5987395735371a041a94087a375a1a051a341
private theorem box27686_31_gram227_checked : box27686_31_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram223_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram227_run (by decide +kernel)

def box27686_31_gram223 : Tree 12 := .split 17 0x879398739740879340319870974087a3879391739073807350734371753170319870 1 10 (153676122173985) box27686_31_gram224 box27686_31_gram227
private theorem box27686_31_gram223_checked : box27686_31_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram223_run box27686_31_gram223_left_eq box27686_31_gram223_right_eq box27686_31_gram224_checked box27686_31_gram227_checked

def box27686_31_gram217 : Tree 12 := .split 9 0x87a380a3a341a04197409574a47197417031 3 7 (-12912544200996) box27686_31_gram218 box27686_31_gram223
theorem box27686_31_gram217_checked : box27686_31_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram217_run box27686_31_gram217_left_eq box27686_31_gram217_right_eq box27686_31_gram218_checked box27686_31_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
