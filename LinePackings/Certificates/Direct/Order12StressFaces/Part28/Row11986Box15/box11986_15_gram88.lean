module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.Bounds

/-! # Gram checks for row 11986 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram76_right.bind (run row11986Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box11986_15_gram88_run0 : Option (Grid 12) := box11986_15_gram88_run0Rows.map Grid.ofRows
private theorem box11986_15_gram88_run0_eq : (box11986_15_gram76_right.bind (run row11986Orientation.signs 1 0xb0a8)) = box11986_15_gram88_run0 := by decide +kernel

private theorem box11986_15_gram88_run : box11986_15_gram76_right.bind (run row11986Orientation.signs 1 0xb0a8) = box11986_15_gram88_run0 :=
  box11986_15_gram88_run0_eq

private def box11986_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram88_run0 0 0 0 5 (132812140036813) false).map Grid.toRows)
private def box11986_15_gram88_left : Option (Grid 12) := box11986_15_gram88_leftRows.map Grid.ofRows
private theorem box11986_15_gram88_left_eq : splitChild? row11986Orientation.signs box11986_15_gram88_run0 0 0 0 5 (132812140036813) false = box11986_15_gram88_left := by decide +kernel

private def box11986_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram88_run0 0 0 0 5 (132812140036813) true).map Grid.toRows)
private def box11986_15_gram88_right : Option (Grid 12) := box11986_15_gram88_rightRows.map Grid.ofRows
private theorem box11986_15_gram88_right_eq : splitChild? row11986Orientation.signs box11986_15_gram88_run0 0 0 0 5 (132812140036813) true = box11986_15_gram88_right := by decide +kernel

private def box11986_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram88_left.bind (run row11986Orientation.signs 11 0x403143104031431040314310403143104031431040a5))).map Grid.toRows)
private def box11986_15_gram89_run0 : Option (Grid 12) := box11986_15_gram89_run0Rows.map Grid.ofRows
private theorem box11986_15_gram89_run0_eq : (box11986_15_gram88_left.bind (run row11986Orientation.signs 11 0x403143104031431040314310403143104031431040a5)) = box11986_15_gram89_run0 := by decide +kernel

private theorem box11986_15_gram89_run : box11986_15_gram88_left.bind (run row11986Orientation.signs 11 0x403143104031431040314310403143104031431040a5) = box11986_15_gram89_run0 :=
  box11986_15_gram89_run0_eq

private def box11986_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram89_run0 0 0 0 10 (192060086102137) false).map Grid.toRows)
private def box11986_15_gram89_left : Option (Grid 12) := box11986_15_gram89_leftRows.map Grid.ofRows
private theorem box11986_15_gram89_left_eq : splitChild? row11986Orientation.signs box11986_15_gram89_run0 0 0 0 10 (192060086102137) false = box11986_15_gram89_left := by decide +kernel

private def box11986_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram89_run0 0 0 0 10 (192060086102137) true).map Grid.toRows)
private def box11986_15_gram89_right : Option (Grid 12) := box11986_15_gram89_rightRows.map Grid.ofRows
private theorem box11986_15_gram89_right_eq : splitChild? row11986Orientation.signs box11986_15_gram89_run0 0 0 0 10 (192060086102137) true = box11986_15_gram89_right := by decide +kernel

private def box11986_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram89_left.bind (run row11986Orientation.signs 32 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a7837083845380434031a340431084ba40a550a454a34031b480a310431040a5a15454a38453403151a0a310431040a5a15454a3403154a0a310431040a5403154a051a0a1504310))).map Grid.toRows)
private def box11986_15_gram90_run0 : Option (Grid 12) := box11986_15_gram90_run0Rows.map Grid.ofRows
private theorem box11986_15_gram90_run0_eq : (box11986_15_gram89_left.bind (run row11986Orientation.signs 32 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a7837083845380434031a340431084ba40a550a454a34031b480a310431040a5a15454a38453403151a0a310431040a5a15454a3403154a0a310431040a5403154a051a0a1504310)) = box11986_15_gram90_run0 := by decide +kernel

private def box11986_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram90_run0.bind (run row11986Orientation.signs 18 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a783708384538043))).map Grid.toRows)
private def box11986_15_gram90_run32 : Option (Grid 12) := box11986_15_gram90_run32Rows.map Grid.ofRows
private theorem box11986_15_gram90_run32_eq : (box11986_15_gram90_run0.bind (run row11986Orientation.signs 18 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a783708384538043)) = box11986_15_gram90_run32 := by decide +kernel

private theorem box11986_15_gram90_run : box11986_15_gram89_left.bind (run row11986Orientation.signs 50 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a7837083845380434031a340431084ba40a550a454a34031b480a310431040a5a15454a38453403151a0a310431040a5a15454a3403154a0a310431040a5403154a051a0a1504310) = box11986_15_gram90_run32 :=
  run_from_eq row11986Orientation.signs 32 18 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a7837083845380434031a340431084ba40a550a454a34031b480a310431040a5a15454a38453403151a0a310431040a5a15454a3403154a0a310431040a5403154a051a0a1504310 box11986_15_gram90_run0_eq (box11986_15_gram90_run32_eq)

def box11986_15_gram90 : Tree 12 := .close 50 0xb07474537041403174b054a0b480431074bab0a840a550a4b08454a3a7837083845380434031a340431084ba40a550a454a34031b480a310431040a5a15454a38453403151a0a310431040a5a15454a3403154a0a310431040a5403154a051a0a1504310
private theorem box11986_15_gram90_checked : box11986_15_gram90.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box11986_15_gram90_run (by decide +kernel)

private def box11986_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram89_right.bind (run row11986Orientation.signs 32 0x4031431040a550a454834031431084ba40a554a34031b480431054ba40a584534031b480431054ba40a58453403154a0b480b570a3104310b0a840a58453a150))).map Grid.toRows)
private def box11986_15_gram91_run0 : Option (Grid 12) := box11986_15_gram91_run0Rows.map Grid.ofRows
private theorem box11986_15_gram91_run0_eq : (box11986_15_gram89_right.bind (run row11986Orientation.signs 32 0x4031431040a550a454834031431084ba40a554a34031b480431054ba40a584534031b480431054ba40a58453403154a0b480b570a3104310b0a840a58453a150)) = box11986_15_gram91_run0 := by decide +kernel

private theorem box11986_15_gram91_run : box11986_15_gram89_right.bind (run row11986Orientation.signs 32 0x4031431040a550a454834031431084ba40a554a34031b480431054ba40a584534031b480431054ba40a58453403154a0b480b570a3104310b0a840a58453a150) = box11986_15_gram91_run0 :=
  box11986_15_gram91_run0_eq

def box11986_15_gram91 : Tree 12 := .close 32 0x4031431040a550a454834031431084ba40a554a34031b480431054ba40a584534031b480431054ba40a58453403154a0b480b570a3104310b0a840a58453a150
private theorem box11986_15_gram91_checked : box11986_15_gram91.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box11986_15_gram91_run (by decide +kernel)

def box11986_15_gram89 : Tree 12 := .split 11 0x403143104031431040314310403143104031431040a5 0 10 (192060086102137) box11986_15_gram90 box11986_15_gram91
private theorem box11986_15_gram89_checked : box11986_15_gram89.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram89_run box11986_15_gram89_left_eq box11986_15_gram89_right_eq box11986_15_gram90_checked box11986_15_gram91_checked

private def box11986_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram88_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_15_gram92_run0 : Option (Grid 12) := box11986_15_gram92_run0Rows.map Grid.ofRows
private theorem box11986_15_gram92_run0_eq : (box11986_15_gram88_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_15_gram92_run0 := by decide +kernel

private theorem box11986_15_gram92_run : box11986_15_gram88_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_15_gram92_run0 :=
  box11986_15_gram92_run0_eq

def box11986_15_gram92 : Tree 12 := .close 1 0x5130
private theorem box11986_15_gram92_checked : box11986_15_gram92.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box11986_15_gram92_run (by decide +kernel)

def box11986_15_gram88 : Tree 12 := .split 1 0xb0a8 0 5 (132812140036813) box11986_15_gram89 box11986_15_gram92
theorem box11986_15_gram88_checked : box11986_15_gram88.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box11986_15_gram88_run box11986_15_gram88_left_eq box11986_15_gram88_right_eq box11986_15_gram89_checked box11986_15_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
