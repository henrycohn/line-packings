module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

/-! # Gram checks for row 28422 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_13_gram7_run0 : Option (Grid 12) := box28422_13_gram7_run0Rows.map Grid.ofRows
private theorem box28422_13_gram7_run0_eq : (box28422_13_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_13_gram7_run0 := by decide +kernel

private theorem box28422_13_gram7_run : box28422_13_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_13_gram7_run0 :=
  box28422_13_gram7_run0_eq

private def box28422_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram7_run0 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box28422_13_gram7_left : Option (Grid 12) := box28422_13_gram7_leftRows.map Grid.ofRows
private theorem box28422_13_gram7_left_eq : splitChild? row28422Orientation.signs box28422_13_gram7_run0 0 0 0 7 (163640562402261) false = box28422_13_gram7_left := by decide +kernel

private def box28422_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram7_run0 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box28422_13_gram7_right : Option (Grid 12) := box28422_13_gram7_rightRows.map Grid.ofRows
private theorem box28422_13_gram7_right_eq : splitChild? row28422Orientation.signs box28422_13_gram7_run0 0 0 0 7 (163640562402261) true = box28422_13_gram7_right := by decide +kernel

private def box28422_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram7_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_13_gram8_run0 : Option (Grid 12) := box28422_13_gram8_run0Rows.map Grid.ofRows
private theorem box28422_13_gram8_run0_eq : (box28422_13_gram7_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_13_gram8_run0 := by decide +kernel

private theorem box28422_13_gram8_run : box28422_13_gram7_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_13_gram8_run0 :=
  box28422_13_gram8_run0_eq

private def box28422_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram8_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box28422_13_gram8_left : Option (Grid 12) := box28422_13_gram8_leftRows.map Grid.ofRows
private theorem box28422_13_gram8_left_eq : splitChild? row28422Orientation.signs box28422_13_gram8_run0 0 0 4 7 (-163640562402262) false = box28422_13_gram8_left := by decide +kernel

private def box28422_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram8_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box28422_13_gram8_right : Option (Grid 12) := box28422_13_gram8_rightRows.map Grid.ofRows
private theorem box28422_13_gram8_right_eq : splitChild? row28422Orientation.signs box28422_13_gram8_run0 0 0 4 7 (-163640562402262) true = box28422_13_gram8_right := by decide +kernel

private def box28422_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4))).map Grid.toRows)
private def box28422_13_gram9_run0 : Option (Grid 12) := box28422_13_gram9_run0Rows.map Grid.ofRows
private theorem box28422_13_gram9_run0_eq : (box28422_13_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4)) = box28422_13_gram9_run0 := by decide +kernel

private theorem box28422_13_gram9_run : box28422_13_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4) = box28422_13_gram9_run0 :=
  box28422_13_gram9_run0_eq

def box28422_13_gram9 : Tree 12 := .close 2 0x948797a4
private theorem box28422_13_gram9_checked : box28422_13_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram9_run (by decide +kernel)

private def box28422_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram8_right.bind (run row28422Orientation.signs 32 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740a34070a9a097b08450a354a1b451b051a190a9409740a34070a9a09750a354a1a091b481a190a9409740a34070a9a097b1a5a041a190a940a09797a4a9749740))).map Grid.toRows)
private def box28422_13_gram10_run0 : Option (Grid 12) := box28422_13_gram10_run0Rows.map Grid.ofRows
private theorem box28422_13_gram10_run0_eq : (box28422_13_gram8_right.bind (run row28422Orientation.signs 32 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740a34070a9a097b08450a354a1b451b051a190a9409740a34070a9a09750a354a1a091b481a190a9409740a34070a9a097b1a5a041a190a940a09797a4a9749740)) = box28422_13_gram10_run0 := by decide +kernel

private def box28422_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram10_run0.bind (run row28422Orientation.signs 32 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740))).map Grid.toRows)
private def box28422_13_gram10_run32 : Option (Grid 12) := box28422_13_gram10_run32Rows.map Grid.ofRows
private theorem box28422_13_gram10_run32_eq : (box28422_13_gram10_run0.bind (run row28422Orientation.signs 32 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740)) = box28422_13_gram10_run32 := by decide +kernel

private def box28422_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram10_run32.bind (run row28422Orientation.signs 17 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5))).map Grid.toRows)
private def box28422_13_gram10_run64 : Option (Grid 12) := box28422_13_gram10_run64Rows.map Grid.ofRows
private theorem box28422_13_gram10_run64_eq : (box28422_13_gram10_run32.bind (run row28422Orientation.signs 17 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5)) = box28422_13_gram10_run64 := by decide +kernel

private theorem box28422_13_gram10_run : box28422_13_gram8_right.bind (run row28422Orientation.signs 81 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740a34070a9a097b08450a354a1b451b051a190a9409740a34070a9a09750a354a1a091b481a190a9409740a34070a9a097b1a5a041a190a940a09797a4a9749740) = box28422_13_gram10_run64 :=
  run_from_eq row28422Orientation.signs 32 49 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740a34070a9a097b08450a354a1b451b051a190a9409740a34070a9a09750a354a1a091b481a190a9409740a34070a9a097b1a5a041a190a940a09797a4a9749740 box28422_13_gram10_run0_eq (run_from_eq row28422Orientation.signs 32 17 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740 box28422_13_gram10_run32_eq (box28422_13_gram10_run64_eq))

private def box28422_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram10_run64 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box28422_13_gram10_left : Option (Grid 12) := box28422_13_gram10_leftRows.map Grid.ofRows
private theorem box28422_13_gram10_left_eq : splitChild? row28422Orientation.signs box28422_13_gram10_run64 0 0 4 7 (-140980850685607) false = box28422_13_gram10_left := by decide +kernel

private def box28422_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram10_run64 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box28422_13_gram10_right : Option (Grid 12) := box28422_13_gram10_rightRows.map Grid.ofRows
private theorem box28422_13_gram10_right_eq : splitChild? row28422Orientation.signs box28422_13_gram10_run64 0 0 4 7 (-140980850685607) true = box28422_13_gram10_right := by decide +kernel

private def box28422_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram10_left.bind (run row28422Orientation.signs 19 0xa1b5b184849398b1b491b981ba90b49098a7b1a597a4ba91b091b981b481b081ba51b451b9a0))).map Grid.toRows)
private def box28422_13_gram11_run0 : Option (Grid 12) := box28422_13_gram11_run0Rows.map Grid.ofRows
private theorem box28422_13_gram11_run0_eq : (box28422_13_gram10_left.bind (run row28422Orientation.signs 19 0xa1b5b184849398b1b491b981ba90b49098a7b1a597a4ba91b091b981b481b081ba51b451b9a0)) = box28422_13_gram11_run0 := by decide +kernel

private theorem box28422_13_gram11_run : box28422_13_gram10_left.bind (run row28422Orientation.signs 19 0xa1b5b184849398b1b491b981ba90b49098a7b1a597a4ba91b091b981b481b081ba51b451b9a0) = box28422_13_gram11_run0 :=
  box28422_13_gram11_run0_eq

def box28422_13_gram11 : Tree 12 := .close 19 0xa1b5b184849398b1b491b981ba90b49098a7b1a597a4ba91b091b981b481b081ba51b451b9a0
private theorem box28422_13_gram11_checked : box28422_13_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram11_run (by decide +kernel)

private def box28422_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram10_right.bind (run row28422Orientation.signs 12 0x90848074849398b1b971b1a571a4ba91b781ba5171909740))).map Grid.toRows)
private def box28422_13_gram12_run0 : Option (Grid 12) := box28422_13_gram12_run0Rows.map Grid.ofRows
private theorem box28422_13_gram12_run0_eq : (box28422_13_gram10_right.bind (run row28422Orientation.signs 12 0x90848074849398b1b971b1a571a4ba91b781ba5171909740)) = box28422_13_gram12_run0 := by decide +kernel

private theorem box28422_13_gram12_run : box28422_13_gram10_right.bind (run row28422Orientation.signs 12 0x90848074849398b1b971b1a571a4ba91b781ba5171909740) = box28422_13_gram12_run0 :=
  box28422_13_gram12_run0_eq

def box28422_13_gram12 : Tree 12 := .close 12 0x90848074849398b1b971b1a571a4ba91b781ba5171909740
private theorem box28422_13_gram12_checked : box28422_13_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram12_run (by decide +kernel)

def box28422_13_gram10 : Tree 12 := .split 81 0xb1a5ba91ba51b1a5ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90b1a5b084b481b451b051ba90b1a5b08450a354a1b481b451b051ba90a190a940a340a097b1a5b08450a3b481b451ba90b1a5b08454a1b451b051ba90a190a9409740a34070a9a097b08450a354a1b451b051a190a9409740a34070a9a09750a354a1a091b481a190a9409740a34070a9a097b1a5a041a190a940a09797a4a9749740 4 7 (-140980850685607) box28422_13_gram11 box28422_13_gram12
private theorem box28422_13_gram10_checked : box28422_13_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram10_run box28422_13_gram10_left_eq box28422_13_gram10_right_eq box28422_13_gram11_checked box28422_13_gram12_checked

def box28422_13_gram8 : Tree 12 := .split 2 0x97817190 4 7 (-163640562402262) box28422_13_gram9 box28422_13_gram10
private theorem box28422_13_gram8_checked : box28422_13_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram8_run box28422_13_gram8_left_eq box28422_13_gram8_right_eq box28422_13_gram9_checked box28422_13_gram10_checked

private theorem box28422_13_gram13_run : box28422_13_gram7_right.bind (run row28422Orientation.signs 0 0x0) = box28422_13_gram7_right :=
  run_from_zero row28422Orientation.signs 0 box28422_13_gram7_right

private def box28422_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram7_right 0 0 4 7 (-156008450122548) false).map Grid.toRows)
private def box28422_13_gram13_left : Option (Grid 12) := box28422_13_gram13_leftRows.map Grid.ofRows
private theorem box28422_13_gram13_left_eq : splitChild? row28422Orientation.signs box28422_13_gram7_right 0 0 4 7 (-156008450122548) false = box28422_13_gram13_left := by decide +kernel

private def box28422_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram7_right 0 0 4 7 (-156008450122548) true).map Grid.toRows)
private def box28422_13_gram13_right : Option (Grid 12) := box28422_13_gram13_rightRows.map Grid.ofRows
private theorem box28422_13_gram13_right_eq : splitChild? row28422Orientation.signs box28422_13_gram7_right 0 0 4 7 (-156008450122548) true = box28422_13_gram13_right := by decide +kernel

private def box28422_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram13_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_13_gram14_run0 : Option (Grid 12) := box28422_13_gram14_run0Rows.map Grid.ofRows
private theorem box28422_13_gram14_run0_eq : (box28422_13_gram13_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_13_gram14_run0 := by decide +kernel

private theorem box28422_13_gram14_run : box28422_13_gram13_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_13_gram14_run0 :=
  box28422_13_gram14_run0_eq

def box28422_13_gram14 : Tree 12 := .close 1 0x8074
private theorem box28422_13_gram14_checked : box28422_13_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram14_run (by decide +kernel)

private def box28422_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram13_right.bind (run row28422Orientation.signs 1 0x7184))).map Grid.toRows)
private def box28422_13_gram15_run0 : Option (Grid 12) := box28422_13_gram15_run0Rows.map Grid.ofRows
private theorem box28422_13_gram15_run0_eq : (box28422_13_gram13_right.bind (run row28422Orientation.signs 1 0x7184)) = box28422_13_gram15_run0 := by decide +kernel

private theorem box28422_13_gram15_run : box28422_13_gram13_right.bind (run row28422Orientation.signs 1 0x7184) = box28422_13_gram15_run0 :=
  box28422_13_gram15_run0_eq

private def box28422_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram15_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box28422_13_gram15_left : Option (Grid 12) := box28422_13_gram15_leftRows.map Grid.ofRows
private theorem box28422_13_gram15_left_eq : splitChild? row28422Orientation.signs box28422_13_gram15_run0 0 0 0 7 (186300274118917) false = box28422_13_gram15_left := by decide +kernel

private def box28422_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram15_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box28422_13_gram15_right : Option (Grid 12) := box28422_13_gram15_rightRows.map Grid.ofRows
private theorem box28422_13_gram15_right_eq : splitChild? row28422Orientation.signs box28422_13_gram15_run0 0 0 0 7 (186300274118917) true = box28422_13_gram15_right := by decide +kernel

private def box28422_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram15_left.bind (run row28422Orientation.signs 18 0xa097a0416390a190a940a09797817190a940a097a9749283607297817190827032707340))).map Grid.toRows)
private def box28422_13_gram16_run0 : Option (Grid 12) := box28422_13_gram16_run0Rows.map Grid.ofRows
private theorem box28422_13_gram16_run0_eq : (box28422_13_gram15_left.bind (run row28422Orientation.signs 18 0xa097a0416390a190a940a09797817190a940a097a9749283607297817190827032707340)) = box28422_13_gram16_run0 := by decide +kernel

private theorem box28422_13_gram16_run : box28422_13_gram15_left.bind (run row28422Orientation.signs 18 0xa097a0416390a190a940a09797817190a940a097a9749283607297817190827032707340) = box28422_13_gram16_run0 :=
  box28422_13_gram16_run0_eq

private def box28422_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram16_run0 0 0 4 7 (-137164794545750) false).map Grid.toRows)
private def box28422_13_gram16_left : Option (Grid 12) := box28422_13_gram16_leftRows.map Grid.ofRows
private theorem box28422_13_gram16_left_eq : splitChild? row28422Orientation.signs box28422_13_gram16_run0 0 0 4 7 (-137164794545750) false = box28422_13_gram16_left := by decide +kernel

private def box28422_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram16_run0 0 0 4 7 (-137164794545750) true).map Grid.toRows)
private def box28422_13_gram16_right : Option (Grid 12) := box28422_13_gram16_rightRows.map Grid.ofRows
private theorem box28422_13_gram16_right_eq : splitChild? row28422Orientation.signs box28422_13_gram16_run0 0 0 4 7 (-137164794545750) true = box28422_13_gram16_right := by decide +kernel

private def box28422_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram16_left.bind (run row28422Orientation.signs 32 0xb1a5ba90b084b471b451b1a5ba90a940a097a940a097b05154915091978195717190a940a0977184a17475a38493b0839781987175a47184807484939871974073407140))).map Grid.toRows)
private def box28422_13_gram17_run0 : Option (Grid 12) := box28422_13_gram17_run0Rows.map Grid.ofRows
private theorem box28422_13_gram17_run0_eq : (box28422_13_gram16_left.bind (run row28422Orientation.signs 32 0xb1a5ba90b084b471b451b1a5ba90a940a097a940a097b05154915091978195717190a940a0977184a17475a38493b0839781987175a47184807484939871974073407140)) = box28422_13_gram17_run0 := by decide +kernel

private def box28422_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram17_run0.bind (run row28422Orientation.signs 2 0xb1a5ba90))).map Grid.toRows)
private def box28422_13_gram17_run32 : Option (Grid 12) := box28422_13_gram17_run32Rows.map Grid.ofRows
private theorem box28422_13_gram17_run32_eq : (box28422_13_gram17_run0.bind (run row28422Orientation.signs 2 0xb1a5ba90)) = box28422_13_gram17_run32 := by decide +kernel

private theorem box28422_13_gram17_run : box28422_13_gram16_left.bind (run row28422Orientation.signs 34 0xb1a5ba90b084b471b451b1a5ba90a940a097a940a097b05154915091978195717190a940a0977184a17475a38493b0839781987175a47184807484939871974073407140) = box28422_13_gram17_run32 :=
  run_from_eq row28422Orientation.signs 32 2 0xb1a5ba90b084b471b451b1a5ba90a940a097a940a097b05154915091978195717190a940a0977184a17475a38493b0839781987175a47184807484939871974073407140 box28422_13_gram17_run0_eq (box28422_13_gram17_run32_eq)

private def box28422_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram17_run32 0 0 0 7 (174970418260589) false).map Grid.toRows)
private def box28422_13_gram17_left : Option (Grid 12) := box28422_13_gram17_leftRows.map Grid.ofRows
private theorem box28422_13_gram17_left_eq : splitChild? row28422Orientation.signs box28422_13_gram17_run32 0 0 0 7 (174970418260589) false = box28422_13_gram17_left := by decide +kernel

private def box28422_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram17_run32 0 0 0 7 (174970418260589) true).map Grid.toRows)
private def box28422_13_gram17_right : Option (Grid 12) := box28422_13_gram17_rightRows.map Grid.ofRows
private theorem box28422_13_gram17_right_eq : splitChild? row28422Orientation.signs box28422_13_gram17_run32 0 0 0 7 (174970418260589) true = box28422_13_gram17_right := by decide +kernel

private def box28422_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram17_left.bind (run row28422Orientation.signs 32 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190a940a34098a7a097b1a5b08475a3a8935491a0919571b4715371b451b051b9a0ba90a940a340a07475a3849354915091b7819871957171909270974073407140))).map Grid.toRows)
private def box28422_13_gram18_run0 : Option (Grid 12) := box28422_13_gram18_run0Rows.map Grid.ofRows
private theorem box28422_13_gram18_run0_eq : (box28422_13_gram17_left.bind (run row28422Orientation.signs 32 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190a940a34098a7a097b1a5b08475a3a8935491a0919571b4715371b451b051b9a0ba90a940a340a07475a3849354915091b7819871957171909270974073407140)) = box28422_13_gram18_run0 := by decide +kernel

private def box28422_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram18_run0.bind (run row28422Orientation.signs 32 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190))).map Grid.toRows)
private def box28422_13_gram18_run32 : Option (Grid 12) := box28422_13_gram18_run32Rows.map Grid.ofRows
private theorem box28422_13_gram18_run32_eq : (box28422_13_gram18_run0.bind (run row28422Orientation.signs 32 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190)) = box28422_13_gram18_run32 := by decide +kernel

private def box28422_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram18_run32.bind (run row28422Orientation.signs 7 0x9720971071a992b6b296a1b5b984))).map Grid.toRows)
private def box28422_13_gram18_run64 : Option (Grid 12) := box28422_13_gram18_run64Rows.map Grid.ofRows
private theorem box28422_13_gram18_run64_eq : (box28422_13_gram18_run32.bind (run row28422Orientation.signs 7 0x9720971071a992b6b296a1b5b984)) = box28422_13_gram18_run64 := by decide +kernel

private theorem box28422_13_gram18_run : box28422_13_gram17_left.bind (run row28422Orientation.signs 71 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190a940a34098a7a097b1a5b08475a3a8935491a0919571b4715371b451b051b9a0ba90a940a340a07475a3849354915091b7819871957171909270974073407140) = box28422_13_gram18_run64 :=
  run_from_eq row28422Orientation.signs 32 39 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190a940a34098a7a097b1a5b08475a3a8935491a0919571b4715371b451b051b9a0ba90a940a340a07475a3849354915091b7819871957171909270974073407140 box28422_13_gram18_run0_eq (run_from_eq row28422Orientation.signs 32 7 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190 box28422_13_gram18_run32_eq (box28422_13_gram18_run64_eq))

def box28422_13_gram18 : Tree 12 := .close 71 0x9720971071a992b6b296a1b5b984b184849398b1b981b481ba90b490b1a5b084b49384938193b091b981b481ba51b9a0ba90b39898a7b3a5b1a5b084a89384938193b4715371ba51b451ba90a190a940a34098a7a097b1a5b08475a3a8935491a0919571b4715371b451b051b9a0ba90a940a340a07475a3849354915091b7819871957171909270974073407140
private theorem box28422_13_gram18_checked : box28422_13_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram18_run (by decide +kernel)

private def box28422_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram17_right.bind (run row28422Orientation.signs 32 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a893928321735491b7819571b451ba90719092708270a9402130a0977184b084a074807475a38493819397839873827354919571b4715371b45171903270974073407320))).map Grid.toRows)
private def box28422_13_gram19_run0 : Option (Grid 12) := box28422_13_gram19_run0Rows.map Grid.ofRows
private theorem box28422_13_gram19_run0_eq : (box28422_13_gram17_right.bind (run row28422Orientation.signs 32 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a893928321735491b7819571b451ba90719092708270a9402130a0977184b084a074807475a38493819397839873827354919571b4715371b45171903270974073407320)) = box28422_13_gram19_run0 := by decide +kernel

private def box28422_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram19_run0.bind (run row28422Orientation.signs 32 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a8939283))).map Grid.toRows)
private def box28422_13_gram19_run32 : Option (Grid 12) := box28422_13_gram19_run32Rows.map Grid.ofRows
private theorem box28422_13_gram19_run32_eq : (box28422_13_gram19_run0.bind (run row28422Orientation.signs 32 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a8939283)) = box28422_13_gram19_run32 := by decide +kernel

private def box28422_13_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram19_run32.bind (run row28422Orientation.signs 2 0x70b8b084))).map Grid.toRows)
private def box28422_13_gram19_run64 : Option (Grid 12) := box28422_13_gram19_run64Rows.map Grid.ofRows
private theorem box28422_13_gram19_run64_eq : (box28422_13_gram19_run32.bind (run row28422Orientation.signs 2 0x70b8b084)) = box28422_13_gram19_run64 := by decide +kernel

private theorem box28422_13_gram19_run : box28422_13_gram17_right.bind (run row28422Orientation.signs 66 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a893928321735491b7819571b451ba90719092708270a9402130a0977184b084a074807475a38493819397839873827354919571b4715371b45171903270974073407320) = box28422_13_gram19_run64 :=
  run_from_eq row28422Orientation.signs 32 34 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a893928321735491b7819571b451ba90719092708270a9402130a0977184b084a074807475a38493819397839873827354919571b4715371b45171903270974073407320 box28422_13_gram19_run0_eq (run_from_eq row28422Orientation.signs 32 2 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a8939283 box28422_13_gram19_run32_eq (box28422_13_gram19_run64_eq))

def box28422_13_gram19 : Tree 12 := .close 66 0x70b8b084b072b732b091b781b481b3217190b296b1a5b9819781ba90b940b39898a7b1a57184b084a89384938193b091b471b451ba90a94098a7a097b1a5b084a893928321735491b7819571b451ba90719092708270a9402130a0977184b084a074807475a38493819397839873827354919571b4715371b45171903270974073407320
private theorem box28422_13_gram19_checked : box28422_13_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram19_run (by decide +kernel)

def box28422_13_gram17 : Tree 12 := .split 34 0xb1a5ba90b084b471b451b1a5ba90a940a097a940a097b05154915091978195717190a940a0977184a17475a38493b0839781987175a47184807484939871974073407140 0 7 (174970418260589) box28422_13_gram18 box28422_13_gram19
private theorem box28422_13_gram17_checked : box28422_13_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram17_run box28422_13_gram17_left_eq box28422_13_gram17_right_eq box28422_13_gram18_checked box28422_13_gram19_checked

private def box28422_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram16_right.bind (run row28422Orientation.signs 18 0xb45175a4619354a1b051a190a940a09750a3a091a940b1a5a174a0747692719092709740))).map Grid.toRows)
private def box28422_13_gram20_run0 : Option (Grid 12) := box28422_13_gram20_run0Rows.map Grid.ofRows
private theorem box28422_13_gram20_run0_eq : (box28422_13_gram16_right.bind (run row28422Orientation.signs 18 0xb45175a4619354a1b051a190a940a09750a3a091a940b1a5a174a0747692719092709740)) = box28422_13_gram20_run0 := by decide +kernel

private theorem box28422_13_gram20_run : box28422_13_gram16_right.bind (run row28422Orientation.signs 18 0xb45175a4619354a1b051a190a940a09750a3a091a940b1a5a174a0747692719092709740) = box28422_13_gram20_run0 :=
  box28422_13_gram20_run0_eq

private def box28422_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram20_run0 0 0 0 7 (174970418260589) false).map Grid.toRows)
private def box28422_13_gram20_left : Option (Grid 12) := box28422_13_gram20_leftRows.map Grid.ofRows
private theorem box28422_13_gram20_left_eq : splitChild? row28422Orientation.signs box28422_13_gram20_run0 0 0 0 7 (174970418260589) false = box28422_13_gram20_left := by decide +kernel

private def box28422_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram20_run0 0 0 0 7 (174970418260589) true).map Grid.toRows)
private def box28422_13_gram20_right : Option (Grid 12) := box28422_13_gram20_rightRows.map Grid.ofRows
private theorem box28422_13_gram20_right_eq : splitChild? row28422Orientation.signs box28422_13_gram20_run0 0 0 0 7 (174970418260589) true = box28422_13_gram20_right := by decide +kernel

private def box28422_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram20_left.bind (run row28422Orientation.signs 31 0x905150a995b665a3a653b971a690a940a34063a9a6976597a097b796b1a595a375a360727632ba90a940a34063a9a697a097b087b7817190327097407340))).map Grid.toRows)
private def box28422_13_gram21_run0 : Option (Grid 12) := box28422_13_gram21_run0Rows.map Grid.ofRows
private theorem box28422_13_gram21_run0_eq : (box28422_13_gram20_left.bind (run row28422Orientation.signs 31 0x905150a995b665a3a653b971a690a940a34063a9a6976597a097b796b1a595a375a360727632ba90a940a34063a9a697a097b087b7817190327097407340)) = box28422_13_gram21_run0 := by decide +kernel

private theorem box28422_13_gram21_run : box28422_13_gram20_left.bind (run row28422Orientation.signs 31 0x905150a995b665a3a653b971a690a940a34063a9a6976597a097b796b1a595a375a360727632ba90a940a34063a9a697a097b087b7817190327097407340) = box28422_13_gram21_run0 :=
  box28422_13_gram21_run0_eq

def box28422_13_gram21 : Tree 12 := .close 31 0x905150a995b665a3a653b971a690a940a34063a9a6976597a097b796b1a595a375a360727632ba90a940a34063a9a697a097b087b7817190327097407340
private theorem box28422_13_gram21_checked : box28422_13_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram21_run (by decide +kernel)

private def box28422_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram20_right.bind (run row28422Orientation.signs 32 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097b08460727632b451b0516397b1a550a3763254919571b9a0ba90a940a340213063a9a697a097b08475a38493807376929871b471719092703270974073407320))).map Grid.toRows)
private def box28422_13_gram22_run0 : Option (Grid 12) := box28422_13_gram22_run0Rows.map Grid.ofRows
private theorem box28422_13_gram22_run0_eq : (box28422_13_gram20_right.bind (run row28422Orientation.signs 32 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097b08460727632b451b0516397b1a550a3763254919571b9a0ba90a940a340213063a9a697a097b08475a38493807376929871b471719092703270974073407320)) = box28422_13_gram22_run0 := by decide +kernel

private def box28422_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram22_run0.bind (run row28422Orientation.signs 32 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097))).map Grid.toRows)
private def box28422_13_gram22_run32 : Option (Grid 12) := box28422_13_gram22_run32Rows.map Grid.ofRows
private theorem box28422_13_gram22_run32_eq : (box28422_13_gram22_run0.bind (run row28422Orientation.signs 32 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097)) = box28422_13_gram22_run32 := by decide +kernel

private def box28422_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram22_run32.bind (run row28422Orientation.signs 32 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51))).map Grid.toRows)
private def box28422_13_gram22_run64 : Option (Grid 12) := box28422_13_gram22_run64Rows.map Grid.ofRows
private theorem box28422_13_gram22_run64_eq : (box28422_13_gram22_run32.bind (run row28422Orientation.signs 32 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51)) = box28422_13_gram22_run64 := by decide +kernel

private def box28422_13_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram22_run64.bind (run row28422Orientation.signs 1 0x6290))).map Grid.toRows)
private def box28422_13_gram22_run96 : Option (Grid 12) := box28422_13_gram22_run96Rows.map Grid.ofRows
private theorem box28422_13_gram22_run96_eq : (box28422_13_gram22_run64.bind (run row28422Orientation.signs 1 0x6290)) = box28422_13_gram22_run96 := by decide +kernel

private theorem box28422_13_gram22_run : box28422_13_gram20_right.bind (run row28422Orientation.signs 97 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097b08460727632b451b0516397b1a550a3763254919571b9a0ba90a940a340213063a9a697a097b08475a38493807376929871b471719092703270974073407320) = box28422_13_gram22_run96 :=
  run_from_eq row28422Orientation.signs 32 65 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097b08460727632b451b0516397b1a550a3763254919571b9a0ba90a940a340213063a9a697a097b08475a38493807376929871b471719092703270974073407320 box28422_13_gram22_run0_eq (run_from_eq row28422Orientation.signs 32 33 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097 box28422_13_gram22_run32_eq (run_from_eq row28422Orientation.signs 32 1 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51 box28422_13_gram22_run64_eq (box28422_13_gram22_run96_eq)))

def box28422_13_gram22 : Tree 12 := .close 97 0x62909270972060a992b6b296a6b565a3928360b2b07282b1b791b781b971ba51ba90a690b970a94063a9b296a6b5b1a5b084b9836072b791b091b7816571b471ba51b451ba90b3a5b1a5b062b091b781b061b9a0ba906097b1a5b0627632b061ba90a690a19063976197a0976097b1a560727632b061ba90a940a34063976197a097b08460727632b451b0516397b1a550a3763254919571b9a0ba90a940a340213063a9a697a097b08475a38493807376929871b471719092703270974073407320
private theorem box28422_13_gram22_checked : box28422_13_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram22_run (by decide +kernel)

def box28422_13_gram20 : Tree 12 := .split 18 0xb45175a4619354a1b051a190a940a09750a3a091a940b1a5a174a0747692719092709740 0 7 (174970418260589) box28422_13_gram21 box28422_13_gram22
private theorem box28422_13_gram20_checked : box28422_13_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram20_run box28422_13_gram20_left_eq box28422_13_gram20_right_eq box28422_13_gram21_checked box28422_13_gram22_checked

def box28422_13_gram16 : Tree 12 := .split 18 0xa097a0416390a190a940a09797817190a940a097a9749283607297817190827032707340 4 7 (-137164794545750) box28422_13_gram17 box28422_13_gram20
private theorem box28422_13_gram16_checked : box28422_13_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram16_run box28422_13_gram16_left_eq box28422_13_gram16_right_eq box28422_13_gram17_checked box28422_13_gram20_checked

private def box28422_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram15_right.bind (run row28422Orientation.signs 6 0x807452919781974071307320))).map Grid.toRows)
private def box28422_13_gram23_run0 : Option (Grid 12) := box28422_13_gram23_run0Rows.map Grid.ofRows
private theorem box28422_13_gram23_run0_eq : (box28422_13_gram15_right.bind (run row28422Orientation.signs 6 0x807452919781974071307320)) = box28422_13_gram23_run0 := by decide +kernel

private theorem box28422_13_gram23_run : box28422_13_gram15_right.bind (run row28422Orientation.signs 6 0x807452919781974071307320) = box28422_13_gram23_run0 :=
  box28422_13_gram23_run0_eq

private def box28422_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram23_run0 0 0 4 7 (-137164794545750) false).map Grid.toRows)
private def box28422_13_gram23_left : Option (Grid 12) := box28422_13_gram23_leftRows.map Grid.ofRows
private theorem box28422_13_gram23_left_eq : splitChild? row28422Orientation.signs box28422_13_gram23_run0 0 0 4 7 (-137164794545750) false = box28422_13_gram23_left := by decide +kernel

private def box28422_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram23_run0 0 0 4 7 (-137164794545750) true).map Grid.toRows)
private def box28422_13_gram23_right : Option (Grid 12) := box28422_13_gram23_rightRows.map Grid.ofRows
private theorem box28422_13_gram23_right_eq : splitChild? row28422Orientation.signs box28422_13_gram23_run0 0 0 4 7 (-137164794545750) true = box28422_13_gram23_right := by decide +kernel

private def box28422_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram23_left.bind (run row28422Orientation.signs 1 0x7043))).map Grid.toRows)
private def box28422_13_gram24_run0 : Option (Grid 12) := box28422_13_gram24_run0Rows.map Grid.ofRows
private theorem box28422_13_gram24_run0_eq : (box28422_13_gram23_left.bind (run row28422Orientation.signs 1 0x7043)) = box28422_13_gram24_run0 := by decide +kernel

private theorem box28422_13_gram24_run : box28422_13_gram23_left.bind (run row28422Orientation.signs 1 0x7043) = box28422_13_gram24_run0 :=
  box28422_13_gram24_run0_eq

def box28422_13_gram24 : Tree 12 := .close 1 0x7043
private theorem box28422_13_gram24_checked : box28422_13_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram24_run (by decide +kernel)

private def box28422_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram23_right.bind (run row28422Orientation.signs 2 0x95a3a974))).map Grid.toRows)
private def box28422_13_gram25_run0 : Option (Grid 12) := box28422_13_gram25_run0Rows.map Grid.ofRows
private theorem box28422_13_gram25_run0_eq : (box28422_13_gram23_right.bind (run row28422Orientation.signs 2 0x95a3a974)) = box28422_13_gram25_run0 := by decide +kernel

private theorem box28422_13_gram25_run : box28422_13_gram23_right.bind (run row28422Orientation.signs 2 0x95a3a974) = box28422_13_gram25_run0 :=
  box28422_13_gram25_run0_eq

private def box28422_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram25_run0 0 0 0 7 (197630129977245) false).map Grid.toRows)
private def box28422_13_gram25_left : Option (Grid 12) := box28422_13_gram25_leftRows.map Grid.ofRows
private theorem box28422_13_gram25_left_eq : splitChild? row28422Orientation.signs box28422_13_gram25_run0 0 0 0 7 (197630129977245) false = box28422_13_gram25_left := by decide +kernel

private def box28422_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram25_run0 0 0 0 7 (197630129977245) true).map Grid.toRows)
private def box28422_13_gram25_right : Option (Grid 12) := box28422_13_gram25_rightRows.map Grid.ofRows
private theorem box28422_13_gram25_right_eq : splitChild? row28422Orientation.signs box28422_13_gram25_run0 0 0 0 7 (197630129977245) true = box28422_13_gram25_right := by decide +kernel

private def box28422_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram25_left.bind (run row28422Orientation.signs 19 0xa087a893b051509195714231639071302130612075a397839283607275908270427032707340))).map Grid.toRows)
private def box28422_13_gram26_run0 : Option (Grid 12) := box28422_13_gram26_run0Rows.map Grid.ofRows
private theorem box28422_13_gram26_run0_eq : (box28422_13_gram25_left.bind (run row28422Orientation.signs 19 0xa087a893b051509195714231639071302130612075a397839283607275908270427032707340)) = box28422_13_gram26_run0 := by decide +kernel

private theorem box28422_13_gram26_run : box28422_13_gram25_left.bind (run row28422Orientation.signs 19 0xa087a893b051509195714231639071302130612075a397839283607275908270427032707340) = box28422_13_gram26_run0 :=
  box28422_13_gram26_run0_eq

private def box28422_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram26_run0 0 0 4 7 (-127742966757351) false).map Grid.toRows)
private def box28422_13_gram26_left : Option (Grid 12) := box28422_13_gram26_leftRows.map Grid.ofRows
private theorem box28422_13_gram26_left_eq : splitChild? row28422Orientation.signs box28422_13_gram26_run0 0 0 4 7 (-127742966757351) false = box28422_13_gram26_left := by decide +kernel

private def box28422_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram26_run0 0 0 4 7 (-127742966757351) true).map Grid.toRows)
private def box28422_13_gram26_right : Option (Grid 12) := box28422_13_gram26_rightRows.map Grid.ofRows
private theorem box28422_13_gram26_right_eq : splitChild? row28422Orientation.signs box28422_13_gram26_run0 0 0 4 7 (-127742966757351) true = box28422_13_gram26_right := by decide +kernel

private def box28422_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram26_left.bind (run row28422Orientation.signs 32 0xb253b382b3525321b2965296b9838273b352957165715371b26152612130921032106197b1a575a352a3a2735273763271325371ba90a19021303210b3986397a097b084a97475a32173807397437692b43298719271974073407140))).map Grid.toRows)
private def box28422_13_gram27_run0 : Option (Grid 12) := box28422_13_gram27_run0Rows.map Grid.ofRows
private theorem box28422_13_gram27_run0_eq : (box28422_13_gram26_left.bind (run row28422Orientation.signs 32 0xb253b382b3525321b2965296b9838273b352957165715371b26152612130921032106197b1a575a352a3a2735273763271325371ba90a19021303210b3986397a097b084a97475a32173807397437692b43298719271974073407140)) = box28422_13_gram27_run0 := by decide +kernel

private def box28422_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram27_run0.bind (run row28422Orientation.signs 14 0xb253b382b3525321b2965296b9838273b352957165715371b2615261))).map Grid.toRows)
private def box28422_13_gram27_run32 : Option (Grid 12) := box28422_13_gram27_run32Rows.map Grid.ofRows
private theorem box28422_13_gram27_run32_eq : (box28422_13_gram27_run0.bind (run row28422Orientation.signs 14 0xb253b382b3525321b2965296b9838273b352957165715371b2615261)) = box28422_13_gram27_run32 := by decide +kernel

private theorem box28422_13_gram27_run : box28422_13_gram26_left.bind (run row28422Orientation.signs 46 0xb253b382b3525321b2965296b9838273b352957165715371b26152612130921032106197b1a575a352a3a2735273763271325371ba90a19021303210b3986397a097b084a97475a32173807397437692b43298719271974073407140) = box28422_13_gram27_run32 :=
  run_from_eq row28422Orientation.signs 32 14 0xb253b382b3525321b2965296b9838273b352957165715371b26152612130921032106197b1a575a352a3a2735273763271325371ba90a19021303210b3986397a097b084a97475a32173807397437692b43298719271974073407140 box28422_13_gram27_run0_eq (box28422_13_gram27_run32_eq)

def box28422_13_gram27 : Tree 12 := .close 46 0xb253b382b3525321b2965296b9838273b352957165715371b26152612130921032106197b1a575a352a3a2735273763271325371ba90a19021303210b3986397a097b084a97475a32173807397437692b43298719271974073407140
private theorem box28422_13_gram27_checked : box28422_13_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram27_run (by decide +kernel)

private def box28422_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram26_right.bind (run row28422Orientation.signs 32 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091b061b451b9a0ba90a69763976197b1a581936072b0517621ba90a190a9406197b084a074849321737692b4325491509198719571b47182719270427097407140))).map Grid.toRows)
private def box28422_13_gram28_run0 : Option (Grid 12) := box28422_13_gram28_run0Rows.map Grid.ofRows
private theorem box28422_13_gram28_run0_eq : (box28422_13_gram26_right.bind (run row28422Orientation.signs 32 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091b061b451b9a0ba90a69763976197b1a581936072b0517621ba90a190a9406197b084a074849321737692b4325491509198719571b47182719270427097407140)) = box28422_13_gram28_run0 := by decide +kernel

private def box28422_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram28_run0.bind (run row28422Orientation.signs 28 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091))).map Grid.toRows)
private def box28422_13_gram28_run32 : Option (Grid 12) := box28422_13_gram28_run32Rows.map Grid.ofRows
private theorem box28422_13_gram28_run32_eq : (box28422_13_gram28_run0.bind (run row28422Orientation.signs 28 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091)) = box28422_13_gram28_run32 := by decide +kernel

private theorem box28422_13_gram28_run : box28422_13_gram26_right.bind (run row28422Orientation.signs 60 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091b061b451b9a0ba90a69763976197b1a581936072b0517621ba90a190a9406197b084a074849321737692b4325491509198719571b47182719270427097407140) = box28422_13_gram28_run32 :=
  run_from_eq row28422Orientation.signs 32 28 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091b061b451b9a0ba90a69763976197b1a581936072b0517621ba90a190a9406197b084a074849321737692b4325491509198719571b47182719270427097407140 box28422_13_gram28_run0_eq (box28422_13_gram28_run32_eq)

def box28422_13_gram28 : Tree 12 := .close 60 0x92b6b296b976b2848493763298b1b491b781b481b971b471b49063a9a6b5b1a5b084b7816571b451b9a0ba906197b796b1a5b0847632b091b061b451b9a0ba90a69763976197b1a581936072b0517621ba90a190a9406197b084a074849321737692b4325491509198719571b47182719270427097407140
private theorem box28422_13_gram28_checked : box28422_13_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram28_run (by decide +kernel)

def box28422_13_gram26 : Tree 12 := .split 19 0xa087a893b051509195714231639071302130612075a397839283607275908270427032707340 4 7 (-127742966757351) box28422_13_gram27 box28422_13_gram28
private theorem box28422_13_gram26_checked : box28422_13_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram26_run box28422_13_gram26_left_eq box28422_13_gram26_right_eq box28422_13_gram27_checked box28422_13_gram28_checked

private def box28422_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram25_right.bind (run row28422Orientation.signs 4 0x9743974073407320))).map Grid.toRows)
private def box28422_13_gram29_run0 : Option (Grid 12) := box28422_13_gram29_run0Rows.map Grid.ofRows
private theorem box28422_13_gram29_run0_eq : (box28422_13_gram25_right.bind (run row28422Orientation.signs 4 0x9743974073407320)) = box28422_13_gram29_run0 := by decide +kernel

private theorem box28422_13_gram29_run : box28422_13_gram25_right.bind (run row28422Orientation.signs 4 0x9743974073407320) = box28422_13_gram29_run0 :=
  box28422_13_gram29_run0_eq

def box28422_13_gram29 : Tree 12 := .close 4 0x9743974073407320
private theorem box28422_13_gram29_checked : box28422_13_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram29_run (by decide +kernel)

def box28422_13_gram25 : Tree 12 := .split 2 0x95a3a974 0 7 (197630129977245) box28422_13_gram26 box28422_13_gram29
private theorem box28422_13_gram25_checked : box28422_13_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram25_run box28422_13_gram25_left_eq box28422_13_gram25_right_eq box28422_13_gram26_checked box28422_13_gram29_checked

def box28422_13_gram23 : Tree 12 := .split 6 0x807452919781974071307320 4 7 (-137164794545750) box28422_13_gram24 box28422_13_gram25
private theorem box28422_13_gram23_checked : box28422_13_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram23_run box28422_13_gram23_left_eq box28422_13_gram23_right_eq box28422_13_gram24_checked box28422_13_gram25_checked

def box28422_13_gram15 : Tree 12 := .split 1 0x7184 0 7 (186300274118917) box28422_13_gram16 box28422_13_gram23
private theorem box28422_13_gram15_checked : box28422_13_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram15_run box28422_13_gram15_left_eq box28422_13_gram15_right_eq box28422_13_gram16_checked box28422_13_gram23_checked

def box28422_13_gram13 : Tree 12 := .split 0 0x0 4 7 (-156008450122548) box28422_13_gram14 box28422_13_gram15
private theorem box28422_13_gram13_checked : box28422_13_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram13_run box28422_13_gram13_left_eq box28422_13_gram13_right_eq box28422_13_gram14_checked box28422_13_gram15_checked

def box28422_13_gram7 : Tree 12 := .split 1 0x97a4 0 7 (163640562402261) box28422_13_gram8 box28422_13_gram13
theorem box28422_13_gram7_checked : box28422_13_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram7_run box28422_13_gram7_left_eq box28422_13_gram7_right_eq box28422_13_gram8_checked box28422_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
