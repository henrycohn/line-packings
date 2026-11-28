module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram7_left.bind (run row28422Orientation.signs 2 0x97817130))).map Grid.toRows)
private def box28422_15_gram8_run0 : Option (Grid 12) := box28422_15_gram8_run0Rows.map Grid.ofRows
private theorem box28422_15_gram8_run0_eq : (box28422_15_gram7_left.bind (run row28422Orientation.signs 2 0x97817130)) = box28422_15_gram8_run0 := by decide +kernel

private theorem box28422_15_gram8_run : box28422_15_gram7_left.bind (run row28422Orientation.signs 2 0x97817130) = box28422_15_gram8_run0 :=
  box28422_15_gram8_run0_eq

private def box28422_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram8_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box28422_15_gram8_left : Option (Grid 12) := box28422_15_gram8_leftRows.map Grid.ofRows
private theorem box28422_15_gram8_left_eq : splitChild? row28422Orientation.signs box28422_15_gram8_run0 0 0 4 7 (-164743236225480) false = box28422_15_gram8_left := by decide +kernel

private def box28422_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram8_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box28422_15_gram8_right : Option (Grid 12) := box28422_15_gram8_rightRows.map Grid.ofRows
private theorem box28422_15_gram8_right_eq : splitChild? row28422Orientation.signs box28422_15_gram8_run0 0 0 4 7 (-164743236225480) true = box28422_15_gram8_right := by decide +kernel

private def box28422_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram8_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_15_gram9_run0 : Option (Grid 12) := box28422_15_gram9_run0Rows.map Grid.ofRows
private theorem box28422_15_gram9_run0_eq : (box28422_15_gram8_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_15_gram9_run0 := by decide +kernel

private theorem box28422_15_gram9_run : box28422_15_gram8_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_15_gram9_run0 :=
  box28422_15_gram9_run0_eq

def box28422_15_gram9 : Tree 12 := .close 1 0x8074
private theorem box28422_15_gram9_checked : box28422_15_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram9_run (by decide +kernel)

private def box28422_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram8_right.bind (run row28422Orientation.signs 17 0x50a3a097a091a94070a9a097b1a5a091a190a940a097a940a09797a4a094a9749740))).map Grid.toRows)
private def box28422_15_gram10_run0 : Option (Grid 12) := box28422_15_gram10_run0Rows.map Grid.ofRows
private theorem box28422_15_gram10_run0_eq : (box28422_15_gram8_right.bind (run row28422Orientation.signs 17 0x50a3a097a091a94070a9a097b1a5a091a190a940a097a940a09797a4a094a9749740)) = box28422_15_gram10_run0 := by decide +kernel

private theorem box28422_15_gram10_run : box28422_15_gram8_right.bind (run row28422Orientation.signs 17 0x50a3a097a091a94070a9a097b1a5a091a190a940a097a940a09797a4a094a9749740) = box28422_15_gram10_run0 :=
  box28422_15_gram10_run0_eq

private def box28422_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram10_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box28422_15_gram10_left : Option (Grid 12) := box28422_15_gram10_leftRows.map Grid.ofRows
private theorem box28422_15_gram10_left_eq : splitChild? row28422Orientation.signs box28422_15_gram10_run0 0 0 4 7 (-142265425513501) false = box28422_15_gram10_left := by decide +kernel

private def box28422_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram10_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box28422_15_gram10_right : Option (Grid 12) := box28422_15_gram10_rightRows.map Grid.ofRows
private theorem box28422_15_gram10_right_eq : splitChild? row28422Orientation.signs box28422_15_gram10_run0 0 0 4 7 (-142265425513501) true = box28422_15_gram10_right := by decide +kernel

private def box28422_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram10_left.bind (run row28422Orientation.signs 32 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097b1a5b08450a3a8938493819380919781b471b451b051ba90719098a7a09750a3a8938193b08354a18091b7819781b051a1907190a94098a7a09797a471a4a893))).map Grid.toRows)
private def box28422_15_gram11_run0 : Option (Grid 12) := box28422_15_gram11_run0Rows.map Grid.ofRows
private theorem box28422_15_gram11_run0_eq : (box28422_15_gram10_left.bind (run row28422Orientation.signs 32 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097b1a5b08450a3a8938493819380919781b471b451b051ba90719098a7a09750a3a8938193b08354a18091b7819781b051a1907190a94098a7a09797a471a4a893)) = box28422_15_gram11_run0 := by decide +kernel

private def box28422_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram11_run0.bind (run row28422Orientation.signs 32 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097))).map Grid.toRows)
private def box28422_15_gram11_run32 : Option (Grid 12) := box28422_15_gram11_run32Rows.map Grid.ofRows
private theorem box28422_15_gram11_run32_eq : (box28422_15_gram11_run0.bind (run row28422Orientation.signs 32 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097)) = box28422_15_gram11_run32 := by decide +kernel

private def box28422_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram11_run32.bind (run row28422Orientation.signs 3 0xa1b5b184ba90))).map Grid.toRows)
private def box28422_15_gram11_run64 : Option (Grid 12) := box28422_15_gram11_run64Rows.map Grid.ofRows
private theorem box28422_15_gram11_run64_eq : (box28422_15_gram11_run32.bind (run row28422Orientation.signs 3 0xa1b5b184ba90)) = box28422_15_gram11_run64 := by decide +kernel

private theorem box28422_15_gram11_run : box28422_15_gram10_left.bind (run row28422Orientation.signs 67 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097b1a5b08450a3a8938493819380919781b471b451b051ba90719098a7a09750a3a8938193b08354a18091b7819781b051a1907190a94098a7a09797a471a4a893) = box28422_15_gram11_run64 :=
  run_from_eq row28422Orientation.signs 32 35 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097b1a5b08450a3a8938493819380919781b471b451b051ba90719098a7a09750a3a8938193b08354a18091b7819781b051a1907190a94098a7a09797a471a4a893 box28422_15_gram11_run0_eq (run_from_eq row28422Orientation.signs 32 3 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097 box28422_15_gram11_run32_eq (box28422_15_gram11_run64_eq))

def box28422_15_gram11 : Tree 12 := .close 67 0xa1b5b184ba90b490b940b0848493b091b481ba51b451b49098a7b1a5b091b481ba51b9a0ba90a190a940a097b1a5b0848193809380439781b481b451b051ba90a94098a7a097b1a5b08450a3a8938493819380919781b471b451b051ba90719098a7a09750a3a8938193b08354a18091b7819781b051a1907190a94098a7a09797a471a4a893
private theorem box28422_15_gram11_checked : box28422_15_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram11_run (by decide +kernel)

private def box28422_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram10_right.bind (run row28422Orientation.signs 32 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a9409740a340734063a971a970a9a697a097b1a554a350a3769254a1ba90a1909270a9409740a340a097b087927670a4a0747692b781b051639071909270a9409740))).map Grid.toRows)
private def box28422_15_gram12_run0 : Option (Grid 12) := box28422_15_gram12_run0Rows.map Grid.ofRows
private theorem box28422_15_gram12_run0_eq : (box28422_15_gram10_right.bind (run row28422Orientation.signs 32 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a9409740a340734063a971a970a9a697a097b1a554a350a3769254a1ba90a1909270a9409740a340a097b087927670a4a0747692b781b051639071909270a9409740)) = box28422_15_gram12_run0 := by decide +kernel

private def box28422_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram12_run0.bind (run row28422Orientation.signs 28 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a940))).map Grid.toRows)
private def box28422_15_gram12_run32 : Option (Grid 12) := box28422_15_gram12_run32Rows.map Grid.ofRows
private theorem box28422_15_gram12_run32_eq : (box28422_15_gram12_run0.bind (run row28422Orientation.signs 28 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a940)) = box28422_15_gram12_run32 := by decide +kernel

private theorem box28422_15_gram12_run : box28422_15_gram10_right.bind (run row28422Orientation.signs 60 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a9409740a340734063a971a970a9a697a097b1a554a350a3769254a1ba90a1909270a9409740a340a097b087927670a4a0747692b781b051639071909270a9409740) = box28422_15_gram12_run32 :=
  run_from_eq row28422Orientation.signs 32 28 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a9409740a340734063a971a970a9a697a097b1a554a350a3769254a1ba90a1909270a9409740a340a097b087927670a4a0747692b781b051639071909270a9409740 box28422_15_gram12_run0_eq (box28422_15_gram12_run32_eq)

def box28422_15_gram12 : Tree 12 := .close 60 0x905150a9a09795b665a3a6535341b9a0ba90a940a340951063a9a697a097b08465a354a3763254a1b471ba51b451b0515341a1903270a9409740a340734063a971a970a9a697a097b1a554a350a3769254a1ba90a1909270a9409740a340a097b087927670a4a0747692b781b051639071909270a9409740
private theorem box28422_15_gram12_checked : box28422_15_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram12_run (by decide +kernel)

def box28422_15_gram10 : Tree 12 := .split 17 0x50a3a097a091a94070a9a097b1a5a091a190a940a097a940a09797a4a094a9749740 4 7 (-142265425513501) box28422_15_gram11 box28422_15_gram12
private theorem box28422_15_gram10_checked : box28422_15_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram10_run box28422_15_gram10_left_eq box28422_15_gram10_right_eq box28422_15_gram11_checked box28422_15_gram12_checked

def box28422_15_gram8 : Tree 12 := .split 2 0x97817130 4 7 (-164743236225480) box28422_15_gram9 box28422_15_gram10
theorem box28422_15_gram8_checked : box28422_15_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram8_run box28422_15_gram8_left_eq box28422_15_gram8_right_eq box28422_15_gram9_checked box28422_15_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
