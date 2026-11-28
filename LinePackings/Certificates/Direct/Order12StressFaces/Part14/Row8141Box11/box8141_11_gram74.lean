module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

/-! # Gram checks for row 8141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram30_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b78174))).map Grid.toRows)
private def box8141_11_gram74_run0 : Option (Grid 12) := box8141_11_gram74_run0Rows.map Grid.ofRows
private theorem box8141_11_gram74_run0_eq : (box8141_11_gram30_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b78174)) = box8141_11_gram74_run0 := by decide +kernel

private theorem box8141_11_gram74_run : box8141_11_gram30_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b78174) = box8141_11_gram74_run0 :=
  box8141_11_gram74_run0_eq

private def box8141_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram74_run0 0 0 1 7 (100616200337990) false).map Grid.toRows)
private def box8141_11_gram74_left : Option (Grid 12) := box8141_11_gram74_leftRows.map Grid.ofRows
private theorem box8141_11_gram74_left_eq : splitChild? row8141Orientation.signs box8141_11_gram74_run0 0 0 1 7 (100616200337990) false = box8141_11_gram74_left := by decide +kernel

private def box8141_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram74_run0 0 0 1 7 (100616200337990) true).map Grid.toRows)
private def box8141_11_gram74_right : Option (Grid 12) := box8141_11_gram74_rightRows.map Grid.ofRows
private theorem box8141_11_gram74_right_eq : splitChild? row8141Orientation.signs box8141_11_gram74_run0 0 0 1 7 (100616200337990) true = box8141_11_gram74_right := by decide +kernel

private def box8141_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram74_left.bind (run row8141Orientation.signs 3 0x804140717031))).map Grid.toRows)
private def box8141_11_gram75_run0 : Option (Grid 12) := box8141_11_gram75_run0Rows.map Grid.ofRows
private theorem box8141_11_gram75_run0_eq : (box8141_11_gram74_left.bind (run row8141Orientation.signs 3 0x804140717031)) = box8141_11_gram75_run0 := by decide +kernel

private theorem box8141_11_gram75_run : box8141_11_gram74_left.bind (run row8141Orientation.signs 3 0x804140717031) = box8141_11_gram75_run0 :=
  box8141_11_gram75_run0_eq

private def box8141_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram75_run0 0 0 1 9 (144496738876500) false).map Grid.toRows)
private def box8141_11_gram75_left : Option (Grid 12) := box8141_11_gram75_leftRows.map Grid.ofRows
private theorem box8141_11_gram75_left_eq : splitChild? row8141Orientation.signs box8141_11_gram75_run0 0 0 1 9 (144496738876500) false = box8141_11_gram75_left := by decide +kernel

private def box8141_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram75_run0 0 0 1 9 (144496738876500) true).map Grid.toRows)
private def box8141_11_gram75_right : Option (Grid 12) := box8141_11_gram75_rightRows.map Grid.ofRows
private theorem box8141_11_gram75_right_eq : splitChild? row8141Orientation.signs box8141_11_gram75_run0 0 0 1 9 (144496738876500) true = box8141_11_gram75_right := by decide +kernel

private def box8141_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram75_left.bind (run row8141Orientation.signs 1 0xb197))).map Grid.toRows)
private def box8141_11_gram76_run0 : Option (Grid 12) := box8141_11_gram76_run0Rows.map Grid.ofRows
private theorem box8141_11_gram76_run0_eq : (box8141_11_gram75_left.bind (run row8141Orientation.signs 1 0xb197)) = box8141_11_gram76_run0 := by decide +kernel

private theorem box8141_11_gram76_run : box8141_11_gram75_left.bind (run row8141Orientation.signs 1 0xb197) = box8141_11_gram76_run0 :=
  box8141_11_gram76_run0_eq

private def box8141_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram76_run0 0 0 1 7 (88096162015841) false).map Grid.toRows)
private def box8141_11_gram76_left : Option (Grid 12) := box8141_11_gram76_leftRows.map Grid.ofRows
private theorem box8141_11_gram76_left_eq : splitChild? row8141Orientation.signs box8141_11_gram76_run0 0 0 1 7 (88096162015841) false = box8141_11_gram76_left := by decide +kernel

private def box8141_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram76_run0 0 0 1 7 (88096162015841) true).map Grid.toRows)
private def box8141_11_gram76_right : Option (Grid 12) := box8141_11_gram76_rightRows.map Grid.ofRows
private theorem box8141_11_gram76_right_eq : splitChild? row8141Orientation.signs box8141_11_gram76_run0 0 0 1 7 (88096162015841) true = box8141_11_gram76_right := by decide +kernel

private def box8141_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram76_left.bind (run row8141Orientation.signs 32 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b672b6b2a5a285b071b261217082b672b6b276b2a5a285b19476b1b47182b6b276b194b06276b16071b4707240214051b8b197b097b06276b19071607140717031))).map Grid.toRows)
private def box8141_11_gram77_run0 : Option (Grid 12) := box8141_11_gram77_run0Rows.map Grid.ofRows
private theorem box8141_11_gram77_run0_eq : (box8141_11_gram76_left.bind (run row8141Orientation.signs 32 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b672b6b2a5a285b071b261217082b672b6b276b2a5a285b19476b1b47182b6b276b194b06276b16071b4707240214051b8b197b097b06276b19071607140717031)) = box8141_11_gram77_run0 := by decide +kernel

private def box8141_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram77_run0.bind (run row8141Orientation.signs 32 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b6))).map Grid.toRows)
private def box8141_11_gram77_run32 : Option (Grid 12) := box8141_11_gram77_run32Rows.map Grid.ofRows
private theorem box8141_11_gram77_run32_eq : (box8141_11_gram77_run0.bind (run row8141Orientation.signs 32 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b6)) = box8141_11_gram77_run32 := by decide +kernel

private def box8141_11_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram77_run32.bind (run row8141Orientation.signs 23 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285))).map Grid.toRows)
private def box8141_11_gram77_run64 : Option (Grid 12) := box8141_11_gram77_run64Rows.map Grid.ofRows
private theorem box8141_11_gram77_run64_eq : (box8141_11_gram77_run32.bind (run row8141Orientation.signs 23 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285)) = box8141_11_gram77_run64 := by decide +kernel

private theorem box8141_11_gram77_run : box8141_11_gram76_left.bind (run row8141Orientation.signs 87 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b672b6b2a5a285b071b261217082b672b6b276b2a5a285b19476b1b47182b6b276b194b06276b16071b4707240214051b8b197b097b06276b19071607140717031) = box8141_11_gram77_run64 :=
  run_from_eq row8141Orientation.signs 32 55 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b672b6b2a5a285b071b261217082b672b6b276b2a5a285b19476b1b47182b6b276b194b06276b16071b4707240214051b8b197b097b06276b19071607140717031 box8141_11_gram77_run0_eq (run_from_eq row8141Orientation.signs 32 23 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b6 box8141_11_gram77_run32_eq (box8141_11_gram77_run64_eq))

private def box8141_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram77_run64 0 0 1 9 (133293227403690) false).map Grid.toRows)
private def box8141_11_gram77_left : Option (Grid 12) := box8141_11_gram77_leftRows.map Grid.ofRows
private theorem box8141_11_gram77_left_eq : splitChild? row8141Orientation.signs box8141_11_gram77_run64 0 0 1 9 (133293227403690) false = box8141_11_gram77_left := by decide +kernel

private def box8141_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram77_run64 0 0 1 9 (133293227403690) true).map Grid.toRows)
private def box8141_11_gram77_right : Option (Grid 12) := box8141_11_gram77_rightRows.map Grid.ofRows
private theorem box8141_11_gram77_right_eq : splitChild? row8141Orientation.signs box8141_11_gram77_run64 0 0 1 9 (133293227403690) true = box8141_11_gram77_right := by decide +kernel

private def box8141_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram77_left.bind (run row8141Orientation.signs 23 0x721072b6b2a5219551b2a2b1b2619241217072b6b2a5a2b1b261217072b6a1b5b2a5b19451b2a271b26151902170))).map Grid.toRows)
private def box8141_11_gram78_run0 : Option (Grid 12) := box8141_11_gram78_run0Rows.map Grid.ofRows
private theorem box8141_11_gram78_run0_eq : (box8141_11_gram77_left.bind (run row8141Orientation.signs 23 0x721072b6b2a5219551b2a2b1b2619241217072b6b2a5a2b1b261217072b6a1b5b2a5b19451b2a271b26151902170)) = box8141_11_gram78_run0 := by decide +kernel

private theorem box8141_11_gram78_run : box8141_11_gram77_left.bind (run row8141Orientation.signs 23 0x721072b6b2a5219551b2a2b1b2619241217072b6b2a5a2b1b261217072b6a1b5b2a5b19451b2a271b26151902170) = box8141_11_gram78_run0 :=
  box8141_11_gram78_run0_eq

def box8141_11_gram78 : Tree 12 := .close 23 0x721072b6b2a5219551b2a2b1b2619241217072b6b2a5a2b1b261217072b6a1b5b2a5b19451b2a271b26151902170
private theorem box8141_11_gram78_checked : box8141_11_gram78.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram78_run (by decide +kernel)

private def box8141_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram77_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram79_run0 : Option (Grid 12) := box8141_11_gram79_run0Rows.map Grid.ofRows
private theorem box8141_11_gram79_run0_eq : (box8141_11_gram77_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram79_run0 := by decide +kernel

private theorem box8141_11_gram79_run : box8141_11_gram77_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram79_run0 :=
  box8141_11_gram79_run0_eq

def box8141_11_gram79 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram79_checked : box8141_11_gram79.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram79_run (by decide +kernel)

def box8141_11_gram77 : Tree 12 := .split 87 0x72b6a1b5b2a5a28551b2b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b261217082b672b6b2a5a285b2615190217050b882b672b6b2a5a28580628091b261217090b782b672b6b2a5a285b071b261217082b672b6b276b2a5a285b19476b1b47182b6b276b194b06276b16071b4707240214051b8b197b097b06276b19071607140717031 1 9 (133293227403690) box8141_11_gram78 box8141_11_gram79
private theorem box8141_11_gram77_checked : box8141_11_gram77.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram77_run box8141_11_gram77_left_eq box8141_11_gram77_right_eq box8141_11_gram78_checked box8141_11_gram79_checked

private def box8141_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram76_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram80_run0 : Option (Grid 12) := box8141_11_gram80_run0Rows.map Grid.ofRows
private theorem box8141_11_gram80_run0_eq : (box8141_11_gram76_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram80_run0 := by decide +kernel

private theorem box8141_11_gram80_run : box8141_11_gram76_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram80_run0 :=
  box8141_11_gram80_run0_eq

def box8141_11_gram80 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram80_checked : box8141_11_gram80.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram80_run (by decide +kernel)

def box8141_11_gram76 : Tree 12 := .split 1 0xb197 1 7 (88096162015841) box8141_11_gram77 box8141_11_gram80
private theorem box8141_11_gram76_checked : box8141_11_gram76.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram76_run box8141_11_gram76_left_eq box8141_11_gram76_right_eq box8141_11_gram77_checked box8141_11_gram80_checked

private def box8141_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram75_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram81_run0 : Option (Grid 12) := box8141_11_gram81_run0Rows.map Grid.ofRows
private theorem box8141_11_gram81_run0_eq : (box8141_11_gram75_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram81_run0 := by decide +kernel

private theorem box8141_11_gram81_run : box8141_11_gram75_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram81_run0 :=
  box8141_11_gram81_run0_eq

def box8141_11_gram81 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram81_checked : box8141_11_gram81.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram81_run (by decide +kernel)

def box8141_11_gram75 : Tree 12 := .split 3 0x804140717031 1 9 (144496738876500) box8141_11_gram76 box8141_11_gram81
private theorem box8141_11_gram75_checked : box8141_11_gram75.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram75_run box8141_11_gram75_left_eq box8141_11_gram75_right_eq box8141_11_gram76_checked box8141_11_gram81_checked

private def box8141_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram74_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram82_run0 : Option (Grid 12) := box8141_11_gram82_run0Rows.map Grid.ofRows
private theorem box8141_11_gram82_run0_eq : (box8141_11_gram74_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram82_run0 := by decide +kernel

private theorem box8141_11_gram82_run : box8141_11_gram74_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram82_run0 :=
  box8141_11_gram82_run0_eq

def box8141_11_gram82 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram82_checked : box8141_11_gram82.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram82_run (by decide +kernel)

def box8141_11_gram74 : Tree 12 := .split 7 0x76b996b776b996b776b996b78174 1 7 (100616200337990) box8141_11_gram75 box8141_11_gram82
theorem box8141_11_gram74_checked : box8141_11_gram74.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram74_run box8141_11_gram74_left_eq box8141_11_gram74_right_eq box8141_11_gram75_checked box8141_11_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
