module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b781))).map Grid.toRows)
private def box27029_14_gram74_run0 : Option (Grid 12) := box27029_14_gram74_run0Rows.map Grid.ofRows
private theorem box27029_14_gram74_run0_eq : (box27029_14_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b781)) = box27029_14_gram74_run0 := by decide +kernel

private theorem box27029_14_gram74_run : box27029_14_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b781) = box27029_14_gram74_run0 :=
  box27029_14_gram74_run0_eq

private def box27029_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram74_run0 0 0 3 11 (-73790564530994) false).map Grid.toRows)
private def box27029_14_gram74_left : Option (Grid 12) := box27029_14_gram74_leftRows.map Grid.ofRows
private theorem box27029_14_gram74_left_eq : splitChild? row27029Orientation.signs box27029_14_gram74_run0 0 0 3 11 (-73790564530994) false = box27029_14_gram74_left := by decide +kernel

private def box27029_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram74_run0 0 0 3 11 (-73790564530994) true).map Grid.toRows)
private def box27029_14_gram74_right : Option (Grid 12) := box27029_14_gram74_rightRows.map Grid.ofRows
private theorem box27029_14_gram74_right_eq : splitChild? row27029Orientation.signs box27029_14_gram74_run0 0 0 3 11 (-73790564530994) true = box27029_14_gram74_right := by decide +kernel

private def box27029_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram74_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_14_gram75_run0 : Option (Grid 12) := box27029_14_gram75_run0Rows.map Grid.ofRows
private theorem box27029_14_gram75_run0_eq : (box27029_14_gram74_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_14_gram75_run0 := by decide +kernel

private theorem box27029_14_gram75_run : box27029_14_gram74_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_14_gram75_run0 :=
  box27029_14_gram75_run0_eq

def box27029_14_gram75 : Tree 12 := .close 1 0xb031
private theorem box27029_14_gram75_checked : box27029_14_gram75.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram75_run (by decide +kernel)

private theorem box27029_14_gram76_run : box27029_14_gram74_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram74_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram74_right

private def box27029_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram74_right 0 0 1 11 (168705113995123) false).map Grid.toRows)
private def box27029_14_gram76_left : Option (Grid 12) := box27029_14_gram76_leftRows.map Grid.ofRows
private theorem box27029_14_gram76_left_eq : splitChild? row27029Orientation.signs box27029_14_gram74_right 0 0 1 11 (168705113995123) false = box27029_14_gram76_left := by decide +kernel

private def box27029_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram74_right 0 0 1 11 (168705113995123) true).map Grid.toRows)
private def box27029_14_gram76_right : Option (Grid 12) := box27029_14_gram76_rightRows.map Grid.ofRows
private theorem box27029_14_gram76_right_eq : splitChild? row27029Orientation.signs box27029_14_gram74_right 0 0 1 11 (168705113995123) true = box27029_14_gram76_right := by decide +kernel

private def box27029_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram76_left.bind (run row27029Orientation.signs 3 0xa17571b5b051))).map Grid.toRows)
private def box27029_14_gram77_run0 : Option (Grid 12) := box27029_14_gram77_run0Rows.map Grid.ofRows
private theorem box27029_14_gram77_run0_eq : (box27029_14_gram76_left.bind (run row27029Orientation.signs 3 0xa17571b5b051)) = box27029_14_gram77_run0 := by decide +kernel

private theorem box27029_14_gram77_run : box27029_14_gram76_left.bind (run row27029Orientation.signs 3 0xa17571b5b051) = box27029_14_gram77_run0 :=
  box27029_14_gram77_run0_eq

private def box27029_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram77_run0 0 0 3 11 (-51284463394852) false).map Grid.toRows)
private def box27029_14_gram77_left : Option (Grid 12) := box27029_14_gram77_leftRows.map Grid.ofRows
private theorem box27029_14_gram77_left_eq : splitChild? row27029Orientation.signs box27029_14_gram77_run0 0 0 3 11 (-51284463394852) false = box27029_14_gram77_left := by decide +kernel

private def box27029_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram77_run0 0 0 3 11 (-51284463394852) true).map Grid.toRows)
private def box27029_14_gram77_right : Option (Grid 12) := box27029_14_gram77_rightRows.map Grid.ofRows
private theorem box27029_14_gram77_right_eq : splitChild? row27029Orientation.signs box27029_14_gram77_run0 0 0 3 11 (-51284463394852) true = box27029_14_gram77_right := by decide +kernel

private def box27029_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram77_left.bind (run row27029Orientation.signs 3 0xa053a3b8a3b5))).map Grid.toRows)
private def box27029_14_gram78_run0 : Option (Grid 12) := box27029_14_gram78_run0Rows.map Grid.ofRows
private theorem box27029_14_gram78_run0_eq : (box27029_14_gram77_left.bind (run row27029Orientation.signs 3 0xa053a3b8a3b5)) = box27029_14_gram78_run0 := by decide +kernel

private theorem box27029_14_gram78_run : box27029_14_gram77_left.bind (run row27029Orientation.signs 3 0xa053a3b8a3b5) = box27029_14_gram78_run0 :=
  box27029_14_gram78_run0_eq

private def box27029_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram78_run0 0 0 1 11 (148392960121432) false).map Grid.toRows)
private def box27029_14_gram78_left : Option (Grid 12) := box27029_14_gram78_leftRows.map Grid.ofRows
private theorem box27029_14_gram78_left_eq : splitChild? row27029Orientation.signs box27029_14_gram78_run0 0 0 1 11 (148392960121432) false = box27029_14_gram78_left := by decide +kernel

private def box27029_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram78_run0 0 0 1 11 (148392960121432) true).map Grid.toRows)
private def box27029_14_gram78_right : Option (Grid 12) := box27029_14_gram78_rightRows.map Grid.ofRows
private theorem box27029_14_gram78_right_eq : splitChild? row27029Orientation.signs box27029_14_gram78_run0 0 0 1 11 (148392960121432) true = box27029_14_gram78_right := by decide +kernel

private def box27029_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram78_left.bind (run row27029Orientation.signs 6 0xb451a0515410a1b550b1b031))).map Grid.toRows)
private def box27029_14_gram79_run0 : Option (Grid 12) := box27029_14_gram79_run0Rows.map Grid.ofRows
private theorem box27029_14_gram79_run0_eq : (box27029_14_gram78_left.bind (run row27029Orientation.signs 6 0xb451a0515410a1b550b1b031)) = box27029_14_gram79_run0 := by decide +kernel

private theorem box27029_14_gram79_run : box27029_14_gram78_left.bind (run row27029Orientation.signs 6 0xb451a0515410a1b550b1b031) = box27029_14_gram79_run0 :=
  box27029_14_gram79_run0_eq

private def box27029_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram79_run0 0 0 3 11 (-62537513962923) false).map Grid.toRows)
private def box27029_14_gram79_left : Option (Grid 12) := box27029_14_gram79_leftRows.map Grid.ofRows
private theorem box27029_14_gram79_left_eq : splitChild? row27029Orientation.signs box27029_14_gram79_run0 0 0 3 11 (-62537513962923) false = box27029_14_gram79_left := by decide +kernel

private def box27029_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram79_run0 0 0 3 11 (-62537513962923) true).map Grid.toRows)
private def box27029_14_gram79_right : Option (Grid 12) := box27029_14_gram79_rightRows.map Grid.ofRows
private theorem box27029_14_gram79_right_eq : splitChild? row27029Orientation.signs box27029_14_gram79_run0 0 0 3 11 (-62537513962923) true = box27029_14_gram79_right := by decide +kernel

private def box27029_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram79_left.bind (run row27029Orientation.signs 32 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253b45154b0325074a573a5a3b4a4b350b1b451a341a4b054b0a3b873b8b04350b1b431b031))).map Grid.toRows)
private def box27029_14_gram80_run0 : Option (Grid 12) := box27029_14_gram80_run0Rows.map Grid.ofRows
private theorem box27029_14_gram80_run0_eq : (box27029_14_gram79_left.bind (run row27029Orientation.signs 32 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253b45154b0325074a573a5a3b4a4b350b1b451a341a4b054b0a3b873b8b04350b1b431b031)) = box27029_14_gram80_run0 := by decide +kernel

private def box27029_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram80_run0.bind (run row27029Orientation.signs 1 0x40ba))).map Grid.toRows)
private def box27029_14_gram80_run32 : Option (Grid 12) := box27029_14_gram80_run32Rows.map Grid.ofRows
private theorem box27029_14_gram80_run32_eq : (box27029_14_gram80_run0.bind (run row27029Orientation.signs 1 0x40ba)) = box27029_14_gram80_run32 := by decide +kernel

private theorem box27029_14_gram80_run : box27029_14_gram79_left.bind (run row27029Orientation.signs 33 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253b45154b0325074a573a5a3b4a4b350b1b451a341a4b054b0a3b873b8b04350b1b431b031) = box27029_14_gram80_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253b45154b0325074a573a5a3b4a4b350b1b451a341a4b054b0a3b873b8b04350b1b431b031 box27029_14_gram80_run0_eq (box27029_14_gram80_run32_eq)

def box27029_14_gram80 : Tree 12 := .close 33 0x40bab4a7ba75b783a07273417041743174ba73b871b5ba75a4b3b783a253b45154b0325074a573a5a3b4a4b350b1b451a341a4b054b0a3b873b8b04350b1b431b031
private theorem box27029_14_gram80_checked : box27029_14_gram80.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram80_run (by decide +kernel)

private def box27029_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram79_right.bind (run row27029Orientation.signs 5 0xa341a4b3a4b0a3b8b431))).map Grid.toRows)
private def box27029_14_gram81_run0 : Option (Grid 12) := box27029_14_gram81_run0Rows.map Grid.ofRows
private theorem box27029_14_gram81_run0_eq : (box27029_14_gram79_right.bind (run row27029Orientation.signs 5 0xa341a4b3a4b0a3b8b431)) = box27029_14_gram81_run0 := by decide +kernel

private theorem box27029_14_gram81_run : box27029_14_gram79_right.bind (run row27029Orientation.signs 5 0xa341a4b3a4b0a3b8b431) = box27029_14_gram81_run0 :=
  box27029_14_gram81_run0_eq

private def box27029_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram81_run0 0 0 1 11 (138236883184586) false).map Grid.toRows)
private def box27029_14_gram81_left : Option (Grid 12) := box27029_14_gram81_leftRows.map Grid.ofRows
private theorem box27029_14_gram81_left_eq : splitChild? row27029Orientation.signs box27029_14_gram81_run0 0 0 1 11 (138236883184586) false = box27029_14_gram81_left := by decide +kernel

private def box27029_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram81_run0 0 0 1 11 (138236883184586) true).map Grid.toRows)
private def box27029_14_gram81_right : Option (Grid 12) := box27029_14_gram81_rightRows.map Grid.ofRows
private theorem box27029_14_gram81_right_eq : splitChild? row27029Orientation.signs box27029_14_gram81_run0 0 0 1 11 (138236883184586) true = box27029_14_gram81_right := by decide +kernel

private def box27029_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram81_left.bind (run row27029Orientation.signs 14 0x73a5a3b4ba75b78373a5a3b4a4b3b451541073b850b1b053b043b431))).map Grid.toRows)
private def box27029_14_gram82_run0 : Option (Grid 12) := box27029_14_gram82_run0Rows.map Grid.ofRows
private theorem box27029_14_gram82_run0_eq : (box27029_14_gram81_left.bind (run row27029Orientation.signs 14 0x73a5a3b4ba75b78373a5a3b4a4b3b451541073b850b1b053b043b431)) = box27029_14_gram82_run0 := by decide +kernel

private theorem box27029_14_gram82_run : box27029_14_gram81_left.bind (run row27029Orientation.signs 14 0x73a5a3b4ba75b78373a5a3b4a4b3b451541073b850b1b053b043b431) = box27029_14_gram82_run0 :=
  box27029_14_gram82_run0_eq

private def box27029_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram82_run0 0 0 3 11 (-56910988678888) false).map Grid.toRows)
private def box27029_14_gram82_left : Option (Grid 12) := box27029_14_gram82_leftRows.map Grid.ofRows
private theorem box27029_14_gram82_left_eq : splitChild? row27029Orientation.signs box27029_14_gram82_run0 0 0 3 11 (-56910988678888) false = box27029_14_gram82_left := by decide +kernel

private def box27029_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram82_run0 0 0 3 11 (-56910988678888) true).map Grid.toRows)
private def box27029_14_gram82_right : Option (Grid 12) := box27029_14_gram82_rightRows.map Grid.ofRows
private theorem box27029_14_gram82_right_eq : splitChild? row27029Orientation.signs box27029_14_gram82_run0 0 0 3 11 (-56910988678888) true = box27029_14_gram82_right := by decide +kernel

private def box27029_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram82_left.bind (run row27029Orientation.signs 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431))).map Grid.toRows)
private def box27029_14_gram83_run0 : Option (Grid 12) := box27029_14_gram83_run0Rows.map Grid.ofRows
private theorem box27029_14_gram83_run0_eq : (box27029_14_gram82_left.bind (run row27029Orientation.signs 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431)) = box27029_14_gram83_run0 := by decide +kernel

private theorem box27029_14_gram83_run : box27029_14_gram82_left.bind (run row27029Orientation.signs 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431) = box27029_14_gram83_run0 :=
  box27029_14_gram83_run0_eq

def box27029_14_gram83 : Tree 12 := .close 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431
private theorem box27029_14_gram83_checked : box27029_14_gram83.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram83_run (by decide +kernel)

private def box27029_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram82_right.bind (run row27029Orientation.signs 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431))).map Grid.toRows)
private def box27029_14_gram84_run0 : Option (Grid 12) := box27029_14_gram84_run0Rows.map Grid.ofRows
private theorem box27029_14_gram84_run0_eq : (box27029_14_gram82_right.bind (run row27029Orientation.signs 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431)) = box27029_14_gram84_run0 := by decide +kernel

private theorem box27029_14_gram84_run : box27029_14_gram82_right.bind (run row27029Orientation.signs 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431) = box27029_14_gram84_run0 :=
  box27029_14_gram84_run0_eq

def box27029_14_gram84 : Tree 12 := .close 9 0xb58185a7a8b385baa3b8ba75a3b4b783b431
private theorem box27029_14_gram84_checked : box27029_14_gram84.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram84_run (by decide +kernel)

def box27029_14_gram82 : Tree 12 := .split 14 0x73a5a3b4ba75b78373a5a3b4a4b3b451541073b850b1b053b043b431 3 11 (-56910988678888) box27029_14_gram83 box27029_14_gram84
private theorem box27029_14_gram82_checked : box27029_14_gram82.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram82_run box27029_14_gram82_left_eq box27029_14_gram82_right_eq box27029_14_gram83_checked box27029_14_gram84_checked

private def box27029_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram81_right.bind (run row27029Orientation.signs 23 0x312032a773a52175a3b4a253325073b871b5ba75a3b4b783b45154b073b873a5a3b4a4b350b1b781b451b431b031))).map Grid.toRows)
private def box27029_14_gram85_run0 : Option (Grid 12) := box27029_14_gram85_run0Rows.map Grid.ofRows
private theorem box27029_14_gram85_run0_eq : (box27029_14_gram81_right.bind (run row27029Orientation.signs 23 0x312032a773a52175a3b4a253325073b871b5ba75a3b4b783b45154b073b873a5a3b4a4b350b1b781b451b431b031)) = box27029_14_gram85_run0 := by decide +kernel

private theorem box27029_14_gram85_run : box27029_14_gram81_right.bind (run row27029Orientation.signs 23 0x312032a773a52175a3b4a253325073b871b5ba75a3b4b783b45154b073b873a5a3b4a4b350b1b781b451b431b031) = box27029_14_gram85_run0 :=
  box27029_14_gram85_run0_eq

def box27029_14_gram85 : Tree 12 := .close 23 0x312032a773a52175a3b4a253325073b871b5ba75a3b4b783b45154b073b873a5a3b4a4b350b1b781b451b431b031
private theorem box27029_14_gram85_checked : box27029_14_gram85.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram85_run (by decide +kernel)

def box27029_14_gram81 : Tree 12 := .split 5 0xa341a4b3a4b0a3b8b431 1 11 (138236883184586) box27029_14_gram82 box27029_14_gram85
private theorem box27029_14_gram81_checked : box27029_14_gram81.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram81_run box27029_14_gram81_left_eq box27029_14_gram81_right_eq box27029_14_gram82_checked box27029_14_gram85_checked

def box27029_14_gram79 : Tree 12 := .split 6 0xb451a0515410a1b550b1b031 3 11 (-62537513962923) box27029_14_gram80 box27029_14_gram81
private theorem box27029_14_gram79_checked : box27029_14_gram79.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram79_run box27029_14_gram79_left_eq box27029_14_gram79_right_eq box27029_14_gram80_checked box27029_14_gram81_checked

private def box27029_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram78_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_14_gram86_run0 : Option (Grid 12) := box27029_14_gram86_run0Rows.map Grid.ofRows
private theorem box27029_14_gram86_run0_eq : (box27029_14_gram78_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_14_gram86_run0 := by decide +kernel

private theorem box27029_14_gram86_run : box27029_14_gram78_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_14_gram86_run0 :=
  box27029_14_gram86_run0_eq

def box27029_14_gram86 : Tree 12 := .close 1 0xb031
private theorem box27029_14_gram86_checked : box27029_14_gram86.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram86_run (by decide +kernel)

def box27029_14_gram78 : Tree 12 := .split 3 0xa053a3b8a3b5 1 11 (148392960121432) box27029_14_gram79 box27029_14_gram86
private theorem box27029_14_gram78_checked : box27029_14_gram78.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram78_run box27029_14_gram78_left_eq box27029_14_gram78_right_eq box27029_14_gram79_checked box27029_14_gram86_checked

private theorem box27029_14_gram87_run : box27029_14_gram77_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram77_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram77_right

private def box27029_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram77_right 0 0 1 11 (148392960121432) false).map Grid.toRows)
private def box27029_14_gram87_left : Option (Grid 12) := box27029_14_gram87_leftRows.map Grid.ofRows
private theorem box27029_14_gram87_left_eq : splitChild? row27029Orientation.signs box27029_14_gram77_right 0 0 1 11 (148392960121432) false = box27029_14_gram87_left := by decide +kernel

private def box27029_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram77_right 0 0 1 11 (148392960121432) true).map Grid.toRows)
private def box27029_14_gram87_right : Option (Grid 12) := box27029_14_gram87_rightRows.map Grid.ofRows
private theorem box27029_14_gram87_right_eq : splitChild? row27029Orientation.signs box27029_14_gram77_right 0 0 1 11 (148392960121432) true = box27029_14_gram87_right := by decide +kernel

private def box27029_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram87_left.bind (run row27029Orientation.signs 3 0xb451a051a1b5))).map Grid.toRows)
private def box27029_14_gram88_run0 : Option (Grid 12) := box27029_14_gram88_run0Rows.map Grid.ofRows
private theorem box27029_14_gram88_run0_eq : (box27029_14_gram87_left.bind (run row27029Orientation.signs 3 0xb451a051a1b5)) = box27029_14_gram88_run0 := by decide +kernel

private theorem box27029_14_gram88_run : box27029_14_gram87_left.bind (run row27029Orientation.signs 3 0xb451a051a1b5) = box27029_14_gram88_run0 :=
  box27029_14_gram88_run0_eq

private def box27029_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram88_run0 0 0 3 11 (-40031412826781) false).map Grid.toRows)
private def box27029_14_gram88_left : Option (Grid 12) := box27029_14_gram88_leftRows.map Grid.ofRows
private theorem box27029_14_gram88_left_eq : splitChild? row27029Orientation.signs box27029_14_gram88_run0 0 0 3 11 (-40031412826781) false = box27029_14_gram88_left := by decide +kernel

private def box27029_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram88_run0 0 0 3 11 (-40031412826781) true).map Grid.toRows)
private def box27029_14_gram88_right : Option (Grid 12) := box27029_14_gram88_rightRows.map Grid.ofRows
private theorem box27029_14_gram88_right_eq : splitChild? row27029Orientation.signs box27029_14_gram88_run0 0 0 3 11 (-40031412826781) true = box27029_14_gram88_right := by decide +kernel

private def box27029_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram88_left.bind (run row27029Orientation.signs 7 0xb4515410421050b1a3b8b043b431))).map Grid.toRows)
private def box27029_14_gram89_run0 : Option (Grid 12) := box27029_14_gram89_run0Rows.map Grid.ofRows
private theorem box27029_14_gram89_run0_eq : (box27029_14_gram88_left.bind (run row27029Orientation.signs 7 0xb4515410421050b1a3b8b043b431)) = box27029_14_gram89_run0 := by decide +kernel

private theorem box27029_14_gram89_run : box27029_14_gram88_left.bind (run row27029Orientation.signs 7 0xb4515410421050b1a3b8b043b431) = box27029_14_gram89_run0 :=
  box27029_14_gram89_run0_eq

private def box27029_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram89_run0 0 0 1 11 (138236883184586) false).map Grid.toRows)
private def box27029_14_gram89_left : Option (Grid 12) := box27029_14_gram89_leftRows.map Grid.ofRows
private theorem box27029_14_gram89_left_eq : splitChild? row27029Orientation.signs box27029_14_gram89_run0 0 0 1 11 (138236883184586) false = box27029_14_gram89_left := by decide +kernel

private def box27029_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram89_run0 0 0 1 11 (138236883184586) true).map Grid.toRows)
private def box27029_14_gram89_right : Option (Grid 12) := box27029_14_gram89_rightRows.map Grid.ofRows
private theorem box27029_14_gram89_right_eq : splitChild? row27029Orientation.signs box27029_14_gram89_run0 0 0 1 11 (138236883184586) true = box27029_14_gram89_right := by decide +kernel

private def box27029_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram89_left.bind (run row27029Orientation.signs 26 0xa1722180a253a3b182712180a17282712180a28186718271218065a7a3b482b38143804376b13250a4b884b353b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram90_run0 : Option (Grid 12) := box27029_14_gram90_run0Rows.map Grid.ofRows
private theorem box27029_14_gram90_run0_eq : (box27029_14_gram89_left.bind (run row27029Orientation.signs 26 0xa1722180a253a3b182712180a17282712180a28186718271218065a7a3b482b38143804376b13250a4b884b353b150b1b431b031)) = box27029_14_gram90_run0 := by decide +kernel

private theorem box27029_14_gram90_run : box27029_14_gram89_left.bind (run row27029Orientation.signs 26 0xa1722180a253a3b182712180a17282712180a28186718271218065a7a3b482b38143804376b13250a4b884b353b150b1b431b031) = box27029_14_gram90_run0 :=
  box27029_14_gram90_run0_eq

private def box27029_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram90_run0 0 0 3 11 (-45657938110817) false).map Grid.toRows)
private def box27029_14_gram90_left : Option (Grid 12) := box27029_14_gram90_leftRows.map Grid.ofRows
private theorem box27029_14_gram90_left_eq : splitChild? row27029Orientation.signs box27029_14_gram90_run0 0 0 3 11 (-45657938110817) false = box27029_14_gram90_left := by decide +kernel

private def box27029_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram90_run0 0 0 3 11 (-45657938110817) true).map Grid.toRows)
private def box27029_14_gram90_right : Option (Grid 12) := box27029_14_gram90_rightRows.map Grid.ofRows
private theorem box27029_14_gram90_right_eq : splitChild? row27029Orientation.signs box27029_14_gram90_run0 0 0 3 11 (-45657938110817) true = box27029_14_gram90_right := by decide +kernel

private def box27029_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram90_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b7813250a3b873a5ba7563b481b3b7838143a37276b150b1a27142b061b02180325064a9a4b873b873a5a3b484b380b3b253a253b043a3b153b150b1b281b431b031))).map Grid.toRows)
private def box27029_14_gram91_run0 : Option (Grid 12) := box27029_14_gram91_run0Rows.map Grid.ofRows
private theorem box27029_14_gram91_run0_eq : (box27029_14_gram90_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b7813250a3b873a5ba7563b481b3b7838143a37276b150b1a27142b061b02180325064a9a4b873b873a5a3b484b380b3b253a253b043a3b153b150b1b281b431b031)) = box27029_14_gram91_run0 := by decide +kernel

private def box27029_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram91_run0.bind (run row27029Orientation.signs 15 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b781))).map Grid.toRows)
private def box27029_14_gram91_run32 : Option (Grid 12) := box27029_14_gram91_run32Rows.map Grid.ofRows
private theorem box27029_14_gram91_run32_eq : (box27029_14_gram91_run0.bind (run row27029Orientation.signs 15 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b781)) = box27029_14_gram91_run32 := by decide +kernel

private theorem box27029_14_gram91_run : box27029_14_gram90_left.bind (run row27029Orientation.signs 47 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b7813250a3b873a5ba7563b481b3b7838143a37276b150b1a27142b061b02180325064a9a4b873b873a5a3b484b380b3b253a253b043a3b153b150b1b281b431b031) = box27029_14_gram91_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b7813250a3b873a5ba7563b481b3b7838143a37276b150b1a27142b061b02180325064a9a4b873b873a5a3b484b380b3b253a253b043a3b153b150b1b281b431b031 box27029_14_gram91_run0_eq (box27029_14_gram91_run32_eq)

def box27029_14_gram91 : Tree 12 := .close 47 0x642064a942b660b4a6b3637264a973a5ba75a3b4a6b3ba53b2536372b7813250a3b873a5ba7563b481b3b7838143a37276b150b1a27142b061b02180325064a9a4b873b873a5a3b484b380b3b253a253b043a3b153b150b1b281b431b031
private theorem box27029_14_gram91_checked : box27029_14_gram91.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram91_run (by decide +kernel)

private def box27029_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram90_right.bind (run row27029Orientation.signs 32 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4a6b385b365b3a4b3a38285b1a3b1b781867182716350ba7565b381b381436372b72185212180325063b873b5a3b484b382b380b3b25353b160b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram92_run0 : Option (Grid 12) := box27029_14_gram92_run0Rows.map Grid.ofRows
private theorem box27029_14_gram92_run0_eq : (box27029_14_gram90_right.bind (run row27029Orientation.signs 32 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4a6b385b365b3a4b3a38285b1a3b1b781867182716350ba7565b381b381436372b72185212180325063b873b5a3b484b382b380b3b25353b160b150b1b431b031)) = box27029_14_gram92_run0 := by decide +kernel

private def box27029_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram92_run0.bind (run row27029Orientation.signs 13 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4))).map Grid.toRows)
private def box27029_14_gram92_run32 : Option (Grid 12) := box27029_14_gram92_run32Rows.map Grid.ofRows
private theorem box27029_14_gram92_run32_eq : (box27029_14_gram92_run0.bind (run row27029Orientation.signs 13 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4)) = box27029_14_gram92_run32 := by decide +kernel

private theorem box27029_14_gram92_run : box27029_14_gram90_right.bind (run row27029Orientation.signs 45 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4a6b385b365b3a4b3a38285b1a3b1b781867182716350ba7565b381b381436372b72185212180325063b873b5a3b484b382b380b3b25353b160b150b1b431b031) = box27029_14_gram92_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4a6b385b365b3a4b3a38285b1a3b1b781867182716350ba7565b381b381436372b72185212180325063b873b5a3b484b382b380b3b25353b160b150b1b431b031 box27029_14_gram92_run0_eq (box27029_14_gram92_run32_eq)

def box27029_14_gram92 : Tree 12 := .close 45 0xa496a694a6b3a4b364b3635264a9a3b863b85287ba75a875a3b4a6b385b365b3a4b3a38285b1a3b1b781867182716350ba7565b381b381436372b72185212180325063b873b5a3b484b382b380b3b25353b160b150b1b431b031
private theorem box27029_14_gram92_checked : box27029_14_gram92.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram92_run (by decide +kernel)

def box27029_14_gram90 : Tree 12 := .split 26 0xa1722180a253a3b182712180a17282712180a28186718271218065a7a3b482b38143804376b13250a4b884b353b150b1b431b031 3 11 (-45657938110817) box27029_14_gram91 box27029_14_gram92
private theorem box27029_14_gram90_checked : box27029_14_gram90.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram90_run box27029_14_gram90_left_eq box27029_14_gram90_right_eq box27029_14_gram91_checked box27029_14_gram92_checked

private def box27029_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram89_right.bind (run row27029Orientation.signs 31 0xa28082b33250a0b150b180b3b0438043a481b45170b5a0b484b354b3b451a287a175a4b354b382b3b4513250541073b873b571b561b550b1b781b431b031))).map Grid.toRows)
private def box27029_14_gram93_run0 : Option (Grid 12) := box27029_14_gram93_run0Rows.map Grid.ofRows
private theorem box27029_14_gram93_run0_eq : (box27029_14_gram89_right.bind (run row27029Orientation.signs 31 0xa28082b33250a0b150b180b3b0438043a481b45170b5a0b484b354b3b451a287a175a4b354b382b3b4513250541073b873b571b561b550b1b781b431b031)) = box27029_14_gram93_run0 := by decide +kernel

private theorem box27029_14_gram93_run : box27029_14_gram89_right.bind (run row27029Orientation.signs 31 0xa28082b33250a0b150b180b3b0438043a481b45170b5a0b484b354b3b451a287a175a4b354b382b3b4513250541073b873b571b561b550b1b781b431b031) = box27029_14_gram93_run0 :=
  box27029_14_gram93_run0_eq

private def box27029_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram93_run0 0 0 3 11 (-45657938110817) false).map Grid.toRows)
private def box27029_14_gram93_left : Option (Grid 12) := box27029_14_gram93_leftRows.map Grid.ofRows
private theorem box27029_14_gram93_left_eq : splitChild? row27029Orientation.signs box27029_14_gram93_run0 0 0 3 11 (-45657938110817) false = box27029_14_gram93_left := by decide +kernel

private def box27029_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram93_run0 0 0 3 11 (-45657938110817) true).map Grid.toRows)
private def box27029_14_gram93_right : Option (Grid 12) := box27029_14_gram93_rightRows.map Grid.ofRows
private theorem box27029_14_gram93_right_eq : splitChild? row27029Orientation.signs box27029_14_gram93_run0 0 0 3 11 (-45657938110817) true = box27029_14_gram93_right := by decide +kernel

private def box27029_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram93_left.bind (run row27029Orientation.signs 32 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031b4a073b871b5ba75b783a072703173a5a4b3a2533250a3b863b870b5a3b4a37250b1a4818671a280325073b8a0b484b382b380b3b043a07270b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram94_run0 : Option (Grid 12) := box27029_14_gram94_run0Rows.map Grid.ofRows
private theorem box27029_14_gram94_run0_eq : (box27029_14_gram93_left.bind (run row27029Orientation.signs 32 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031b4a073b871b5ba75b783a072703173a5a4b3a2533250a3b863b870b5a3b4a37250b1a4818671a280325073b8a0b484b382b380b3b043a07270b150b1b431b031)) = box27029_14_gram94_run0 := by decide +kernel

private def box27029_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram94_run0.bind (run row27029Orientation.signs 15 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031))).map Grid.toRows)
private def box27029_14_gram94_run32 : Option (Grid 12) := box27029_14_gram94_run32Rows.map Grid.ofRows
private theorem box27029_14_gram94_run32_eq : (box27029_14_gram94_run0.bind (run row27029Orientation.signs 15 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031)) = box27029_14_gram94_run32 := by decide +kernel

private theorem box27029_14_gram94_run : box27029_14_gram93_left.bind (run row27029Orientation.signs 47 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031b4a073b871b5ba75b783a072703173a5a4b3a2533250a3b863b870b5a3b4a37250b1a4818671a280325073b8a0b484b382b380b3b043a07270b150b1b431b031) = box27029_14_gram94_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031b4a073b871b5ba75b783a072703173a5a4b3a2533250a3b863b870b5a3b4a37250b1a4818671a280325073b8a0b484b382b380b3b043a07270b150b1b431b031 box27029_14_gram94_run0_eq (box27029_14_gram94_run32_eq)

def box27029_14_gram94 : Tree 12 := .close 47 0x42b6b2a342b0b4a0b2a064a9a3b4a0b4a6b3b273b0436372a07276b17031b4a073b871b5ba75b783a072703173a5a4b3a2533250a3b863b870b5a3b4a37250b1a4818671a280325073b8a0b484b382b380b3b043a07270b150b1b431b031
private theorem box27029_14_gram94_checked : box27029_14_gram94.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram94_run (by decide +kernel)

private def box27029_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram93_right.bind (run row27029Orientation.signs 32 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253a3826372b28182712180325063b873a5a25381438043a382a37276b150b18671a271827161b0a28021803250a3b484b382b381b380b3b04353b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram95_run0 : Option (Grid 12) := box27029_14_gram95_run0Rows.map Grid.ofRows
private theorem box27029_14_gram95_run0_eq : (box27029_14_gram93_right.bind (run row27029Orientation.signs 32 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253a3826372b28182712180325063b873a5a25381438043a382a37276b150b18671a271827161b0a28021803250a3b484b382b381b380b3b04353b150b1b431b031)) = box27029_14_gram95_run0 := by decide +kernel

private def box27029_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram95_run0.bind (run row27029Orientation.signs 14 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253))).map Grid.toRows)
private def box27029_14_gram95_run32 : Option (Grid 12) := box27029_14_gram95_run32Rows.map Grid.ofRows
private theorem box27029_14_gram95_run32_eq : (box27029_14_gram95_run0.bind (run row27029Orientation.signs 14 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253)) = box27029_14_gram95_run32 := by decide +kernel

private theorem box27029_14_gram95_run : box27029_14_gram93_right.bind (run row27029Orientation.signs 46 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253a3826372b28182712180325063b873a5a25381438043a382a37276b150b18671a271827161b0a28021803250a3b484b382b381b380b3b04353b150b1b431b031) = box27029_14_gram95_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253a3826372b28182712180325063b873a5a25381438043a382a37276b150b18671a271827161b0a28021803250a3b484b382b381b380b3b04353b150b1b431b031 box27029_14_gram95_run0_eq (box27029_14_gram95_run32_eq)

def box27029_14_gram95 : Tree 12 := .close 46 0xb251b240214042b62175b2a342b064a971b5ba75a6b3a4b3b783b253a3826372b28182712180325063b873a5a25381438043a382a37276b150b18671a271827161b0a28021803250a3b484b382b381b380b3b04353b150b1b431b031
private theorem box27029_14_gram95_checked : box27029_14_gram95.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram95_run (by decide +kernel)

def box27029_14_gram93 : Tree 12 := .split 31 0xa28082b33250a0b150b180b3b0438043a481b45170b5a0b484b354b3b451a287a175a4b354b382b3b4513250541073b873b571b561b550b1b781b431b031 3 11 (-45657938110817) box27029_14_gram94 box27029_14_gram95
private theorem box27029_14_gram93_checked : box27029_14_gram93.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram93_run box27029_14_gram93_left_eq box27029_14_gram93_right_eq box27029_14_gram94_checked box27029_14_gram95_checked

def box27029_14_gram89 : Tree 12 := .split 7 0xb4515410421050b1a3b8b043b431 1 11 (138236883184586) box27029_14_gram90 box27029_14_gram93
private theorem box27029_14_gram89_checked : box27029_14_gram89.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram89_run box27029_14_gram89_left_eq box27029_14_gram89_right_eq box27029_14_gram90_checked box27029_14_gram93_checked

private def box27029_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram88_right.bind (run row27029Orientation.signs 21 0x82b32180321082b32180321063b882b38671218032108143804384b3b4312180b410a3b882b380b3b031))).map Grid.toRows)
private def box27029_14_gram96_run0 : Option (Grid 12) := box27029_14_gram96_run0Rows.map Grid.ofRows
private theorem box27029_14_gram96_run0_eq : (box27029_14_gram88_right.bind (run row27029Orientation.signs 21 0x82b32180321082b32180321063b882b38671218032108143804384b3b4312180b410a3b882b380b3b031)) = box27029_14_gram96_run0 := by decide +kernel

private theorem box27029_14_gram96_run : box27029_14_gram88_right.bind (run row27029Orientation.signs 21 0x82b32180321082b32180321063b882b38671218032108143804384b3b4312180b410a3b882b380b3b031) = box27029_14_gram96_run0 :=
  box27029_14_gram96_run0_eq

private def box27029_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram96_run0 0 0 1 11 (138236883184586) false).map Grid.toRows)
private def box27029_14_gram96_left : Option (Grid 12) := box27029_14_gram96_leftRows.map Grid.ofRows
private theorem box27029_14_gram96_left_eq : splitChild? row27029Orientation.signs box27029_14_gram96_run0 0 0 1 11 (138236883184586) false = box27029_14_gram96_left := by decide +kernel

private def box27029_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram96_run0 0 0 1 11 (138236883184586) true).map Grid.toRows)
private def box27029_14_gram96_right : Option (Grid 12) := box27029_14_gram96_rightRows.map Grid.ofRows
private theorem box27029_14_gram96_right_eq : splitChild? row27029Orientation.signs box27029_14_gram96_run0 0 0 1 11 (138236883184586) true = box27029_14_gram96_right := by decide +kernel

private def box27029_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram96_left.bind (run row27029Orientation.signs 32 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372a07260b1a28170818271b721328021803210a4b382b3b2538143804365b1a0b161b032802180321073b584b382b380b3b25376b153b150b1b431b03121803210))).map Grid.toRows)
private def box27029_14_gram97_run0 : Option (Grid 12) := box27029_14_gram97_run0Rows.map Grid.ofRows
private theorem box27029_14_gram97_run0_eq : (box27029_14_gram96_left.bind (run row27029Orientation.signs 32 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372a07260b1a28170818271b721328021803210a4b382b3b2538143804365b1a0b161b032802180321073b584b382b380b3b25376b153b150b1b431b03121803210)) = box27029_14_gram97_run0 := by decide +kernel

private def box27029_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram97_run0.bind (run row27029Orientation.signs 32 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372))).map Grid.toRows)
private def box27029_14_gram97_run32 : Option (Grid 12) := box27029_14_gram97_run32Rows.map Grid.ofRows
private theorem box27029_14_gram97_run32_eq : (box27029_14_gram97_run0.bind (run row27029Orientation.signs 32 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372)) = box27029_14_gram97_run32 := by decide +kernel

private def box27029_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram97_run32.bind (run row27029Orientation.signs 32 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b1))).map Grid.toRows)
private def box27029_14_gram97_run64 : Option (Grid 12) := box27029_14_gram97_run64Rows.map Grid.ofRows
private theorem box27029_14_gram97_run64_eq : (box27029_14_gram97_run32.bind (run row27029Orientation.signs 32 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b1)) = box27029_14_gram97_run64 := by decide +kernel

private def box27029_14_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram97_run64.bind (run row27029Orientation.signs 8 0xb294b964b26464b392b342b3b463b263))).map Grid.toRows)
private def box27029_14_gram97_run96 : Option (Grid 12) := box27029_14_gram97_run96Rows.map Grid.ofRows
private theorem box27029_14_gram97_run96_eq : (box27029_14_gram97_run64.bind (run row27029Orientation.signs 8 0xb294b964b26464b392b342b3b463b263)) = box27029_14_gram97_run96 := by decide +kernel

private theorem box27029_14_gram97_run : box27029_14_gram96_left.bind (run row27029Orientation.signs 104 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372a07260b1a28170818271b721328021803210a4b382b3b2538143804365b1a0b161b032802180321073b584b382b380b3b25376b153b150b1b431b03121803210) = box27029_14_gram97_run96 :=
  run_from_eq row27029Orientation.signs 32 72 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372a07260b1a28170818271b721328021803210a4b382b3b2538143804365b1a0b161b032802180321073b584b382b380b3b25376b153b150b1b431b03121803210 box27029_14_gram97_run0_eq (run_from_eq row27029Orientation.signs 32 40 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372 box27029_14_gram97_run32_eq (run_from_eq row27029Orientation.signs 32 8 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b1 box27029_14_gram97_run64_eq (box27029_14_gram97_run96_eq)))

def box27029_14_gram97 : Tree 12 := .close 104 0xb294b964b26464b392b342b3b463b263b2536352321064a952a742b6326593b463b4b964a6b365b3a4b364b3b2536352a3b1a2712180321064a963b852a7ba75a175a3b4a6b365b3a4b3a1726352a3b18671a2718271b721a2802180321063b871b5ba75a175a3b465b382b3b253a082a172a0b18671b721a280218063506320321071b5ba7565b382b3b253a0826372a07260b1a28170818271b721328021803210a4b382b3b2538143804365b1a0b161b032802180321073b584b382b380b3b25376b153b150b1b431b03121803210
private theorem box27029_14_gram97_checked : box27029_14_gram97.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram97_run (by decide +kernel)

private def box27029_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram96_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5ba7565b3a271b7212180635032b8a17565b3a2b382b3b283b25381438043637276b160b13250658773b571b561b5a3b485b3a4b384b353b150b1b781b431b031))).map Grid.toRows)
private def box27029_14_gram98_run0 : Option (Grid 12) := box27029_14_gram98_run0Rows.map Grid.ofRows
private theorem box27029_14_gram98_run0_eq : (box27029_14_gram96_right.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5ba7565b3a271b7212180635032b8a17565b3a2b382b3b283b25381438043637276b160b13250658773b571b561b5a3b485b3a4b384b353b150b1b781b431b031)) = box27029_14_gram98_run0 := by decide +kernel

private def box27029_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram98_run0.bind (run row27029Orientation.signs 28 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5))).map Grid.toRows)
private def box27029_14_gram98_run32 : Option (Grid 12) := box27029_14_gram98_run32Rows.map Grid.ofRows
private theorem box27029_14_gram98_run32_eq : (box27029_14_gram98_run0.bind (run row27029Orientation.signs 28 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5)) = box27029_14_gram98_run32 := by decide +kernel

private theorem box27029_14_gram98_run : box27029_14_gram96_right.bind (run row27029Orientation.signs 60 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5ba7565b3a271b7212180635032b8a17565b3a2b382b3b283b25381438043637276b160b13250658773b571b561b5a3b485b3a4b384b353b150b1b781b431b031) = box27029_14_gram98_run32 :=
  run_from_eq row27029Orientation.signs 32 28 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5ba7565b3a271b7212180635032b8a17565b3a2b382b3b283b25381438043637276b160b13250658773b571b561b5a3b485b3a4b384b353b150b1b781b431b031 box27029_14_gram98_run0_eq (box27029_14_gram98_run32_eq)

def box27029_14_gram98 : Tree 12 := .close 60 0xa694a6b3a4b364b3b463a3826352a27182715271321064a963b871b5ba75a1752175a3b4a6b365b3a4b3a38263528671b72152a7a3b571b5ba7565b3a271b7212180635032b8a17565b3a2b382b3b283b25381438043637276b160b13250658773b571b561b5a3b485b3a4b384b353b150b1b781b431b031
private theorem box27029_14_gram98_checked : box27029_14_gram98.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram98_run (by decide +kernel)

def box27029_14_gram96 : Tree 12 := .split 21 0x82b32180321082b32180321063b882b38671218032108143804384b3b4312180b410a3b882b380b3b031 1 11 (138236883184586) box27029_14_gram97 box27029_14_gram98
private theorem box27029_14_gram96_checked : box27029_14_gram96.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram96_run box27029_14_gram96_left_eq box27029_14_gram96_right_eq box27029_14_gram97_checked box27029_14_gram98_checked

def box27029_14_gram88 : Tree 12 := .split 3 0xb451a051a1b5 3 11 (-40031412826781) box27029_14_gram89 box27029_14_gram96
private theorem box27029_14_gram88_checked : box27029_14_gram88.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram88_run box27029_14_gram88_left_eq box27029_14_gram88_right_eq box27029_14_gram89_checked box27029_14_gram96_checked

private def box27029_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram87_right.bind (run row27029Orientation.signs 12 0xb451a051541065a773b571b5ba75b27550b1b781b051b031))).map Grid.toRows)
private def box27029_14_gram99_run0 : Option (Grid 12) := box27029_14_gram99_run0Rows.map Grid.ofRows
private theorem box27029_14_gram99_run0_eq : (box27029_14_gram87_right.bind (run row27029Orientation.signs 12 0xb451a051541065a773b571b5ba75b27550b1b781b051b031)) = box27029_14_gram99_run0 := by decide +kernel

private theorem box27029_14_gram99_run : box27029_14_gram87_right.bind (run row27029Orientation.signs 12 0xb451a051541065a773b571b5ba75b27550b1b781b051b031) = box27029_14_gram99_run0 :=
  box27029_14_gram99_run0_eq

private def box27029_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram99_run0 0 0 3 11 (-40031412826781) false).map Grid.toRows)
private def box27029_14_gram99_left : Option (Grid 12) := box27029_14_gram99_leftRows.map Grid.ofRows
private theorem box27029_14_gram99_left_eq : splitChild? row27029Orientation.signs box27029_14_gram99_run0 0 0 3 11 (-40031412826781) false = box27029_14_gram99_left := by decide +kernel

private def box27029_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram99_run0 0 0 3 11 (-40031412826781) true).map Grid.toRows)
private def box27029_14_gram99_right : Option (Grid 12) := box27029_14_gram99_rightRows.map Grid.ofRows
private theorem box27029_14_gram99_right_eq : splitChild? row27029Orientation.signs box27029_14_gram99_run0 0 0 3 11 (-40031412826781) true = box27029_14_gram99_right := by decide +kernel

private def box27029_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram99_left.bind (run row27029Orientation.signs 32 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a0727031a3b0b4a0a28073a5a3b482b3a372a072a4b0a2803250a0b482b38043a07250b1b451703154b03250a3b873b8a28770b584b382b380b3b04350b1b431b031))).map Grid.toRows)
private def box27029_14_gram100_run0 : Option (Grid 12) := box27029_14_gram100_run0Rows.map Grid.ofRows
private theorem box27029_14_gram100_run0_eq : (box27029_14_gram99_left.bind (run row27029Orientation.signs 32 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a0727031a3b0b4a0a28073a5a3b482b3a372a072a4b0a2803250a0b482b38043a07250b1b451703154b03250a3b873b8a28770b584b382b380b3b04350b1b431b031)) = box27029_14_gram100_run0 := by decide +kernel

private def box27029_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram100_run0.bind (run row27029Orientation.signs 31 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a072))).map Grid.toRows)
private def box27029_14_gram100_run32 : Option (Grid 12) := box27029_14_gram100_run32Rows.map Grid.ofRows
private theorem box27029_14_gram100_run32_eq : (box27029_14_gram100_run0.bind (run row27029Orientation.signs 31 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a072)) = box27029_14_gram100_run32 := by decide +kernel

private theorem box27029_14_gram100_run : box27029_14_gram99_left.bind (run row27029Orientation.signs 63 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a0727031a3b0b4a0a28073a5a3b482b3a372a072a4b0a2803250a0b482b38043a07250b1b451703154b03250a3b873b8a28770b584b382b380b3b04350b1b431b031) = box27029_14_gram100_run32 :=
  run_from_eq row27029Orientation.signs 32 31 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a0727031a3b0b4a0a28073a5a3b482b3a372a072a4b0a2803250a0b482b38043a07250b1b451703154b03250a3b873b8a28770b584b382b380b3b04350b1b431b031 box27029_14_gram100_run0_eq (box27029_14_gram100_run32_eq)

def box27029_14_gram100 : Tree 12 := .close 63 0xb152b231213032a773a5a3b4a2b3b4a0325073b8ba75b275a3b4b783a07250b1b0417031b4a052a773a5a3b4a2b3a0727031b4a0a3b873a5a3b4a2b3a0727031a3b0b4a0a28073a5a3b482b3a372a072a4b0a2803250a0b482b38043a07250b1b451703154b03250a3b873b8a28770b584b382b380b3b04350b1b431b031
private theorem box27029_14_gram100_checked : box27029_14_gram100.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram100_run (by decide +kernel)

private def box27029_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram99_right.bind (run row27029Orientation.signs 22 0x82b3a07254b3a2b37081325070b5a3b4a4b380b3b053804350b1b451a3b873b584b354b381b3b053b043b431))).map Grid.toRows)
private def box27029_14_gram101_run0 : Option (Grid 12) := box27029_14_gram101_run0Rows.map Grid.ofRows
private theorem box27029_14_gram101_run0_eq : (box27029_14_gram99_right.bind (run row27029Orientation.signs 22 0x82b3a07254b3a2b37081325070b5a3b4a4b380b3b053804350b1b451a3b873b584b354b381b3b053b043b431)) = box27029_14_gram101_run0 := by decide +kernel

private theorem box27029_14_gram101_run : box27029_14_gram99_right.bind (run row27029Orientation.signs 22 0x82b3a07254b3a2b37081325070b5a3b4a4b380b3b053804350b1b451a3b873b584b354b381b3b053b043b431) = box27029_14_gram101_run0 :=
  box27029_14_gram101_run0_eq

private def box27029_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram101_run0 0 0 1 11 (158549037058277) false).map Grid.toRows)
private def box27029_14_gram101_left : Option (Grid 12) := box27029_14_gram101_leftRows.map Grid.ofRows
private theorem box27029_14_gram101_left_eq : splitChild? row27029Orientation.signs box27029_14_gram101_run0 0 0 1 11 (158549037058277) false = box27029_14_gram101_left := by decide +kernel

private def box27029_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram101_run0 0 0 1 11 (158549037058277) true).map Grid.toRows)
private def box27029_14_gram101_right : Option (Grid 12) := box27029_14_gram101_rightRows.map Grid.ofRows
private theorem box27029_14_gram101_right_eq : splitChild? row27029Orientation.signs box27029_14_gram101_run0 0 0 1 11 (158549037058277) true = box27029_14_gram101_right := by decide +kernel

private def box27029_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram101_left.bind (run row27029Orientation.signs 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253a3826372a27182712180321063b852a721a7a1b5a175a2b382b3b2538043a3b276b18671a3b02180325071b5a3b4a0b484b380b3b043a08250b1b451b431b031))).map Grid.toRows)
private def box27029_14_gram102_run0 : Option (Grid 12) := box27029_14_gram102_run0Rows.map Grid.ofRows
private theorem box27029_14_gram102_run0_eq : (box27029_14_gram101_left.bind (run row27029Orientation.signs 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253a3826372a27182712180321063b852a721a7a1b5a175a2b382b3b2538043a3b276b18671a3b02180325071b5a3b4a0b484b380b3b043a08250b1b451b431b031)) = box27029_14_gram102_run0 := by decide +kernel

private def box27029_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram102_run0.bind (run row27029Orientation.signs 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253))).map Grid.toRows)
private def box27029_14_gram102_run32 : Option (Grid 12) := box27029_14_gram102_run32Rows.map Grid.ofRows
private theorem box27029_14_gram102_run32_eq : (box27029_14_gram102_run0.bind (run row27029Orientation.signs 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253)) = box27029_14_gram102_run32 := by decide +kernel

private def box27029_14_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram102_run32.bind (run row27029Orientation.signs 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5))).map Grid.toRows)
private def box27029_14_gram102_run64 : Option (Grid 12) := box27029_14_gram102_run64Rows.map Grid.ofRows
private theorem box27029_14_gram102_run64_eq : (box27029_14_gram102_run32.bind (run row27029Orientation.signs 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5)) = box27029_14_gram102_run64 := by decide +kernel

private theorem box27029_14_gram102_run : box27029_14_gram101_left.bind (run row27029Orientation.signs 96 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253a3826372a27182712180321063b852a721a7a1b5a175a2b382b3b2538043a3b276b18671a3b02180325071b5a3b4a0b484b380b3b043a08250b1b451b431b031) = box27029_14_gram102_run64 :=
  run_from_eq row27029Orientation.signs 32 64 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253a3826372a27182712180321063b852a721a7a1b5a175a2b382b3b2538043a3b276b18671a3b02180325071b5a3b4a0b484b380b3b043a08250b1b451b431b031 box27029_14_gram102_run0_eq (run_from_eq row27029Orientation.signs 32 32 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253 box27029_14_gram102_run32_eq (box27029_14_gram102_run64_eq))

def box27029_14_gram102 : Tree 12 := .close 96 0x321032b621b563b4b263b2536352321064a921b563b4a6b365b3b2636352321064a932b821a771b5ba7563b4a6b365b3b75263522180321064a952a721a771b5b27563b4a6b365b3a2b382b3b253a382b75263522180321064a952a7b27563b4a6b365b3a2b382b3b25363722180321064a952a773a5b275a6b3a4b382b3b253a3826372a27182712180321063b852a721a7a1b5a175a2b382b3b2538043a3b276b18671a3b02180325071b5a3b4a0b484b380b3b043a08250b1b451b431b031
private theorem box27029_14_gram102_checked : box27029_14_gram102.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram102_run (by decide +kernel)

private def box27029_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram101_right.bind (run row27029Orientation.signs 7 0x821021a7a1b5ba7580b3b781b051))).map Grid.toRows)
private def box27029_14_gram103_run0 : Option (Grid 12) := box27029_14_gram103_run0Rows.map Grid.ofRows
private theorem box27029_14_gram103_run0_eq : (box27029_14_gram101_right.bind (run row27029Orientation.signs 7 0x821021a7a1b5ba7580b3b781b051)) = box27029_14_gram103_run0 := by decide +kernel

private theorem box27029_14_gram103_run : box27029_14_gram101_right.bind (run row27029Orientation.signs 7 0x821021a7a1b5ba7580b3b781b051) = box27029_14_gram103_run0 :=
  box27029_14_gram103_run0_eq

def box27029_14_gram103 : Tree 12 := .close 7 0x821021a7a1b5ba7580b3b781b051
private theorem box27029_14_gram103_checked : box27029_14_gram103.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram103_run (by decide +kernel)

def box27029_14_gram101 : Tree 12 := .split 22 0x82b3a07254b3a2b37081325070b5a3b4a4b380b3b053804350b1b451a3b873b584b354b381b3b053b043b431 1 11 (158549037058277) box27029_14_gram102 box27029_14_gram103
private theorem box27029_14_gram101_checked : box27029_14_gram101.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram101_run box27029_14_gram101_left_eq box27029_14_gram101_right_eq box27029_14_gram102_checked box27029_14_gram103_checked

def box27029_14_gram99 : Tree 12 := .split 12 0xb451a051541065a773b571b5ba75b27550b1b781b051b031 3 11 (-40031412826781) box27029_14_gram100 box27029_14_gram101
private theorem box27029_14_gram99_checked : box27029_14_gram99.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram99_run box27029_14_gram99_left_eq box27029_14_gram99_right_eq box27029_14_gram100_checked box27029_14_gram101_checked

def box27029_14_gram87 : Tree 12 := .split 0 0x0 1 11 (148392960121432) box27029_14_gram88 box27029_14_gram99
private theorem box27029_14_gram87_checked : box27029_14_gram87.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram87_run box27029_14_gram87_left_eq box27029_14_gram87_right_eq box27029_14_gram88_checked box27029_14_gram99_checked

def box27029_14_gram77 : Tree 12 := .split 3 0xa17571b5b051 3 11 (-51284463394852) box27029_14_gram78 box27029_14_gram87
private theorem box27029_14_gram77_checked : box27029_14_gram77.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram77_run box27029_14_gram77_left_eq box27029_14_gram77_right_eq box27029_14_gram78_checked box27029_14_gram87_checked

private def box27029_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram76_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_14_gram104_run0 : Option (Grid 12) := box27029_14_gram104_run0Rows.map Grid.ofRows
private theorem box27029_14_gram104_run0_eq : (box27029_14_gram76_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_14_gram104_run0 := by decide +kernel

private theorem box27029_14_gram104_run : box27029_14_gram76_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_14_gram104_run0 :=
  box27029_14_gram104_run0_eq

def box27029_14_gram104 : Tree 12 := .close 1 0xb031
private theorem box27029_14_gram104_checked : box27029_14_gram104.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram104_run (by decide +kernel)

def box27029_14_gram76 : Tree 12 := .split 0 0x0 1 11 (168705113995123) box27029_14_gram77 box27029_14_gram104
private theorem box27029_14_gram76_checked : box27029_14_gram76.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram76_run box27029_14_gram76_left_eq box27029_14_gram76_right_eq box27029_14_gram77_checked box27029_14_gram104_checked

def box27029_14_gram74 : Tree 12 := .split 2 0x61b5b781 3 11 (-73790564530994) box27029_14_gram75 box27029_14_gram76
theorem box27029_14_gram74_checked : box27029_14_gram74.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram74_run box27029_14_gram74_left_eq box27029_14_gram74_right_eq box27029_14_gram75_checked box27029_14_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
