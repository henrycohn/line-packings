module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram150_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_22_gram170_run0 : Option (Grid 12) := box27686_22_gram170_run0Rows.map Grid.ofRows
private theorem box27686_22_gram170_run0_eq : (box27686_22_gram150_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_22_gram170_run0 := by decide +kernel

private theorem box27686_22_gram170_run : box27686_22_gram150_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_22_gram170_run0 :=
  box27686_22_gram170_run0_eq

private def box27686_22_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram170_run0 0 0 1 7 (-139549281893457) false).map Grid.toRows)
private def box27686_22_gram170_left : Option (Grid 12) := box27686_22_gram170_leftRows.map Grid.ofRows
private theorem box27686_22_gram170_left_eq : splitChild? row27686Orientation.signs box27686_22_gram170_run0 0 0 1 7 (-139549281893457) false = box27686_22_gram170_left := by decide +kernel

private def box27686_22_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram170_run0 0 0 1 7 (-139549281893457) true).map Grid.toRows)
private def box27686_22_gram170_right : Option (Grid 12) := box27686_22_gram170_rightRows.map Grid.ofRows
private theorem box27686_22_gram170_right_eq : splitChild? row27686Orientation.signs box27686_22_gram170_run0 0 0 1 7 (-139549281893457) true = box27686_22_gram170_right := by decide +kernel

private def box27686_22_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram170_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031))).map Grid.toRows)
private def box27686_22_gram171_run0 : Option (Grid 12) := box27686_22_gram171_run0Rows.map Grid.ofRows
private theorem box27686_22_gram171_run0_eq : (box27686_22_gram170_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031)) = box27686_22_gram171_run0 := by decide +kernel

private theorem box27686_22_gram171_run : box27686_22_gram170_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031) = box27686_22_gram171_run0 :=
  box27686_22_gram171_run0_eq

private def box27686_22_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram171_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram171_left : Option (Grid 12) := box27686_22_gram171_leftRows.map Grid.ofRows
private theorem box27686_22_gram171_left_eq : splitChild? row27686Orientation.signs box27686_22_gram171_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram171_left := by decide +kernel

private def box27686_22_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram171_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram171_right : Option (Grid 12) := box27686_22_gram171_rightRows.map Grid.ofRows
private theorem box27686_22_gram171_right_eq : splitChild? row27686Orientation.signs box27686_22_gram171_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram171_right := by decide +kernel

private def box27686_22_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram171_left.bind (run row27686Orientation.signs 18 0x879391739870974087a380a387939073a341a04140319870974090738073507343717031))).map Grid.toRows)
private def box27686_22_gram172_run0 : Option (Grid 12) := box27686_22_gram172_run0Rows.map Grid.ofRows
private theorem box27686_22_gram172_run0_eq : (box27686_22_gram171_left.bind (run row27686Orientation.signs 18 0x879391739870974087a380a387939073a341a04140319870974090738073507343717031)) = box27686_22_gram172_run0 := by decide +kernel

private theorem box27686_22_gram172_run : box27686_22_gram171_left.bind (run row27686Orientation.signs 18 0x879391739870974087a380a387939073a341a04140319870974090738073507343717031) = box27686_22_gram172_run0 :=
  box27686_22_gram172_run0_eq

private def box27686_22_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram172_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram172_left : Option (Grid 12) := box27686_22_gram172_leftRows.map Grid.ofRows
private theorem box27686_22_gram172_left_eq : splitChild? row27686Orientation.signs box27686_22_gram172_run0 0 0 1 10 (150992513048507) false = box27686_22_gram172_left := by decide +kernel

private def box27686_22_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram172_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram172_right : Option (Grid 12) := box27686_22_gram172_rightRows.map Grid.ofRows
private theorem box27686_22_gram172_right_eq : splitChild? row27686Orientation.signs box27686_22_gram172_run0 0 0 1 10 (150992513048507) true = box27686_22_gram172_right := by decide +kernel

private def box27686_22_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram172_left.bind (run row27686Orientation.signs 9 0xb3989873987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_22_gram173_run0 : Option (Grid 12) := box27686_22_gram173_run0Rows.map Grid.ofRows
private theorem box27686_22_gram173_run0_eq : (box27686_22_gram172_left.bind (run row27686Orientation.signs 9 0xb3989873987087a380a3a341a041a471a051)) = box27686_22_gram173_run0 := by decide +kernel

private theorem box27686_22_gram173_run : box27686_22_gram172_left.bind (run row27686Orientation.signs 9 0xb3989873987087a380a3a341a041a471a051) = box27686_22_gram173_run0 :=
  box27686_22_gram173_run0_eq

private def box27686_22_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram173_run0 0 0 1 7 (-150940831221851) false).map Grid.toRows)
private def box27686_22_gram173_left : Option (Grid 12) := box27686_22_gram173_leftRows.map Grid.ofRows
private theorem box27686_22_gram173_left_eq : splitChild? row27686Orientation.signs box27686_22_gram173_run0 0 0 1 7 (-150940831221851) false = box27686_22_gram173_left := by decide +kernel

private def box27686_22_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram173_run0 0 0 1 7 (-150940831221851) true).map Grid.toRows)
private def box27686_22_gram173_right : Option (Grid 12) := box27686_22_gram173_rightRows.map Grid.ofRows
private theorem box27686_22_gram173_right_eq : splitChild? row27686Orientation.signs box27686_22_gram173_run0 0 0 1 7 (-150940831221851) true = box27686_22_gram173_right := by decide +kernel

private def box27686_22_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram173_left.bind (run row27686Orientation.signs 12 0xa9b8ba81b198b193987391738173a9409740a983a4717031))).map Grid.toRows)
private def box27686_22_gram174_run0 : Option (Grid 12) := box27686_22_gram174_run0Rows.map Grid.ofRows
private theorem box27686_22_gram174_run0_eq : (box27686_22_gram173_left.bind (run row27686Orientation.signs 12 0xa9b8ba81b198b193987391738173a9409740a983a4717031)) = box27686_22_gram174_run0 := by decide +kernel

private theorem box27686_22_gram174_run : box27686_22_gram173_left.bind (run row27686Orientation.signs 12 0xa9b8ba81b198b193987391738173a9409740a983a4717031) = box27686_22_gram174_run0 :=
  box27686_22_gram174_run0_eq

def box27686_22_gram174 : Tree 12 := .close 12 0xa9b8ba81b198b193987391738173a9409740a983a4717031
private theorem box27686_22_gram174_checked : box27686_22_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram174_run (by decide +kernel)

private def box27686_22_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram173_right.bind (run row27686Orientation.signs 13 0x40a9a9b89873ba81a041a940b19887a3b193a9839173a471a371))).map Grid.toRows)
private def box27686_22_gram175_run0 : Option (Grid 12) := box27686_22_gram175_run0Rows.map Grid.ofRows
private theorem box27686_22_gram175_run0_eq : (box27686_22_gram173_right.bind (run row27686Orientation.signs 13 0x40a9a9b89873ba81a041a940b19887a3b193a9839173a471a371)) = box27686_22_gram175_run0 := by decide +kernel

private theorem box27686_22_gram175_run : box27686_22_gram173_right.bind (run row27686Orientation.signs 13 0x40a9a9b89873ba81a041a940b19887a3b193a9839173a471a371) = box27686_22_gram175_run0 :=
  box27686_22_gram175_run0_eq

def box27686_22_gram175 : Tree 12 := .close 13 0x40a9a9b89873ba81a041a940b19887a3b193a9839173a471a371
private theorem box27686_22_gram175_checked : box27686_22_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram173_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram175_run (by decide +kernel)

def box27686_22_gram173 : Tree 12 := .split 9 0xb3989873987087a380a3a341a041a471a051 1 7 (-150940831221851) box27686_22_gram174 box27686_22_gram175
private theorem box27686_22_gram173_checked : box27686_22_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram173_run box27686_22_gram173_left_eq box27686_22_gram173_right_eq box27686_22_gram174_checked box27686_22_gram175_checked

private def box27686_22_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram172_right.bind (run row27686Orientation.signs 24 0xa094a0747041a49040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a351a051))).map Grid.toRows)
private def box27686_22_gram176_run0 : Option (Grid 12) := box27686_22_gram176_run0Rows.map Grid.ofRows
private theorem box27686_22_gram176_run0_eq : (box27686_22_gram172_right.bind (run row27686Orientation.signs 24 0xa094a0747041a49040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a351a051)) = box27686_22_gram176_run0 := by decide +kernel

private theorem box27686_22_gram176_run : box27686_22_gram172_right.bind (run row27686Orientation.signs 24 0xa094a0747041a49040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a351a051) = box27686_22_gram176_run0 :=
  box27686_22_gram176_run0_eq

def box27686_22_gram176 : Tree 12 := .close 24 0xa094a0747041a49040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a351a051
private theorem box27686_22_gram176_checked : box27686_22_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram176_run (by decide +kernel)

def box27686_22_gram172 : Tree 12 := .split 18 0x879391739870974087a380a387939073a341a04140319870974090738073507343717031 1 10 (150992513048507) box27686_22_gram173 box27686_22_gram176
private theorem box27686_22_gram172_checked : box27686_22_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram171_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram172_run box27686_22_gram172_left_eq box27686_22_gram172_right_eq box27686_22_gram173_checked box27686_22_gram176_checked

private def box27686_22_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram171_right.bind (run row27686Orientation.signs 11 0x87939870807387939870974087a39073807350737031))).map Grid.toRows)
private def box27686_22_gram177_run0 : Option (Grid 12) := box27686_22_gram177_run0Rows.map Grid.ofRows
private theorem box27686_22_gram177_run0_eq : (box27686_22_gram171_right.bind (run row27686Orientation.signs 11 0x87939870807387939870974087a39073807350737031)) = box27686_22_gram177_run0 := by decide +kernel

private theorem box27686_22_gram177_run : box27686_22_gram171_right.bind (run row27686Orientation.signs 11 0x87939870807387939870974087a39073807350737031) = box27686_22_gram177_run0 :=
  box27686_22_gram177_run0_eq

private def box27686_22_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram177_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram177_left : Option (Grid 12) := box27686_22_gram177_leftRows.map Grid.ofRows
private theorem box27686_22_gram177_left_eq : splitChild? row27686Orientation.signs box27686_22_gram177_run0 0 0 1 10 (150992513048507) false = box27686_22_gram177_left := by decide +kernel

private def box27686_22_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram177_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram177_right : Option (Grid 12) := box27686_22_gram177_rightRows.map Grid.ofRows
private theorem box27686_22_gram177_right_eq : splitChild? row27686Orientation.signs box27686_22_gram177_run0 0 0 1 10 (150992513048507) true = box27686_22_gram177_right := by decide +kernel

private def box27686_22_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram177_left.bind (run row27686Orientation.signs 7 0xb3989873987087a375a1a051a341))).map Grid.toRows)
private def box27686_22_gram178_run0 : Option (Grid 12) := box27686_22_gram178_run0Rows.map Grid.ofRows
private theorem box27686_22_gram178_run0_eq : (box27686_22_gram177_left.bind (run row27686Orientation.signs 7 0xb3989873987087a375a1a051a341)) = box27686_22_gram178_run0 := by decide +kernel

private theorem box27686_22_gram178_run : box27686_22_gram177_left.bind (run row27686Orientation.signs 7 0xb3989873987087a375a1a051a341) = box27686_22_gram178_run0 :=
  box27686_22_gram178_run0_eq

private def box27686_22_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram178_run0 0 0 1 7 (-150940831221851) false).map Grid.toRows)
private def box27686_22_gram178_left : Option (Grid 12) := box27686_22_gram178_leftRows.map Grid.ofRows
private theorem box27686_22_gram178_left_eq : splitChild? row27686Orientation.signs box27686_22_gram178_run0 0 0 1 7 (-150940831221851) false = box27686_22_gram178_left := by decide +kernel

private def box27686_22_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram178_run0 0 0 1 7 (-150940831221851) true).map Grid.toRows)
private def box27686_22_gram178_right : Option (Grid 12) := box27686_22_gram178_rightRows.map Grid.ofRows
private theorem box27686_22_gram178_right_eq : splitChild? row27686Orientation.signs box27686_22_gram178_run0 0 0 1 7 (-150940831221851) true = box27686_22_gram178_right := by decide +kernel

private def box27686_22_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram178_left.bind (run row27686Orientation.signs 12 0xa097a094a9839073a3514031a3709740a471537143717031))).map Grid.toRows)
private def box27686_22_gram179_run0 : Option (Grid 12) := box27686_22_gram179_run0Rows.map Grid.ofRows
private theorem box27686_22_gram179_run0_eq : (box27686_22_gram178_left.bind (run row27686Orientation.signs 12 0xa097a094a9839073a3514031a3709740a471537143717031)) = box27686_22_gram179_run0 := by decide +kernel

private theorem box27686_22_gram179_run : box27686_22_gram178_left.bind (run row27686Orientation.signs 12 0xa097a094a9839073a3514031a3709740a471537143717031) = box27686_22_gram179_run0 :=
  box27686_22_gram179_run0_eq

def box27686_22_gram179 : Tree 12 := .close 12 0xa097a094a9839073a3514031a3709740a471537143717031
private theorem box27686_22_gram179_checked : box27686_22_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram178_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram179_run (by decide +kernel)

private def box27686_22_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram178_right.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81a940b198a98398738173a04187a3b1939173a471a371))).map Grid.toRows)
private def box27686_22_gram180_run0 : Option (Grid 12) := box27686_22_gram180_run0Rows.map Grid.ofRows
private theorem box27686_22_gram180_run0_eq : (box27686_22_gram178_right.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81a940b198a98398738173a04187a3b1939173a471a371)) = box27686_22_gram180_run0 := by decide +kernel

private theorem box27686_22_gram180_run : box27686_22_gram178_right.bind (run row27686Orientation.signs 14 0x40a9a9b8ba81a940b198a98398738173a04187a3b1939173a471a371) = box27686_22_gram180_run0 :=
  box27686_22_gram180_run0_eq

def box27686_22_gram180 : Tree 12 := .close 14 0x40a9a9b8ba81a940b198a98398738173a04187a3b1939173a471a371
private theorem box27686_22_gram180_checked : box27686_22_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram178_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram180_run (by decide +kernel)

def box27686_22_gram178 : Tree 12 := .split 7 0xb3989873987087a375a1a051a341 1 7 (-150940831221851) box27686_22_gram179 box27686_22_gram180
private theorem box27686_22_gram178_checked : box27686_22_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram178_run box27686_22_gram178_left_eq box27686_22_gram178_right_eq box27686_22_gram179_checked box27686_22_gram180_checked

private def box27686_22_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram177_right.bind (run row27686Orientation.signs 32 0xb197b1a571a4917497a3b783b573b753b781a341a490b3a9a9b8b7a89873ba81b19891a587a3b19398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051))).map Grid.toRows)
private def box27686_22_gram181_run0 : Option (Grid 12) := box27686_22_gram181_run0Rows.map Grid.ofRows
private theorem box27686_22_gram181_run0_eq : (box27686_22_gram177_right.bind (run row27686Orientation.signs 32 0xb197b1a571a4917497a3b783b573b753b781a341a490b3a9a9b8b7a89873ba81b19891a587a3b19398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051)) = box27686_22_gram181_run0 := by decide +kernel

private def box27686_22_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram181_run0.bind (run row27686Orientation.signs 8 0xb197b1a571a4917497a3b783b573b753))).map Grid.toRows)
private def box27686_22_gram181_run32 : Option (Grid 12) := box27686_22_gram181_run32Rows.map Grid.ofRows
private theorem box27686_22_gram181_run32_eq : (box27686_22_gram181_run0.bind (run row27686Orientation.signs 8 0xb197b1a571a4917497a3b783b573b753)) = box27686_22_gram181_run32 := by decide +kernel

private theorem box27686_22_gram181_run : box27686_22_gram177_right.bind (run row27686Orientation.signs 40 0xb197b1a571a4917497a3b783b573b753b781a341a490b3a9a9b8b7a89873ba81b19891a587a3b19398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051) = box27686_22_gram181_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb197b1a571a4917497a3b783b573b753b781a341a490b3a9a9b8b7a89873ba81b19891a587a3b19398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051 box27686_22_gram181_run0_eq (box27686_22_gram181_run32_eq)

def box27686_22_gram181 : Tree 12 := .close 40 0xb197b1a571a4917497a3b783b573b753b781a341a490b3a9a9b8b7a89873ba81b19891a587a3b19398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051
private theorem box27686_22_gram181_checked : box27686_22_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram181_run (by decide +kernel)

def box27686_22_gram177 : Tree 12 := .split 11 0x87939870807387939870974087a39073807350737031 1 10 (150992513048507) box27686_22_gram178 box27686_22_gram181
private theorem box27686_22_gram177_checked : box27686_22_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram177_run box27686_22_gram177_left_eq box27686_22_gram177_right_eq box27686_22_gram178_checked box27686_22_gram181_checked

def box27686_22_gram171 : Tree 12 := .split 9 0x974087a3a34140319574a471437197417031 3 7 (-17129694464417) box27686_22_gram172 box27686_22_gram177
private theorem box27686_22_gram171_checked : box27686_22_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram171_run box27686_22_gram171_left_eq box27686_22_gram171_right_eq box27686_22_gram172_checked box27686_22_gram177_checked

private def box27686_22_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram170_right.bind (run row27686Orientation.signs 4 0x4031a47143719741))).map Grid.toRows)
private def box27686_22_gram182_run0 : Option (Grid 12) := box27686_22_gram182_run0Rows.map Grid.ofRows
private theorem box27686_22_gram182_run0_eq : (box27686_22_gram170_right.bind (run row27686Orientation.signs 4 0x4031a47143719741)) = box27686_22_gram182_run0 := by decide +kernel

private theorem box27686_22_gram182_run : box27686_22_gram170_right.bind (run row27686Orientation.signs 4 0x4031a47143719741) = box27686_22_gram182_run0 :=
  box27686_22_gram182_run0_eq

private def box27686_22_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram182_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram182_left : Option (Grid 12) := box27686_22_gram182_leftRows.map Grid.ofRows
private theorem box27686_22_gram182_left_eq : splitChild? row27686Orientation.signs box27686_22_gram182_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram182_left := by decide +kernel

private def box27686_22_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram182_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram182_right : Option (Grid 12) := box27686_22_gram182_rightRows.map Grid.ofRows
private theorem box27686_22_gram182_right_eq : splitChild? row27686Orientation.signs box27686_22_gram182_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram182_right := by decide +kernel

private def box27686_22_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram182_left.bind (run row27686Orientation.signs 19 0x90738091917384715041974084a787938493987154714031974087a375a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram183_run0 : Option (Grid 12) := box27686_22_gram183_run0Rows.map Grid.ofRows
private theorem box27686_22_gram183_run0_eq : (box27686_22_gram182_left.bind (run row27686Orientation.signs 19 0x90738091917384715041974084a787938493987154714031974087a375a39143a37143717031)) = box27686_22_gram183_run0 := by decide +kernel

private theorem box27686_22_gram183_run : box27686_22_gram182_left.bind (run row27686Orientation.signs 19 0x90738091917384715041974084a787938493987154714031974087a375a39143a37143717031) = box27686_22_gram183_run0 :=
  box27686_22_gram183_run0_eq

private def box27686_22_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram183_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram183_left : Option (Grid 12) := box27686_22_gram183_leftRows.map Grid.ofRows
private theorem box27686_22_gram183_left_eq : splitChild? row27686Orientation.signs box27686_22_gram183_run0 0 0 1 10 (150992513048507) false = box27686_22_gram183_left := by decide +kernel

private def box27686_22_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram183_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram183_right : Option (Grid 12) := box27686_22_gram183_rightRows.map Grid.ofRows
private theorem box27686_22_gram183_right_eq : splitChild? row27686Orientation.signs box27686_22_gram183_run0 0 0 1 10 (150992513048507) true = box27686_22_gram183_right := by decide +kernel

private def box27686_22_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram183_left.bind (run row27686Orientation.signs 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341))).map Grid.toRows)
private def box27686_22_gram184_run0 : Option (Grid 12) := box27686_22_gram184_run0Rows.map Grid.ofRows
private theorem box27686_22_gram184_run0_eq : (box27686_22_gram183_left.bind (run row27686Orientation.signs 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341)) = box27686_22_gram184_run0 := by decide +kernel

private theorem box27686_22_gram184_run : box27686_22_gram183_left.bind (run row27686Orientation.signs 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341) = box27686_22_gram184_run0 :=
  box27686_22_gram184_run0_eq

private def box27686_22_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram184_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram184_left : Option (Grid 12) := box27686_22_gram184_leftRows.map Grid.ofRows
private theorem box27686_22_gram184_left_eq : splitChild? row27686Orientation.signs box27686_22_gram184_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram184_left := by decide +kernel

private def box27686_22_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram184_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram184_right : Option (Grid 12) := box27686_22_gram184_rightRows.map Grid.ofRows
private theorem box27686_22_gram184_right_eq : splitChild? row27686Orientation.signs box27686_22_gram184_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram184_right := by decide +kernel

private def box27686_22_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram184_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b3759873b573ba81b781a940b7a8b398b19887a38793b193a9839873a2735273917390735371a341a041403132709740914087a3907375a142a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram185_run0 : Option (Grid 12) := box27686_22_gram185_run0Rows.map Grid.ofRows
private theorem box27686_22_gram185_run0_eq : (box27686_22_gram184_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b3759873b573ba81b781a940b7a8b398b19887a38793b193a9839873a2735273917390735371a341a041403132709740914087a3907375a142a1a471a37143717031)) = box27686_22_gram185_run0 := by decide +kernel

private def box27686_22_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram185_run0.bind (run row27686Orientation.signs 14 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_22_gram185_run32 : Option (Grid 12) := box27686_22_gram185_run32Rows.map Grid.ofRows
private theorem box27686_22_gram185_run32_eq : (box27686_22_gram185_run0.bind (run row27686Orientation.signs 14 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b375)) = box27686_22_gram185_run32 := by decide +kernel

private theorem box27686_22_gram185_run : box27686_22_gram184_left.bind (run row27686Orientation.signs 46 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b3759873b573ba81b781a940b7a8b398b19887a38793b193a9839873a2735273917390735371a341a041403132709740914087a3907375a142a1a471a37143717031) = box27686_22_gram185_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b3759873b573ba81b781a940b7a8b398b19887a38793b193a9839873a2735273917390735371a341a041403132709740914087a3907375a142a1a471a37143717031 box27686_22_gram185_run0_eq (box27686_22_gram185_run32_eq)

def box27686_22_gram185 : Tree 12 := .close 46 0xb265527475b3b783b573b273b75354a142a0a490b3a9a9b8b7a8b3759873b573ba81b781a940b7a8b398b19887a38793b193a9839873a2735273917390735371a341a041403132709740914087a3907375a142a1a471a37143717031
private theorem box27686_22_gram185_checked : box27686_22_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram185_run (by decide +kernel)

private def box27686_22_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram184_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783908381738091b7a8b39880a387939873527391735371a04140313270974087a3a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram186_run0 : Option (Grid 12) := box27686_22_gram186_run0Rows.map Grid.ofRows
private theorem box27686_22_gram186_run0_eq : (box27686_22_gram184_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783908381738091b7a8b39880a387939873527391735371a04140313270974087a3a98375a1a471a37143717031)) = box27686_22_gram186_run0 := by decide +kernel

private def box27686_22_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram186_run0.bind (run row27686Orientation.signs 3 0x52b6b573b273))).map Grid.toRows)
private def box27686_22_gram186_run32 : Option (Grid 12) := box27686_22_gram186_run32Rows.map Grid.ofRows
private theorem box27686_22_gram186_run32_eq : (box27686_22_gram186_run0.bind (run row27686Orientation.signs 3 0x52b6b573b273)) = box27686_22_gram186_run32 := by decide +kernel

private theorem box27686_22_gram186_run : box27686_22_gram184_right.bind (run row27686Orientation.signs 35 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783908381738091b7a8b39880a387939873527391735371a04140313270974087a3a98375a1a471a37143717031) = box27686_22_gram186_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783908381738091b7a8b39880a387939873527391735371a04140313270974087a3a98375a1a471a37143717031 box27686_22_gram186_run0_eq (box27686_22_gram186_run32_eq)

def box27686_22_gram186 : Tree 12 := .close 35 0x52b6b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783908381738091b7a8b39880a387939873527391735371a04140313270974087a3a98375a1a471a37143717031
private theorem box27686_22_gram186_checked : box27686_22_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram186_run (by decide +kernel)

def box27686_22_gram184 : Tree 12 := .split 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341 1 7 (-128157732565063) box27686_22_gram185 box27686_22_gram186
private theorem box27686_22_gram184_checked : box27686_22_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram184_run box27686_22_gram184_left_eq box27686_22_gram184_right_eq box27686_22_gram185_checked box27686_22_gram186_checked

private def box27686_22_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram183_right.bind (run row27686Orientation.signs 15 0x8793b19398739140b39887a39873a341984087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_22_gram187_run0 : Option (Grid 12) := box27686_22_gram187_run0Rows.map Grid.ofRows
private theorem box27686_22_gram187_run0_eq : (box27686_22_gram183_right.bind (run row27686Orientation.signs 15 0x8793b19398739140b39887a39873a341984087a380a3a471a051a341a041)) = box27686_22_gram187_run0 := by decide +kernel

private theorem box27686_22_gram187_run : box27686_22_gram183_right.bind (run row27686Orientation.signs 15 0x8793b19398739140b39887a39873a341984087a380a3a471a051a341a041) = box27686_22_gram187_run0 :=
  box27686_22_gram187_run0_eq

private def box27686_22_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram187_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram187_left : Option (Grid 12) := box27686_22_gram187_leftRows.map Grid.ofRows
private theorem box27686_22_gram187_left_eq : splitChild? row27686Orientation.signs box27686_22_gram187_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram187_left := by decide +kernel

private def box27686_22_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram187_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram187_right : Option (Grid 12) := box27686_22_gram187_rightRows.map Grid.ofRows
private theorem box27686_22_gram187_right_eq : splitChild? row27686Orientation.signs box27686_22_gram187_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram187_right := by decide +kernel

private def box27686_22_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram187_left.bind (run row27686Orientation.signs 32 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b3759873b5739073ba81b781a9409740b7a8b398b198879397839873917381739073ba815371a041974087a3a98375a1a471a3717031))).map Grid.toRows)
private def box27686_22_gram188_run0 : Option (Grid 12) := box27686_22_gram188_run0Rows.map Grid.ofRows
private theorem box27686_22_gram188_run0_eq : (box27686_22_gram187_left.bind (run row27686Orientation.signs 32 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b3759873b5739073ba81b781a9409740b7a8b398b198879397839873917381739073ba815371a041974087a3a98375a1a471a3717031)) = box27686_22_gram188_run0 := by decide +kernel

private def box27686_22_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram188_run0.bind (run row27686Orientation.signs 5 0xb973b75397a197409140))).map Grid.toRows)
private def box27686_22_gram188_run32 : Option (Grid 12) := box27686_22_gram188_run32Rows.map Grid.ofRows
private theorem box27686_22_gram188_run32_eq : (box27686_22_gram188_run0.bind (run row27686Orientation.signs 5 0xb973b75397a197409140)) = box27686_22_gram188_run32 := by decide +kernel

private theorem box27686_22_gram188_run : box27686_22_gram187_left.bind (run row27686Orientation.signs 37 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b3759873b5739073ba81b781a9409740b7a8b398b198879397839873917381739073ba815371a041974087a3a98375a1a471a3717031) = box27686_22_gram188_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b3759873b5739073ba81b781a9409740b7a8b398b198879397839873917381739073ba815371a041974087a3a98375a1a471a3717031 box27686_22_gram188_run0_eq (box27686_22_gram188_run32_eq)

def box27686_22_gram188 : Tree 12 := .close 37 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b3759873b5739073ba81b781a9409740b7a8b398b198879397839873917381739073ba815371a041974087a3a98375a1a471a3717031
private theorem box27686_22_gram188_checked : box27686_22_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram188_run (by decide +kernel)

private def box27686_22_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram187_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b39875a38793ba8153713270a9409740b198b193a983908391738173a073807375a1a471a3717031))).map Grid.toRows)
private def box27686_22_gram189_run0 : Option (Grid 12) := box27686_22_gram189_run0Rows.map Grid.ofRows
private theorem box27686_22_gram189_run0_eq : (box27686_22_gram187_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b39875a38793ba8153713270a9409740b198b193a983908391738173a073807375a1a471a3717031)) = box27686_22_gram189_run0 := by decide +kernel

private theorem box27686_22_gram189_run : box27686_22_gram187_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b39875a38793ba8153713270a9409740b198b193a983908391738173a073807375a1a471a3717031) = box27686_22_gram189_run0 :=
  box27686_22_gram189_run0_eq

def box27686_22_gram189 : Tree 12 := .close 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b39875a38793ba8153713270a9409740b198b193a983908391738173a073807375a1a471a3717031
private theorem box27686_22_gram189_checked : box27686_22_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram189_run (by decide +kernel)

def box27686_22_gram187 : Tree 12 := .split 15 0x8793b19398739140b39887a39873a341984087a380a3a471a051a341a041 1 7 (-128157732565063) box27686_22_gram188 box27686_22_gram189
private theorem box27686_22_gram187_checked : box27686_22_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram187_run box27686_22_gram187_left_eq box27686_22_gram187_right_eq box27686_22_gram188_checked box27686_22_gram189_checked

def box27686_22_gram183 : Tree 12 := .split 19 0x90738091917384715041974084a787938493987154714031974087a375a39143a37143717031 1 10 (150992513048507) box27686_22_gram184 box27686_22_gram187
private theorem box27686_22_gram183_checked : box27686_22_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram183_run box27686_22_gram183_left_eq box27686_22_gram183_right_eq box27686_22_gram184_checked box27686_22_gram187_checked

private def box27686_22_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram182_right.bind (run row27686Orientation.signs 3 0x917397407031))).map Grid.toRows)
private def box27686_22_gram190_run0 : Option (Grid 12) := box27686_22_gram190_run0Rows.map Grid.ofRows
private theorem box27686_22_gram190_run0_eq : (box27686_22_gram182_right.bind (run row27686Orientation.signs 3 0x917397407031)) = box27686_22_gram190_run0 := by decide +kernel

private theorem box27686_22_gram190_run : box27686_22_gram182_right.bind (run row27686Orientation.signs 3 0x917397407031) = box27686_22_gram190_run0 :=
  box27686_22_gram190_run0_eq

private def box27686_22_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram190_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram190_left : Option (Grid 12) := box27686_22_gram190_leftRows.map Grid.ofRows
private theorem box27686_22_gram190_left_eq : splitChild? row27686Orientation.signs box27686_22_gram190_run0 0 0 1 10 (150992513048507) false = box27686_22_gram190_left := by decide +kernel

private def box27686_22_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram190_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram190_right : Option (Grid 12) := box27686_22_gram190_rightRows.map Grid.ofRows
private theorem box27686_22_gram190_right_eq : splitChild? row27686Orientation.signs box27686_22_gram190_run0 0 0 1 10 (150992513048507) true = box27686_22_gram190_right := by decide +kernel

private def box27686_22_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram190_left.bind (run row27686Orientation.signs 9 0x84a78793981087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_22_gram191_run0 : Option (Grid 12) := box27686_22_gram191_run0Rows.map Grid.ofRows
private theorem box27686_22_gram191_run0_eq : (box27686_22_gram190_left.bind (run row27686Orientation.signs 9 0x84a78793981087a380a3a341a041a471a051)) = box27686_22_gram191_run0 := by decide +kernel

private theorem box27686_22_gram191_run : box27686_22_gram190_left.bind (run row27686Orientation.signs 9 0x84a78793981087a380a3a341a041a471a051) = box27686_22_gram191_run0 :=
  box27686_22_gram191_run0_eq

private def box27686_22_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram191_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram191_left : Option (Grid 12) := box27686_22_gram191_leftRows.map Grid.ofRows
private theorem box27686_22_gram191_left_eq : splitChild? row27686Orientation.signs box27686_22_gram191_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram191_left := by decide +kernel

private def box27686_22_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram191_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram191_right : Option (Grid 12) := box27686_22_gram191_rightRows.map Grid.ofRows
private theorem box27686_22_gram191_right_eq : splitChild? row27686Orientation.signs box27686_22_gram191_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram191_right := by decide +kernel

private def box27686_22_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram191_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b1939873b39887a3a9839873527391739073a341a041403132709840974084939073807375a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram192_run0 : Option (Grid 12) := box27686_22_gram192_run0Rows.map Grid.ofRows
private theorem box27686_22_gram192_run0_eq : (box27686_22_gram191_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b1939873b39887a3a9839873527391739073a341a041403132709840974084939073807375a1a471847143717031)) = box27686_22_gram192_run0 := by decide +kernel

private def box27686_22_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram192_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b753b3a9a9b8))).map Grid.toRows)
private def box27686_22_gram192_run32 : Option (Grid 12) := box27686_22_gram192_run32Rows.map Grid.ofRows
private theorem box27686_22_gram192_run32_eq : (box27686_22_gram192_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b753b3a9a9b8)) = box27686_22_gram192_run32 := by decide +kernel

private theorem box27686_22_gram192_run : box27686_22_gram191_left.bind (run row27686Orientation.signs 39 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b1939873b39887a3a9839873527391739073a341a041403132709840974084939073807375a1a471847143717031) = box27686_22_gram192_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b1939873b39887a3a9839873527391739073a341a041403132709840974084939073807375a1a471847143717031 box27686_22_gram192_run0_eq (box27686_22_gram192_run32_eq)

def box27686_22_gram192 : Tree 12 := .close 39 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b1988793b1939873b39887a3a9839873527391739073a341a041403132709840974084939073807375a1a471847143717031
private theorem box27686_22_gram192_checked : box27686_22_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram192_run (by decide +kernel)

private def box27686_22_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram191_right.bind (run row27686Orientation.signs 17 0xb398879398739740a0414031984087a384939073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_22_gram193_run0 : Option (Grid 12) := box27686_22_gram193_run0Rows.map Grid.ofRows
private theorem box27686_22_gram193_run0_eq : (box27686_22_gram191_right.bind (run row27686Orientation.signs 17 0xb398879398739740a0414031984087a384939073807375a1a4718471a37143717031)) = box27686_22_gram193_run0 := by decide +kernel

private theorem box27686_22_gram193_run : box27686_22_gram191_right.bind (run row27686Orientation.signs 17 0xb398879398739740a0414031984087a384939073807375a1a4718471a37143717031) = box27686_22_gram193_run0 :=
  box27686_22_gram193_run0_eq

private def box27686_22_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram193_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram193_left : Option (Grid 12) := box27686_22_gram193_leftRows.map Grid.ofRows
private theorem box27686_22_gram193_left_eq : splitChild? row27686Orientation.signs box27686_22_gram193_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram193_left := by decide +kernel

private def box27686_22_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram193_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram193_right : Option (Grid 12) := box27686_22_gram193_rightRows.map Grid.ofRows
private theorem box27686_22_gram193_right_eq : splitChild? row27686Orientation.signs box27686_22_gram193_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram193_right := by decide +kernel

private def box27686_22_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram193_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b571b3a9a9b8b7a8b198b375b794b184879397839873b573527391738173ba81b7813270a9409740b19884a787a387938493b193a983987391738173a0739073a37153717031))).map Grid.toRows)
private def box27686_22_gram194_run0 : Option (Grid 12) := box27686_22_gram194_run0Rows.map Grid.ofRows
private theorem box27686_22_gram194_run0_eq : (box27686_22_gram193_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b571b3a9a9b8b7a8b198b375b794b184879397839873b573527391738173ba81b7813270a9409740b19884a787a387938493b193a983987391738173a0739073a37153717031)) = box27686_22_gram194_run0 := by decide +kernel

private def box27686_22_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram194_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b781b571b3a9a9b8))).map Grid.toRows)
private def box27686_22_gram194_run32 : Option (Grid 12) := box27686_22_gram194_run32Rows.map Grid.ofRows
private theorem box27686_22_gram194_run32_eq : (box27686_22_gram194_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b781b571b3a9a9b8)) = box27686_22_gram194_run32 := by decide +kernel

private theorem box27686_22_gram194_run : box27686_22_gram193_left.bind (run row27686Orientation.signs 40 0xb265b573b273b753b781b571b3a9a9b8b7a8b198b375b794b184879397839873b573527391738173ba81b7813270a9409740b19884a787a387938493b193a983987391738173a0739073a37153717031) = box27686_22_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b781b571b3a9a9b8b7a8b198b375b794b184879397839873b573527391738173ba81b7813270a9409740b19884a787a387938493b193a983987391738173a0739073a37153717031 box27686_22_gram194_run0_eq (box27686_22_gram194_run32_eq)

def box27686_22_gram194 : Tree 12 := .close 40 0xb265b573b273b753b781b571b3a9a9b8b7a8b198b375b794b184879397839873b573527391738173ba81b7813270a9409740b19884a787a387938493b193a983987391738173a0739073a37153717031
private theorem box27686_22_gram194_checked : box27686_22_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram194_run (by decide +kernel)

private def box27686_22_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram193_right.bind (run row27686Orientation.signs 19 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b1988793b193a983987391738173))).map Grid.toRows)
private def box27686_22_gram195_run0 : Option (Grid 12) := box27686_22_gram195_run0Rows.map Grid.ofRows
private theorem box27686_22_gram195_run0_eq : (box27686_22_gram193_right.bind (run row27686Orientation.signs 19 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b1988793b193a983987391738173)) = box27686_22_gram195_run0 := by decide +kernel

private theorem box27686_22_gram195_run : box27686_22_gram193_right.bind (run row27686Orientation.signs 19 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b1988793b193a983987391738173) = box27686_22_gram195_run0 :=
  box27686_22_gram195_run0_eq

def box27686_22_gram195 : Tree 12 := .close 19 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b1988793b193a983987391738173
private theorem box27686_22_gram195_checked : box27686_22_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram195_run (by decide +kernel)

def box27686_22_gram193 : Tree 12 := .split 17 0xb398879398739740a0414031984087a384939073807375a1a4718471a37143717031 3 7 (-11204271029347) box27686_22_gram194 box27686_22_gram195
private theorem box27686_22_gram193_checked : box27686_22_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram191_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram193_run box27686_22_gram193_left_eq box27686_22_gram193_right_eq box27686_22_gram194_checked box27686_22_gram195_checked

def box27686_22_gram191 : Tree 12 := .split 9 0x84a78793981087a380a3a341a041a471a051 1 7 (-128157732565063) box27686_22_gram192 box27686_22_gram193
private theorem box27686_22_gram191_checked : box27686_22_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram190_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram191_run box27686_22_gram191_left_eq box27686_22_gram191_right_eq box27686_22_gram192_checked box27686_22_gram193_checked

private def box27686_22_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram190_right.bind (run row27686Orientation.signs 11 0x9840847184a787a387938493981080a3a051a341a041))).map Grid.toRows)
private def box27686_22_gram196_run0 : Option (Grid 12) := box27686_22_gram196_run0Rows.map Grid.ofRows
private theorem box27686_22_gram196_run0_eq : (box27686_22_gram190_right.bind (run row27686Orientation.signs 11 0x9840847184a787a387938493981080a3a051a341a041)) = box27686_22_gram196_run0 := by decide +kernel

private theorem box27686_22_gram196_run : box27686_22_gram190_right.bind (run row27686Orientation.signs 11 0x9840847184a787a387938493981080a3a051a341a041) = box27686_22_gram196_run0 :=
  box27686_22_gram196_run0_eq

private def box27686_22_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram196_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram196_left : Option (Grid 12) := box27686_22_gram196_leftRows.map Grid.ofRows
private theorem box27686_22_gram196_left_eq : splitChild? row27686Orientation.signs box27686_22_gram196_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram196_left := by decide +kernel

private def box27686_22_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram196_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram196_right : Option (Grid 12) := box27686_22_gram196_rightRows.map Grid.ofRows
private theorem box27686_22_gram196_right_eq : splitChild? row27686Orientation.signs box27686_22_gram196_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram196_right := by decide +kernel

private def box27686_22_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram196_left.bind (run row27686Orientation.signs 31 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba83987391738173b39887a38793a9839873a341a0419740a073907375a1a47143717031))).map Grid.toRows)
private def box27686_22_gram197_run0 : Option (Grid 12) := box27686_22_gram197_run0Rows.map Grid.ofRows
private theorem box27686_22_gram197_run0_eq : (box27686_22_gram196_left.bind (run row27686Orientation.signs 31 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba83987391738173b39887a38793a9839873a341a0419740a073907375a1a47143717031)) = box27686_22_gram197_run0 := by decide +kernel

private theorem box27686_22_gram197_run : box27686_22_gram196_left.bind (run row27686Orientation.signs 31 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba83987391738173b39887a38793a9839873a341a0419740a073907375a1a47143717031) = box27686_22_gram197_run0 :=
  box27686_22_gram197_run0_eq

def box27686_22_gram197 : Tree 12 := .close 31 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba83987391738173b39887a38793a9839873a341a0419740a073907375a1a47143717031
private theorem box27686_22_gram197_checked : box27686_22_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram197_run (by decide +kernel)

private def box27686_22_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram196_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b193987352739173817390739740b39887a38793a983987390735371a341a04140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram198_run0 : Option (Grid 12) := box27686_22_gram198_run0Rows.map Grid.ofRows
private theorem box27686_22_gram198_run0_eq : (box27686_22_gram196_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b193987352739173817390739740b39887a38793a983987390735371a341a04140313270974087a375a1a471a37143717031)) = box27686_22_gram198_run0 := by decide +kernel

private def box27686_22_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram198_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b3a9))).map Grid.toRows)
private def box27686_22_gram198_run32 : Option (Grid 12) := box27686_22_gram198_run32Rows.map Grid.ofRows
private theorem box27686_22_gram198_run32_eq : (box27686_22_gram198_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b3a9)) = box27686_22_gram198_run32 := by decide +kernel

private theorem box27686_22_gram198_run : box27686_22_gram196_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b193987352739173817390739740b39887a38793a983987390735371a341a04140313270974087a375a1a471a37143717031) = box27686_22_gram198_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b193987352739173817390739740b39887a38793a983987390735371a341a04140313270974087a375a1a471a37143717031 box27686_22_gram198_run0_eq (box27686_22_gram198_run32_eq)

def box27686_22_gram198 : Tree 12 := .close 38 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b193987352739173817390739740b39887a38793a983987390735371a341a04140313270974087a375a1a471a37143717031
private theorem box27686_22_gram198_checked : box27686_22_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram198_run (by decide +kernel)

def box27686_22_gram196 : Tree 12 := .split 11 0x9840847184a787a387938493981080a3a051a341a041 1 7 (-128157732565063) box27686_22_gram197 box27686_22_gram198
private theorem box27686_22_gram196_checked : box27686_22_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram190_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram196_run box27686_22_gram196_left_eq box27686_22_gram196_right_eq box27686_22_gram197_checked box27686_22_gram198_checked

def box27686_22_gram190 : Tree 12 := .split 3 0x917397407031 1 10 (150992513048507) box27686_22_gram191 box27686_22_gram196
private theorem box27686_22_gram190_checked : box27686_22_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram182_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram190_run box27686_22_gram190_left_eq box27686_22_gram190_right_eq box27686_22_gram191_checked box27686_22_gram196_checked

def box27686_22_gram182 : Tree 12 := .split 4 0x4031a47143719741 3 7 (-17129694464417) box27686_22_gram183 box27686_22_gram190
private theorem box27686_22_gram182_checked : box27686_22_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram182_run box27686_22_gram182_left_eq box27686_22_gram182_right_eq box27686_22_gram183_checked box27686_22_gram190_checked

def box27686_22_gram170 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139549281893457) box27686_22_gram171 box27686_22_gram182
theorem box27686_22_gram170_checked : box27686_22_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram150_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram170_run box27686_22_gram170_left_eq box27686_22_gram170_right_eq box27686_22_gram171_checked box27686_22_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
