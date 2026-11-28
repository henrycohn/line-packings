module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram233_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_29_gram234_run0 : Option (Grid 12) := box27686_29_gram234_run0Rows.map Grid.ofRows
private theorem box27686_29_gram234_run0_eq : (box27686_29_gram233_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_29_gram234_run0 := by decide +kernel

private theorem box27686_29_gram234_run : box27686_29_gram233_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_29_gram234_run0 :=
  box27686_29_gram234_run0_eq

private def box27686_29_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram234_run0 0 0 1 7 (-139518174666795) false).map Grid.toRows)
private def box27686_29_gram234_left : Option (Grid 12) := box27686_29_gram234_leftRows.map Grid.ofRows
private theorem box27686_29_gram234_left_eq : splitChild? row27686Orientation.signs box27686_29_gram234_run0 0 0 1 7 (-139518174666795) false = box27686_29_gram234_left := by decide +kernel

private def box27686_29_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram234_run0 0 0 1 7 (-139518174666795) true).map Grid.toRows)
private def box27686_29_gram234_right : Option (Grid 12) := box27686_29_gram234_rightRows.map Grid.ofRows
private theorem box27686_29_gram234_right_eq : splitChild? row27686Orientation.signs box27686_29_gram234_run0 0 0 1 7 (-139518174666795) true = box27686_29_gram234_right := by decide +kernel

private def box27686_29_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram234_left.bind (run row27686Orientation.signs 7 0xa051a34140315073a47143717031))).map Grid.toRows)
private def box27686_29_gram235_run0 : Option (Grid 12) := box27686_29_gram235_run0Rows.map Grid.ofRows
private theorem box27686_29_gram235_run0_eq : (box27686_29_gram234_left.bind (run row27686Orientation.signs 7 0xa051a34140315073a47143717031)) = box27686_29_gram235_run0 := by decide +kernel

private theorem box27686_29_gram235_run : box27686_29_gram234_left.bind (run row27686Orientation.signs 7 0xa051a34140315073a47143717031) = box27686_29_gram235_run0 :=
  box27686_29_gram235_run0_eq

private def box27686_29_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram235_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram235_left : Option (Grid 12) := box27686_29_gram235_leftRows.map Grid.ofRows
private theorem box27686_29_gram235_left_eq : splitChild? row27686Orientation.signs box27686_29_gram235_run0 0 0 3 7 (9634827184666) false = box27686_29_gram235_left := by decide +kernel

private def box27686_29_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram235_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram235_right : Option (Grid 12) := box27686_29_gram235_rightRows.map Grid.ofRows
private theorem box27686_29_gram235_right_eq : splitChild? row27686Orientation.signs box27686_29_gram235_run0 0 0 3 7 (9634827184666) true = box27686_29_gram235_right := by decide +kernel

private def box27686_29_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram235_left.bind (run row27686Orientation.signs 8 0x8793987090738073974087a343717031))).map Grid.toRows)
private def box27686_29_gram236_run0 : Option (Grid 12) := box27686_29_gram236_run0Rows.map Grid.ofRows
private theorem box27686_29_gram236_run0_eq : (box27686_29_gram235_left.bind (run row27686Orientation.signs 8 0x8793987090738073974087a343717031)) = box27686_29_gram236_run0 := by decide +kernel

private theorem box27686_29_gram236_run : box27686_29_gram235_left.bind (run row27686Orientation.signs 8 0x8793987090738073974087a343717031) = box27686_29_gram236_run0 :=
  box27686_29_gram236_run0_eq

private def box27686_29_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram236_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram236_left : Option (Grid 12) := box27686_29_gram236_leftRows.map Grid.ofRows
private theorem box27686_29_gram236_left_eq : splitChild? row27686Orientation.signs box27686_29_gram236_run0 0 0 1 10 (130578416770589) false = box27686_29_gram236_left := by decide +kernel

private def box27686_29_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram236_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram236_right : Option (Grid 12) := box27686_29_gram236_rightRows.map Grid.ofRows
private theorem box27686_29_gram236_right_eq : splitChild? row27686Orientation.signs box27686_29_gram236_run0 0 0 1 10 (130578416770589) true = box27686_29_gram236_right := by decide +kernel

private def box27686_29_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram236_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341))).map Grid.toRows)
private def box27686_29_gram237_run0 : Option (Grid 12) := box27686_29_gram237_run0Rows.map Grid.ofRows
private theorem box27686_29_gram237_run0_eq : (box27686_29_gram236_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341)) = box27686_29_gram237_run0 := by decide +kernel

private theorem box27686_29_gram237_run : box27686_29_gram236_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341) = box27686_29_gram237_run0 :=
  box27686_29_gram237_run0_eq

def box27686_29_gram237 : Tree 12 := .close 8 0xa094a983a341a490a983a073a471a341
private theorem box27686_29_gram237_checked : box27686_29_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram236_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram237_run (by decide +kernel)

private def box27686_29_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram236_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_29_gram238_run0 : Option (Grid 12) := box27686_29_gram238_run0Rows.map Grid.ofRows
private theorem box27686_29_gram238_run0_eq : (box27686_29_gram236_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_29_gram238_run0 := by decide +kernel

private theorem box27686_29_gram238_run : box27686_29_gram236_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_29_gram238_run0 :=
  box27686_29_gram238_run0_eq

private def box27686_29_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram238_run0 0 0 1 7 (-149613125398606) false).map Grid.toRows)
private def box27686_29_gram238_left : Option (Grid 12) := box27686_29_gram238_leftRows.map Grid.ofRows
private theorem box27686_29_gram238_left_eq : splitChild? row27686Orientation.signs box27686_29_gram238_run0 0 0 1 7 (-149613125398606) false = box27686_29_gram238_left := by decide +kernel

private def box27686_29_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram238_run0 0 0 1 7 (-149613125398606) true).map Grid.toRows)
private def box27686_29_gram238_right : Option (Grid 12) := box27686_29_gram238_rightRows.map Grid.ofRows
private theorem box27686_29_gram238_right_eq : splitChild? row27686Orientation.signs box27686_29_gram238_run0 0 0 1 7 (-149613125398606) true = box27686_29_gram238_right := by decide +kernel

private def box27686_29_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram238_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_29_gram239_run0 : Option (Grid 12) := box27686_29_gram239_run0Rows.map Grid.ofRows
private theorem box27686_29_gram239_run0_eq : (box27686_29_gram238_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_29_gram239_run0 := by decide +kernel

private theorem box27686_29_gram239_run : box27686_29_gram238_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_29_gram239_run0 :=
  box27686_29_gram239_run0_eq

def box27686_29_gram239 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_29_gram239_checked : box27686_29_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram238_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram239_run (by decide +kernel)

private def box27686_29_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram238_right.bind (run row27686Orientation.signs 13 0xa9839873a341a490a940974087a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram240_run0 : Option (Grid 12) := box27686_29_gram240_run0Rows.map Grid.ofRows
private theorem box27686_29_gram240_run0_eq : (box27686_29_gram238_right.bind (run row27686Orientation.signs 13 0xa9839873a341a490a940974087a3a983a073a471a37143717031)) = box27686_29_gram240_run0 := by decide +kernel

private theorem box27686_29_gram240_run : box27686_29_gram238_right.bind (run row27686Orientation.signs 13 0xa9839873a341a490a940974087a3a983a073a471a37143717031) = box27686_29_gram240_run0 :=
  box27686_29_gram240_run0_eq

def box27686_29_gram240 : Tree 12 := .close 13 0xa9839873a341a490a940974087a3a983a073a471a37143717031
private theorem box27686_29_gram240_checked : box27686_29_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram240_run (by decide +kernel)

def box27686_29_gram238 : Tree 12 := .split 1 0xa051 1 7 (-149613125398606) box27686_29_gram239 box27686_29_gram240
private theorem box27686_29_gram238_checked : box27686_29_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram236_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram238_run box27686_29_gram238_left_eq box27686_29_gram238_right_eq box27686_29_gram239_checked box27686_29_gram240_checked

def box27686_29_gram236 : Tree 12 := .split 8 0x8793987090738073974087a343717031 1 10 (130578416770589) box27686_29_gram237 box27686_29_gram238
private theorem box27686_29_gram236_checked : box27686_29_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram235_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram236_run box27686_29_gram236_left_eq box27686_29_gram236_right_eq box27686_29_gram237_checked box27686_29_gram238_checked

private def box27686_29_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram235_right.bind (run row27686Orientation.signs 31 0xa094a983a0839073a3417031a490a37073a880a78793a983a3417031a490a37073a88793a98398709740a07390738073a3414031a370974087a343717031))).map Grid.toRows)
private def box27686_29_gram241_run0 : Option (Grid 12) := box27686_29_gram241_run0Rows.map Grid.ofRows
private theorem box27686_29_gram241_run0_eq : (box27686_29_gram235_right.bind (run row27686Orientation.signs 31 0xa094a983a0839073a3417031a490a37073a880a78793a983a3417031a490a37073a88793a98398709740a07390738073a3414031a370974087a343717031)) = box27686_29_gram241_run0 := by decide +kernel

private theorem box27686_29_gram241_run : box27686_29_gram235_right.bind (run row27686Orientation.signs 31 0xa094a983a0839073a3417031a490a37073a880a78793a983a3417031a490a37073a88793a98398709740a07390738073a3414031a370974087a343717031) = box27686_29_gram241_run0 :=
  box27686_29_gram241_run0_eq

def box27686_29_gram241 : Tree 12 := .close 31 0xa094a983a0839073a3417031a490a37073a880a78793a983a3417031a490a37073a88793a98398709740a07390738073a3414031a370974087a343717031
private theorem box27686_29_gram241_checked : box27686_29_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram235_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram241_run (by decide +kernel)

def box27686_29_gram235 : Tree 12 := .split 7 0xa051a34140315073a47143717031 3 7 (9634827184666) box27686_29_gram236 box27686_29_gram241
private theorem box27686_29_gram235_checked : box27686_29_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram234_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram235_run box27686_29_gram235_left_eq box27686_29_gram235_right_eq box27686_29_gram236_checked box27686_29_gram241_checked

private def box27686_29_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram234_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_29_gram242_run0 : Option (Grid 12) := box27686_29_gram242_run0Rows.map Grid.ofRows
private theorem box27686_29_gram242_run0_eq : (box27686_29_gram234_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_29_gram242_run0 := by decide +kernel

private theorem box27686_29_gram242_run : box27686_29_gram234_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_29_gram242_run0 :=
  box27686_29_gram242_run0_eq

private def box27686_29_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram242_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram242_left : Option (Grid 12) := box27686_29_gram242_leftRows.map Grid.ofRows
private theorem box27686_29_gram242_left_eq : splitChild? row27686Orientation.signs box27686_29_gram242_run0 0 0 3 7 (9634827184666) false = box27686_29_gram242_left := by decide +kernel

private def box27686_29_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram242_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram242_right : Option (Grid 12) := box27686_29_gram242_rightRows.map Grid.ofRows
private theorem box27686_29_gram242_right_eq : splitChild? row27686Orientation.signs box27686_29_gram242_run0 0 0 3 7 (9634827184666) true = box27686_29_gram242_right := by decide +kernel

private def box27686_29_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram242_left.bind (run row27686Orientation.signs 9 0x974090739740907340319740507343717031))).map Grid.toRows)
private def box27686_29_gram243_run0 : Option (Grid 12) := box27686_29_gram243_run0Rows.map Grid.ofRows
private theorem box27686_29_gram243_run0_eq : (box27686_29_gram242_left.bind (run row27686Orientation.signs 9 0x974090739740907340319740507343717031)) = box27686_29_gram243_run0 := by decide +kernel

private theorem box27686_29_gram243_run : box27686_29_gram242_left.bind (run row27686Orientation.signs 9 0x974090739740907340319740507343717031) = box27686_29_gram243_run0 :=
  box27686_29_gram243_run0_eq

private def box27686_29_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram243_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram243_left : Option (Grid 12) := box27686_29_gram243_leftRows.map Grid.ofRows
private theorem box27686_29_gram243_left_eq : splitChild? row27686Orientation.signs box27686_29_gram243_run0 0 0 1 10 (130578416770589) false = box27686_29_gram243_left := by decide +kernel

private def box27686_29_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram243_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram243_right : Option (Grid 12) := box27686_29_gram243_rightRows.map Grid.ofRows
private theorem box27686_29_gram243_right_eq : splitChild? row27686Orientation.signs box27686_29_gram243_run0 0 0 1 10 (130578416770589) true = box27686_29_gram243_right := by decide +kernel

private def box27686_29_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram243_left.bind (run row27686Orientation.signs 32 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870a94087a38073a34187a3a073a471a051a341))).map Grid.toRows)
private def box27686_29_gram244_run0 : Option (Grid 12) := box27686_29_gram244_run0Rows.map Grid.ofRows
private theorem box27686_29_gram244_run0_eq : (box27686_29_gram243_left.bind (run row27686Orientation.signs 32 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870a94087a38073a34187a3a073a471a051a341)) = box27686_29_gram244_run0 := by decide +kernel

private def box27686_29_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram244_run0.bind (run row27686Orientation.signs 31 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493))).map Grid.toRows)
private def box27686_29_gram244_run32 : Option (Grid 12) := box27686_29_gram244_run32Rows.map Grid.ofRows
private theorem box27686_29_gram244_run32_eq : (box27686_29_gram244_run0.bind (run row27686Orientation.signs 31 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493)) = box27686_29_gram244_run32 := by decide +kernel

private theorem box27686_29_gram244_run : box27686_29_gram243_left.bind (run row27686Orientation.signs 63 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870a94087a38073a34187a3a073a471a051a341) = box27686_29_gram244_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870a94087a38073a34187a3a073a471a051a341 box27686_29_gram244_run0_eq (box27686_29_gram244_run32_eq)

def box27686_29_gram244 : Tree 12 := .close 63 0x71a8a1948193a9839873917397a1a341a49091a4917497a387a38793a98398739173a0739073a341a49097a387a3a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870a94087a38073a34187a3a073a471a051a341
private theorem box27686_29_gram244_checked : box27686_29_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram244_run (by decide +kernel)

private def box27686_29_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram243_right.bind (run row27686Orientation.signs 32 0x84a78793984084a787938073984084a787938493984084a787938493984084a78793984084a7879384938073984084a78793984084a787938493807398708793807398708793807398a387a3a341a940a471a051a041))).map Grid.toRows)
private def box27686_29_gram245_run0 : Option (Grid 12) := box27686_29_gram245_run0Rows.map Grid.ofRows
private theorem box27686_29_gram245_run0_eq : (box27686_29_gram243_right.bind (run row27686Orientation.signs 32 0x84a78793984084a787938073984084a787938493984084a787938493984084a78793984084a7879384938073984084a78793984084a787938493807398708793807398708793807398a387a3a341a940a471a051a041)) = box27686_29_gram245_run0 := by decide +kernel

private def box27686_29_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram245_run0.bind (run row27686Orientation.signs 11 0x84a78793984084a787938073984084a7879384939840))).map Grid.toRows)
private def box27686_29_gram245_run32 : Option (Grid 12) := box27686_29_gram245_run32Rows.map Grid.ofRows
private theorem box27686_29_gram245_run32_eq : (box27686_29_gram245_run0.bind (run row27686Orientation.signs 11 0x84a78793984084a787938073984084a7879384939840)) = box27686_29_gram245_run32 := by decide +kernel

private theorem box27686_29_gram245_run : box27686_29_gram243_right.bind (run row27686Orientation.signs 43 0x84a78793984084a787938073984084a787938493984084a787938493984084a78793984084a7879384938073984084a78793984084a787938493807398708793807398708793807398a387a3a341a940a471a051a041) = box27686_29_gram245_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x84a78793984084a787938073984084a787938493984084a787938493984084a78793984084a7879384938073984084a78793984084a787938493807398708793807398708793807398a387a3a341a940a471a051a041 box27686_29_gram245_run0_eq (box27686_29_gram245_run32_eq)

private def box27686_29_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram245_run32 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram245_left : Option (Grid 12) := box27686_29_gram245_leftRows.map Grid.ofRows
private theorem box27686_29_gram245_left_eq : splitChild? row27686Orientation.signs box27686_29_gram245_run32 0 0 1 7 (-129423223934984) false = box27686_29_gram245_left := by decide +kernel

private def box27686_29_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram245_run32 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram245_right : Option (Grid 12) := box27686_29_gram245_rightRows.map Grid.ofRows
private theorem box27686_29_gram245_right_eq : splitChild? row27686Orientation.signs box27686_29_gram245_run32 0 0 1 7 (-129423223934984) true = box27686_29_gram245_right := by decide +kernel

private def box27686_29_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram245_left.bind (run row27686Orientation.signs 11 0xa094a983a0739073a341403198409740a47143717031))).map Grid.toRows)
private def box27686_29_gram246_run0 : Option (Grid 12) := box27686_29_gram246_run0Rows.map Grid.ofRows
private theorem box27686_29_gram246_run0_eq : (box27686_29_gram245_left.bind (run row27686Orientation.signs 11 0xa094a983a0739073a341403198409740a47143717031)) = box27686_29_gram246_run0 := by decide +kernel

private theorem box27686_29_gram246_run : box27686_29_gram245_left.bind (run row27686Orientation.signs 11 0xa094a983a0739073a341403198409740a47143717031) = box27686_29_gram246_run0 :=
  box27686_29_gram246_run0_eq

def box27686_29_gram246 : Tree 12 := .close 11 0xa094a983a0739073a341403198409740a47143717031
private theorem box27686_29_gram246_checked : box27686_29_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram246_run (by decide +kernel)

private def box27686_29_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram245_right.bind (run row27686Orientation.signs 25 0xa740a41040a940a8a09480a38493a9839873a0739073a3414031a9409840974087a38493a0739073a4718471a37143717031))).map Grid.toRows)
private def box27686_29_gram247_run0 : Option (Grid 12) := box27686_29_gram247_run0Rows.map Grid.ofRows
private theorem box27686_29_gram247_run0_eq : (box27686_29_gram245_right.bind (run row27686Orientation.signs 25 0xa740a41040a940a8a09480a38493a9839873a0739073a3414031a9409840974087a38493a0739073a4718471a37143717031)) = box27686_29_gram247_run0 := by decide +kernel

private theorem box27686_29_gram247_run : box27686_29_gram245_right.bind (run row27686Orientation.signs 25 0xa740a41040a940a8a09480a38493a9839873a0739073a3414031a9409840974087a38493a0739073a4718471a37143717031) = box27686_29_gram247_run0 :=
  box27686_29_gram247_run0_eq

def box27686_29_gram247 : Tree 12 := .close 25 0xa740a41040a940a8a09480a38493a9839873a0739073a3414031a9409840974087a38493a0739073a4718471a37143717031
private theorem box27686_29_gram247_checked : box27686_29_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram247_run (by decide +kernel)

def box27686_29_gram245 : Tree 12 := .split 43 0x84a78793984084a787938073984084a787938493984084a787938493984084a78793984084a7879384938073984084a78793984084a787938493807398708793807398708793807398a387a3a341a940a471a051a041 1 7 (-129423223934984) box27686_29_gram246 box27686_29_gram247
private theorem box27686_29_gram245_checked : box27686_29_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram243_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram245_run box27686_29_gram245_left_eq box27686_29_gram245_right_eq box27686_29_gram246_checked box27686_29_gram247_checked

def box27686_29_gram243 : Tree 12 := .split 9 0x974090739740907340319740507343717031 1 10 (130578416770589) box27686_29_gram244 box27686_29_gram245
private theorem box27686_29_gram243_checked : box27686_29_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram242_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram243_run box27686_29_gram243_left_eq box27686_29_gram243_right_eq box27686_29_gram244_checked box27686_29_gram245_checked

private def box27686_29_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram242_right.bind (run row27686Orientation.signs 32 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a78793984084a7879384939073987087939870974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_29_gram248_run0 : Option (Grid 12) := box27686_29_gram248_run0Rows.map Grid.ofRows
private theorem box27686_29_gram248_run0_eq : (box27686_29_gram242_right.bind (run row27686Orientation.signs 32 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a78793984084a7879384939073987087939870974090738073974087a3a3414031507343717031)) = box27686_29_gram248_run0 := by decide +kernel

private def box27686_29_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram248_run0.bind (run row27686Orientation.signs 6 0x84a7879384938073984084a7))).map Grid.toRows)
private def box27686_29_gram248_run32 : Option (Grid 12) := box27686_29_gram248_run32Rows.map Grid.ofRows
private theorem box27686_29_gram248_run32_eq : (box27686_29_gram248_run0.bind (run row27686Orientation.signs 6 0x84a7879384938073984084a7)) = box27686_29_gram248_run32 := by decide +kernel

private theorem box27686_29_gram248_run : box27686_29_gram242_right.bind (run row27686Orientation.signs 38 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a78793984084a7879384939073987087939870974090738073974087a3a3414031507343717031) = box27686_29_gram248_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a78793984084a7879384939073987087939870974090738073974087a3a3414031507343717031 box27686_29_gram248_run0_eq (box27686_29_gram248_run32_eq)

private def box27686_29_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram248_run32 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram248_left : Option (Grid 12) := box27686_29_gram248_leftRows.map Grid.ofRows
private theorem box27686_29_gram248_left_eq : splitChild? row27686Orientation.signs box27686_29_gram248_run32 0 0 1 10 (130578416770589) false = box27686_29_gram248_left := by decide +kernel

private def box27686_29_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram248_run32 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram248_right : Option (Grid 12) := box27686_29_gram248_rightRows.map Grid.ofRows
private theorem box27686_29_gram248_right_eq : splitChild? row27686Orientation.signs box27686_29_gram248_run32 0 0 1 10 (130578416770589) true = box27686_29_gram248_right := by decide +kernel

private def box27686_29_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram248_left.bind (run row27686Orientation.signs 11 0xa094a9839873a073a341984084a787a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram249_run0 : Option (Grid 12) := box27686_29_gram249_run0Rows.map Grid.ofRows
private theorem box27686_29_gram249_run0_eq : (box27686_29_gram248_left.bind (run row27686Orientation.signs 11 0xa094a9839873a073a341984084a787a3a471a051a341)) = box27686_29_gram249_run0 := by decide +kernel

private theorem box27686_29_gram249_run : box27686_29_gram248_left.bind (run row27686Orientation.signs 11 0xa094a9839873a073a341984084a787a3a471a051a341) = box27686_29_gram249_run0 :=
  box27686_29_gram249_run0_eq

def box27686_29_gram249 : Tree 12 := .close 11 0xa094a9839873a073a341984084a787a3a471a051a341
private theorem box27686_29_gram249_checked : box27686_29_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram249_run (by decide +kernel)

private def box27686_29_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram248_right.bind (run row27686Orientation.signs 32 0xa194917497a3a9839173a341a49097a390a3a983a073a341a490a940a983a073a341a490a9839873a073a341a490984084a787a387938493a983a073a341984084a787a3879384938073a471a051a3419840))).map Grid.toRows)
private def box27686_29_gram250_run0 : Option (Grid 12) := box27686_29_gram250_run0Rows.map Grid.ofRows
private theorem box27686_29_gram250_run0_eq : (box27686_29_gram248_right.bind (run row27686Orientation.signs 32 0xa194917497a3a9839173a341a49097a390a3a983a073a341a490a940a983a073a341a490a9839873a073a341a490984084a787a387938493a983a073a341984084a787a3879384938073a471a051a3419840)) = box27686_29_gram250_run0 := by decide +kernel

private def box27686_29_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram250_run0.bind (run row27686Orientation.signs 9 0xa194917497a3a9839173a341a49097a390a3))).map Grid.toRows)
private def box27686_29_gram250_run32 : Option (Grid 12) := box27686_29_gram250_run32Rows.map Grid.ofRows
private theorem box27686_29_gram250_run32_eq : (box27686_29_gram250_run0.bind (run row27686Orientation.signs 9 0xa194917497a3a9839173a341a49097a390a3)) = box27686_29_gram250_run32 := by decide +kernel

private theorem box27686_29_gram250_run : box27686_29_gram248_right.bind (run row27686Orientation.signs 41 0xa194917497a3a9839173a341a49097a390a3a983a073a341a490a940a983a073a341a490a9839873a073a341a490984084a787a387938493a983a073a341984084a787a3879384938073a471a051a3419840) = box27686_29_gram250_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa194917497a3a9839173a341a49097a390a3a983a073a341a490a940a983a073a341a490a9839873a073a341a490984084a787a387938493a983a073a341984084a787a3879384938073a471a051a3419840 box27686_29_gram250_run0_eq (box27686_29_gram250_run32_eq)

def box27686_29_gram250 : Tree 12 := .close 41 0xa194917497a3a9839173a341a49097a390a3a983a073a341a490a940a983a073a341a490a9839873a073a341a490984084a787a387938493a983a073a341984084a787a3879384938073a471a051a3419840
private theorem box27686_29_gram250_checked : box27686_29_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram250_run (by decide +kernel)

def box27686_29_gram248 : Tree 12 := .split 38 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a78793984084a7879384939073987087939870974090738073974087a3a3414031507343717031 1 10 (130578416770589) box27686_29_gram249 box27686_29_gram250
private theorem box27686_29_gram248_checked : box27686_29_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram242_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram248_run box27686_29_gram248_left_eq box27686_29_gram248_right_eq box27686_29_gram249_checked box27686_29_gram250_checked

def box27686_29_gram242 : Tree 12 := .split 2 0xa4719741 3 7 (9634827184666) box27686_29_gram243 box27686_29_gram248
private theorem box27686_29_gram242_checked : box27686_29_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram234_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram242_run box27686_29_gram242_left_eq box27686_29_gram242_right_eq box27686_29_gram243_checked box27686_29_gram248_checked

def box27686_29_gram234 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139518174666795) box27686_29_gram235 box27686_29_gram242
theorem box27686_29_gram234_checked : box27686_29_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram234_run box27686_29_gram234_left_eq box27686_29_gram234_right_eq box27686_29_gram235_checked box27686_29_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
