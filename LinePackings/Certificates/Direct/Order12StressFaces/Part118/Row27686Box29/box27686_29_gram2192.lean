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
private def box27686_29_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2191_left.bind (run row27686Orientation.signs 3 0x75a1a4719731))).map Grid.toRows)
private def box27686_29_gram2192_run0 : Option (Grid 12) := box27686_29_gram2192_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2192_run0_eq : (box27686_29_gram2191_left.bind (run row27686Orientation.signs 3 0x75a1a4719731)) = box27686_29_gram2192_run0 := by decide +kernel

private theorem box27686_29_gram2192_run : box27686_29_gram2191_left.bind (run row27686Orientation.signs 3 0x75a1a4719731) = box27686_29_gram2192_run0 :=
  box27686_29_gram2192_run0_eq

private def box27686_29_gram2192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2192_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram2192_left : Option (Grid 12) := box27686_29_gram2192_leftRows.map Grid.ofRows
private theorem box27686_29_gram2192_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2192_run0 0 0 3 7 (56621790610040) false = box27686_29_gram2192_left := by decide +kernel

private def box27686_29_gram2192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2192_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram2192_right : Option (Grid 12) := box27686_29_gram2192_rightRows.map Grid.ofRows
private theorem box27686_29_gram2192_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2192_run0 0 0 3 7 (56621790610040) true = box27686_29_gram2192_right := by decide +kernel

private def box27686_29_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2192_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_29_gram2193_run0 : Option (Grid 12) := box27686_29_gram2193_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2193_run0_eq : (box27686_29_gram2192_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_29_gram2193_run0 := by decide +kernel

private theorem box27686_29_gram2193_run : box27686_29_gram2192_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_29_gram2193_run0 :=
  box27686_29_gram2193_run0_eq

private def box27686_29_gram2193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2193_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2193_left : Option (Grid 12) := box27686_29_gram2193_leftRows.map Grid.ofRows
private theorem box27686_29_gram2193_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2193_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2193_left := by decide +kernel

private def box27686_29_gram2193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2193_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2193_right : Option (Grid 12) := box27686_29_gram2193_rightRows.map Grid.ofRows
private theorem box27686_29_gram2193_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2193_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2193_right := by decide +kernel

private def box27686_29_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2193_left.bind (run row27686Orientation.signs 25 0x87a3a341a490a983a341a490a940a9839840849384a098409830807384a0974084a787a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram2194_run0 : Option (Grid 12) := box27686_29_gram2194_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2194_run0_eq : (box27686_29_gram2193_left.bind (run row27686Orientation.signs 25 0x87a3a341a490a983a341a490a940a9839840849384a098409830807384a0974084a787a3a0738073a34187a3a471a051a341)) = box27686_29_gram2194_run0 := by decide +kernel

private theorem box27686_29_gram2194_run : box27686_29_gram2193_left.bind (run row27686Orientation.signs 25 0x87a3a341a490a983a341a490a940a9839840849384a098409830807384a0974084a787a3a0738073a34187a3a471a051a341) = box27686_29_gram2194_run0 :=
  box27686_29_gram2194_run0_eq

private def box27686_29_gram2194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2194_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2194_left : Option (Grid 12) := box27686_29_gram2194_leftRows.map Grid.ofRows
private theorem box27686_29_gram2194_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2194_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2194_left := by decide +kernel

private def box27686_29_gram2194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2194_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2194_right : Option (Grid 12) := box27686_29_gram2194_rightRows.map Grid.ofRows
private theorem box27686_29_gram2194_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2194_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2194_right := by decide +kernel

private def box27686_29_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2194_left.bind (run row27686Orientation.signs 18 0xa084a083807387a1a34187a084a080a4a084849381939873917380739143a47143717031))).map Grid.toRows)
private def box27686_29_gram2195_run0 : Option (Grid 12) := box27686_29_gram2195_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2195_run0_eq : (box27686_29_gram2194_left.bind (run row27686Orientation.signs 18 0xa084a083807387a1a34187a084a080a4a084849381939873917380739143a47143717031)) = box27686_29_gram2195_run0 := by decide +kernel

private theorem box27686_29_gram2195_run : box27686_29_gram2194_left.bind (run row27686Orientation.signs 18 0xa084a083807387a1a34187a084a080a4a084849381939873917380739143a47143717031) = box27686_29_gram2195_run0 :=
  box27686_29_gram2195_run0_eq

def box27686_29_gram2195 : Tree 12 := .close 18 0xa084a083807387a1a34187a084a080a4a084849381939873917380739143a47143717031
private theorem box27686_29_gram2195_checked : box27686_29_gram2195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2194_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2195_run (by decide +kernel)

private def box27686_29_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2194_right.bind (run row27686Orientation.signs 8 0xa09490a3a493a983a3414031a4714371))).map Grid.toRows)
private def box27686_29_gram2196_run0 : Option (Grid 12) := box27686_29_gram2196_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2196_run0_eq : (box27686_29_gram2194_right.bind (run row27686Orientation.signs 8 0xa09490a3a493a983a3414031a4714371)) = box27686_29_gram2196_run0 := by decide +kernel

private theorem box27686_29_gram2196_run : box27686_29_gram2194_right.bind (run row27686Orientation.signs 8 0xa09490a3a493a983a3414031a4714371) = box27686_29_gram2196_run0 :=
  box27686_29_gram2196_run0_eq

def box27686_29_gram2196 : Tree 12 := .close 8 0xa09490a3a493a983a3414031a4714371
private theorem box27686_29_gram2196_checked : box27686_29_gram2196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2194_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2196_run (by decide +kernel)

def box27686_29_gram2194 : Tree 12 := .split 25 0x87a3a341a490a983a341a490a940a9839840849384a098409830807384a0974084a787a3a0738073a34187a3a471a051a341 1 7 (-106542349293527) box27686_29_gram2195 box27686_29_gram2196
private theorem box27686_29_gram2194_checked : box27686_29_gram2194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2193_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2194_run box27686_29_gram2194_left_eq box27686_29_gram2194_right_eq box27686_29_gram2195_checked box27686_29_gram2196_checked

private def box27686_29_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2193_right.bind (run row27686Orientation.signs 19 0x984087a384938073a341403184a084a787a3a07380734351a34187a375a154a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2197_run0 : Option (Grid 12) := box27686_29_gram2197_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2197_run0_eq : (box27686_29_gram2193_right.bind (run row27686Orientation.signs 19 0x984087a384938073a341403184a084a787a3a07380734351a34187a375a154a1a471a051a341)) = box27686_29_gram2197_run0 := by decide +kernel

private theorem box27686_29_gram2197_run : box27686_29_gram2193_right.bind (run row27686Orientation.signs 19 0x984087a384938073a341403184a084a787a3a07380734351a34187a375a154a1a471a051a341) = box27686_29_gram2197_run0 :=
  box27686_29_gram2197_run0_eq

private def box27686_29_gram2197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2197_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2197_left : Option (Grid 12) := box27686_29_gram2197_leftRows.map Grid.ofRows
private theorem box27686_29_gram2197_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2197_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2197_left := by decide +kernel

private def box27686_29_gram2197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2197_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2197_right : Option (Grid 12) := box27686_29_gram2197_rightRows.map Grid.ofRows
private theorem box27686_29_gram2197_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2197_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2197_right := by decide +kernel

private def box27686_29_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2197_left.bind (run row27686Orientation.signs 20 0x913090a4917497a3a983a34198a0a9409840a37584939173a073807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_29_gram2198_run0 : Option (Grid 12) := box27686_29_gram2198_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2198_run0_eq : (box27686_29_gram2197_left.bind (run row27686Orientation.signs 20 0x913090a4917497a3a983a34198a0a9409840a37584939173a073807375a1a4715371437175317031)) = box27686_29_gram2198_run0 := by decide +kernel

private theorem box27686_29_gram2198_run : box27686_29_gram2197_left.bind (run row27686Orientation.signs 20 0x913090a4917497a3a983a34198a0a9409840a37584939173a073807375a1a4715371437175317031) = box27686_29_gram2198_run0 :=
  box27686_29_gram2198_run0_eq

def box27686_29_gram2198 : Tree 12 := .close 20 0x913090a4917497a3a983a34198a0a9409840a37584939173a073807375a1a4715371437175317031
private theorem box27686_29_gram2198_checked : box27686_29_gram2198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2197_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2198_run (by decide +kernel)

private def box27686_29_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2197_right.bind (run row27686Orientation.signs 32 0x93a898a3a983a94093a898a390a3a94093a898a390a3a94090a3a490a94090a3a9839873a073a341a490a94087a390a3a983a073a341403198a0a9409840974084a787a38493a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2199_run0 : Option (Grid 12) := box27686_29_gram2199_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2199_run0_eq : (box27686_29_gram2197_right.bind (run row27686Orientation.signs 32 0x93a898a3a983a94093a898a390a3a94093a898a390a3a94090a3a490a94090a3a9839873a073a341a490a94087a390a3a983a073a341403198a0a9409840974084a787a38493a983a0738073a471a37143717031)) = box27686_29_gram2199_run0 := by decide +kernel

private def box27686_29_gram2199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2199_run0.bind (run row27686Orientation.signs 10 0x93a898a3a983a94093a898a390a3a94093a898a3))).map Grid.toRows)
private def box27686_29_gram2199_run32 : Option (Grid 12) := box27686_29_gram2199_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2199_run32_eq : (box27686_29_gram2199_run0.bind (run row27686Orientation.signs 10 0x93a898a3a983a94093a898a390a3a94093a898a3)) = box27686_29_gram2199_run32 := by decide +kernel

private theorem box27686_29_gram2199_run : box27686_29_gram2197_right.bind (run row27686Orientation.signs 42 0x93a898a3a983a94093a898a390a3a94093a898a390a3a94090a3a490a94090a3a9839873a073a341a490a94087a390a3a983a073a341403198a0a9409840974084a787a38493a983a0738073a471a37143717031) = box27686_29_gram2199_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x93a898a3a983a94093a898a390a3a94093a898a390a3a94090a3a490a94090a3a9839873a073a341a490a94087a390a3a983a073a341403198a0a9409840974084a787a38493a983a0738073a471a37143717031 box27686_29_gram2199_run0_eq (box27686_29_gram2199_run32_eq)

def box27686_29_gram2199 : Tree 12 := .close 42 0x93a898a3a983a94093a898a390a3a94093a898a390a3a94090a3a490a94090a3a9839873a073a341a490a94087a390a3a983a073a341403198a0a9409840974084a787a38493a983a0738073a471a37143717031
private theorem box27686_29_gram2199_checked : box27686_29_gram2199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2197_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2199_run (by decide +kernel)

def box27686_29_gram2197 : Tree 12 := .split 19 0x984087a384938073a341403184a084a787a3a07380734351a34187a375a154a1a471a051a341 1 7 (-106542349293527) box27686_29_gram2198 box27686_29_gram2199
private theorem box27686_29_gram2197_checked : box27686_29_gram2197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2193_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2197_run box27686_29_gram2197_left_eq box27686_29_gram2197_right_eq box27686_29_gram2198_checked box27686_29_gram2199_checked

def box27686_29_gram2193 : Tree 12 := .split 4 0x4031507343717031 1 10 (130578416770589) box27686_29_gram2194 box27686_29_gram2197
private theorem box27686_29_gram2193_checked : box27686_29_gram2193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2192_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2193_run box27686_29_gram2193_left_eq box27686_29_gram2193_right_eq box27686_29_gram2194_checked box27686_29_gram2197_checked

private def box27686_29_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2192_right.bind (run row27686Orientation.signs 10 0x2130321021303210917350734371327175317031))).map Grid.toRows)
private def box27686_29_gram2200_run0 : Option (Grid 12) := box27686_29_gram2200_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2200_run0_eq : (box27686_29_gram2192_right.bind (run row27686Orientation.signs 10 0x2130321021303210917350734371327175317031)) = box27686_29_gram2200_run0 := by decide +kernel

private theorem box27686_29_gram2200_run : box27686_29_gram2192_right.bind (run row27686Orientation.signs 10 0x2130321021303210917350734371327175317031) = box27686_29_gram2200_run0 :=
  box27686_29_gram2200_run0_eq

private def box27686_29_gram2200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2200_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2200_left : Option (Grid 12) := box27686_29_gram2200_leftRows.map Grid.ofRows
private theorem box27686_29_gram2200_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2200_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2200_left := by decide +kernel

private def box27686_29_gram2200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2200_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2200_right : Option (Grid 12) := box27686_29_gram2200_rightRows.map Grid.ofRows
private theorem box27686_29_gram2200_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2200_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2200_right := by decide +kernel

private def box27686_29_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2200_left.bind (run row27686Orientation.signs 30 0x91749783807387a09840807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_29_gram2201_run0 : Option (Grid 12) := box27686_29_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2201_run0_eq : (box27686_29_gram2200_left.bind (run row27686Orientation.signs 30 0x91749783807387a09840807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051)) = box27686_29_gram2201_run0 := by decide +kernel

private theorem box27686_29_gram2201_run : box27686_29_gram2200_left.bind (run row27686Orientation.signs 30 0x91749783807387a09840807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051) = box27686_29_gram2201_run0 :=
  box27686_29_gram2201_run0_eq

private def box27686_29_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2201_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2201_left : Option (Grid 12) := box27686_29_gram2201_leftRows.map Grid.ofRows
private theorem box27686_29_gram2201_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2201_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2201_left := by decide +kernel

private def box27686_29_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2201_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2201_right : Option (Grid 12) := box27686_29_gram2201_rightRows.map Grid.ofRows
private theorem box27686_29_gram2201_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2201_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2201_right := by decide +kernel

private def box27686_29_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2201_left.bind (run row27686Orientation.signs 14 0x738585a48493857375a1a4715471537143718741753187a084a08490))).map Grid.toRows)
private def box27686_29_gram2202_run0 : Option (Grid 12) := box27686_29_gram2202_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2202_run0_eq : (box27686_29_gram2201_left.bind (run row27686Orientation.signs 14 0x738585a48493857375a1a4715471537143718741753187a084a08490)) = box27686_29_gram2202_run0 := by decide +kernel

private theorem box27686_29_gram2202_run : box27686_29_gram2201_left.bind (run row27686Orientation.signs 14 0x738585a48493857375a1a4715471537143718741753187a084a08490) = box27686_29_gram2202_run0 :=
  box27686_29_gram2202_run0_eq

def box27686_29_gram2202 : Tree 12 := .close 14 0x738585a48493857375a1a4715471537143718741753187a084a08490
private theorem box27686_29_gram2202_checked : box27686_29_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2201_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2202_run (by decide +kernel)

private def box27686_29_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2201_right.bind (run row27686Orientation.signs 21 0xa1949174a9839783917387a1a341a490a980a94080a4a08484938193978391738073a4714371703187a0))).map Grid.toRows)
private def box27686_29_gram2203_run0 : Option (Grid 12) := box27686_29_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2203_run0_eq : (box27686_29_gram2201_right.bind (run row27686Orientation.signs 21 0xa1949174a9839783917387a1a341a490a980a94080a4a08484938193978391738073a4714371703187a0)) = box27686_29_gram2203_run0 := by decide +kernel

private theorem box27686_29_gram2203_run : box27686_29_gram2201_right.bind (run row27686Orientation.signs 21 0xa1949174a9839783917387a1a341a490a980a94080a4a08484938193978391738073a4714371703187a0) = box27686_29_gram2203_run0 :=
  box27686_29_gram2203_run0_eq

def box27686_29_gram2203 : Tree 12 := .close 21 0xa1949174a9839783917387a1a341a490a980a94080a4a08484938193978391738073a4714371703187a0
private theorem box27686_29_gram2203_checked : box27686_29_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2201_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2203_run (by decide +kernel)

def box27686_29_gram2201 : Tree 12 := .split 30 0x91749783807387a09840807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051 1 7 (-106542349293527) box27686_29_gram2202 box27686_29_gram2203
private theorem box27686_29_gram2201_checked : box27686_29_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2200_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2201_run box27686_29_gram2201_left_eq box27686_29_gram2201_right_eq box27686_29_gram2202_checked box27686_29_gram2203_checked

private def box27686_29_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2200_right.bind (run row27686Orientation.signs 10 0x4031632084a7602161a587a375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2204_run0 : Option (Grid 12) := box27686_29_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2204_run0_eq : (box27686_29_gram2200_right.bind (run row27686Orientation.signs 10 0x4031632084a7602161a587a375a1a471a051a341)) = box27686_29_gram2204_run0 := by decide +kernel

private theorem box27686_29_gram2204_run : box27686_29_gram2200_right.bind (run row27686Orientation.signs 10 0x4031632084a7602161a587a375a1a471a051a341) = box27686_29_gram2204_run0 :=
  box27686_29_gram2204_run0_eq

private def box27686_29_gram2204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2204_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2204_left : Option (Grid 12) := box27686_29_gram2204_leftRows.map Grid.ofRows
private theorem box27686_29_gram2204_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2204_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2204_left := by decide +kernel

private def box27686_29_gram2204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2204_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2204_right : Option (Grid 12) := box27686_29_gram2204_rightRows.map Grid.ofRows
private theorem box27686_29_gram2204_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2204_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2204_right := by decide +kernel

private def box27686_29_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2204_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_29_gram2205_run0 : Option (Grid 12) := box27686_29_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2205_run0_eq : (box27686_29_gram2204_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_29_gram2205_run0 := by decide +kernel

private theorem box27686_29_gram2205_run : box27686_29_gram2204_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_29_gram2205_run0 :=
  box27686_29_gram2205_run0_eq

def box27686_29_gram2205 : Tree 12 := .close 2 0xa7517531
private theorem box27686_29_gram2205_checked : box27686_29_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2204_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2205_run (by decide +kernel)

private def box27686_29_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2204_right.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740213084a7a37587a390a3a9835273a0735471537143517051a3415431503140313270a9409840a675a3758493a073807375a154a1a47163715371437170517031))).map Grid.toRows)
private def box27686_29_gram2206_run0 : Option (Grid 12) := box27686_29_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2206_run0_eq : (box27686_29_gram2204_right.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740213084a7a37587a390a3a9835273a0735471537143517051a3415431503140313270a9409840a675a3758493a073807375a154a1a47163715371437170517031)) = box27686_29_gram2206_run0 := by decide +kernel

private def box27686_29_gram2206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2206_run0.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740))).map Grid.toRows)
private def box27686_29_gram2206_run32 : Option (Grid 12) := box27686_29_gram2206_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2206_run32_eq : (box27686_29_gram2206_run0.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740)) = box27686_29_gram2206_run32 := by decide +kernel

private def box27686_29_gram2206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2206_run32.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a073))).map Grid.toRows)
private def box27686_29_gram2206_run64 : Option (Grid 12) := box27686_29_gram2206_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2206_run64_eq : (box27686_29_gram2206_run32.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a073)) = box27686_29_gram2206_run64 := by decide +kernel

private def box27686_29_gram2206_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2206_run64.bind (run row27686Orientation.signs 3 0x856282618621))).map Grid.toRows)
private def box27686_29_gram2206_run96 : Option (Grid 12) := box27686_29_gram2206_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2206_run96_eq : (box27686_29_gram2206_run64.bind (run row27686Orientation.signs 3 0x856282618621)) = box27686_29_gram2206_run96 := by decide +kernel

private theorem box27686_29_gram2206_run : box27686_29_gram2204_right.bind (run row27686Orientation.signs 99 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740213084a7a37587a390a3a9835273a0735471537143517051a3415431503140313270a9409840a675a3758493a073807375a154a1a47163715371437170517031) = box27686_29_gram2206_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740213084a7a37587a390a3a9835273a0735471537143517051a3415431503140313270a9409840a675a3758493a073807375a154a1a47163715371437170517031 box27686_29_gram2206_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740 box27686_29_gram2206_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a073 box27686_29_gram2206_run64_eq (box27686_29_gram2206_run96_eq)))

def box27686_29_gram2206 : Tree 12 := .close 99 0x85628261862182a086b996b896a561a585a498a381938573917380739571a621862187a084a082a0a490a9409740954086b961a580a498a396a390a3a98397839873a273a07380736352957182718741a3414031a62187a084a0a490a940213090a384938193a9839873a2735273a0738073914361524351a341503140313270a94098409740213084a7a37587a390a3a9835273a0735471537143517051a3415431503140313270a9409840a675a3758493a073807375a154a1a47163715371437170517031
private theorem box27686_29_gram2206_checked : box27686_29_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2204_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2206_run (by decide +kernel)

def box27686_29_gram2204 : Tree 12 := .split 10 0x4031632084a7602161a587a375a1a471a051a341 1 7 (-106542349293527) box27686_29_gram2205 box27686_29_gram2206
private theorem box27686_29_gram2204_checked : box27686_29_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2200_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2204_run box27686_29_gram2204_left_eq box27686_29_gram2204_right_eq box27686_29_gram2205_checked box27686_29_gram2206_checked

def box27686_29_gram2200 : Tree 12 := .split 10 0x2130321021303210917350734371327175317031 1 10 (130578416770589) box27686_29_gram2201 box27686_29_gram2204
private theorem box27686_29_gram2200_checked : box27686_29_gram2200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2192_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2200_run box27686_29_gram2200_left_eq box27686_29_gram2200_right_eq box27686_29_gram2201_checked box27686_29_gram2204_checked

def box27686_29_gram2192 : Tree 12 := .split 3 0x75a1a4719731 3 7 (56621790610040) box27686_29_gram2193 box27686_29_gram2200
theorem box27686_29_gram2192_checked : box27686_29_gram2192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2191_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2192_run box27686_29_gram2192_left_eq box27686_29_gram2192_right_eq box27686_29_gram2193_checked box27686_29_gram2200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
