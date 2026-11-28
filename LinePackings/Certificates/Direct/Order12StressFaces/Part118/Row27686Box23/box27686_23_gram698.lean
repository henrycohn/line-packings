module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram476_right.bind (run row27686Orientation.signs 3 0x43a7a451a351))).map Grid.toRows)
private def box27686_23_gram698_run0 : Option (Grid 12) := box27686_23_gram698_run0Rows.map Grid.ofRows
private theorem box27686_23_gram698_run0_eq : (box27686_23_gram476_right.bind (run row27686Orientation.signs 3 0x43a7a451a351)) = box27686_23_gram698_run0 := by decide +kernel

private theorem box27686_23_gram698_run : box27686_23_gram476_right.bind (run row27686Orientation.signs 3 0x43a7a451a351) = box27686_23_gram698_run0 :=
  box27686_23_gram698_run0_eq

private def box27686_23_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram698_run0 0 0 3 7 (-4830060132401) false).map Grid.toRows)
private def box27686_23_gram698_left : Option (Grid 12) := box27686_23_gram698_leftRows.map Grid.ofRows
private theorem box27686_23_gram698_left_eq : splitChild? row27686Orientation.signs box27686_23_gram698_run0 0 0 3 7 (-4830060132401) false = box27686_23_gram698_left := by decide +kernel

private def box27686_23_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram698_run0 0 0 3 7 (-4830060132401) true).map Grid.toRows)
private def box27686_23_gram698_right : Option (Grid 12) := box27686_23_gram698_rightRows.map Grid.ofRows
private theorem box27686_23_gram698_right_eq : splitChild? row27686Orientation.signs box27686_23_gram698_run0 0 0 3 7 (-4830060132401) true = box27686_23_gram698_right := by decide +kernel

private def box27686_23_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram698_left.bind (run row27686Orientation.signs 32 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031a940a173a07373a1a471a341a031703190a38493a983a17373a1a471a3414031a9409810b3a880a3a173a073914373a1a471a3714371a931a031703171a3a173))).map Grid.toRows)
private def box27686_23_gram699_run0 : Option (Grid 12) := box27686_23_gram699_run0Rows.map Grid.ofRows
private theorem box27686_23_gram699_run0_eq : (box27686_23_gram698_left.bind (run row27686Orientation.signs 32 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031a940a173a07373a1a471a341a031703190a38493a983a17373a1a471a3414031a9409810b3a880a3a173a073914373a1a471a3714371a931a031703171a3a173)) = box27686_23_gram699_run0 := by decide +kernel

private def box27686_23_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram699_run0.bind (run row27686Orientation.signs 25 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031))).map Grid.toRows)
private def box27686_23_gram699_run32 : Option (Grid 12) := box27686_23_gram699_run32Rows.map Grid.ofRows
private theorem box27686_23_gram699_run32_eq : (box27686_23_gram699_run0.bind (run row27686Orientation.signs 25 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031)) = box27686_23_gram699_run32 := by decide +kernel

private theorem box27686_23_gram699_run : box27686_23_gram698_left.bind (run row27686Orientation.signs 57 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031a940a173a07373a1a471a341a031703190a38493a983a17373a1a471a3414031a9409810b3a880a3a173a073914373a1a471a3714371a931a031703171a3a173) = box27686_23_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031a940a173a07373a1a471a341a031703190a38493a983a17373a1a471a3414031a9409810b3a880a3a173a073914373a1a471a3714371a931a031703171a3a173 box27686_23_gram699_run0_eq (box27686_23_gram699_run32_eq)

private def box27686_23_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram699_run32 0 0 3 7 (-14545691140128) false).map Grid.toRows)
private def box27686_23_gram699_left : Option (Grid 12) := box27686_23_gram699_leftRows.map Grid.ofRows
private theorem box27686_23_gram699_left_eq : splitChild? row27686Orientation.signs box27686_23_gram699_run32 0 0 3 7 (-14545691140128) false = box27686_23_gram699_left := by decide +kernel

private def box27686_23_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram699_run32 0 0 3 7 (-14545691140128) true).map Grid.toRows)
private def box27686_23_gram699_right : Option (Grid 12) := box27686_23_gram699_rightRows.map Grid.ofRows
private theorem box27686_23_gram699_right_eq : splitChild? row27686Orientation.signs box27686_23_gram699_run32 0 0 3 7 (-14545691140128) true = box27686_23_gram699_right := by decide +kernel

private def box27686_23_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram699_left.bind (run row27686Orientation.signs 32 0x43b9b485b37575a3b793b573857387a185a175a173a1b78184715471537143719740b7a8b3a8b1a8b19887a375a381a371a370a3b1939873a1739173ba81a371))).map Grid.toRows)
private def box27686_23_gram700_run0 : Option (Grid 12) := box27686_23_gram700_run0Rows.map Grid.ofRows
private theorem box27686_23_gram700_run0_eq : (box27686_23_gram699_left.bind (run row27686Orientation.signs 32 0x43b9b485b37575a3b793b573857387a185a175a173a1b78184715471537143719740b7a8b3a8b1a8b19887a375a381a371a370a3b1939873a1739173ba81a371)) = box27686_23_gram700_run0 := by decide +kernel

private theorem box27686_23_gram700_run : box27686_23_gram699_left.bind (run row27686Orientation.signs 32 0x43b9b485b37575a3b793b573857387a185a175a173a1b78184715471537143719740b7a8b3a8b1a8b19887a375a381a371a370a3b1939873a1739173ba81a371) = box27686_23_gram700_run0 :=
  box27686_23_gram700_run0_eq

def box27686_23_gram700 : Tree 12 := .close 32 0x43b9b485b37575a3b793b573857387a185a175a173a1b78184715471537143719740b7a8b3a8b1a8b19887a375a381a371a370a3b1939873a1739173ba81a371
private theorem box27686_23_gram700_checked : box27686_23_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram700_run (by decide +kernel)

private def box27686_23_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram699_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b375b265b573a2738273527375a182a1ba81b7815371a34132a0b7a8b398b198b1939873a273a1739173217387a1ba8132a03270974087a375a381a3b193a37153717031))).map Grid.toRows)
private def box27686_23_gram701_run0 : Option (Grid 12) := box27686_23_gram701_run0Rows.map Grid.ofRows
private theorem box27686_23_gram701_run0_eq : (box27686_23_gram699_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b375b265b573a2738273527375a182a1ba81b7815371a34132a0b7a8b398b198b1939873a273a1739173217387a1ba8132a03270974087a375a381a3b193a37153717031)) = box27686_23_gram701_run0 := by decide +kernel

private def box27686_23_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram701_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b2a852b6b375b265))).map Grid.toRows)
private def box27686_23_gram701_run32 : Option (Grid 12) := box27686_23_gram701_run32Rows.map Grid.ofRows
private theorem box27686_23_gram701_run32_eq : (box27686_23_gram701_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b2a852b6b375b265)) = box27686_23_gram701_run32 := by decide +kernel

private theorem box27686_23_gram701_run : box27686_23_gram699_right.bind (run row27686Orientation.signs 39 0xb753b562b732b2a852b6b375b265b573a2738273527375a182a1ba81b7815371a34132a0b7a8b398b198b1939873a273a1739173217387a1ba8132a03270974087a375a381a3b193a37153717031) = box27686_23_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b562b732b2a852b6b375b265b573a2738273527375a182a1ba81b7815371a34132a0b7a8b398b198b1939873a273a1739173217387a1ba8132a03270974087a375a381a3b193a37153717031 box27686_23_gram701_run0_eq (box27686_23_gram701_run32_eq)

def box27686_23_gram701 : Tree 12 := .close 39 0xb753b562b732b2a852b6b375b265b573a2738273527375a182a1ba81b7815371a34132a0b7a8b398b198b1939873a273a1739173217387a1ba8132a03270974087a375a381a3b193a37153717031
private theorem box27686_23_gram701_checked : box27686_23_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram701_run (by decide +kernel)

def box27686_23_gram699 : Tree 12 := .split 57 0xb39898409740b3a880a3807387a175a18471a341a0317031914097a387a381a390a3b193a983a173a07373a1a471a3417031a940a173a07373a1a471a341a031703190a38493a983a17373a1a471a3414031a9409810b3a880a3a173a073914373a1a471a3714371a931a031703171a3a173 3 7 (-14545691140128) box27686_23_gram700 box27686_23_gram701
private theorem box27686_23_gram699_checked : box27686_23_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram699_run box27686_23_gram699_left_eq box27686_23_gram699_right_eq box27686_23_gram700_checked box27686_23_gram701_checked

private def box27686_23_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram698_right.bind (run row27686Orientation.signs 2 0x87a387a1))).map Grid.toRows)
private def box27686_23_gram702_run0 : Option (Grid 12) := box27686_23_gram702_run0Rows.map Grid.ofRows
private theorem box27686_23_gram702_run0_eq : (box27686_23_gram698_right.bind (run row27686Orientation.signs 2 0x87a387a1)) = box27686_23_gram702_run0 := by decide +kernel

private theorem box27686_23_gram702_run : box27686_23_gram698_right.bind (run row27686Orientation.signs 2 0x87a387a1) = box27686_23_gram702_run0 :=
  box27686_23_gram702_run0_eq

private def box27686_23_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram702_run0 0 0 1 7 (-101102456900603) false).map Grid.toRows)
private def box27686_23_gram702_left : Option (Grid 12) := box27686_23_gram702_leftRows.map Grid.ofRows
private theorem box27686_23_gram702_left_eq : splitChild? row27686Orientation.signs box27686_23_gram702_run0 0 0 1 7 (-101102456900603) false = box27686_23_gram702_left := by decide +kernel

private def box27686_23_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram702_run0 0 0 1 7 (-101102456900603) true).map Grid.toRows)
private def box27686_23_gram702_right : Option (Grid 12) := box27686_23_gram702_rightRows.map Grid.ofRows
private theorem box27686_23_gram702_right_eq : splitChild? row27686Orientation.signs box27686_23_gram702_run0 0 0 1 7 (-101102456900603) true = box27686_23_gram702_right := by decide +kernel

private def box27686_23_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram702_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371))).map Grid.toRows)
private def box27686_23_gram703_run0 : Option (Grid 12) := box27686_23_gram703_run0Rows.map Grid.ofRows
private theorem box27686_23_gram703_run0_eq : (box27686_23_gram702_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371)) = box27686_23_gram703_run0 := by decide +kernel

private theorem box27686_23_gram703_run : box27686_23_gram702_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371) = box27686_23_gram703_run0 :=
  box27686_23_gram703_run0_eq

private def box27686_23_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram703_run0 0 0 1 10 (175515754433721) false).map Grid.toRows)
private def box27686_23_gram703_left : Option (Grid 12) := box27686_23_gram703_leftRows.map Grid.ofRows
private theorem box27686_23_gram703_left_eq : splitChild? row27686Orientation.signs box27686_23_gram703_run0 0 0 1 10 (175515754433721) false = box27686_23_gram703_left := by decide +kernel

private def box27686_23_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram703_run0 0 0 1 10 (175515754433721) true).map Grid.toRows)
private def box27686_23_gram703_right : Option (Grid 12) := box27686_23_gram703_rightRows.map Grid.ofRows
private theorem box27686_23_gram703_right_eq : splitChild? row27686Orientation.signs box27686_23_gram703_run0 0 0 1 10 (175515754433721) true = box27686_23_gram703_right := by decide +kernel

private def box27686_23_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram703_left.bind (run row27686Orientation.signs 7 0x847187a381a387a182a1a471a341))).map Grid.toRows)
private def box27686_23_gram704_run0 : Option (Grid 12) := box27686_23_gram704_run0Rows.map Grid.ofRows
private theorem box27686_23_gram704_run0_eq : (box27686_23_gram703_left.bind (run row27686Orientation.signs 7 0x847187a381a387a182a1a471a341)) = box27686_23_gram704_run0 := by decide +kernel

private theorem box27686_23_gram704_run : box27686_23_gram703_left.bind (run row27686Orientation.signs 7 0x847187a381a387a182a1a471a341) = box27686_23_gram704_run0 :=
  box27686_23_gram704_run0_eq

private def box27686_23_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram704_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram704_left : Option (Grid 12) := box27686_23_gram704_leftRows.map Grid.ofRows
private theorem box27686_23_gram704_left_eq : splitChild? row27686Orientation.signs box27686_23_gram704_run0 0 0 3 7 (7006116209494) false = box27686_23_gram704_left := by decide +kernel

private def box27686_23_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram704_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram704_right : Option (Grid 12) := box27686_23_gram704_rightRows.map Grid.ofRows
private theorem box27686_23_gram704_right_eq : splitChild? row27686Orientation.signs box27686_23_gram704_run0 0 0 3 7 (7006116209494) true = box27686_23_gram704_right := by decide +kernel

private def box27686_23_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram704_left.bind (run row27686Orientation.signs 8 0xa940b3a8a983a3419840a07380737031))).map Grid.toRows)
private def box27686_23_gram705_run0 : Option (Grid 12) := box27686_23_gram705_run0Rows.map Grid.ofRows
private theorem box27686_23_gram705_run0_eq : (box27686_23_gram704_left.bind (run row27686Orientation.signs 8 0xa940b3a8a983a3419840a07380737031)) = box27686_23_gram705_run0 := by decide +kernel

private theorem box27686_23_gram705_run : box27686_23_gram704_left.bind (run row27686Orientation.signs 8 0xa940b3a8a983a3419840a07380737031) = box27686_23_gram705_run0 :=
  box27686_23_gram705_run0_eq

private def box27686_23_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram705_run0 0 0 1 7 (-109116962831344) false).map Grid.toRows)
private def box27686_23_gram705_left : Option (Grid 12) := box27686_23_gram705_leftRows.map Grid.ofRows
private theorem box27686_23_gram705_left_eq : splitChild? row27686Orientation.signs box27686_23_gram705_run0 0 0 1 7 (-109116962831344) false = box27686_23_gram705_left := by decide +kernel

private def box27686_23_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram705_run0 0 0 1 7 (-109116962831344) true).map Grid.toRows)
private def box27686_23_gram705_right : Option (Grid 12) := box27686_23_gram705_rightRows.map Grid.ofRows
private theorem box27686_23_gram705_right_eq : splitChild? row27686Orientation.signs box27686_23_gram705_run0 0 0 1 7 (-109116962831344) true = box27686_23_gram705_right := by decide +kernel

private def box27686_23_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram705_left.bind (run row27686Orientation.signs 32 0x7052753252b6b265b2a3b573a2735273ba81b781b7a8b398b198b193ba839873917387a150319740b3a8b39887a381a390a398735371a34140313270a9409840974087a38073507375a1a47143717031))).map Grid.toRows)
private def box27686_23_gram706_run0 : Option (Grid 12) := box27686_23_gram706_run0Rows.map Grid.ofRows
private theorem box27686_23_gram706_run0_eq : (box27686_23_gram705_left.bind (run row27686Orientation.signs 32 0x7052753252b6b265b2a3b573a2735273ba81b781b7a8b398b198b193ba839873917387a150319740b3a8b39887a381a390a398735371a34140313270a9409840974087a38073507375a1a47143717031)) = box27686_23_gram706_run0 := by decide +kernel

private def box27686_23_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram706_run0.bind (run row27686Orientation.signs 8 0x7052753252b6b265b2a3b573a2735273))).map Grid.toRows)
private def box27686_23_gram706_run32 : Option (Grid 12) := box27686_23_gram706_run32Rows.map Grid.ofRows
private theorem box27686_23_gram706_run32_eq : (box27686_23_gram706_run0.bind (run row27686Orientation.signs 8 0x7052753252b6b265b2a3b573a2735273)) = box27686_23_gram706_run32 := by decide +kernel

private theorem box27686_23_gram706_run : box27686_23_gram705_left.bind (run row27686Orientation.signs 40 0x7052753252b6b265b2a3b573a2735273ba81b781b7a8b398b198b193ba839873917387a150319740b3a8b39887a381a390a398735371a34140313270a9409840974087a38073507375a1a47143717031) = box27686_23_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7052753252b6b265b2a3b573a2735273ba81b781b7a8b398b198b193ba839873917387a150319740b3a8b39887a381a390a398735371a34140313270a9409840974087a38073507375a1a47143717031 box27686_23_gram706_run0_eq (box27686_23_gram706_run32_eq)

def box27686_23_gram706 : Tree 12 := .close 40 0x7052753252b6b265b2a3b573a2735273ba81b781b7a8b398b198b193ba839873917387a150319740b3a8b39887a381a390a398735371a34140313270a9409840974087a38073507375a1a47143717031
private theorem box27686_23_gram706_checked : box27686_23_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram706_run (by decide +kernel)

private def box27686_23_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram705_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a381a390a3b193b7839873a273917387a175a1ba815371a341a03140313270a94098409740b3a897a387a3b193a983a173a073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_23_gram707_run0 : Option (Grid 12) := box27686_23_gram707_run0Rows.map Grid.ofRows
private theorem box27686_23_gram707_run0_eq : (box27686_23_gram705_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a381a390a3b193b7839873a273917387a175a1ba815371a341a03140313270a94098409740b3a897a387a3b193a983a173a073914375a1a4718471a37143717031)) = box27686_23_gram707_run0 := by decide +kernel

private def box27686_23_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram707_run0.bind (run row27686Orientation.signs 29 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a3))).map Grid.toRows)
private def box27686_23_gram707_run32 : Option (Grid 12) := box27686_23_gram707_run32Rows.map Grid.ofRows
private theorem box27686_23_gram707_run32_eq : (box27686_23_gram707_run0.bind (run row27686Orientation.signs 29 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a3)) = box27686_23_gram707_run32 := by decide +kernel

private theorem box27686_23_gram707_run : box27686_23_gram705_right.bind (run row27686Orientation.signs 61 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a381a390a3b193b7839873a273917387a175a1ba815371a341a03140313270a94098409740b3a897a387a3b193a983a173a073914375a1a4718471a37143717031) = box27686_23_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a381a390a3b193b7839873a273917387a175a1ba815371a341a03140313270a94098409740b3a897a387a3b193a983a173a073914375a1a4718471a37143717031 box27686_23_gram707_run0_eq (box27686_23_gram707_run32_eq)

def box27686_23_gram707 : Tree 12 := .close 61 0xb265b573b273b753b562b781b7a8b2a8b398b198b265ba93b1939873b573a2738273527382a1ba81537132a0a9409740b7a8b3a8b39887a375a381a390a3b193b7839873a273917387a175a1ba815371a341a03140313270a94098409740b3a897a387a3b193a983a173a073914375a1a4718471a37143717031
private theorem box27686_23_gram707_checked : box27686_23_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram707_run (by decide +kernel)

def box27686_23_gram705 : Tree 12 := .split 8 0xa940b3a8a983a3419840a07380737031 1 7 (-109116962831344) box27686_23_gram706 box27686_23_gram707
private theorem box27686_23_gram705_checked : box27686_23_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram704_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram705_run box27686_23_gram705_left_eq box27686_23_gram705_right_eq box27686_23_gram706_checked box27686_23_gram707_checked

private def box27686_23_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram704_right.bind (run row27686Orientation.signs 12 0xb39875a398739740b3a8a3414031984087a3807343717031))).map Grid.toRows)
private def box27686_23_gram708_run0 : Option (Grid 12) := box27686_23_gram708_run0Rows.map Grid.ofRows
private theorem box27686_23_gram708_run0_eq : (box27686_23_gram704_right.bind (run row27686Orientation.signs 12 0xb39875a398739740b3a8a3414031984087a3807343717031)) = box27686_23_gram708_run0 := by decide +kernel

private theorem box27686_23_gram708_run : box27686_23_gram704_right.bind (run row27686Orientation.signs 12 0xb39875a398739740b3a8a3414031984087a3807343717031) = box27686_23_gram708_run0 :=
  box27686_23_gram708_run0_eq

private def box27686_23_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram708_run0 0 0 1 7 (-109116962831344) false).map Grid.toRows)
private def box27686_23_gram708_left : Option (Grid 12) := box27686_23_gram708_leftRows.map Grid.ofRows
private theorem box27686_23_gram708_left_eq : splitChild? row27686Orientation.signs box27686_23_gram708_run0 0 0 1 7 (-109116962831344) false = box27686_23_gram708_left := by decide +kernel

private def box27686_23_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram708_run0 0 0 1 7 (-109116962831344) true).map Grid.toRows)
private def box27686_23_gram708_right : Option (Grid 12) := box27686_23_gram708_rightRows.map Grid.ofRows
private theorem box27686_23_gram708_right_eq : splitChild? row27686Orientation.signs box27686_23_gram708_run0 0 0 1 7 (-109116962831344) true = box27686_23_gram708_right := by decide +kernel

private def box27686_23_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram708_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba83987391739740b39887a381a390a3a9839873a051a341503140313270a9409740a0735073a471537143717031))).map Grid.toRows)
private def box27686_23_gram709_run0 : Option (Grid 12) := box27686_23_gram709_run0Rows.map Grid.ofRows
private theorem box27686_23_gram709_run0_eq : (box27686_23_gram708_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba83987391739740b39887a381a390a3a9839873a051a341503140313270a9409740a0735073a471537143717031)) = box27686_23_gram709_run0 := by decide +kernel

private def box27686_23_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram709_run0.bind (run row27686Orientation.signs 6 0x52b6b265b2a3b573a2735273))).map Grid.toRows)
private def box27686_23_gram709_run32 : Option (Grid 12) := box27686_23_gram709_run32Rows.map Grid.ofRows
private theorem box27686_23_gram709_run32_eq : (box27686_23_gram709_run0.bind (run row27686Orientation.signs 6 0x52b6b265b2a3b573a2735273)) = box27686_23_gram709_run32 := by decide +kernel

private theorem box27686_23_gram709_run : box27686_23_gram708_left.bind (run row27686Orientation.signs 38 0x52b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba83987391739740b39887a381a390a3a9839873a051a341503140313270a9409740a0735073a471537143717031) = box27686_23_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba83987391739740b39887a381a390a3a9839873a051a341503140313270a9409740a0735073a471537143717031 box27686_23_gram709_run0_eq (box27686_23_gram709_run32_eq)

def box27686_23_gram709 : Tree 12 := .close 38 0x52b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba83987391739740b39887a381a390a3a9839873a051a341503140313270a9409740a0735073a471537143717031
private theorem box27686_23_gram709_checked : box27686_23_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram709_run (by decide +kernel)

private def box27686_23_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram708_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265b573a27382735273ba81b781b7a8b398b19875a3b1939873917387a1ba8153719740b3a887a375a381a390a3b193a34140313270a940a0739143a47143717031))).map Grid.toRows)
private def box27686_23_gram710_run0 : Option (Grid 12) := box27686_23_gram710_run0Rows.map Grid.ofRows
private theorem box27686_23_gram710_run0_eq : (box27686_23_gram708_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265b573a27382735273ba81b781b7a8b398b19875a3b1939873917387a1ba8153719740b3a887a375a381a390a3b193a34140313270a940a0739143a47143717031)) = box27686_23_gram710_run0 := by decide +kernel

private def box27686_23_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram710_run0.bind (run row27686Orientation.signs 6 0xb753b562b732b2a852b6b265))).map Grid.toRows)
private def box27686_23_gram710_run32 : Option (Grid 12) := box27686_23_gram710_run32Rows.map Grid.ofRows
private theorem box27686_23_gram710_run32_eq : (box27686_23_gram710_run0.bind (run row27686Orientation.signs 6 0xb753b562b732b2a852b6b265)) = box27686_23_gram710_run32 := by decide +kernel

private theorem box27686_23_gram710_run : box27686_23_gram708_right.bind (run row27686Orientation.signs 38 0xb753b562b732b2a852b6b265b573a27382735273ba81b781b7a8b398b19875a3b1939873917387a1ba8153719740b3a887a375a381a390a3b193a34140313270a940a0739143a47143717031) = box27686_23_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb753b562b732b2a852b6b265b573a27382735273ba81b781b7a8b398b19875a3b1939873917387a1ba8153719740b3a887a375a381a390a3b193a34140313270a940a0739143a47143717031 box27686_23_gram710_run0_eq (box27686_23_gram710_run32_eq)

def box27686_23_gram710 : Tree 12 := .close 38 0xb753b562b732b2a852b6b265b573a27382735273ba81b781b7a8b398b19875a3b1939873917387a1ba8153719740b3a887a375a381a390a3b193a34140313270a940a0739143a47143717031
private theorem box27686_23_gram710_checked : box27686_23_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram710_run (by decide +kernel)

def box27686_23_gram708 : Tree 12 := .split 12 0xb39875a398739740b3a8a3414031984087a3807343717031 1 7 (-109116962831344) box27686_23_gram709 box27686_23_gram710
private theorem box27686_23_gram708_checked : box27686_23_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram704_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram708_run box27686_23_gram708_left_eq box27686_23_gram708_right_eq box27686_23_gram709_checked box27686_23_gram710_checked

def box27686_23_gram704 : Tree 12 := .split 7 0x847187a381a387a182a1a471a341 3 7 (7006116209494) box27686_23_gram705 box27686_23_gram708
private theorem box27686_23_gram704_checked : box27686_23_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram703_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram704_run box27686_23_gram704_left_eq box27686_23_gram704_right_eq box27686_23_gram705_checked box27686_23_gram708_checked

private def box27686_23_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram703_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram711_run0 : Option (Grid 12) := box27686_23_gram711_run0Rows.map Grid.ofRows
private theorem box27686_23_gram711_run0_eq : (box27686_23_gram703_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram711_run0 := by decide +kernel

private theorem box27686_23_gram711_run : box27686_23_gram703_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram711_run0 :=
  box27686_23_gram711_run0_eq

def box27686_23_gram711 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram711_checked : box27686_23_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram711_run (by decide +kernel)

def box27686_23_gram703 : Tree 12 := .split 5 0x974184a79143a4714371 1 10 (175515754433721) box27686_23_gram704 box27686_23_gram711
private theorem box27686_23_gram703_checked : box27686_23_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram703_run box27686_23_gram703_left_eq box27686_23_gram703_right_eq box27686_23_gram704_checked box27686_23_gram711_checked

private def box27686_23_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram702_right.bind (run row27686Orientation.signs 32 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371a341703132a043a775a381a371a3a273a173a4714371a34132a071a3a273a173a073a4714371a341327043a79283a17382a1a4717031327071a3a173a3717031))).map Grid.toRows)
private def box27686_23_gram712_run0 : Option (Grid 12) := box27686_23_gram712_run0Rows.map Grid.ofRows
private theorem box27686_23_gram712_run0_eq : (box27686_23_gram702_right.bind (run row27686Orientation.signs 32 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371a341703132a043a775a381a371a3a273a173a4714371a34132a071a3a273a173a073a4714371a341327043a79283a17382a1a4717031327071a3a173a3717031)) = box27686_23_gram712_run0 := by decide +kernel

private def box27686_23_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram712_run0.bind (run row27686Orientation.signs 24 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371))).map Grid.toRows)
private def box27686_23_gram712_run32 : Option (Grid 12) := box27686_23_gram712_run32Rows.map Grid.ofRows
private theorem box27686_23_gram712_run32_eq : (box27686_23_gram712_run0.bind (run row27686Orientation.signs 24 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371)) = box27686_23_gram712_run32 := by decide +kernel

private theorem box27686_23_gram712_run : box27686_23_gram702_right.bind (run row27686Orientation.signs 56 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371a341703132a043a775a381a371a3a273a173a4714371a34132a071a3a273a173a073a4714371a341327043a79283a17382a1a4717031327071a3a173a3717031) = box27686_23_gram712_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371a341703132a043a775a381a371a3a273a173a4714371a34132a071a3a273a173a073a4714371a341327043a79283a17382a1a4717031327071a3a173a3717031 box27686_23_gram712_run0_eq (box27686_23_gram712_run32_eq)

private def box27686_23_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram712_run32 0 0 3 7 (7043880186018) false).map Grid.toRows)
private def box27686_23_gram712_left : Option (Grid 12) := box27686_23_gram712_leftRows.map Grid.ofRows
private theorem box27686_23_gram712_left_eq : splitChild? row27686Orientation.signs box27686_23_gram712_run32 0 0 3 7 (7043880186018) false = box27686_23_gram712_left := by decide +kernel

private def box27686_23_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram712_run32 0 0 3 7 (7043880186018) true).map Grid.toRows)
private def box27686_23_gram712_right : Option (Grid 12) := box27686_23_gram712_rightRows.map Grid.ofRows
private theorem box27686_23_gram712_right_eq : splitChild? row27686Orientation.signs box27686_23_gram712_run32 0 0 3 7 (7043880186018) true = box27686_23_gram712_right := by decide +kernel

private def box27686_23_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram712_left.bind (run row27686Orientation.signs 32 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471a37153714371a0317031403132a0a94098409740b7a8b1a884a743a781a797a387a375a371a390a370a3b193b783a173a07380739143ba81537143717031a940))).map Grid.toRows)
private def box27686_23_gram713_run0 : Option (Grid 12) := box27686_23_gram713_run0Rows.map Grid.ofRows
private theorem box27686_23_gram713_run0_eq : (box27686_23_gram712_left.bind (run row27686Orientation.signs 32 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471a37153714371a0317031403132a0a94098409740b7a8b1a884a743a781a797a387a375a371a390a370a3b193b783a173a07380739143ba81537143717031a940)) = box27686_23_gram713_run0 := by decide +kernel

private def box27686_23_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram713_run0.bind (run row27686Orientation.signs 32 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471))).map Grid.toRows)
private def box27686_23_gram713_run32 : Option (Grid 12) := box27686_23_gram713_run32Rows.map Grid.ofRows
private theorem box27686_23_gram713_run32_eq : (box27686_23_gram713_run0.bind (run row27686Orientation.signs 32 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471)) = box27686_23_gram713_run32 := by decide +kernel

private def box27686_23_gram713_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram713_run32.bind (run row27686Orientation.signs 19 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a1))).map Grid.toRows)
private def box27686_23_gram713_run64 : Option (Grid 12) := box27686_23_gram713_run64Rows.map Grid.ofRows
private theorem box27686_23_gram713_run64_eq : (box27686_23_gram713_run32.bind (run row27686Orientation.signs 19 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a1)) = box27686_23_gram713_run64 := by decide +kernel

private theorem box27686_23_gram713_run : box27686_23_gram712_left.bind (run row27686Orientation.signs 83 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471a37153714371a0317031403132a0a94098409740b7a8b1a884a743a781a797a387a375a371a390a370a3b193b783a173a07380739143ba81537143717031a940) = box27686_23_gram713_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471a37153714371a0317031403132a0a94098409740b7a8b1a884a743a781a797a387a375a371a390a370a3b193b783a173a07380739143ba81537143717031a940 box27686_23_gram713_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471 box27686_23_gram713_run32_eq (box27686_23_gram713_run64_eq))

def box27686_23_gram713 : Tree 12 := .close 83 0xb261b2a8b19861a5a675b17521a3ba93b793b193b573a27382732173a6539143b792635287a175a192a032a0a94098409740b7a8b375b26597a387a375a392a391a381a380a38493b7839873b573a2735273a173a0738073637287a175a173a1ba81a4718471a37153714371a0317031403132a0a94098409740b7a8b1a884a743a781a797a387a375a371a390a370a3b193b783a173a07380739143ba81537143717031a940
private theorem box27686_23_gram713_checked : box27686_23_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram712_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram713_run (by decide +kernel)

private def box27686_23_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram712_right.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a031403132a0a94043a775a390a38493a273a173a07353714371703132a0a940))).map Grid.toRows)
private def box27686_23_gram714_run0 : Option (Grid 12) := box27686_23_gram714_run0Rows.map Grid.ofRows
private theorem box27686_23_gram714_run0_eq : (box27686_23_gram712_right.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a031403132a0a94043a775a390a38493a273a173a07353714371703132a0a940)) = box27686_23_gram714_run0 := by decide +kernel

private def box27686_23_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram714_run0.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a471))).map Grid.toRows)
private def box27686_23_gram714_run32 : Option (Grid 12) := box27686_23_gram714_run32Rows.map Grid.ofRows
private theorem box27686_23_gram714_run32_eq : (box27686_23_gram714_run0.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a471)) = box27686_23_gram714_run32 := by decide +kernel

private def box27686_23_gram714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram714_run32.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a3))).map Grid.toRows)
private def box27686_23_gram714_run64 : Option (Grid 12) := box27686_23_gram714_run64Rows.map Grid.ofRows
private theorem box27686_23_gram714_run64_eq : (box27686_23_gram714_run32.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a3)) = box27686_23_gram714_run64 := by decide +kernel

private def box27686_23_gram714_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram714_run64.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a5))).map Grid.toRows)
private def box27686_23_gram714_run96 : Option (Grid 12) := box27686_23_gram714_run96Rows.map Grid.ofRows
private theorem box27686_23_gram714_run96_eq : (box27686_23_gram714_run64.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a5)) = box27686_23_gram714_run96 := by decide +kernel

private def box27686_23_gram714_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram714_run96.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740))).map Grid.toRows)
private def box27686_23_gram714_run128 : Option (Grid 12) := box27686_23_gram714_run128Rows.map Grid.ofRows
private theorem box27686_23_gram714_run128_eq : (box27686_23_gram714_run96.bind (run row27686Orientation.signs 32 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740)) = box27686_23_gram714_run128 := by decide +kernel

private def box27686_23_gram714_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram714_run128.bind (run row27686Orientation.signs 5 0x9265957475a396735273))).map Grid.toRows)
private def box27686_23_gram714_run160 : Option (Grid 12) := box27686_23_gram714_run160Rows.map Grid.ofRows
private theorem box27686_23_gram714_run160_eq : (box27686_23_gram714_run128.bind (run row27686Orientation.signs 5 0x9265957475a396735273)) = box27686_23_gram714_run160 := by decide +kernel

private theorem box27686_23_gram714_run : box27686_23_gram712_right.bind (run row27686Orientation.signs 165 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a031403132a0a94043a775a390a38493a273a173a07353714371703132a0a940) = box27686_23_gram714_run160 :=
  run_from_eq row27686Orientation.signs 32 133 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a031403132a0a94043a775a390a38493a273a173a07353714371703132a0a940 box27686_23_gram714_run0_eq (run_from_eq row27686Orientation.signs 32 101 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a471 box27686_23_gram714_run32_eq (run_from_eq row27686Orientation.signs 32 69 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a3 box27686_23_gram714_run64_eq (run_from_eq row27686Orientation.signs 32 37 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a5 box27686_23_gram714_run96_eq (run_from_eq row27686Orientation.signs 32 5 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740 box27686_23_gram714_run128_eq (box27686_23_gram714_run160_eq)))))

def box27686_23_gram714 : Tree 12 := .close 165 0x9265957475a396735273975376929562769154715371a341632192a032a0a9409740914063b996b8b3a8b39861a597a392a3a273527321739671a4714031a621862132a0a94098409740914086b996b861a5a67597a375a381a371a321a390a380a370a38493a2738273217380739143769287a19671a621862192a032a0a94098409740914043a761a58493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a03170315031403132a0a94043a775a371a390a3a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a031403132a0a94043a775a390a38493a273a173a07353714371703132a0a940
private theorem box27686_23_gram714_checked : box27686_23_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram712_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram714_run (by decide +kernel)

def box27686_23_gram712 : Tree 12 := .split 56 0xb193a27332a0a273a0739143a471a341a0317031403132a0b3a843a775a371a3a273a173a07387a173a1a47153714371a341703132a043a775a381a371a3a273a173a4714371a34132a071a3a273a173a073a4714371a341327043a79283a17382a1a4717031327071a3a173a3717031 3 7 (7043880186018) box27686_23_gram713 box27686_23_gram714
private theorem box27686_23_gram712_checked : box27686_23_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram712_run box27686_23_gram712_left_eq box27686_23_gram712_right_eq box27686_23_gram713_checked box27686_23_gram714_checked

def box27686_23_gram702 : Tree 12 := .split 2 0x87a387a1 1 7 (-101102456900603) box27686_23_gram703 box27686_23_gram712
private theorem box27686_23_gram702_checked : box27686_23_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram698_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram702_run box27686_23_gram702_left_eq box27686_23_gram702_right_eq box27686_23_gram703_checked box27686_23_gram712_checked

def box27686_23_gram698 : Tree 12 := .split 3 0x43a7a451a351 3 7 (-4830060132401) box27686_23_gram699 box27686_23_gram702
theorem box27686_23_gram698_checked : box27686_23_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram698_run box27686_23_gram698_left_eq box27686_23_gram698_right_eq box27686_23_gram699_checked box27686_23_gram702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
