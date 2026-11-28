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
private theorem box27686_29_gram593_run : box27686_29_gram592_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram592_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram592_left

private def box27686_29_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram592_left 0 0 1 7 (-101034979370407) false).map Grid.toRows)
private def box27686_29_gram593_left : Option (Grid 12) := box27686_29_gram593_leftRows.map Grid.ofRows
private theorem box27686_29_gram593_left_eq : splitChild? row27686Orientation.signs box27686_29_gram592_left 0 0 1 7 (-101034979370407) false = box27686_29_gram593_left := by decide +kernel

private def box27686_29_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram592_left 0 0 1 7 (-101034979370407) true).map Grid.toRows)
private def box27686_29_gram593_right : Option (Grid 12) := box27686_29_gram593_rightRows.map Grid.ofRows
private theorem box27686_29_gram593_right_eq : splitChild? row27686Orientation.signs box27686_29_gram592_left 0 0 1 7 (-101034979370407) true = box27686_29_gram593_right := by decide +kernel

private def box27686_29_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram593_left.bind (run row27686Orientation.signs 6 0x98314031a073914343717341))).map Grid.toRows)
private def box27686_29_gram594_run0 : Option (Grid 12) := box27686_29_gram594_run0Rows.map Grid.ofRows
private theorem box27686_29_gram594_run0_eq : (box27686_29_gram593_left.bind (run row27686Orientation.signs 6 0x98314031a073914343717341)) = box27686_29_gram594_run0 := by decide +kernel

private theorem box27686_29_gram594_run : box27686_29_gram593_left.bind (run row27686Orientation.signs 6 0x98314031a073914343717341) = box27686_29_gram594_run0 :=
  box27686_29_gram594_run0_eq

private def box27686_29_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram594_run0 0 0 1 10 (129216622418996) false).map Grid.toRows)
private def box27686_29_gram594_left : Option (Grid 12) := box27686_29_gram594_leftRows.map Grid.ofRows
private theorem box27686_29_gram594_left_eq : splitChild? row27686Orientation.signs box27686_29_gram594_run0 0 0 1 10 (129216622418996) false = box27686_29_gram594_left := by decide +kernel

private def box27686_29_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram594_run0 0 0 1 10 (129216622418996) true).map Grid.toRows)
private def box27686_29_gram594_right : Option (Grid 12) := box27686_29_gram594_rightRows.map Grid.ofRows
private theorem box27686_29_gram594_right_eq : splitChild? row27686Orientation.signs box27686_29_gram594_run0 0 0 1 10 (129216622418996) true = box27686_29_gram594_right := by decide +kernel

private def box27686_29_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram594_left.bind (run row27686Orientation.signs 13 0x98408041a9408493a9839840847187a380a38493a341a041a471))).map Grid.toRows)
private def box27686_29_gram595_run0 : Option (Grid 12) := box27686_29_gram595_run0Rows.map Grid.ofRows
private theorem box27686_29_gram595_run0_eq : (box27686_29_gram594_left.bind (run row27686Orientation.signs 13 0x98408041a9408493a9839840847187a380a38493a341a041a471)) = box27686_29_gram595_run0 := by decide +kernel

private theorem box27686_29_gram595_run : box27686_29_gram594_left.bind (run row27686Orientation.signs 13 0x98408041a9408493a9839840847187a380a38493a341a041a471) = box27686_29_gram595_run0 :=
  box27686_29_gram595_run0_eq

private def box27686_29_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram595_run0 0 0 3 7 (-34813508160812) false).map Grid.toRows)
private def box27686_29_gram595_left : Option (Grid 12) := box27686_29_gram595_leftRows.map Grid.ofRows
private theorem box27686_29_gram595_left_eq : splitChild? row27686Orientation.signs box27686_29_gram595_run0 0 0 3 7 (-34813508160812) false = box27686_29_gram595_left := by decide +kernel

private def box27686_29_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram595_run0 0 0 3 7 (-34813508160812) true).map Grid.toRows)
private def box27686_29_gram595_right : Option (Grid 12) := box27686_29_gram595_rightRows.map Grid.ofRows
private theorem box27686_29_gram595_right_eq : splitChild? row27686Orientation.signs box27686_29_gram595_run0 0 0 3 7 (-34813508160812) true = box27686_29_gram595_right := by decide +kernel

private def box27686_29_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram595_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_29_gram596_run0 : Option (Grid 12) := box27686_29_gram596_run0Rows.map Grid.ofRows
private theorem box27686_29_gram596_run0_eq : (box27686_29_gram595_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_29_gram596_run0 := by decide +kernel

private theorem box27686_29_gram596_run : box27686_29_gram595_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_29_gram596_run0 :=
  box27686_29_gram596_run0_eq

def box27686_29_gram596 : Tree 12 := .close 3 0x417371434371
private theorem box27686_29_gram596_checked : box27686_29_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram595_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram596_run (by decide +kernel)

private def box27686_29_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram595_right.bind (run row27686Orientation.signs 8 0xb3989873974097a387a390a3a3717031))).map Grid.toRows)
private def box27686_29_gram597_run0 : Option (Grid 12) := box27686_29_gram597_run0Rows.map Grid.ofRows
private theorem box27686_29_gram597_run0_eq : (box27686_29_gram595_right.bind (run row27686Orientation.signs 8 0xb3989873974097a387a390a3a3717031)) = box27686_29_gram597_run0 := by decide +kernel

private theorem box27686_29_gram597_run : box27686_29_gram595_right.bind (run row27686Orientation.signs 8 0xb3989873974097a387a390a3a3717031) = box27686_29_gram597_run0 :=
  box27686_29_gram597_run0_eq

private def box27686_29_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram597_run0 0 0 1 7 (-110181626286790) false).map Grid.toRows)
private def box27686_29_gram597_left : Option (Grid 12) := box27686_29_gram597_leftRows.map Grid.ofRows
private theorem box27686_29_gram597_left_eq : splitChild? row27686Orientation.signs box27686_29_gram597_run0 0 0 1 7 (-110181626286790) false = box27686_29_gram597_left := by decide +kernel

private def box27686_29_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram597_run0 0 0 1 7 (-110181626286790) true).map Grid.toRows)
private def box27686_29_gram597_right : Option (Grid 12) := box27686_29_gram597_rightRows.map Grid.ofRows
private theorem box27686_29_gram597_right_eq : splitChild? row27686Orientation.signs box27686_29_gram597_run0 0 0 1 7 (-110181626286790) true = box27686_29_gram597_right := by decide +kernel

private def box27686_29_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram597_left.bind (run row27686Orientation.signs 20 0xa094a08480a3a983807384718741a341a094a084817487a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram598_run0 : Option (Grid 12) := box27686_29_gram598_run0Rows.map Grid.ofRows
private theorem box27686_29_gram598_run0_eq : (box27686_29_gram597_left.bind (run row27686Orientation.signs 20 0xa094a08480a3a983807384718741a341a094a084817487a380a38493a983a073a471a37143717031)) = box27686_29_gram598_run0 := by decide +kernel

private theorem box27686_29_gram598_run : box27686_29_gram597_left.bind (run row27686Orientation.signs 20 0xa094a08480a3a983807384718741a341a094a084817487a380a38493a983a073a471a37143717031) = box27686_29_gram598_run0 :=
  box27686_29_gram598_run0_eq

def box27686_29_gram598 : Tree 12 := .close 20 0xa094a08480a3a983807384718741a341a094a084817487a380a38493a983a073a471a37143717031
private theorem box27686_29_gram598_checked : box27686_29_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram598_run (by decide +kernel)

private def box27686_29_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram597_right.bind (run row27686Orientation.signs 30 0x85b995b89873b57395738573b78185719740b398b198b79498a397a387a38793b193a9839873917381735371a3414031a94087a375a1a471a3714371))).map Grid.toRows)
private def box27686_29_gram599_run0 : Option (Grid 12) := box27686_29_gram599_run0Rows.map Grid.ofRows
private theorem box27686_29_gram599_run0_eq : (box27686_29_gram597_right.bind (run row27686Orientation.signs 30 0x85b995b89873b57395738573b78185719740b398b198b79498a397a387a38793b193a9839873917381735371a3414031a94087a375a1a471a3714371)) = box27686_29_gram599_run0 := by decide +kernel

private theorem box27686_29_gram599_run : box27686_29_gram597_right.bind (run row27686Orientation.signs 30 0x85b995b89873b57395738573b78185719740b398b198b79498a397a387a38793b193a9839873917381735371a3414031a94087a375a1a471a3714371) = box27686_29_gram599_run0 :=
  box27686_29_gram599_run0_eq

def box27686_29_gram599 : Tree 12 := .close 30 0x85b995b89873b57395738573b78185719740b398b198b79498a397a387a38793b193a9839873917381735371a3414031a94087a375a1a471a3714371
private theorem box27686_29_gram599_checked : box27686_29_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram597_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram599_run (by decide +kernel)

def box27686_29_gram597 : Tree 12 := .split 8 0xb3989873974097a387a390a3a3717031 1 7 (-110181626286790) box27686_29_gram598 box27686_29_gram599
private theorem box27686_29_gram597_checked : box27686_29_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram597_run box27686_29_gram597_left_eq box27686_29_gram597_right_eq box27686_29_gram598_checked box27686_29_gram599_checked

def box27686_29_gram595 : Tree 12 := .split 13 0x98408041a9408493a9839840847187a380a38493a341a041a471 3 7 (-34813508160812) box27686_29_gram596 box27686_29_gram597
private theorem box27686_29_gram595_checked : box27686_29_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram594_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram595_run box27686_29_gram595_left_eq box27686_29_gram595_right_eq box27686_29_gram596_checked box27686_29_gram597_checked

private def box27686_29_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram594_right.bind (run row27686Orientation.signs 7 0x8091847187a38493a041a471a371))).map Grid.toRows)
private def box27686_29_gram600_run0 : Option (Grid 12) := box27686_29_gram600_run0Rows.map Grid.ofRows
private theorem box27686_29_gram600_run0_eq : (box27686_29_gram594_right.bind (run row27686Orientation.signs 7 0x8091847187a38493a041a471a371)) = box27686_29_gram600_run0 := by decide +kernel

private theorem box27686_29_gram600_run : box27686_29_gram594_right.bind (run row27686Orientation.signs 7 0x8091847187a38493a041a471a371) = box27686_29_gram600_run0 :=
  box27686_29_gram600_run0_eq

private def box27686_29_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram600_run0 0 0 3 7 (-34813508160812) false).map Grid.toRows)
private def box27686_29_gram600_left : Option (Grid 12) := box27686_29_gram600_leftRows.map Grid.ofRows
private theorem box27686_29_gram600_left_eq : splitChild? row27686Orientation.signs box27686_29_gram600_run0 0 0 3 7 (-34813508160812) false = box27686_29_gram600_left := by decide +kernel

private def box27686_29_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram600_run0 0 0 3 7 (-34813508160812) true).map Grid.toRows)
private def box27686_29_gram600_right : Option (Grid 12) := box27686_29_gram600_rightRows.map Grid.ofRows
private theorem box27686_29_gram600_right_eq : splitChild? row27686Orientation.signs box27686_29_gram600_run0 0 0 3 7 (-34813508160812) true = box27686_29_gram600_right := by decide +kernel

private def box27686_29_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram600_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_29_gram601_run0 : Option (Grid 12) := box27686_29_gram601_run0Rows.map Grid.ofRows
private theorem box27686_29_gram601_run0_eq : (box27686_29_gram600_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_29_gram601_run0 := by decide +kernel

private theorem box27686_29_gram601_run : box27686_29_gram600_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_29_gram601_run0 :=
  box27686_29_gram601_run0_eq

def box27686_29_gram601 : Tree 12 := .close 3 0x417371434371
private theorem box27686_29_gram601_checked : box27686_29_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram601_run (by decide +kernel)

private def box27686_29_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram600_right.bind (run row27686Orientation.signs 7 0x8793974091409731984080a37031))).map Grid.toRows)
private def box27686_29_gram602_run0 : Option (Grid 12) := box27686_29_gram602_run0Rows.map Grid.ofRows
private theorem box27686_29_gram602_run0_eq : (box27686_29_gram600_right.bind (run row27686Orientation.signs 7 0x8793974091409731984080a37031)) = box27686_29_gram602_run0 := by decide +kernel

private theorem box27686_29_gram602_run : box27686_29_gram600_right.bind (run row27686Orientation.signs 7 0x8793974091409731984080a37031) = box27686_29_gram602_run0 :=
  box27686_29_gram602_run0_eq

private def box27686_29_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram602_run0 0 0 1 7 (-110181626286790) false).map Grid.toRows)
private def box27686_29_gram602_left : Option (Grid 12) := box27686_29_gram602_leftRows.map Grid.ofRows
private theorem box27686_29_gram602_left_eq : splitChild? row27686Orientation.signs box27686_29_gram602_run0 0 0 1 7 (-110181626286790) false = box27686_29_gram602_left := by decide +kernel

private def box27686_29_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram602_run0 0 0 1 7 (-110181626286790) true).map Grid.toRows)
private def box27686_29_gram602_right : Option (Grid 12) := box27686_29_gram602_rightRows.map Grid.ofRows
private theorem box27686_29_gram602_right_eq : splitChild? row27686Orientation.signs box27686_29_gram602_run0 0 0 1 7 (-110181626286790) true = box27686_29_gram602_right := by decide +kernel

private def box27686_29_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram602_left.bind (run row27686Orientation.signs 32 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8b375ba83b783a94097409140b3a9b398b79497a387a390a38793a98398735371a341a0414031a940974087a3a983a0739143904375a1a471a371437197317031))).map Grid.toRows)
private def box27686_29_gram603_run0 : Option (Grid 12) := box27686_29_gram603_run0Rows.map Grid.ofRows
private theorem box27686_29_gram603_run0_eq : (box27686_29_gram602_left.bind (run row27686Orientation.signs 32 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8b375ba83b783a94097409140b3a9b398b79497a387a390a38793a98398735371a341a0414031a940974087a3a983a0739143904375a1a471a371437197317031)) = box27686_29_gram603_run0 := by decide +kernel

private def box27686_29_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram603_run0.bind (run row27686Orientation.signs 10 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8))).map Grid.toRows)
private def box27686_29_gram603_run32 : Option (Grid 12) := box27686_29_gram603_run32Rows.map Grid.ofRows
private theorem box27686_29_gram603_run32_eq : (box27686_29_gram603_run0.bind (run row27686Orientation.signs 10 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8)) = box27686_29_gram603_run32 := by decide +kernel

private theorem box27686_29_gram603_run : box27686_29_gram602_left.bind (run row27686Orientation.signs 42 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8b375ba83b783a94097409140b3a9b398b79497a387a390a38793a98398735371a341a0414031a940974087a3a983a0739143904375a1a471a371437197317031) = box27686_29_gram603_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8b375ba83b783a94097409140b3a9b398b79497a387a390a38793a98398735371a341a0414031a940974087a3a983a0739143904375a1a471a371437197317031 box27686_29_gram603_run0_eq (box27686_29_gram603_run32_eq)

def box27686_29_gram603 : Tree 12 := .close 42 0xb753b791b1a5b7a3ba93b793b193b573b3a9b7a8b375ba83b783a94097409140b3a9b398b79497a387a390a38793a98398735371a341a0414031a940974087a3a983a0739143904375a1a471a371437197317031
private theorem box27686_29_gram603_checked : box27686_29_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram602_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram603_run (by decide +kernel)

private def box27686_29_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram602_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b7948793b1939873973192a097409140b39887a392a3a9839873a27392735273917390435371a34140313270a940974087a3a98375a1a471a371437197317031))).map Grid.toRows)
private def box27686_29_gram604_run0 : Option (Grid 12) := box27686_29_gram604_run0Rows.map Grid.ofRows
private theorem box27686_29_gram604_run0_eq : (box27686_29_gram602_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b7948793b1939873973192a097409140b39887a392a3a9839873a27392735273917390435371a34140313270a940974087a3a98375a1a471a371437197317031)) = box27686_29_gram604_run0 := by decide +kernel

private def box27686_29_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram604_run0.bind (run row27686Orientation.signs 17 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198))).map Grid.toRows)
private def box27686_29_gram604_run32 : Option (Grid 12) := box27686_29_gram604_run32Rows.map Grid.ofRows
private theorem box27686_29_gram604_run32_eq : (box27686_29_gram604_run0.bind (run row27686Orientation.signs 17 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198)) = box27686_29_gram604_run32 := by decide +kernel

private theorem box27686_29_gram604_run : box27686_29_gram602_right.bind (run row27686Orientation.signs 49 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b7948793b1939873973192a097409140b39887a392a3a9839873a27392735273917390435371a34140313270a940974087a3a98375a1a471a371437197317031) = box27686_29_gram604_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b7948793b1939873973192a097409140b39887a392a3a9839873a27392735273917390435371a34140313270a940974087a3a98375a1a471a371437197317031 box27686_29_gram604_run0_eq (box27686_29_gram604_run32_eq)

def box27686_29_gram604 : Tree 12 := .close 49 0x43b9b375b793b375b793b792b352b265b573b792b7a8b265b573ba81b781b398b198b7948793b1939873973192a097409140b39887a392a3a9839873a27392735273917390435371a34140313270a940974087a3a98375a1a471a371437197317031
private theorem box27686_29_gram604_checked : box27686_29_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram602_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram604_run (by decide +kernel)

def box27686_29_gram602 : Tree 12 := .split 7 0x8793974091409731984080a37031 1 7 (-110181626286790) box27686_29_gram603 box27686_29_gram604
private theorem box27686_29_gram602_checked : box27686_29_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram602_run box27686_29_gram602_left_eq box27686_29_gram602_right_eq box27686_29_gram603_checked box27686_29_gram604_checked

def box27686_29_gram600 : Tree 12 := .split 7 0x8091847187a38493a041a471a371 3 7 (-34813508160812) box27686_29_gram601 box27686_29_gram602
private theorem box27686_29_gram600_checked : box27686_29_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram594_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram600_run box27686_29_gram600_left_eq box27686_29_gram600_right_eq box27686_29_gram601_checked box27686_29_gram602_checked

def box27686_29_gram594 : Tree 12 := .split 6 0x98314031a073914343717341 1 10 (129216622418996) box27686_29_gram595 box27686_29_gram600
private theorem box27686_29_gram594_checked : box27686_29_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram593_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram594_run box27686_29_gram594_left_eq box27686_29_gram594_right_eq box27686_29_gram595_checked box27686_29_gram600_checked

private def box27686_29_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram593_right.bind (run row27686Orientation.signs 7 0x9831503140319143537143717341))).map Grid.toRows)
private def box27686_29_gram605_run0 : Option (Grid 12) := box27686_29_gram605_run0Rows.map Grid.ofRows
private theorem box27686_29_gram605_run0_eq : (box27686_29_gram593_right.bind (run row27686Orientation.signs 7 0x9831503140319143537143717341)) = box27686_29_gram605_run0 := by decide +kernel

private theorem box27686_29_gram605_run : box27686_29_gram593_right.bind (run row27686Orientation.signs 7 0x9831503140319143537143717341) = box27686_29_gram605_run0 :=
  box27686_29_gram605_run0_eq

private def box27686_29_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram605_run0 0 0 3 7 (-35792630975661) false).map Grid.toRows)
private def box27686_29_gram605_left : Option (Grid 12) := box27686_29_gram605_leftRows.map Grid.ofRows
private theorem box27686_29_gram605_left_eq : splitChild? row27686Orientation.signs box27686_29_gram605_run0 0 0 3 7 (-35792630975661) false = box27686_29_gram605_left := by decide +kernel

private def box27686_29_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram605_run0 0 0 3 7 (-35792630975661) true).map Grid.toRows)
private def box27686_29_gram605_right : Option (Grid 12) := box27686_29_gram605_rightRows.map Grid.ofRows
private theorem box27686_29_gram605_right_eq : splitChild? row27686Orientation.signs box27686_29_gram605_run0 0 0 3 7 (-35792630975661) true = box27686_29_gram605_right := by decide +kernel

private def box27686_29_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram605_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_29_gram606_run0 : Option (Grid 12) := box27686_29_gram606_run0Rows.map Grid.ofRows
private theorem box27686_29_gram606_run0_eq : (box27686_29_gram605_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_29_gram606_run0 := by decide +kernel

private theorem box27686_29_gram606_run : box27686_29_gram605_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_29_gram606_run0 :=
  box27686_29_gram606_run0_eq

def box27686_29_gram606 : Tree 12 := .close 1 0x3174
private theorem box27686_29_gram606_checked : box27686_29_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram605_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram606_run (by decide +kernel)

private def box27686_29_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram605_right.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
private def box27686_29_gram607_run0 : Option (Grid 12) := box27686_29_gram607_run0Rows.map Grid.ofRows
private theorem box27686_29_gram607_run0_eq : (box27686_29_gram605_right.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_29_gram607_run0 := by decide +kernel

private theorem box27686_29_gram607_run : box27686_29_gram605_right.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_29_gram607_run0 :=
  box27686_29_gram607_run0_eq

private def box27686_29_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram607_run0 0 0 1 10 (129216622418996) false).map Grid.toRows)
private def box27686_29_gram607_left : Option (Grid 12) := box27686_29_gram607_leftRows.map Grid.ofRows
private theorem box27686_29_gram607_left_eq : splitChild? row27686Orientation.signs box27686_29_gram607_run0 0 0 1 10 (129216622418996) false = box27686_29_gram607_left := by decide +kernel

private def box27686_29_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram607_run0 0 0 1 10 (129216622418996) true).map Grid.toRows)
private def box27686_29_gram607_right : Option (Grid 12) := box27686_29_gram607_rightRows.map Grid.ofRows
private theorem box27686_29_gram607_right_eq : splitChild? row27686Orientation.signs box27686_29_gram607_run0 0 0 1 10 (129216622418996) true = box27686_29_gram607_right := by decide +kernel

private theorem box27686_29_gram608_run : box27686_29_gram607_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram607_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram607_left

private def box27686_29_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram607_left 0 0 1 7 (-91888332454024) false).map Grid.toRows)
private def box27686_29_gram608_left : Option (Grid 12) := box27686_29_gram608_leftRows.map Grid.ofRows
private theorem box27686_29_gram608_left_eq : splitChild? row27686Orientation.signs box27686_29_gram607_left 0 0 1 7 (-91888332454024) false = box27686_29_gram608_left := by decide +kernel

private def box27686_29_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram607_left 0 0 1 7 (-91888332454024) true).map Grid.toRows)
private def box27686_29_gram608_right : Option (Grid 12) := box27686_29_gram608_rightRows.map Grid.ofRows
private theorem box27686_29_gram608_right_eq : splitChild? row27686Orientation.signs box27686_29_gram607_left 0 0 1 7 (-91888332454024) true = box27686_29_gram608_right := by decide +kernel

private def box27686_29_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram608_left.bind (run row27686Orientation.signs 32 0x96a1a675b7837632b39861a5b79487939873a65363529731a940632087a3a98352739173605298715371a34132709740914087a392735273a0735073904375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_29_gram609_run0 : Option (Grid 12) := box27686_29_gram609_run0Rows.map Grid.ofRows
private theorem box27686_29_gram609_run0_eq : (box27686_29_gram608_left.bind (run row27686Orientation.signs 32 0x96a1a675b7837632b39861a5b79487939873a65363529731a940632087a3a98352739173605298715371a34132709740914087a392735273a0735073904375a1a471a3715371437197417031)) = box27686_29_gram609_run0 := by decide +kernel

private def box27686_29_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram609_run0.bind (run row27686Orientation.signs 6 0x96a1a675b7837632b39861a5))).map Grid.toRows)
private def box27686_29_gram609_run32 : Option (Grid 12) := box27686_29_gram609_run32Rows.map Grid.ofRows
private theorem box27686_29_gram609_run32_eq : (box27686_29_gram609_run0.bind (run row27686Orientation.signs 6 0x96a1a675b7837632b39861a5)) = box27686_29_gram609_run32 := by decide +kernel

private theorem box27686_29_gram609_run : box27686_29_gram608_left.bind (run row27686Orientation.signs 38 0x96a1a675b7837632b39861a5b79487939873a65363529731a940632087a3a98352739173605298715371a34132709740914087a392735273a0735073904375a1a471a3715371437197417031) = box27686_29_gram609_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96a1a675b7837632b39861a5b79487939873a65363529731a940632087a3a98352739173605298715371a34132709740914087a392735273a0735073904375a1a471a3715371437197417031 box27686_29_gram609_run0_eq (box27686_29_gram609_run32_eq)

private def box27686_29_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram609_run32 0 0 3 7 (-30699013180013) false).map Grid.toRows)
private def box27686_29_gram609_left : Option (Grid 12) := box27686_29_gram609_leftRows.map Grid.ofRows
private theorem box27686_29_gram609_left_eq : splitChild? row27686Orientation.signs box27686_29_gram609_run32 0 0 3 7 (-30699013180013) false = box27686_29_gram609_left := by decide +kernel

private def box27686_29_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram609_run32 0 0 3 7 (-30699013180013) true).map Grid.toRows)
private def box27686_29_gram609_right : Option (Grid 12) := box27686_29_gram609_rightRows.map Grid.ofRows
private theorem box27686_29_gram609_right_eq : splitChild? row27686Orientation.signs box27686_29_gram609_run32 0 0 3 7 (-30699013180013) true = box27686_29_gram609_right := by decide +kernel

private def box27686_29_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram609_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_29_gram610_run0 : Option (Grid 12) := box27686_29_gram610_run0Rows.map Grid.ofRows
private theorem box27686_29_gram610_run0_eq : (box27686_29_gram609_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_29_gram610_run0 := by decide +kernel

private theorem box27686_29_gram610_run : box27686_29_gram609_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_29_gram610_run0 :=
  box27686_29_gram610_run0_eq

def box27686_29_gram610 : Tree 12 := .close 2 0x31744371
private theorem box27686_29_gram610_checked : box27686_29_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram609_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram610_run (by decide +kernel)

private def box27686_29_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram609_right.bind (run row27686Orientation.signs 31 0x805185b9b59895b698739673b57395738573b79276926352857132709740b398b26597a387a396a392a38793a9839873b573a2735273a371637170313270))).map Grid.toRows)
private def box27686_29_gram611_run0 : Option (Grid 12) := box27686_29_gram611_run0Rows.map Grid.ofRows
private theorem box27686_29_gram611_run0_eq : (box27686_29_gram609_right.bind (run row27686Orientation.signs 31 0x805185b9b59895b698739673b57395738573b79276926352857132709740b398b26597a387a396a392a38793a9839873b573a2735273a371637170313270)) = box27686_29_gram611_run0 := by decide +kernel

private theorem box27686_29_gram611_run : box27686_29_gram609_right.bind (run row27686Orientation.signs 31 0x805185b9b59895b698739673b57395738573b79276926352857132709740b398b26597a387a396a392a38793a9839873b573a2735273a371637170313270) = box27686_29_gram611_run0 :=
  box27686_29_gram611_run0_eq

def box27686_29_gram611 : Tree 12 := .close 31 0x805185b9b59895b698739673b57395738573b79276926352857132709740b398b26597a387a396a392a38793a9839873b573a2735273a371637170313270
private theorem box27686_29_gram611_checked : box27686_29_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram609_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram611_run (by decide +kernel)

def box27686_29_gram609 : Tree 12 := .split 38 0x96a1a675b7837632b39861a5b79487939873a65363529731a940632087a3a98352739173605298715371a34132709740914087a392735273a0735073904375a1a471a3715371437197417031 3 7 (-30699013180013) box27686_29_gram610 box27686_29_gram611
private theorem box27686_29_gram609_checked : box27686_29_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram609_run box27686_29_gram609_left_eq box27686_29_gram609_right_eq box27686_29_gram610_checked box27686_29_gram611_checked

private def box27686_29_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram608_right.bind (run row27686Orientation.signs 32 0x21736352213032105273217321303210504197315031a940984097402130632080a32173904360528471547153719741a04140313270914087a38493a9835273a07387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram612_run0 : Option (Grid 12) := box27686_29_gram612_run0Rows.map Grid.ofRows
private theorem box27686_29_gram612_run0_eq : (box27686_29_gram608_right.bind (run row27686Orientation.signs 32 0x21736352213032105273217321303210504197315031a940984097402130632080a32173904360528471547153719741a04140313270914087a38493a9835273a07387a175a1a471a37143717031)) = box27686_29_gram612_run0 := by decide +kernel

private def box27686_29_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram612_run0.bind (run row27686Orientation.signs 7 0x2173635221303210527321732130))).map Grid.toRows)
private def box27686_29_gram612_run32 : Option (Grid 12) := box27686_29_gram612_run32Rows.map Grid.ofRows
private theorem box27686_29_gram612_run32_eq : (box27686_29_gram612_run0.bind (run row27686Orientation.signs 7 0x2173635221303210527321732130)) = box27686_29_gram612_run32 := by decide +kernel

private theorem box27686_29_gram612_run : box27686_29_gram608_right.bind (run row27686Orientation.signs 39 0x21736352213032105273217321303210504197315031a940984097402130632080a32173904360528471547153719741a04140313270914087a38493a9835273a07387a175a1a471a37143717031) = box27686_29_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21736352213032105273217321303210504197315031a940984097402130632080a32173904360528471547153719741a04140313270914087a38493a9835273a07387a175a1a471a37143717031 box27686_29_gram612_run0_eq (box27686_29_gram612_run32_eq)

private def box27686_29_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram612_run32 0 0 3 7 (-30699013180013) false).map Grid.toRows)
private def box27686_29_gram612_left : Option (Grid 12) := box27686_29_gram612_leftRows.map Grid.ofRows
private theorem box27686_29_gram612_left_eq : splitChild? row27686Orientation.signs box27686_29_gram612_run32 0 0 3 7 (-30699013180013) false = box27686_29_gram612_left := by decide +kernel

private def box27686_29_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram612_run32 0 0 3 7 (-30699013180013) true).map Grid.toRows)
private def box27686_29_gram612_right : Option (Grid 12) := box27686_29_gram612_rightRows.map Grid.ofRows
private theorem box27686_29_gram612_right_eq : splitChild? row27686Orientation.signs box27686_29_gram612_run32 0 0 3 7 (-30699013180013) true = box27686_29_gram612_right := by decide +kernel

private def box27686_29_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram612_left.bind (run row27686Orientation.signs 32 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a653765390436352763263715371a0419731403132709650a94097409140961061a587a375a3a9835273a0735073a653954391439043635260527632a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram613_run0 : Option (Grid 12) := box27686_29_gram613_run0Rows.map Grid.ofRows
private theorem box27686_29_gram613_run0_eq : (box27686_29_gram612_left.bind (run row27686Orientation.signs 32 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a653765390436352763263715371a0419731403132709650a94097409140961061a587a375a3a9835273a0735073a653954391439043635260527632a3715371437170313270)) = box27686_29_gram613_run0 := by decide +kernel

private def box27686_29_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram613_run0.bind (run row27686Orientation.signs 32 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a65376539043))).map Grid.toRows)
private def box27686_29_gram613_run32 : Option (Grid 12) := box27686_29_gram613_run32Rows.map Grid.ofRows
private theorem box27686_29_gram613_run32_eq : (box27686_29_gram613_run0.bind (run row27686Orientation.signs 32 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a65376539043)) = box27686_29_gram613_run32 := by decide +kernel

private def box27686_29_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram613_run32.bind (run row27686Orientation.signs 10 0x7693967397539562965263527691321096b85296))).map Grid.toRows)
private def box27686_29_gram613_run64 : Option (Grid 12) := box27686_29_gram613_run64Rows.map Grid.ofRows
private theorem box27686_29_gram613_run64_eq : (box27686_29_gram613_run32.bind (run row27686Orientation.signs 10 0x7693967397539562965263527691321096b85296)) = box27686_29_gram613_run64 := by decide +kernel

private theorem box27686_29_gram613_run : box27686_29_gram612_left.bind (run row27686Orientation.signs 74 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a653765390436352763263715371a0419731403132709650a94097409140961061a587a375a3a9835273a0735073a653954391439043635260527632a3715371437170313270) = box27686_29_gram613_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a653765390436352763263715371a0419731403132709650a94097409140961061a587a375a3a9835273a0735073a653954391439043635260527632a3715371437170313270 box27686_29_gram613_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a65376539043 box27686_29_gram613_run32_eq (box27686_29_gram613_run64_eq))

def box27686_29_gram613 : Tree 12 := .close 74 0x7693967397539562965263527691321096b8529661a592a3a6939873967395732173a653765363528621a940974021309210321086b9529661a592a3987396739573a27392738273527391732173a653765390436352763263715371a0419731403132709650a94097409140961061a587a375a3a9835273a0735073a653954391439043635260527632a3715371437170313270
private theorem box27686_29_gram613_checked : box27686_29_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram613_run (by decide +kernel)

private def box27686_29_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram612_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a38793987395738273527381732173a6536352763263715371973196703270a94097409140a67587a375a390a38793a983987392735273a073765360527632a37170313210))).map Grid.toRows)
private def box27686_29_gram614_run0 : Option (Grid 12) := box27686_29_gram614_run0Rows.map Grid.ofRows
private theorem box27686_29_gram614_run0_eq : (box27686_29_gram612_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a38793987395738273527381732173a6536352763263715371973196703270a94097409140a67587a375a390a38793a983987392735273a073765360527632a37170313210)) = box27686_29_gram614_run0 := by decide +kernel

private def box27686_29_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram614_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a387939873))).map Grid.toRows)
private def box27686_29_gram614_run32 : Option (Grid 12) := box27686_29_gram614_run32Rows.map Grid.ofRows
private theorem box27686_29_gram614_run32_eq : (box27686_29_gram614_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a387939873)) = box27686_29_gram614_run32 := by decide +kernel

private theorem box27686_29_gram614_run : box27686_29_gram612_right.bind (run row27686Orientation.signs 61 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a38793987395738273527381732173a6536352763263715371973196703270a94097409140a67587a375a390a38793a983987392735273a073765360527632a37170313210) = box27686_29_gram614_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a38793987395738273527381732173a6536352763263715371973196703270a94097409140a67587a375a390a38793a983987392735273a073765360527632a37170313210 box27686_29_gram614_run0_eq (box27686_29_gram614_run32_eq)

def box27686_29_gram614 : Tree 12 := .close 61 0x63b8b39898b696a586a5a69395626352321086b996b8529692a396738573a2735273217376536352763263718621321086b961a596a38793987395738273527381732173a6536352763263715371973196703270a94097409140a67587a375a390a38793a983987392735273a073765360527632a37170313210
private theorem box27686_29_gram614_checked : box27686_29_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram614_run (by decide +kernel)

def box27686_29_gram612 : Tree 12 := .split 39 0x21736352213032105273217321303210504197315031a940984097402130632080a32173904360528471547153719741a04140313270914087a38493a9835273a07387a175a1a471a37143717031 3 7 (-30699013180013) box27686_29_gram613 box27686_29_gram614
private theorem box27686_29_gram612_checked : box27686_29_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram612_run box27686_29_gram612_left_eq box27686_29_gram612_right_eq box27686_29_gram613_checked box27686_29_gram614_checked

def box27686_29_gram608 : Tree 12 := .split 0 0x0 1 7 (-91888332454024) box27686_29_gram609 box27686_29_gram612
private theorem box27686_29_gram608_checked : box27686_29_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram608_run box27686_29_gram608_left_eq box27686_29_gram608_right_eq box27686_29_gram609_checked box27686_29_gram612_checked

private def box27686_29_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram607_right.bind (run row27686Orientation.signs 6 0x8493605287a3527375a1a371))).map Grid.toRows)
private def box27686_29_gram615_run0 : Option (Grid 12) := box27686_29_gram615_run0Rows.map Grid.ofRows
private theorem box27686_29_gram615_run0_eq : (box27686_29_gram607_right.bind (run row27686Orientation.signs 6 0x8493605287a3527375a1a371)) = box27686_29_gram615_run0 := by decide +kernel

private theorem box27686_29_gram615_run : box27686_29_gram607_right.bind (run row27686Orientation.signs 6 0x8493605287a3527375a1a371) = box27686_29_gram615_run0 :=
  box27686_29_gram615_run0_eq

private def box27686_29_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram615_run0 0 0 1 7 (-91888332454024) false).map Grid.toRows)
private def box27686_29_gram615_left : Option (Grid 12) := box27686_29_gram615_leftRows.map Grid.ofRows
private theorem box27686_29_gram615_left_eq : splitChild? row27686Orientation.signs box27686_29_gram615_run0 0 0 1 7 (-91888332454024) false = box27686_29_gram615_left := by decide +kernel

private def box27686_29_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram615_run0 0 0 1 7 (-91888332454024) true).map Grid.toRows)
private def box27686_29_gram615_right : Option (Grid 12) := box27686_29_gram615_rightRows.map Grid.ofRows
private theorem box27686_29_gram615_right_eq : splitChild? row27686Orientation.signs box27686_29_gram615_run0 0 0 1 7 (-91888332454024) true = box27686_29_gram615_right := by decide +kernel

private def box27686_29_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram615_left.bind (run row27686Orientation.signs 17 0x6320b794904360529871a0419731503140319740914075a1a4715371437197417031))).map Grid.toRows)
private def box27686_29_gram616_run0 : Option (Grid 12) := box27686_29_gram616_run0Rows.map Grid.ofRows
private theorem box27686_29_gram616_run0_eq : (box27686_29_gram615_left.bind (run row27686Orientation.signs 17 0x6320b794904360529871a0419731503140319740914075a1a4715371437197417031)) = box27686_29_gram616_run0 := by decide +kernel

private theorem box27686_29_gram616_run : box27686_29_gram615_left.bind (run row27686Orientation.signs 17 0x6320b794904360529871a0419731503140319740914075a1a4715371437197417031) = box27686_29_gram616_run0 :=
  box27686_29_gram616_run0_eq

private def box27686_29_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram616_run0 0 0 3 7 (-30699013180013) false).map Grid.toRows)
private def box27686_29_gram616_left : Option (Grid 12) := box27686_29_gram616_leftRows.map Grid.ofRows
private theorem box27686_29_gram616_left_eq : splitChild? row27686Orientation.signs box27686_29_gram616_run0 0 0 3 7 (-30699013180013) false = box27686_29_gram616_left := by decide +kernel

private def box27686_29_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram616_run0 0 0 3 7 (-30699013180013) true).map Grid.toRows)
private def box27686_29_gram616_right : Option (Grid 12) := box27686_29_gram616_rightRows.map Grid.ofRows
private theorem box27686_29_gram616_right_eq : splitChild? row27686Orientation.signs box27686_29_gram616_run0 0 0 3 7 (-30699013180013) true = box27686_29_gram616_right := by decide +kernel

private def box27686_29_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram616_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_29_gram617_run0 : Option (Grid 12) := box27686_29_gram617_run0Rows.map Grid.ofRows
private theorem box27686_29_gram617_run0_eq : (box27686_29_gram616_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_29_gram617_run0 := by decide +kernel

private theorem box27686_29_gram617_run : box27686_29_gram616_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_29_gram617_run0 :=
  box27686_29_gram617_run0_eq

def box27686_29_gram617 : Tree 12 := .close 2 0x31744371
private theorem box27686_29_gram617_checked : box27686_29_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram617_run (by decide +kernel)

private def box27686_29_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram616_right.bind (run row27686Orientation.signs 32 0x926592739753965295b652969673b573962163219610b39861a592a3b78398739573a2739273527391732173a6537653635260523270a9409740b39887a3879398735273a073a371637170313270))).map Grid.toRows)
private def box27686_29_gram618_run0 : Option (Grid 12) := box27686_29_gram618_run0Rows.map Grid.ofRows
private theorem box27686_29_gram618_run0_eq : (box27686_29_gram616_right.bind (run row27686Orientation.signs 32 0x926592739753965295b652969673b573962163219610b39861a592a3b78398739573a2739273527391732173a6537653635260523270a9409740b39887a3879398735273a073a371637170313270)) = box27686_29_gram618_run0 := by decide +kernel

private def box27686_29_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram618_run0.bind (run row27686Orientation.signs 7 0x926592739753965295b652969673))).map Grid.toRows)
private def box27686_29_gram618_run32 : Option (Grid 12) := box27686_29_gram618_run32Rows.map Grid.ofRows
private theorem box27686_29_gram618_run32_eq : (box27686_29_gram618_run0.bind (run row27686Orientation.signs 7 0x926592739753965295b652969673)) = box27686_29_gram618_run32 := by decide +kernel

private theorem box27686_29_gram618_run : box27686_29_gram616_right.bind (run row27686Orientation.signs 39 0x926592739753965295b652969673b573962163219610b39861a592a3b78398739573a2739273527391732173a6537653635260523270a9409740b39887a3879398735273a073a371637170313270) = box27686_29_gram618_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x926592739753965295b652969673b573962163219610b39861a592a3b78398739573a2739273527391732173a6537653635260523270a9409740b39887a3879398735273a073a371637170313270 box27686_29_gram618_run0_eq (box27686_29_gram618_run32_eq)

def box27686_29_gram618 : Tree 12 := .close 39 0x926592739753965295b652969673b573962163219610b39861a592a3b78398739573a2739273527391732173a6537653635260523270a9409740b39887a3879398735273a073a371637170313270
private theorem box27686_29_gram618_checked : box27686_29_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram616_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram618_run (by decide +kernel)

def box27686_29_gram616 : Tree 12 := .split 17 0x6320b794904360529871a0419731503140319740914075a1a4715371437197417031 3 7 (-30699013180013) box27686_29_gram617 box27686_29_gram618
private theorem box27686_29_gram616_checked : box27686_29_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram616_run box27686_29_gram616_left_eq box27686_29_gram616_right_eq box27686_29_gram617_checked box27686_29_gram618_checked

private def box27686_29_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram615_right.bind (run row27686Orientation.signs 32 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a6536352605232a0a94097402130a2739273527390439741a04150414031327098406320321087a32173a0738073914387a175a1a47184715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram619_run0 : Option (Grid 12) := box27686_29_gram619_run0Rows.map Grid.ofRows
private theorem box27686_29_gram619_run0_eq : (box27686_29_gram615_right.bind (run row27686Orientation.signs 32 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a6536352605232a0a94097402130a2739273527390439741a04150414031327098406320321087a32173a0738073914387a175a1a47184715471a371537143717031)) = box27686_29_gram619_run0 := by decide +kernel

private def box27686_29_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram619_run0.bind (run row27686Orientation.signs 27 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a653))).map Grid.toRows)
private def box27686_29_gram619_run32 : Option (Grid 12) := box27686_29_gram619_run32Rows.map Grid.ofRows
private theorem box27686_29_gram619_run32_eq : (box27686_29_gram619_run0.bind (run row27686Orientation.signs 27 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a653)) = box27686_29_gram619_run32 := by decide +kernel

private theorem box27686_29_gram619_run : box27686_29_gram615_right.bind (run row27686Orientation.signs 59 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a6536352605232a0a94097402130a2739273527390439741a04150414031327098406320321087a32173a0738073914387a175a1a47184715471a371537143717031) = box27686_29_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a6536352605232a0a94097402130a2739273527390439741a04150414031327098406320321087a32173a0738073914387a175a1a47184715471a371537143717031 box27686_29_gram619_run0_eq (box27686_29_gram619_run32_eq)

private def box27686_29_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram619_run32 0 0 3 7 (-30699013180013) false).map Grid.toRows)
private def box27686_29_gram619_left : Option (Grid 12) := box27686_29_gram619_leftRows.map Grid.ofRows
private theorem box27686_29_gram619_left_eq : splitChild? row27686Orientation.signs box27686_29_gram619_run32 0 0 3 7 (-30699013180013) false = box27686_29_gram619_left := by decide +kernel

private def box27686_29_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram619_run32 0 0 3 7 (-30699013180013) true).map Grid.toRows)
private def box27686_29_gram619_right : Option (Grid 12) := box27686_29_gram619_rightRows.map Grid.ofRows
private theorem box27686_29_gram619_right_eq : splitChild? row27686Orientation.signs box27686_29_gram619_run32 0 0 3 7 (-30699013180013) true = box27686_29_gram619_right := by decide +kernel

private def box27686_29_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram619_left.bind (run row27686Orientation.signs 32 0x619060a996b898b696a586a561a5a675a693987395738573917390436352605276325371a04197315031403132a0a9409740914086b9529687a396a375a392a398739573a2735273a073a65390436352a371637153714371973170313270))).map Grid.toRows)
private def box27686_29_gram620_run0 : Option (Grid 12) := box27686_29_gram620_run0Rows.map Grid.ofRows
private theorem box27686_29_gram620_run0_eq : (box27686_29_gram619_left.bind (run row27686Orientation.signs 32 0x619060a996b898b696a586a561a5a675a693987395738573917390436352605276325371a04197315031403132a0a9409740914086b9529687a396a375a392a398739573a2735273a073a65390436352a371637153714371973170313270)) = box27686_29_gram620_run0 := by decide +kernel

private def box27686_29_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram620_run0.bind (run row27686Orientation.signs 15 0x619060a996b898b696a586a561a5a675a693987395738573917390436352))).map Grid.toRows)
private def box27686_29_gram620_run32 : Option (Grid 12) := box27686_29_gram620_run32Rows.map Grid.ofRows
private theorem box27686_29_gram620_run32_eq : (box27686_29_gram620_run0.bind (run row27686Orientation.signs 15 0x619060a996b898b696a586a561a5a675a693987395738573917390436352)) = box27686_29_gram620_run32 := by decide +kernel

private theorem box27686_29_gram620_run : box27686_29_gram619_left.bind (run row27686Orientation.signs 47 0x619060a996b898b696a586a561a5a675a693987395738573917390436352605276325371a04197315031403132a0a9409740914086b9529687a396a375a392a398739573a2735273a073a65390436352a371637153714371973170313270) = box27686_29_gram620_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x619060a996b898b696a586a561a5a675a693987395738573917390436352605276325371a04197315031403132a0a9409740914086b9529687a396a375a392a398739573a2735273a073a65390436352a371637153714371973170313270 box27686_29_gram620_run0_eq (box27686_29_gram620_run32_eq)

def box27686_29_gram620 : Tree 12 := .close 47 0x619060a996b898b696a586a561a5a675a693987395738573917390436352605276325371a04197315031403132a0a9409740914086b9529687a396a375a392a398739573a2735273a073a65390436352a371637153714371973170313270
private theorem box27686_29_gram620_checked : box27686_29_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram619_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram620_run (by decide +kernel)

private def box27686_29_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram619_right.bind (run row27686Orientation.signs 32 0x926592a3a2735273a953956296523210529692a396739573a2735273217376536352763297313270a9409740529696a392a390a39573a2735273a073a37163717031))).map Grid.toRows)
private def box27686_29_gram621_run0 : Option (Grid 12) := box27686_29_gram621_run0Rows.map Grid.ofRows
private theorem box27686_29_gram621_run0_eq : (box27686_29_gram619_right.bind (run row27686Orientation.signs 32 0x926592a3a2735273a953956296523210529692a396739573a2735273217376536352763297313270a9409740529696a392a390a39573a2735273a073a37163717031)) = box27686_29_gram621_run0 := by decide +kernel

private def box27686_29_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram621_run0.bind (run row27686Orientation.signs 1 0x9265))).map Grid.toRows)
private def box27686_29_gram621_run32 : Option (Grid 12) := box27686_29_gram621_run32Rows.map Grid.ofRows
private theorem box27686_29_gram621_run32_eq : (box27686_29_gram621_run0.bind (run row27686Orientation.signs 1 0x9265)) = box27686_29_gram621_run32 := by decide +kernel

private theorem box27686_29_gram621_run : box27686_29_gram619_right.bind (run row27686Orientation.signs 33 0x926592a3a2735273a953956296523210529692a396739573a2735273217376536352763297313270a9409740529696a392a390a39573a2735273a073a37163717031) = box27686_29_gram621_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x926592a3a2735273a953956296523210529692a396739573a2735273217376536352763297313270a9409740529696a392a390a39573a2735273a073a37163717031 box27686_29_gram621_run0_eq (box27686_29_gram621_run32_eq)

def box27686_29_gram621 : Tree 12 := .close 33 0x926592a3a2735273a953956296523210529692a396739573a2735273217376536352763297313270a9409740529696a392a390a39573a2735273a073a37163717031
private theorem box27686_29_gram621_checked : box27686_29_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram619_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram621_run (by decide +kernel)

def box27686_29_gram619 : Tree 12 := .split 59 0xa675527376323210217363522130321052732173a94091402130321090a32173a9402130321090a3217321309610321061a52173a6536352605232a0a94097402130a2739273527390439741a04150414031327098406320321087a32173a0738073914387a175a1a47184715471a371537143717031 3 7 (-30699013180013) box27686_29_gram620 box27686_29_gram621
private theorem box27686_29_gram619_checked : box27686_29_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram619_run box27686_29_gram619_left_eq box27686_29_gram619_right_eq box27686_29_gram620_checked box27686_29_gram621_checked

def box27686_29_gram615 : Tree 12 := .split 6 0x8493605287a3527375a1a371 1 7 (-91888332454024) box27686_29_gram616 box27686_29_gram619
private theorem box27686_29_gram615_checked : box27686_29_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram615_run box27686_29_gram615_left_eq box27686_29_gram615_right_eq box27686_29_gram616_checked box27686_29_gram619_checked

def box27686_29_gram607 : Tree 12 := .split 3 0x213032707031 1 10 (129216622418996) box27686_29_gram608 box27686_29_gram615
private theorem box27686_29_gram607_checked : box27686_29_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram607_run box27686_29_gram607_left_eq box27686_29_gram607_right_eq box27686_29_gram608_checked box27686_29_gram615_checked

def box27686_29_gram605 : Tree 12 := .split 7 0x9831503140319143537143717341 3 7 (-35792630975661) box27686_29_gram606 box27686_29_gram607
private theorem box27686_29_gram605_checked : box27686_29_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram593_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram605_run box27686_29_gram605_left_eq box27686_29_gram605_right_eq box27686_29_gram606_checked box27686_29_gram607_checked

def box27686_29_gram593 : Tree 12 := .split 0 0x0 1 7 (-101034979370407) box27686_29_gram594 box27686_29_gram605
theorem box27686_29_gram593_checked : box27686_29_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram592_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram593_run box27686_29_gram593_left_eq box27686_29_gram593_right_eq box27686_29_gram594_checked box27686_29_gram605_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
