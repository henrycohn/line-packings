module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram388_run : box27686_15_gram372_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram372_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram372_right

private def box27686_15_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram372_right 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram388_left : Option (Grid 12) := box27686_15_gram388_leftRows.map Grid.ofRows
private theorem box27686_15_gram388_left_eq : splitChild? row27686Orientation.signs box27686_15_gram372_right 0 0 1 7 (-102650048262245) false = box27686_15_gram388_left := by decide +kernel

private def box27686_15_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram372_right 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram388_right : Option (Grid 12) := box27686_15_gram388_rightRows.map Grid.ofRows
private theorem box27686_15_gram388_right_eq : splitChild? row27686Orientation.signs box27686_15_gram372_right 0 0 1 7 (-102650048262245) true = box27686_15_gram388_right := by decide +kernel

private def box27686_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram388_left.bind (run row27686Orientation.signs 21 0x87939840974084a7879384939073807350738091987140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_15_gram389_run0 : Option (Grid 12) := box27686_15_gram389_run0Rows.map Grid.ofRows
private theorem box27686_15_gram389_run0_eq : (box27686_15_gram388_left.bind (run row27686Orientation.signs 21 0x87939840974084a7879384939073807350738091987140313270974087a39143a471a371437197417031)) = box27686_15_gram389_run0 := by decide +kernel

private theorem box27686_15_gram389_run : box27686_15_gram388_left.bind (run row27686Orientation.signs 21 0x87939840974084a7879384939073807350738091987140313270974087a39143a471a371437197417031) = box27686_15_gram389_run0 :=
  box27686_15_gram389_run0_eq

private def box27686_15_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram389_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram389_left : Option (Grid 12) := box27686_15_gram389_leftRows.map Grid.ofRows
private theorem box27686_15_gram389_left_eq : splitChild? row27686Orientation.signs box27686_15_gram389_run0 0 0 1 10 (148913746987458) false = box27686_15_gram389_left := by decide +kernel

private def box27686_15_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram389_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram389_right : Option (Grid 12) := box27686_15_gram389_rightRows.map Grid.ofRows
private theorem box27686_15_gram389_right_eq : splitChild? row27686Orientation.signs box27686_15_gram389_run0 0 0 1 10 (148913746987458) true = box27686_15_gram389_right := by decide +kernel

private def box27686_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram389_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a273b792a34192a0a490a940b3a9b398b79497a392a3a9839873a2735273a07390735371a341a94087a3a983a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_15_gram390_run0 : Option (Grid 12) := box27686_15_gram390_run0Rows.map Grid.ofRows
private theorem box27686_15_gram390_run0_eq : (box27686_15_gram389_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a273b792a34192a0a490a940b3a9b398b79497a392a3a9839873a2735273a07390735371a341a94087a3a983a07375a1a471a371a051a341)) = box27686_15_gram390_run0 := by decide +kernel

private theorem box27686_15_gram390_run : box27686_15_gram389_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a273b792a34192a0a490a940b3a9b398b79497a392a3a9839873a2735273a07390735371a341a94087a3a983a07375a1a471a371a051a341) = box27686_15_gram390_run0 :=
  box27686_15_gram390_run0_eq

def box27686_15_gram390 : Tree 12 := .close 31 0x52b6b2a3b573a273b792a34192a0a490a940b3a9b398b79497a392a3a9839873a2735273a07390735371a341a94087a3a983a07375a1a471a371a051a341
private theorem box27686_15_gram390_checked : box27686_15_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram389_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram390_run (by decide +kernel)

private def box27686_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram389_right.bind (run row27686Orientation.signs 12 0xb398879398739740907387a3a34161a5a67575a1a471a051))).map Grid.toRows)
private def box27686_15_gram391_run0 : Option (Grid 12) := box27686_15_gram391_run0Rows.map Grid.ofRows
private theorem box27686_15_gram391_run0_eq : (box27686_15_gram389_right.bind (run row27686Orientation.signs 12 0xb398879398739740907387a3a34161a5a67575a1a471a051)) = box27686_15_gram391_run0 := by decide +kernel

private theorem box27686_15_gram391_run : box27686_15_gram389_right.bind (run row27686Orientation.signs 12 0xb398879398739740907387a3a34161a5a67575a1a471a051) = box27686_15_gram391_run0 :=
  box27686_15_gram391_run0_eq

private def box27686_15_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram391_run0 0 0 3 7 (9540893373448) false).map Grid.toRows)
private def box27686_15_gram391_left : Option (Grid 12) := box27686_15_gram391_leftRows.map Grid.ofRows
private theorem box27686_15_gram391_left_eq : splitChild? row27686Orientation.signs box27686_15_gram391_run0 0 0 3 7 (9540893373448) false = box27686_15_gram391_left := by decide +kernel

private def box27686_15_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram391_run0 0 0 3 7 (9540893373448) true).map Grid.toRows)
private def box27686_15_gram391_right : Option (Grid 12) := box27686_15_gram391_rightRows.map Grid.ofRows
private theorem box27686_15_gram391_right_eq : splitChild? row27686Orientation.signs box27686_15_gram391_run0 0 0 3 7 (9540893373448) true = box27686_15_gram391_right := by decide +kernel

private def box27686_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram391_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273ba81b781b398b198b794b19397839873a2739173817332709740914087a3879390737031))).map Grid.toRows)
private def box27686_15_gram392_run0 : Option (Grid 12) := box27686_15_gram392_run0Rows.map Grid.ofRows
private theorem box27686_15_gram392_run0_eq : (box27686_15_gram391_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273ba81b781b398b198b794b19397839873a2739173817332709740914087a3879390737031)) = box27686_15_gram392_run0 := by decide +kernel

private theorem box27686_15_gram392_run : box27686_15_gram391_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273ba81b781b398b198b794b19397839873a2739173817332709740914087a3879390737031) = box27686_15_gram392_run0 :=
  box27686_15_gram392_run0_eq

def box27686_15_gram392 : Tree 12 := .close 22 0x52b6b2a3b5735273ba81b781b398b198b794b19397839873a2739173817332709740914087a3879390737031
private theorem box27686_15_gram392_checked : box27686_15_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram392_run (by decide +kernel)

private def box27686_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram391_right.bind (run row27686Orientation.signs 32 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b78397839873b573a2739273527321739073a34150314031a62192a03270a9409740b398b79487a387938493b78397839873a2732173a07390735371437170313270))).map Grid.toRows)
private def box27686_15_gram393_run0 : Option (Grid 12) := box27686_15_gram393_run0Rows.map Grid.ofRows
private theorem box27686_15_gram393_run0_eq : (box27686_15_gram391_right.bind (run row27686Orientation.signs 32 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b78397839873b573a2739273527321739073a34150314031a62192a03270a9409740b398b79487a387938493b78397839873a2732173a07390735371437170313270)) = box27686_15_gram393_run0 := by decide +kernel

private def box27686_15_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram393_run0.bind (run row27686Orientation.signs 32 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b783))).map Grid.toRows)
private def box27686_15_gram393_run32 : Option (Grid 12) := box27686_15_gram393_run32Rows.map Grid.ofRows
private theorem box27686_15_gram393_run32_eq : (box27686_15_gram393_run0.bind (run row27686Orientation.signs 32 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b783)) = box27686_15_gram393_run32 := by decide +kernel

private def box27686_15_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram393_run32.bind (run row27686Orientation.signs 2 0xb0626052))).map Grid.toRows)
private def box27686_15_gram393_run64 : Option (Grid 12) := box27686_15_gram393_run64Rows.map Grid.ofRows
private theorem box27686_15_gram393_run64_eq : (box27686_15_gram393_run32.bind (run row27686Orientation.signs 2 0xb0626052)) = box27686_15_gram393_run64 := by decide +kernel

private theorem box27686_15_gram393_run : box27686_15_gram391_right.bind (run row27686Orientation.signs 66 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b78397839873b573a2739273527321739073a34150314031a62192a03270a9409740b398b79487a387938493b78397839873a2732173a07390735371437170313270) = box27686_15_gram393_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b78397839873b573a2739273527321739073a34150314031a62192a03270a9409740b398b79487a387938493b78397839873a2732173a07390735371437170313270 box27686_15_gram393_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b783 box27686_15_gram393_run32_eq (box27686_15_gram393_run64_eq))

def box27686_15_gram393 : Tree 12 := .close 66 0xb0626052b261b0a9a9b8b2a8b198b09852b661a5b184b2a3b193b0839873b57382739173817390738073b792ba32a621a9409740b39884a761a5b375b265b7948793b78397839873b573a2739273527321739073a34150314031a62192a03270a9409740b398b79487a387938493b78397839873a2732173a07390735371437170313270
private theorem box27686_15_gram393_checked : box27686_15_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram393_run (by decide +kernel)

def box27686_15_gram391 : Tree 12 := .split 12 0xb398879398739740907387a3a34161a5a67575a1a471a051 3 7 (9540893373448) box27686_15_gram392 box27686_15_gram393
private theorem box27686_15_gram391_checked : box27686_15_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram391_run box27686_15_gram391_left_eq box27686_15_gram391_right_eq box27686_15_gram392_checked box27686_15_gram393_checked

def box27686_15_gram389 : Tree 12 := .split 21 0x87939840974084a7879384939073807350738091987140313270974087a39143a471a371437197417031 1 10 (148913746987458) box27686_15_gram390 box27686_15_gram391
private theorem box27686_15_gram389_checked : box27686_15_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram388_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram389_run box27686_15_gram389_left_eq box27686_15_gram389_right_eq box27686_15_gram390_checked box27686_15_gram391_checked

private def box27686_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram388_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787939871974087a3a34197314031a47143717031))).map Grid.toRows)
private def box27686_15_gram394_run0 : Option (Grid 12) := box27686_15_gram394_run0Rows.map Grid.ofRows
private theorem box27686_15_gram394_run0_eq : (box27686_15_gram388_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787939871974087a3a34197314031a47143717031)) = box27686_15_gram394_run0 := by decide +kernel

private theorem box27686_15_gram394_run : box27686_15_gram388_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787939871974087a3a34197314031a47143717031) = box27686_15_gram394_run0 :=
  box27686_15_gram394_run0_eq

private def box27686_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram394_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram394_left : Option (Grid 12) := box27686_15_gram394_leftRows.map Grid.ofRows
private theorem box27686_15_gram394_left_eq : splitChild? row27686Orientation.signs box27686_15_gram394_run0 0 0 1 10 (148913746987458) false = box27686_15_gram394_left := by decide +kernel

private def box27686_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram394_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram394_right : Option (Grid 12) := box27686_15_gram394_rightRows.map Grid.ofRows
private theorem box27686_15_gram394_right_eq : splitChild? row27686Orientation.signs box27686_15_gram394_run0 0 0 1 10 (148913746987458) true = box27686_15_gram394_right := by decide +kernel

private def box27686_15_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram394_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_15_gram395_run0 : Option (Grid 12) := box27686_15_gram395_run0Rows.map Grid.ofRows
private theorem box27686_15_gram395_run0_eq : (box27686_15_gram394_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram395_run0 := by decide +kernel

private theorem box27686_15_gram395_run : box27686_15_gram394_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram395_run0 :=
  box27686_15_gram395_run0_eq

private def box27686_15_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram395_run0 0 0 3 7 (9540893373448) false).map Grid.toRows)
private def box27686_15_gram395_left : Option (Grid 12) := box27686_15_gram395_leftRows.map Grid.ofRows
private theorem box27686_15_gram395_left_eq : splitChild? row27686Orientation.signs box27686_15_gram395_run0 0 0 3 7 (9540893373448) false = box27686_15_gram395_left := by decide +kernel

private def box27686_15_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram395_run0 0 0 3 7 (9540893373448) true).map Grid.toRows)
private def box27686_15_gram395_right : Option (Grid 12) := box27686_15_gram395_rightRows.map Grid.ofRows
private theorem box27686_15_gram395_right_eq : splitChild? row27686Orientation.signs box27686_15_gram395_run0 0 0 3 7 (9540893373448) true = box27686_15_gram395_right := by decide +kernel

private def box27686_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram395_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a38793a37153717031))).map Grid.toRows)
private def box27686_15_gram396_run0 : Option (Grid 12) := box27686_15_gram396_run0Rows.map Grid.ofRows
private theorem box27686_15_gram396_run0_eq : (box27686_15_gram395_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a38793a37153717031)) = box27686_15_gram396_run0 := by decide +kernel

private theorem box27686_15_gram396_run : box27686_15_gram395_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a38793a37153717031) = box27686_15_gram396_run0 :=
  box27686_15_gram396_run0_eq

def box27686_15_gram396 : Tree 12 := .close 18 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a38793a37153717031
private theorem box27686_15_gram396_checked : box27686_15_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram395_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram396_run (by decide +kernel)

private def box27686_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram395_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a273b792a34192a09740b398b79492a397839873a27340313270a940974087a3a9835273a073a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram397_run0 : Option (Grid 12) := box27686_15_gram397_run0Rows.map Grid.ofRows
private theorem box27686_15_gram397_run0_eq : (box27686_15_gram395_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a273b792a34192a09740b398b79492a397839873a27340313270a940974087a3a9835273a073a3715371437170313270)) = box27686_15_gram397_run0 := by decide +kernel

private theorem box27686_15_gram397_run : box27686_15_gram395_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a273b792a34192a09740b398b79492a397839873a27340313270a940974087a3a9835273a073a3715371437170313270) = box27686_15_gram397_run0 :=
  box27686_15_gram397_run0_eq

def box27686_15_gram397 : Tree 12 := .close 27 0x52b6b2a3b573a273b792a34192a09740b398b79492a397839873a27340313270a940974087a3a9835273a073a3715371437170313270
private theorem box27686_15_gram397_checked : box27686_15_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram395_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram397_run (by decide +kernel)

def box27686_15_gram395 : Tree 12 := .split 1 0x75a1 3 7 (9540893373448) box27686_15_gram396 box27686_15_gram397
private theorem box27686_15_gram395_checked : box27686_15_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram395_run box27686_15_gram395_left_eq box27686_15_gram395_right_eq box27686_15_gram396_checked box27686_15_gram397_checked

private def box27686_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram394_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_15_gram398_run0 : Option (Grid 12) := box27686_15_gram398_run0Rows.map Grid.ofRows
private theorem box27686_15_gram398_run0_eq : (box27686_15_gram394_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_15_gram398_run0 := by decide +kernel

private theorem box27686_15_gram398_run : box27686_15_gram394_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_15_gram398_run0 :=
  box27686_15_gram398_run0_eq

private def box27686_15_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram398_run0 0 0 3 7 (9540893373448) false).map Grid.toRows)
private def box27686_15_gram398_left : Option (Grid 12) := box27686_15_gram398_leftRows.map Grid.ofRows
private theorem box27686_15_gram398_left_eq : splitChild? row27686Orientation.signs box27686_15_gram398_run0 0 0 3 7 (9540893373448) false = box27686_15_gram398_left := by decide +kernel

private def box27686_15_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram398_run0 0 0 3 7 (9540893373448) true).map Grid.toRows)
private def box27686_15_gram398_right : Option (Grid 12) := box27686_15_gram398_rightRows.map Grid.ofRows
private theorem box27686_15_gram398_right_eq : splitChild? row27686Orientation.signs box27686_15_gram398_run0 0 0 3 7 (9540893373448) true = box27686_15_gram398_right := by decide +kernel

private def box27686_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram398_left.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5a675b79487a375a390a38793b78397839873a27382738173217363725371a3414031a6213270a940974061a5a67587a375a38793a2732173a073437170313270))).map Grid.toRows)
private def box27686_15_gram399_run0 : Option (Grid 12) := box27686_15_gram399_run0Rows.map Grid.ofRows
private theorem box27686_15_gram399_run0_eq : (box27686_15_gram398_left.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5a675b79487a375a390a38793b78397839873a27382738173217363725371a3414031a6213270a940974061a5a67587a375a38793a2732173a073437170313270)) = box27686_15_gram399_run0 := by decide +kernel

private def box27686_15_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram399_run0.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5))).map Grid.toRows)
private def box27686_15_gram399_run32 : Option (Grid 12) := box27686_15_gram399_run32Rows.map Grid.ofRows
private theorem box27686_15_gram399_run32_eq : (box27686_15_gram399_run0.bind (run row27686Orientation.signs 32 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5)) = box27686_15_gram399_run32 := by decide +kernel

private def box27686_15_gram399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram399_run32.bind (run row27686Orientation.signs 4 0x61a9a9b8a6b896b8))).map Grid.toRows)
private def box27686_15_gram399_run64 : Option (Grid 12) := box27686_15_gram399_run64Rows.map Grid.ofRows
private theorem box27686_15_gram399_run64_eq : (box27686_15_gram399_run32.bind (run row27686Orientation.signs 4 0x61a9a9b8a6b896b8)) = box27686_15_gram399_run64 := by decide +kernel

private theorem box27686_15_gram399_run : box27686_15_gram398_left.bind (run row27686Orientation.signs 68 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5a675b79487a375a390a38793b78397839873a27382738173217363725371a3414031a6213270a940974061a5a67587a375a38793a2732173a073437170313270) = box27686_15_gram399_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5a675b79487a375a390a38793b78397839873a27382738173217363725371a3414031a6213270a940974061a5a67587a375a38793a2732173a073437170313270 box27686_15_gram399_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5 box27686_15_gram399_run32_eq (box27686_15_gram399_run64_eq))

def box27686_15_gram399 : Tree 12 := .close 68 0x61a9a9b8a6b896b898b661a598739673917376a2ba3276919671a651a62186216321a9409740914096b8b39861a5b2659873b573827352739173817376a25371a6218621b39861a5a675b79487a375a390a38793b78397839873a27382738173217363725371a3414031a6213270a940974061a5a67587a375a38793a2732173a073437170313270
private theorem box27686_15_gram399_checked : box27686_15_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram399_run (by decide +kernel)

private def box27686_15_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram398_right.bind (run row27686Orientation.signs 29 0x96b898b69873967186217621974061a5827391738173907376a2a621974061a521734031a621327061a5a67587a38793a2732173437170313270))).map Grid.toRows)
private def box27686_15_gram400_run0 : Option (Grid 12) := box27686_15_gram400_run0Rows.map Grid.ofRows
private theorem box27686_15_gram400_run0_eq : (box27686_15_gram398_right.bind (run row27686Orientation.signs 29 0x96b898b69873967186217621974061a5827391738173907376a2a621974061a521734031a621327061a5a67587a38793a2732173437170313270)) = box27686_15_gram400_run0 := by decide +kernel

private theorem box27686_15_gram400_run : box27686_15_gram398_right.bind (run row27686Orientation.signs 29 0x96b898b69873967186217621974061a5827391738173907376a2a621974061a521734031a621327061a5a67587a38793a2732173437170313270) = box27686_15_gram400_run0 :=
  box27686_15_gram400_run0_eq

def box27686_15_gram400 : Tree 12 := .close 29 0x96b898b69873967186217621974061a5827391738173907376a2a621974061a521734031a621327061a5a67587a38793a2732173437170313270
private theorem box27686_15_gram400_checked : box27686_15_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram398_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram400_run (by decide +kernel)

def box27686_15_gram398 : Tree 12 := .split 3 0xa34175a1a471 3 7 (9540893373448) box27686_15_gram399 box27686_15_gram400
private theorem box27686_15_gram398_checked : box27686_15_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram398_run box27686_15_gram398_left_eq box27686_15_gram398_right_eq box27686_15_gram399_checked box27686_15_gram400_checked

def box27686_15_gram394 : Tree 12 := .split 15 0x984084938073847184a787939871974087a3a34197314031a47143717031 1 10 (148913746987458) box27686_15_gram395 box27686_15_gram398
private theorem box27686_15_gram394_checked : box27686_15_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram388_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram394_run box27686_15_gram394_left_eq box27686_15_gram394_right_eq box27686_15_gram395_checked box27686_15_gram398_checked

def box27686_15_gram388 : Tree 12 := .split 0 0x0 1 7 (-102650048262245) box27686_15_gram389 box27686_15_gram394
theorem box27686_15_gram388_checked : box27686_15_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram372_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram388_run box27686_15_gram388_left_eq box27686_15_gram388_right_eq box27686_15_gram389_checked box27686_15_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
