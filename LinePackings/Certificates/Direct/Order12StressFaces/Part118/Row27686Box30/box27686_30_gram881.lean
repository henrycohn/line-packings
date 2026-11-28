module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram880_left.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_30_gram881_run0 : Option (Grid 12) := box27686_30_gram881_run0Rows.map Grid.ofRows
private theorem box27686_30_gram881_run0_eq : (box27686_30_gram880_left.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_30_gram881_run0 := by decide +kernel

private theorem box27686_30_gram881_run : box27686_30_gram880_left.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_30_gram881_run0 :=
  box27686_30_gram881_run0_eq

private def box27686_30_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram881_run0 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram881_left : Option (Grid 12) := box27686_30_gram881_leftRows.map Grid.ofRows
private theorem box27686_30_gram881_left_eq : splitChild? row27686Orientation.signs box27686_30_gram881_run0 0 0 1 7 (-108467895340889) false = box27686_30_gram881_left := by decide +kernel

private def box27686_30_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram881_run0 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram881_right : Option (Grid 12) := box27686_30_gram881_rightRows.map Grid.ofRows
private theorem box27686_30_gram881_right_eq : splitChild? row27686Orientation.signs box27686_30_gram881_run0 0 0 1 7 (-108467895340889) true = box27686_30_gram881_right := by decide +kernel

private def box27686_30_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram881_left.bind (run row27686Orientation.signs 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram882_run0 : Option (Grid 12) := box27686_30_gram882_run0Rows.map Grid.ofRows
private theorem box27686_30_gram882_run0_eq : (box27686_30_gram881_left.bind (run row27686Orientation.signs 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031)) = box27686_30_gram882_run0 := by decide +kernel

private theorem box27686_30_gram882_run : box27686_30_gram881_left.bind (run row27686Orientation.signs 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031) = box27686_30_gram882_run0 :=
  box27686_30_gram882_run0_eq

private def box27686_30_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram882_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram882_left : Option (Grid 12) := box27686_30_gram882_leftRows.map Grid.ofRows
private theorem box27686_30_gram882_left_eq : splitChild? row27686Orientation.signs box27686_30_gram882_run0 0 0 1 10 (152108529444469) false = box27686_30_gram882_left := by decide +kernel

private def box27686_30_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram882_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram882_right : Option (Grid 12) := box27686_30_gram882_rightRows.map Grid.ofRows
private theorem box27686_30_gram882_right_eq : splitChild? row27686Orientation.signs box27686_30_gram882_run0 0 0 1 10 (152108529444469) true = box27686_30_gram882_right := by decide +kernel

private def box27686_30_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram882_left.bind (run row27686Orientation.signs 3 0x537175a1a471))).map Grid.toRows)
private def box27686_30_gram883_run0 : Option (Grid 12) := box27686_30_gram883_run0Rows.map Grid.ofRows
private theorem box27686_30_gram883_run0_eq : (box27686_30_gram882_left.bind (run row27686Orientation.signs 3 0x537175a1a471)) = box27686_30_gram883_run0 := by decide +kernel

private theorem box27686_30_gram883_run : box27686_30_gram882_left.bind (run row27686Orientation.signs 3 0x537175a1a471) = box27686_30_gram883_run0 :=
  box27686_30_gram883_run0_eq

private def box27686_30_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram883_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram883_left : Option (Grid 12) := box27686_30_gram883_leftRows.map Grid.ofRows
private theorem box27686_30_gram883_left_eq : splitChild? row27686Orientation.signs box27686_30_gram883_run0 0 0 3 7 (4211157207408) false = box27686_30_gram883_left := by decide +kernel

private def box27686_30_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram883_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram883_right : Option (Grid 12) := box27686_30_gram883_rightRows.map Grid.ofRows
private theorem box27686_30_gram883_right_eq : splitChild? row27686Orientation.signs box27686_30_gram883_run0 0 0 3 7 (4211157207408) true = box27686_30_gram883_right := by decide +kernel

private def box27686_30_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram883_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b19887939873917381739073ba81a9409740b1988793b193987391738173907397409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_30_gram884_run0 : Option (Grid 12) := box27686_30_gram884_run0Rows.map Grid.ofRows
private theorem box27686_30_gram884_run0_eq : (box27686_30_gram883_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b19887939873917381739073ba81a9409740b1988793b193987391738173907397409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031)) = box27686_30_gram884_run0 := by decide +kernel

private def box27686_30_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram884_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b1988793))).map Grid.toRows)
private def box27686_30_gram884_run32 : Option (Grid 12) := box27686_30_gram884_run32Rows.map Grid.ofRows
private theorem box27686_30_gram884_run32_eq : (box27686_30_gram884_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b1988793)) = box27686_30_gram884_run32 := by decide +kernel

private def box27686_30_gram884_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram884_run32.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740))).map Grid.toRows)
private def box27686_30_gram884_run64 : Option (Grid 12) := box27686_30_gram884_run64Rows.map Grid.ofRows
private theorem box27686_30_gram884_run64_eq : (box27686_30_gram884_run32.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740)) = box27686_30_gram884_run64 := by decide +kernel

private theorem box27686_30_gram884_run : box27686_30_gram883_left.bind (run row27686Orientation.signs 96 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b19887939873917381739073ba81a9409740b1988793b193987391738173907397409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031) = box27686_30_gram884_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b19887939873917381739073ba81a9409740b1988793b193987391738173907397409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031 box27686_30_gram884_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b1988793 box27686_30_gram884_run32_eq (box27686_30_gram884_run64_eq))

def box27686_30_gram884 : Tree 12 := .close 96 0x52b6b265b573b2735372b7327532b3a9a9b8b7a852b6b265ba93b573b273b732b3a9a9b8b7a8b375b265ba93b7938793b573b7a8b397b375b732ba81a9409740a9b8b7a8b198b397b26587939873b5739073b7329740b397b265b5739073b79292a0b7a8b397b26597a392a38793b573ba81b7819740a9b8b7a8b398b19887939873917381739073ba81a9409740b1988793b193987391738173907397409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031
private theorem box27686_30_gram884_checked : box27686_30_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram884_run (by decide +kernel)

private def box27686_30_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram883_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b26597a3b573a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a0739073a34140313270974052735371437170313270))).map Grid.toRows)
private def box27686_30_gram885_run0 : Option (Grid 12) := box27686_30_gram885_run0Rows.map Grid.ofRows
private theorem box27686_30_gram885_run0_eq : (box27686_30_gram883_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b26597a3b573a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a0739073a34140313270974052735371437170313270)) = box27686_30_gram885_run0 := by decide +kernel

private def box27686_30_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram885_run0.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b265))).map Grid.toRows)
private def box27686_30_gram885_run32 : Option (Grid 12) := box27686_30_gram885_run32Rows.map Grid.ofRows
private theorem box27686_30_gram885_run32_eq : (box27686_30_gram885_run0.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b265)) = box27686_30_gram885_run32 := by decide +kernel

private theorem box27686_30_gram885_run : box27686_30_gram883_right.bind (run row27686Orientation.signs 58 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b26597a3b573a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a0739073a34140313270974052735371437170313270) = box27686_30_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b26597a3b573a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a0739073a34140313270974052735371437170313270 box27686_30_gram885_run0_eq (box27686_30_gram885_run32_eq)

def box27686_30_gram885 : Tree 12 := .close 58 0x52b6b265b573b273b352b732b3a9a9b8b7a852b6b265ba73b573b273b732a94052b6b375b265b573b2739073b732b3a9b397b26597a3b573a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a0739073a34140313270974052735371437170313270
private theorem box27686_30_gram885_checked : box27686_30_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram883_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram885_run (by decide +kernel)

def box27686_30_gram883 : Tree 12 := .split 3 0x537175a1a471 3 7 (4211157207408) box27686_30_gram884 box27686_30_gram885
private theorem box27686_30_gram883_checked : box27686_30_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram882_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram883_run box27686_30_gram883_left_eq box27686_30_gram883_right_eq box27686_30_gram884_checked box27686_30_gram885_checked

private def box27686_30_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram882_right.bind (run row27686Orientation.signs 4 0x5371a34175a1a471))).map Grid.toRows)
private def box27686_30_gram886_run0 : Option (Grid 12) := box27686_30_gram886_run0Rows.map Grid.ofRows
private theorem box27686_30_gram886_run0_eq : (box27686_30_gram882_right.bind (run row27686Orientation.signs 4 0x5371a34175a1a471)) = box27686_30_gram886_run0 := by decide +kernel

private theorem box27686_30_gram886_run : box27686_30_gram882_right.bind (run row27686Orientation.signs 4 0x5371a34175a1a471) = box27686_30_gram886_run0 :=
  box27686_30_gram886_run0_eq

private def box27686_30_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram886_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram886_left : Option (Grid 12) := box27686_30_gram886_leftRows.map Grid.ofRows
private theorem box27686_30_gram886_left_eq : splitChild? row27686Orientation.signs box27686_30_gram886_run0 0 0 3 7 (4211157207408) false = box27686_30_gram886_left := by decide +kernel

private def box27686_30_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram886_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram886_right : Option (Grid 12) := box27686_30_gram886_rightRows.map Grid.ofRows
private theorem box27686_30_gram886_right_eq : splitChild? row27686Orientation.signs box27686_30_gram886_run0 0 0 3 7 (4211157207408) true = box27686_30_gram886_right := by decide +kernel

private def box27686_30_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram886_left.bind (run row27686Orientation.signs 32 0xa15252b6b5732173b732b7a8b2a8b398b2659873b57382735273ba81b781b7a8b1988793b193ba8332a09740b3989873a2739173817340313270974087a375a38793a073907343717031))).map Grid.toRows)
private def box27686_30_gram887_run0 : Option (Grid 12) := box27686_30_gram887_run0Rows.map Grid.ofRows
private theorem box27686_30_gram887_run0_eq : (box27686_30_gram886_left.bind (run row27686Orientation.signs 32 0xa15252b6b5732173b732b7a8b2a8b398b2659873b57382735273ba81b781b7a8b1988793b193ba8332a09740b3989873a2739173817340313270974087a375a38793a073907343717031)) = box27686_30_gram887_run0 := by decide +kernel

private def box27686_30_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram887_run0.bind (run row27686Orientation.signs 5 0xa15252b6b5732173b732))).map Grid.toRows)
private def box27686_30_gram887_run32 : Option (Grid 12) := box27686_30_gram887_run32Rows.map Grid.ofRows
private theorem box27686_30_gram887_run32_eq : (box27686_30_gram887_run0.bind (run row27686Orientation.signs 5 0xa15252b6b5732173b732)) = box27686_30_gram887_run32 := by decide +kernel

private theorem box27686_30_gram887_run : box27686_30_gram886_left.bind (run row27686Orientation.signs 37 0xa15252b6b5732173b732b7a8b2a8b398b2659873b57382735273ba81b781b7a8b1988793b193ba8332a09740b3989873a2739173817340313270974087a375a38793a073907343717031) = box27686_30_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa15252b6b5732173b732b7a8b2a8b398b2659873b57382735273ba81b781b7a8b1988793b193ba8332a09740b3989873a2739173817340313270974087a375a38793a073907343717031 box27686_30_gram887_run0_eq (box27686_30_gram887_run32_eq)

def box27686_30_gram887 : Tree 12 := .close 37 0xa15252b6b5732173b732b7a8b2a8b398b2659873b57382735273ba81b781b7a8b1988793b193ba8332a09740b3989873a2739173817340313270974087a375a38793a073907343717031
private theorem box27686_30_gram887_checked : box27686_30_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram886_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram887_run (by decide +kernel)

private def box27686_30_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram886_right.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b397b265b573b7a8ba81b781b398b1988793b193987352739173817397409140b398987340313270974087a375a343717031))).map Grid.toRows)
private def box27686_30_gram888_run0 : Option (Grid 12) := box27686_30_gram888_run0Rows.map Grid.ofRows
private theorem box27686_30_gram888_run0_eq : (box27686_30_gram886_right.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b397b265b573b7a8ba81b781b398b1988793b193987352739173817397409140b398987340313270974087a375a343717031)) = box27686_30_gram888_run0 := by decide +kernel

private theorem box27686_30_gram888_run : box27686_30_gram886_right.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b397b265b573b7a8ba81b781b398b1988793b193987352739173817397409140b398987340313270974087a375a343717031) = box27686_30_gram888_run0 :=
  box27686_30_gram888_run0_eq

def box27686_30_gram888 : Tree 12 := .close 29 0x52b6b573b273b732b397b265b573b7a8ba81b781b398b1988793b193987352739173817397409140b398987340313270974087a375a343717031
private theorem box27686_30_gram888_checked : box27686_30_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram886_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram888_run (by decide +kernel)

def box27686_30_gram886 : Tree 12 := .split 4 0x5371a34175a1a471 3 7 (4211157207408) box27686_30_gram887 box27686_30_gram888
private theorem box27686_30_gram886_checked : box27686_30_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram882_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram886_run box27686_30_gram886_left_eq box27686_30_gram886_right_eq box27686_30_gram887_checked box27686_30_gram888_checked

def box27686_30_gram882 : Tree 12 := .split 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031 1 10 (152108529444469) box27686_30_gram883 box27686_30_gram886
private theorem box27686_30_gram882_checked : box27686_30_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram881_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram882_run box27686_30_gram882_left_eq box27686_30_gram882_right_eq box27686_30_gram883_checked box27686_30_gram886_checked

private def box27686_30_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram881_right.bind (run row27686Orientation.signs 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram889_run0 : Option (Grid 12) := box27686_30_gram889_run0Rows.map Grid.ofRows
private theorem box27686_30_gram889_run0_eq : (box27686_30_gram881_right.bind (run row27686Orientation.signs 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031)) = box27686_30_gram889_run0 := by decide +kernel

private theorem box27686_30_gram889_run : box27686_30_gram881_right.bind (run row27686Orientation.signs 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031) = box27686_30_gram889_run0 :=
  box27686_30_gram889_run0_eq

private def box27686_30_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram889_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram889_left : Option (Grid 12) := box27686_30_gram889_leftRows.map Grid.ofRows
private theorem box27686_30_gram889_left_eq : splitChild? row27686Orientation.signs box27686_30_gram889_run0 0 0 1 10 (152108529444469) false = box27686_30_gram889_left := by decide +kernel

private def box27686_30_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram889_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram889_right : Option (Grid 12) := box27686_30_gram889_rightRows.map Grid.ofRows
private theorem box27686_30_gram889_right_eq : splitChild? row27686Orientation.signs box27686_30_gram889_run0 0 0 1 10 (152108529444469) true = box27686_30_gram889_right := by decide +kernel

private def box27686_30_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram889_left.bind (run row27686Orientation.signs 2 0xa983a471))).map Grid.toRows)
private def box27686_30_gram890_run0 : Option (Grid 12) := box27686_30_gram890_run0Rows.map Grid.ofRows
private theorem box27686_30_gram890_run0_eq : (box27686_30_gram889_left.bind (run row27686Orientation.signs 2 0xa983a471)) = box27686_30_gram890_run0 := by decide +kernel

private theorem box27686_30_gram890_run : box27686_30_gram889_left.bind (run row27686Orientation.signs 2 0xa983a471) = box27686_30_gram890_run0 :=
  box27686_30_gram890_run0_eq

private def box27686_30_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram890_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram890_left : Option (Grid 12) := box27686_30_gram890_leftRows.map Grid.ofRows
private theorem box27686_30_gram890_left_eq : splitChild? row27686Orientation.signs box27686_30_gram890_run0 0 0 3 7 (4211157207408) false = box27686_30_gram890_left := by decide +kernel

private def box27686_30_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram890_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram890_right : Option (Grid 12) := box27686_30_gram890_rightRows.map Grid.ofRows
private theorem box27686_30_gram890_right_eq : splitChild? row27686Orientation.signs box27686_30_gram890_run0 0 0 3 7 (4211157207408) true = box27686_30_gram890_right := by decide +kernel

private def box27686_30_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram890_left.bind (run row27686Orientation.signs 13 0xa94075a3537175a3a34140313270a07363725371437170313270))).map Grid.toRows)
private def box27686_30_gram891_run0 : Option (Grid 12) := box27686_30_gram891_run0Rows.map Grid.ofRows
private theorem box27686_30_gram891_run0_eq : (box27686_30_gram890_left.bind (run row27686Orientation.signs 13 0xa94075a3537175a3a34140313270a07363725371437170313270)) = box27686_30_gram891_run0 := by decide +kernel

private theorem box27686_30_gram891_run : box27686_30_gram890_left.bind (run row27686Orientation.signs 13 0xa94075a3537175a3a34140313270a07363725371437170313270) = box27686_30_gram891_run0 :=
  box27686_30_gram891_run0_eq

private def box27686_30_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram891_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram891_left : Option (Grid 12) := box27686_30_gram891_leftRows.map Grid.ofRows
private theorem box27686_30_gram891_left_eq : splitChild? row27686Orientation.signs box27686_30_gram891_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram891_left := by decide +kernel

private def box27686_30_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram891_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram891_right : Option (Grid 12) := box27686_30_gram891_rightRows.map Grid.ofRows
private theorem box27686_30_gram891_right_eq : splitChild? row27686Orientation.signs box27686_30_gram891_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram891_right := by decide +kernel

private def box27686_30_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram891_left.bind (run row27686Orientation.signs 32 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793b7839873a27352732173a073765363726072605253718741a3415031403132a03270a940974090a38493a2735273a073765375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_30_gram892_run0 : Option (Grid 12) := box27686_30_gram892_run0Rows.map Grid.ofRows
private theorem box27686_30_gram892_run0_eq : (box27686_30_gram891_left.bind (run row27686Orientation.signs 32 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793b7839873a27352732173a073765363726072605253718741a3415031403132a03270a940974090a38493a2735273a073765375a1a4718471a371537143717031)) = box27686_30_gram892_run0 := by decide +kernel

private def box27686_30_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram892_run0.bind (run row27686Orientation.signs 32 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793))).map Grid.toRows)
private def box27686_30_gram892_run32 : Option (Grid 12) := box27686_30_gram892_run32Rows.map Grid.ofRows
private theorem box27686_30_gram892_run32_eq : (box27686_30_gram892_run0.bind (run row27686Orientation.signs 32 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793)) = box27686_30_gram892_run32 := by decide +kernel

private def box27686_30_gram892_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram892_run32.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_30_gram892_run64 : Option (Grid 12) := box27686_30_gram892_run64Rows.map Grid.ofRows
private theorem box27686_30_gram892_run64_eq : (box27686_30_gram892_run32.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_30_gram892_run64 := by decide +kernel

private theorem box27686_30_gram892_run : box27686_30_gram891_left.bind (run row27686Orientation.signs 65 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793b7839873a27352732173a073765363726072605253718741a3415031403132a03270a940974090a38493a2735273a073765375a1a4718471a371537143717031) = box27686_30_gram892_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793b7839873a27352732173a073765363726072605253718741a3415031403132a03270a940974090a38493a2735273a073765375a1a4718471a371537143717031 box27686_30_gram892_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793 box27686_30_gram892_run32_eq (box27686_30_gram892_run64_eq))

def box27686_30_gram892 : Tree 12 := .close 65 0x98b6965295718621914086b995b6529661a592a398739673b57395738273917381732173a65376926352632192a032a09670a9409740b398b79487a392a390a38793b7839873a27352732173a073765363726072605253718741a3415031403132a03270a940974090a38493a2735273a073765375a1a4718471a371537143717031
private theorem box27686_30_gram892_checked : box27686_30_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram891_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram892_run (by decide +kernel)

private def box27686_30_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram891_right.bind (run row27686Orientation.signs 32 0x219696a561a59265a693a653956296526352529692a3967395735273917376926352537192a09670a9409740632075a392a390a3a27360525371a341503140313270a94052732173a073765375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram893_run0 : Option (Grid 12) := box27686_30_gram893_run0Rows.map Grid.ofRows
private theorem box27686_30_gram893_run0_eq : (box27686_30_gram891_right.bind (run row27686Orientation.signs 32 0x219696a561a59265a693a653956296526352529692a3967395735273917376926352537192a09670a9409740632075a392a390a3a27360525371a341503140313270a94052732173a073765375a1a471a3716371537143717031)) = box27686_30_gram893_run0 := by decide +kernel

private def box27686_30_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram893_run0.bind (run row27686Orientation.signs 13 0x219696a561a59265a693a653956296526352529692a396739573))).map Grid.toRows)
private def box27686_30_gram893_run32 : Option (Grid 12) := box27686_30_gram893_run32Rows.map Grid.ofRows
private theorem box27686_30_gram893_run32_eq : (box27686_30_gram893_run0.bind (run row27686Orientation.signs 13 0x219696a561a59265a693a653956296526352529692a396739573)) = box27686_30_gram893_run32 := by decide +kernel

private theorem box27686_30_gram893_run : box27686_30_gram891_right.bind (run row27686Orientation.signs 45 0x219696a561a59265a693a653956296526352529692a3967395735273917376926352537192a09670a9409740632075a392a390a3a27360525371a341503140313270a94052732173a073765375a1a471a3716371537143717031) = box27686_30_gram893_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x219696a561a59265a693a653956296526352529692a3967395735273917376926352537192a09670a9409740632075a392a390a3a27360525371a341503140313270a94052732173a073765375a1a471a3716371537143717031 box27686_30_gram893_run0_eq (box27686_30_gram893_run32_eq)

def box27686_30_gram893 : Tree 12 := .close 45 0x219696a561a59265a693a653956296526352529692a3967395735273917376926352537192a09670a9409740632075a392a390a3a27360525371a341503140313270a94052732173a073765375a1a471a3716371537143717031
private theorem box27686_30_gram893_checked : box27686_30_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram893_run (by decide +kernel)

def box27686_30_gram891 : Tree 12 := .split 13 0xa94075a3537175a3a34140313270a07363725371437170313270 1 7 (-102854215098940) box27686_30_gram892 box27686_30_gram893
private theorem box27686_30_gram891_checked : box27686_30_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram890_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram891_run box27686_30_gram891_left_eq box27686_30_gram891_right_eq box27686_30_gram892_checked box27686_30_gram893_checked

private def box27686_30_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram890_right.bind (run row27686Orientation.signs 17 0xa940b783b39890a387939873a940974087a390a3a073a3414031a940a07343717031))).map Grid.toRows)
private def box27686_30_gram894_run0 : Option (Grid 12) := box27686_30_gram894_run0Rows.map Grid.ofRows
private theorem box27686_30_gram894_run0_eq : (box27686_30_gram890_right.bind (run row27686Orientation.signs 17 0xa940b783b39890a387939873a940974087a390a3a073a3414031a940a07343717031)) = box27686_30_gram894_run0 := by decide +kernel

private theorem box27686_30_gram894_run : box27686_30_gram890_right.bind (run row27686Orientation.signs 17 0xa940b783b39890a387939873a940974087a390a3a073a3414031a940a07343717031) = box27686_30_gram894_run0 :=
  box27686_30_gram894_run0_eq

private def box27686_30_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram894_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram894_left : Option (Grid 12) := box27686_30_gram894_leftRows.map Grid.ofRows
private theorem box27686_30_gram894_left_eq : splitChild? row27686Orientation.signs box27686_30_gram894_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram894_left := by decide +kernel

private def box27686_30_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram894_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram894_right : Option (Grid 12) := box27686_30_gram894_rightRows.map Grid.ofRows
private theorem box27686_30_gram894_right_eq : splitChild? row27686Orientation.signs box27686_30_gram894_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram894_right := by decide +kernel

private def box27686_30_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram894_left.bind (run row27686Orientation.signs 32 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba839873b573a2738273917321739073a653635232a097409140b398b79487a398735273a073907363725371a34140313270974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram895_run0 : Option (Grid 12) := box27686_30_gram895_run0Rows.map Grid.ofRows
private theorem box27686_30_gram895_run0_eq : (box27686_30_gram894_left.bind (run row27686Orientation.signs 32 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba839873b573a2738273917321739073a653635232a097409140b398b79487a398735273a073907363725371a34140313270974087a3907375a1a471a37143717031)) = box27686_30_gram895_run0 := by decide +kernel

private def box27686_30_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram895_run0.bind (run row27686Orientation.signs 24 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba83))).map Grid.toRows)
private def box27686_30_gram895_run32 : Option (Grid 12) := box27686_30_gram895_run32Rows.map Grid.ofRows
private theorem box27686_30_gram895_run32_eq : (box27686_30_gram895_run0.bind (run row27686Orientation.signs 24 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba83)) = box27686_30_gram895_run32 := by decide +kernel

private theorem box27686_30_gram895_run : box27686_30_gram894_left.bind (run row27686Orientation.signs 56 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba839873b573a2738273917321739073a653635232a097409140b398b79487a398735273a073907363725371a34140313270974087a3907375a1a471a37143717031) = box27686_30_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba839873b573a2738273917321739073a653635232a097409140b398b79487a398735273a073907363725371a34140313270974087a3907375a1a471a37143717031 box27686_30_gram895_run0_eq (box27686_30_gram895_run32_eq)

def box27686_30_gram895 : Tree 12 := .close 56 0x85b995b885b69873b573b3a2ba32b73295718571b26186219740b7a8b398b19861a5b265b18487938493b1938193ba839873b573a2738273917321739073a653635232a097409140b398b79487a398735273a073907363725371a34140313270974087a3907375a1a471a37143717031
private theorem box27686_30_gram895_checked : box27686_30_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram895_run (by decide +kernel)

private def box27686_30_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram894_right.bind (run row27686Orientation.signs 32 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173a65376926352a9409740b398b79487a392a390a387939873a27382735273a07363725371a341403192a03270a940974087a390a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram896_run0 : Option (Grid 12) := box27686_30_gram896_run0Rows.map Grid.ofRows
private theorem box27686_30_gram896_run0_eq : (box27686_30_gram894_right.bind (run row27686Orientation.signs 32 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173a65376926352a9409740b398b79487a392a390a387939873a27382735273a07363725371a341403192a03270a940974087a390a3a07375a1a471a37143717031)) = box27686_30_gram896_run0 := by decide +kernel

private def box27686_30_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram896_run0.bind (run row27686Orientation.signs 32 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173))).map Grid.toRows)
private def box27686_30_gram896_run32 : Option (Grid 12) := box27686_30_gram896_run32Rows.map Grid.ofRows
private theorem box27686_30_gram896_run32_eq : (box27686_30_gram896_run0.bind (run row27686Orientation.signs 32 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173)) = box27686_30_gram896_run32 := by decide +kernel

private def box27686_30_gram896_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram896_run32.bind (run row27686Orientation.signs 10 0xb182b162b261826186b996b8b2a8b19861a5b175))).map Grid.toRows)
private def box27686_30_gram896_run64 : Option (Grid 12) := box27686_30_gram896_run64Rows.map Grid.ofRows
private theorem box27686_30_gram896_run64_eq : (box27686_30_gram896_run32.bind (run row27686Orientation.signs 10 0xb182b162b261826186b996b8b2a8b19861a5b175)) = box27686_30_gram896_run64 := by decide +kernel

private theorem box27686_30_gram896_run : box27686_30_gram894_right.bind (run row27686Orientation.signs 74 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173a65376926352a9409740b398b79487a392a390a387939873a27382735273a07363725371a341403192a03270a940974087a390a3a07375a1a471a37143717031) = box27686_30_gram896_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173a65376926352a9409740b398b79487a392a390a387939873a27382735273a07363725371a341403192a03270a940974087a390a3a07375a1a471a37143717031 box27686_30_gram896_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173 box27686_30_gram896_run32_eq (box27686_30_gram896_run64_eq))

def box27686_30_gram896 : Tree 12 := .close 74 0xb182b162b261826186b996b8b2a8b19861a5b175b794b1939673b5738273917381732173ba92b7929671a62186217621632192a032a0a9409740b39861a5b265b794b18492a390a3879384939873b57381732173a65376926352a9409740b398b79487a392a390a387939873a27382735273a07363725371a341403192a03270a940974087a390a3a07375a1a471a37143717031
private theorem box27686_30_gram896_checked : box27686_30_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram894_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram896_run (by decide +kernel)

def box27686_30_gram894 : Tree 12 := .split 17 0xa940b783b39890a387939873a940974087a390a3a073a3414031a940a07343717031 1 7 (-102854215098940) box27686_30_gram895 box27686_30_gram896
private theorem box27686_30_gram894_checked : box27686_30_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram890_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram894_run box27686_30_gram894_left_eq box27686_30_gram894_right_eq box27686_30_gram895_checked box27686_30_gram896_checked

def box27686_30_gram890 : Tree 12 := .split 2 0xa983a471 3 7 (4211157207408) box27686_30_gram891 box27686_30_gram894
private theorem box27686_30_gram890_checked : box27686_30_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram889_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram890_run box27686_30_gram890_left_eq box27686_30_gram890_right_eq box27686_30_gram891_checked box27686_30_gram894_checked

private def box27686_30_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram889_right.bind (run row27686Orientation.signs 6 0xa940a983a07375a1a471a341))).map Grid.toRows)
private def box27686_30_gram897_run0 : Option (Grid 12) := box27686_30_gram897_run0Rows.map Grid.ofRows
private theorem box27686_30_gram897_run0_eq : (box27686_30_gram889_right.bind (run row27686Orientation.signs 6 0xa940a983a07375a1a471a341)) = box27686_30_gram897_run0 := by decide +kernel

private theorem box27686_30_gram897_run : box27686_30_gram889_right.bind (run row27686Orientation.signs 6 0xa940a983a07375a1a471a341) = box27686_30_gram897_run0 :=
  box27686_30_gram897_run0_eq

private def box27686_30_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram897_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram897_left : Option (Grid 12) := box27686_30_gram897_leftRows.map Grid.ofRows
private theorem box27686_30_gram897_left_eq : splitChild? row27686Orientation.signs box27686_30_gram897_run0 0 0 3 7 (4211157207408) false = box27686_30_gram897_left := by decide +kernel

private def box27686_30_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram897_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram897_right : Option (Grid 12) := box27686_30_gram897_rightRows.map Grid.ofRows
private theorem box27686_30_gram897_right_eq : splitChild? row27686Orientation.signs box27686_30_gram897_run0 0 0 3 7 (4211157207408) true = box27686_30_gram897_right := by decide +kernel

private def box27686_30_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram897_left.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b7839873605287a1503132a0a94097409140b3a8b39887a381a390a39873a273527391732173a0735371a3413270a9409740b18487a375a390a38493537143717031))).map Grid.toRows)
private def box27686_30_gram898_run0 : Option (Grid 12) := box27686_30_gram898_run0Rows.map Grid.ofRows
private theorem box27686_30_gram898_run0_eq : (box27686_30_gram897_left.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b7839873605287a1503132a0a94097409140b3a8b39887a381a390a39873a273527391732173a0735371a3413270a9409740b18487a375a390a38493537143717031)) = box27686_30_gram898_run0 := by decide +kernel

private def box27686_30_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram898_run0.bind (run row27686Orientation.signs 27 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b783))).map Grid.toRows)
private def box27686_30_gram898_run32 : Option (Grid 12) := box27686_30_gram898_run32Rows.map Grid.ofRows
private theorem box27686_30_gram898_run32_eq : (box27686_30_gram898_run0.bind (run row27686Orientation.signs 27 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b783)) = box27686_30_gram898_run32 := by decide +kernel

private theorem box27686_30_gram898_run : box27686_30_gram897_left.bind (run row27686Orientation.signs 59 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b7839873605287a1503132a0a94097409140b3a8b39887a381a390a39873a273527391732173a0735371a3413270a9409740b18487a375a390a38493537143717031) = box27686_30_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b7839873605287a1503132a0a94097409140b3a8b39887a381a390a39873a273527391732173a0735371a3413270a9409740b18487a375a390a38493537143717031 box27686_30_gram898_run0_eq (box27686_30_gram898_run32_eq)

def box27686_30_gram898 : Tree 12 := .close 59 0x52b6b573b792b562b26192a0b7a8b2a861a5b26592a3b573a273827352732173a653635282a1ba816320b7a8b398b198b193ba83b7839873605287a1503132a0a94097409140b3a8b39887a381a390a39873a273527391732173a0735371a3413270a9409740b18487a375a390a38493537143717031
private theorem box27686_30_gram898_checked : box27686_30_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram897_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram898_run (by decide +kernel)

private def box27686_30_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram897_right.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173ba81537132a0a9409740b39875a390a3b1939873a94097409140b3a8b39887a381a390a398732173a0735371a34140313270a940974087a390a3914343717031))).map Grid.toRows)
private def box27686_30_gram899_run0 : Option (Grid 12) := box27686_30_gram899_run0Rows.map Grid.ofRows
private theorem box27686_30_gram899_run0_eq : (box27686_30_gram897_right.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173ba81537132a0a9409740b39875a390a3b1939873a94097409140b3a8b39887a381a390a398732173a0735371a34140313270a940974087a390a3914343717031)) = box27686_30_gram899_run0 := by decide +kernel

private def box27686_30_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram899_run0.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173))).map Grid.toRows)
private def box27686_30_gram899_run32 : Option (Grid 12) := box27686_30_gram899_run32Rows.map Grid.ofRows
private theorem box27686_30_gram899_run32_eq : (box27686_30_gram899_run0.bind (run row27686Orientation.signs 32 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173)) = box27686_30_gram899_run32 := by decide +kernel

private def box27686_30_gram899_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram899_run32.bind (run row27686Orientation.signs 8 0x21b821a5b175b265b573b792b562b352))).map Grid.toRows)
private def box27686_30_gram899_run64 : Option (Grid 12) := box27686_30_gram899_run64Rows.map Grid.ofRows
private theorem box27686_30_gram899_run64_eq : (box27686_30_gram899_run32.bind (run row27686Orientation.signs 8 0x21b821a5b175b265b573b792b562b352)) = box27686_30_gram899_run64 := by decide +kernel

private theorem box27686_30_gram899_run : box27686_30_gram897_right.bind (run row27686Orientation.signs 72 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173ba81537132a0a9409740b39875a390a3b1939873a94097409140b3a8b39887a381a390a398732173a0735371a34140313270a940974087a390a3914343717031) = box27686_30_gram899_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173ba81537132a0a9409740b39875a390a3b1939873a94097409140b3a8b39887a381a390a398732173a0735371a34140313270a940974087a390a3914343717031 box27686_30_gram899_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173 box27686_30_gram899_run32_eq (box27686_30_gram899_run64_eq))

def box27686_30_gram899 : Tree 12 := .close 72 0x21b821a5b175b265b573b792b562b352b39852b6b1a5b26597a392a39873b573b7929740a9b8b7a8b2a8b265b57382a1ba81b781537192a0b7a8b398b19875a392a390a3b1939873a273827352739173ba81537132a0a9409740b39875a390a3b1939873a94097409140b3a8b39887a381a390a398732173a0735371a34140313270a940974087a390a3914343717031
private theorem box27686_30_gram899_checked : box27686_30_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram897_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram899_run (by decide +kernel)

def box27686_30_gram897 : Tree 12 := .split 6 0xa940a983a07375a1a471a341 3 7 (4211157207408) box27686_30_gram898 box27686_30_gram899
private theorem box27686_30_gram897_checked : box27686_30_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram889_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram897_run box27686_30_gram897_left_eq box27686_30_gram897_right_eq box27686_30_gram898_checked box27686_30_gram899_checked

def box27686_30_gram889 : Tree 12 := .split 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031 1 10 (152108529444469) box27686_30_gram890 box27686_30_gram897
private theorem box27686_30_gram889_checked : box27686_30_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram881_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram889_run box27686_30_gram889_left_eq box27686_30_gram889_right_eq box27686_30_gram890_checked box27686_30_gram897_checked

def box27686_30_gram881 : Tree 12 := .split 4 0x9230914343713270 1 7 (-108467895340889) box27686_30_gram882 box27686_30_gram889
theorem box27686_30_gram881_checked : box27686_30_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram880_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram881_run box27686_30_gram881_left_eq box27686_30_gram881_right_eq box27686_30_gram882_checked box27686_30_gram889_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
