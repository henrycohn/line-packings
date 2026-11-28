module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram112_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_6_gram144_run0 : Option (Grid 12) := box27686_6_gram144_run0Rows.map Grid.ofRows
private theorem box27686_6_gram144_run0_eq : (box27686_6_gram112_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_6_gram144_run0 := by decide +kernel

private theorem box27686_6_gram144_run : box27686_6_gram112_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_6_gram144_run0 :=
  box27686_6_gram144_run0_eq

private def box27686_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram144_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram144_left : Option (Grid 12) := box27686_6_gram144_leftRows.map Grid.ofRows
private theorem box27686_6_gram144_left_eq : splitChild? row27686Orientation.signs box27686_6_gram144_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram144_left := by decide +kernel

private def box27686_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram144_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram144_right : Option (Grid 12) := box27686_6_gram144_rightRows.map Grid.ofRows
private theorem box27686_6_gram144_right_eq : splitChild? row27686Orientation.signs box27686_6_gram144_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram144_right := by decide +kernel

private def box27686_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram144_left.bind (run row27686Orientation.signs 4 0x954187a391434371))).map Grid.toRows)
private def box27686_6_gram145_run0 : Option (Grid 12) := box27686_6_gram145_run0Rows.map Grid.ofRows
private theorem box27686_6_gram145_run0_eq : (box27686_6_gram144_left.bind (run row27686Orientation.signs 4 0x954187a391434371)) = box27686_6_gram145_run0 := by decide +kernel

private theorem box27686_6_gram145_run : box27686_6_gram144_left.bind (run row27686Orientation.signs 4 0x954187a391434371) = box27686_6_gram145_run0 :=
  box27686_6_gram145_run0_eq

private def box27686_6_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram145_run0 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram145_left : Option (Grid 12) := box27686_6_gram145_leftRows.map Grid.ofRows
private theorem box27686_6_gram145_left_eq : splitChild? row27686Orientation.signs box27686_6_gram145_run0 0 0 1 7 (-134486167441727) false = box27686_6_gram145_left := by decide +kernel

private def box27686_6_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram145_run0 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram145_right : Option (Grid 12) := box27686_6_gram145_rightRows.map Grid.ofRows
private theorem box27686_6_gram145_right_eq : splitChild? row27686Orientation.signs box27686_6_gram145_run0 0 0 1 7 (-134486167441727) true = box27686_6_gram145_right := by decide +kernel

private def box27686_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram145_left.bind (run row27686Orientation.signs 29 0x87939173809198409740914091739073847184a780a387938493a041504140319870a940974080a3a073a9539543a47154714371974175417031))).map Grid.toRows)
private def box27686_6_gram146_run0 : Option (Grid 12) := box27686_6_gram146_run0Rows.map Grid.ofRows
private theorem box27686_6_gram146_run0_eq : (box27686_6_gram145_left.bind (run row27686Orientation.signs 29 0x87939173809198409740914091739073847184a780a387938493a041504140319870a940974080a3a073a9539543a47154714371974175417031)) = box27686_6_gram146_run0 := by decide +kernel

private theorem box27686_6_gram146_run : box27686_6_gram145_left.bind (run row27686Orientation.signs 29 0x87939173809198409740914091739073847184a780a387938493a041504140319870a940974080a3a073a9539543a47154714371974175417031) = box27686_6_gram146_run0 :=
  box27686_6_gram146_run0_eq

private def box27686_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram146_run0 0 0 1 10 (181549328355761) false).map Grid.toRows)
private def box27686_6_gram146_left : Option (Grid 12) := box27686_6_gram146_leftRows.map Grid.ofRows
private theorem box27686_6_gram146_left_eq : splitChild? row27686Orientation.signs box27686_6_gram146_run0 0 0 1 10 (181549328355761) false = box27686_6_gram146_left := by decide +kernel

private def box27686_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram146_run0 0 0 1 10 (181549328355761) true).map Grid.toRows)
private def box27686_6_gram146_right : Option (Grid 12) := box27686_6_gram146_rightRows.map Grid.ofRows
private theorem box27686_6_gram146_right_eq : splitChild? row27686Orientation.signs box27686_6_gram146_run0 0 0 1 10 (181549328355761) true = box27686_6_gram146_right := by decide +kernel

private def box27686_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram146_left.bind (run row27686Orientation.signs 32 0xb197b175917475b397a375a3b783b573b173b753a341a490b3a973a9a9b8b7a8b375b573ba81b781b198b193b398a9739873a341a0419840b7a884a787a375a1a471a451a051a341))).map Grid.toRows)
private def box27686_6_gram147_run0 : Option (Grid 12) := box27686_6_gram147_run0Rows.map Grid.ofRows
private theorem box27686_6_gram147_run0_eq : (box27686_6_gram146_left.bind (run row27686Orientation.signs 32 0xb197b175917475b397a375a3b783b573b173b753a341a490b3a973a9a9b8b7a8b375b573ba81b781b198b193b398a9739873a341a0419840b7a884a787a375a1a471a451a051a341)) = box27686_6_gram147_run0 := by decide +kernel

private def box27686_6_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram147_run0.bind (run row27686Orientation.signs 4 0xb197b175917475b3))).map Grid.toRows)
private def box27686_6_gram147_run32 : Option (Grid 12) := box27686_6_gram147_run32Rows.map Grid.ofRows
private theorem box27686_6_gram147_run32_eq : (box27686_6_gram147_run0.bind (run row27686Orientation.signs 4 0xb197b175917475b3)) = box27686_6_gram147_run32 := by decide +kernel

private theorem box27686_6_gram147_run : box27686_6_gram146_left.bind (run row27686Orientation.signs 36 0xb197b175917475b397a375a3b783b573b173b753a341a490b3a973a9a9b8b7a8b375b573ba81b781b198b193b398a9739873a341a0419840b7a884a787a375a1a471a451a051a341) = box27686_6_gram147_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb197b175917475b397a375a3b783b573b173b753a341a490b3a973a9a9b8b7a8b375b573ba81b781b198b193b398a9739873a341a0419840b7a884a787a375a1a471a451a051a341 box27686_6_gram147_run0_eq (box27686_6_gram147_run32_eq)

def box27686_6_gram147 : Tree 12 := .close 36 0xb197b175917475b397a375a3b783b573b173b753a341a490b3a973a9a9b8b7a8b375b573ba81b781b198b193b398a9739873a341a0419840b7a884a787a375a1a471a451a051a341
private theorem box27686_6_gram147_checked : box27686_6_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram146_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram147_run (by decide +kernel)

private def box27686_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram146_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram148_run0 : Option (Grid 12) := box27686_6_gram148_run0Rows.map Grid.ofRows
private theorem box27686_6_gram148_run0_eq : (box27686_6_gram146_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram148_run0 := by decide +kernel

private theorem box27686_6_gram148_run : box27686_6_gram146_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram148_run0 :=
  box27686_6_gram148_run0_eq

def box27686_6_gram148 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram148_checked : box27686_6_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram146_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram148_run (by decide +kernel)

def box27686_6_gram146 : Tree 12 := .split 29 0x87939173809198409740914091739073847184a780a387938493a041504140319870a940974080a3a073a9539543a47154714371974175417031 1 10 (181549328355761) box27686_6_gram147 box27686_6_gram148
private theorem box27686_6_gram146_checked : box27686_6_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram145_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram146_run box27686_6_gram146_left_eq box27686_6_gram146_right_eq box27686_6_gram147_checked box27686_6_gram148_checked

private def box27686_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram145_right.bind (run row27686Orientation.signs 15 0x8793849398714031a9409740a073a95395439143a4715471437197417031))).map Grid.toRows)
private def box27686_6_gram149_run0 : Option (Grid 12) := box27686_6_gram149_run0Rows.map Grid.ofRows
private theorem box27686_6_gram149_run0_eq : (box27686_6_gram145_right.bind (run row27686Orientation.signs 15 0x8793849398714031a9409740a073a95395439143a4715471437197417031)) = box27686_6_gram149_run0 := by decide +kernel

private theorem box27686_6_gram149_run : box27686_6_gram145_right.bind (run row27686Orientation.signs 15 0x8793849398714031a9409740a073a95395439143a4715471437197417031) = box27686_6_gram149_run0 :=
  box27686_6_gram149_run0_eq

private def box27686_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram149_run0 0 0 1 10 (181354550255981) false).map Grid.toRows)
private def box27686_6_gram149_left : Option (Grid 12) := box27686_6_gram149_leftRows.map Grid.ofRows
private theorem box27686_6_gram149_left_eq : splitChild? row27686Orientation.signs box27686_6_gram149_run0 0 0 1 10 (181354550255981) false = box27686_6_gram149_left := by decide +kernel

private def box27686_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram149_run0 0 0 1 10 (181354550255981) true).map Grid.toRows)
private def box27686_6_gram149_right : Option (Grid 12) := box27686_6_gram149_rightRows.map Grid.ofRows
private theorem box27686_6_gram149_right_eq : splitChild? row27686Orientation.signs box27686_6_gram149_run0 0 0 1 10 (181354550255981) true = box27686_6_gram149_right := by decide +kernel

private def box27686_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram149_left.bind (run row27686Orientation.signs 9 0x9740984087a380a38471a341a04175a1a471))).map Grid.toRows)
private def box27686_6_gram150_run0 : Option (Grid 12) := box27686_6_gram150_run0Rows.map Grid.ofRows
private theorem box27686_6_gram150_run0_eq : (box27686_6_gram149_left.bind (run row27686Orientation.signs 9 0x9740984087a380a38471a341a04175a1a471)) = box27686_6_gram150_run0 := by decide +kernel

private theorem box27686_6_gram150_run : box27686_6_gram149_left.bind (run row27686Orientation.signs 9 0x9740984087a380a38471a341a04175a1a471) = box27686_6_gram150_run0 :=
  box27686_6_gram150_run0_eq

private def box27686_6_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram150_run0 0 0 3 7 (-24309996458562) false).map Grid.toRows)
private def box27686_6_gram150_left : Option (Grid 12) := box27686_6_gram150_leftRows.map Grid.ofRows
private theorem box27686_6_gram150_left_eq : splitChild? row27686Orientation.signs box27686_6_gram150_run0 0 0 3 7 (-24309996458562) false = box27686_6_gram150_left := by decide +kernel

private def box27686_6_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram150_run0 0 0 3 7 (-24309996458562) true).map Grid.toRows)
private def box27686_6_gram150_right : Option (Grid 12) := box27686_6_gram150_rightRows.map Grid.ofRows
private theorem box27686_6_gram150_right_eq : splitChild? row27686Orientation.signs box27686_6_gram150_run0 0 0 3 7 (-24309996458562) true = box27686_6_gram150_right := by decide +kernel

private def box27686_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram150_left.bind (run row27686Orientation.signs 26 0x75b995b8b7a8b793b573ba81b398b198b375b794b193b783978398739573857381738571b39887a375a3879398739743a3714371))).map Grid.toRows)
private def box27686_6_gram151_run0 : Option (Grid 12) := box27686_6_gram151_run0Rows.map Grid.ofRows
private theorem box27686_6_gram151_run0_eq : (box27686_6_gram150_left.bind (run row27686Orientation.signs 26 0x75b995b8b7a8b793b573ba81b398b198b375b794b193b783978398739573857381738571b39887a375a3879398739743a3714371)) = box27686_6_gram151_run0 := by decide +kernel

private theorem box27686_6_gram151_run : box27686_6_gram150_left.bind (run row27686Orientation.signs 26 0x75b995b8b7a8b793b573ba81b398b198b375b794b193b783978398739573857381738571b39887a375a3879398739743a3714371) = box27686_6_gram151_run0 :=
  box27686_6_gram151_run0_eq

def box27686_6_gram151 : Tree 12 := .close 26 0x75b995b8b7a8b793b573ba81b398b198b375b794b193b783978398739573857381738571b39887a375a3879398739743a3714371
private theorem box27686_6_gram151_checked : box27686_6_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram151_run (by decide +kernel)

private def box27686_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram150_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a852b6b375b793b783b573ba81b398b198b375b7948793b193b7839783a9739873b57352739173817332709740b7a8b39887a38793b78398737031))).map Grid.toRows)
private def box27686_6_gram152_run0 : Option (Grid 12) := box27686_6_gram152_run0Rows.map Grid.ofRows
private theorem box27686_6_gram152_run0_eq : (box27686_6_gram150_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a852b6b375b793b783b573ba81b398b198b375b7948793b193b7839783a9739873b57352739173817332709740b7a8b39887a38793b78398737031)) = box27686_6_gram152_run0 := by decide +kernel

private def box27686_6_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram152_run0.bind (run row27686Orientation.signs 4 0xb265b573b273b753))).map Grid.toRows)
private def box27686_6_gram152_run32 : Option (Grid 12) := box27686_6_gram152_run32Rows.map Grid.ofRows
private theorem box27686_6_gram152_run32_eq : (box27686_6_gram152_run0.bind (run row27686Orientation.signs 4 0xb265b573b273b753)) = box27686_6_gram152_run32 := by decide +kernel

private theorem box27686_6_gram152_run : box27686_6_gram150_right.bind (run row27686Orientation.signs 36 0xb265b573b273b753b3a9a9b8b7a852b6b375b793b783b573ba81b398b198b375b7948793b193b7839783a9739873b57352739173817332709740b7a8b39887a38793b78398737031) = box27686_6_gram152_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb265b573b273b753b3a9a9b8b7a852b6b375b793b783b573ba81b398b198b375b7948793b193b7839783a9739873b57352739173817332709740b7a8b39887a38793b78398737031 box27686_6_gram152_run0_eq (box27686_6_gram152_run32_eq)

def box27686_6_gram152 : Tree 12 := .close 36 0xb265b573b273b753b3a9a9b8b7a852b6b375b793b783b573ba81b398b198b375b7948793b193b7839783a9739873b57352739173817332709740b7a8b39887a38793b78398737031
private theorem box27686_6_gram152_checked : box27686_6_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram152_run (by decide +kernel)

def box27686_6_gram150 : Tree 12 := .split 9 0x9740984087a380a38471a341a04175a1a471 3 7 (-24309996458562) box27686_6_gram151 box27686_6_gram152
private theorem box27686_6_gram150_checked : box27686_6_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram150_run box27686_6_gram150_left_eq box27686_6_gram150_right_eq box27686_6_gram151_checked box27686_6_gram152_checked

private def box27686_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram149_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram153_run0 : Option (Grid 12) := box27686_6_gram153_run0Rows.map Grid.ofRows
private theorem box27686_6_gram153_run0_eq : (box27686_6_gram149_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram153_run0 := by decide +kernel

private theorem box27686_6_gram153_run : box27686_6_gram149_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram153_run0 :=
  box27686_6_gram153_run0_eq

def box27686_6_gram153 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram153_checked : box27686_6_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram149_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram153_run (by decide +kernel)

def box27686_6_gram149 : Tree 12 := .split 15 0x8793849398714031a9409740a073a95395439143a4715471437197417031 1 10 (181354550255981) box27686_6_gram150 box27686_6_gram153
private theorem box27686_6_gram149_checked : box27686_6_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram145_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram149_run box27686_6_gram149_left_eq box27686_6_gram149_right_eq box27686_6_gram150_checked box27686_6_gram153_checked

def box27686_6_gram145 : Tree 12 := .split 4 0x954187a391434371 1 7 (-134486167441727) box27686_6_gram146 box27686_6_gram149
private theorem box27686_6_gram145_checked : box27686_6_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram145_run box27686_6_gram145_left_eq box27686_6_gram145_right_eq box27686_6_gram146_checked box27686_6_gram149_checked

private def box27686_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram144_right.bind (run row27686Orientation.signs 10 0xa95395409541403143755073547187a375a37031))).map Grid.toRows)
private def box27686_6_gram154_run0 : Option (Grid 12) := box27686_6_gram154_run0Rows.map Grid.ofRows
private theorem box27686_6_gram154_run0_eq : (box27686_6_gram144_right.bind (run row27686Orientation.signs 10 0xa95395409541403143755073547187a375a37031)) = box27686_6_gram154_run0 := by decide +kernel

private theorem box27686_6_gram154_run : box27686_6_gram144_right.bind (run row27686Orientation.signs 10 0xa95395409541403143755073547187a375a37031) = box27686_6_gram154_run0 :=
  box27686_6_gram154_run0_eq

private def box27686_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram154_run0 0 0 1 7 (-134486167441727) false).map Grid.toRows)
private def box27686_6_gram154_left : Option (Grid 12) := box27686_6_gram154_leftRows.map Grid.ofRows
private theorem box27686_6_gram154_left_eq : splitChild? row27686Orientation.signs box27686_6_gram154_run0 0 0 1 7 (-134486167441727) false = box27686_6_gram154_left := by decide +kernel

private def box27686_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram154_run0 0 0 1 7 (-134486167441727) true).map Grid.toRows)
private def box27686_6_gram154_right : Option (Grid 12) := box27686_6_gram154_rightRows.map Grid.ofRows
private theorem box27686_6_gram154_right_eq : splitChild? row27686Orientation.signs box27686_6_gram154_run0 0 0 1 7 (-134486167441727) true = box27686_6_gram154_right := by decide +kernel

private def box27686_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram154_left.bind (run row27686Orientation.signs 32 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b7839873a351503198409740879384938073547153714031984084a74375705487a375a3879384939073a3519870a9409740a0738073a47154715371974175317031))).map Grid.toRows)
private def box27686_6_gram155_run0 : Option (Grid 12) := box27686_6_gram155_run0Rows.map Grid.ofRows
private theorem box27686_6_gram155_run0_eq : (box27686_6_gram154_left.bind (run row27686Orientation.signs 32 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b7839873a351503198409740879384938073547153714031984084a74375705487a375a3879384939073a3519870a9409740a0738073a47154715371974175317031)) = box27686_6_gram155_run0 := by decide +kernel

private def box27686_6_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram155_run0.bind (run row27686Orientation.signs 32 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b783))).map Grid.toRows)
private def box27686_6_gram155_run32 : Option (Grid 12) := box27686_6_gram155_run32Rows.map Grid.ofRows
private theorem box27686_6_gram155_run32_eq : (box27686_6_gram155_run0.bind (run row27686Orientation.signs 32 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b783)) = box27686_6_gram155_run32 := by decide +kernel

private def box27686_6_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram155_run32.bind (run row27686Orientation.signs 25 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371))).map Grid.toRows)
private def box27686_6_gram155_run64 : Option (Grid 12) := box27686_6_gram155_run64Rows.map Grid.ofRows
private theorem box27686_6_gram155_run64_eq : (box27686_6_gram155_run32.bind (run row27686Orientation.signs 25 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371)) = box27686_6_gram155_run64 := by decide +kernel

private theorem box27686_6_gram155_run : box27686_6_gram154_left.bind (run row27686Orientation.signs 89 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b7839873a351503198409740879384938073547153714031984084a74375705487a375a3879384939073a3519870a9409740a0738073a47154715371974175317031) = box27686_6_gram155_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b7839873a351503198409740879384938073547153714031984084a74375705487a375a3879384939073a3519870a9409740a0738073a47154715371974175317031 box27686_6_gram155_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b783 box27686_6_gram155_run32_eq (box27686_6_gram155_run64_eq))

def box27686_6_gram155 : Tree 12 := .close 89 0xb397b375b7a3ba93b793b783ba73b3a9a9b8b7a8b37575a3ba81b781a351b7a8b398b19891a5b193a97398739573ba815371974095b8b375705487a375a38793b193b783b57385739173a3515031b39885a7b375b7839873b5735471537140319740b7a8b3984375705487a375a38793b7839873a351503198409740879384938073547153714031984084a74375705487a375a3879384939073a3519870a9409740a0738073a47154715371974175317031
private theorem box27686_6_gram155_checked : box27686_6_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram155_run (by decide +kernel)

private def box27686_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram154_right.bind (run row27686Orientation.signs 7 0x9871917397404031437197417031))).map Grid.toRows)
private def box27686_6_gram156_run0 : Option (Grid 12) := box27686_6_gram156_run0Rows.map Grid.ofRows
private theorem box27686_6_gram156_run0_eq : (box27686_6_gram154_right.bind (run row27686Orientation.signs 7 0x9871917397404031437197417031)) = box27686_6_gram156_run0 := by decide +kernel

private theorem box27686_6_gram156_run : box27686_6_gram154_right.bind (run row27686Orientation.signs 7 0x9871917397404031437197417031) = box27686_6_gram156_run0 :=
  box27686_6_gram156_run0_eq

private def box27686_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram156_run0 0 0 1 10 (181549328355761) false).map Grid.toRows)
private def box27686_6_gram156_left : Option (Grid 12) := box27686_6_gram156_leftRows.map Grid.ofRows
private theorem box27686_6_gram156_left_eq : splitChild? row27686Orientation.signs box27686_6_gram156_run0 0 0 1 10 (181549328355761) false = box27686_6_gram156_left := by decide +kernel

private def box27686_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram156_run0 0 0 1 10 (181549328355761) true).map Grid.toRows)
private def box27686_6_gram156_right : Option (Grid 12) := box27686_6_gram156_rightRows.map Grid.ofRows
private theorem box27686_6_gram156_right_eq : splitChild? row27686Orientation.signs box27686_6_gram156_run0 0 0 1 10 (181549328355761) true = box27686_6_gram156_right := by decide +kernel

private def box27686_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram156_left.bind (run row27686Orientation.signs 16 0x9840847184a787938493a940984084a780a387938493a341a04175a1a471a051))).map Grid.toRows)
private def box27686_6_gram157_run0 : Option (Grid 12) := box27686_6_gram157_run0Rows.map Grid.ofRows
private theorem box27686_6_gram157_run0_eq : (box27686_6_gram156_left.bind (run row27686Orientation.signs 16 0x9840847184a787938493a940984084a780a387938493a341a04175a1a471a051)) = box27686_6_gram157_run0 := by decide +kernel

private theorem box27686_6_gram157_run : box27686_6_gram156_left.bind (run row27686Orientation.signs 16 0x9840847184a787938493a940984084a780a387938493a341a04175a1a471a051) = box27686_6_gram157_run0 :=
  box27686_6_gram157_run0_eq

private def box27686_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram157_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram157_left : Option (Grid 12) := box27686_6_gram157_leftRows.map Grid.ofRows
private theorem box27686_6_gram157_left_eq : splitChild? row27686Orientation.signs box27686_6_gram157_run0 0 0 3 7 (-219439702473) false = box27686_6_gram157_left := by decide +kernel

private def box27686_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram157_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram157_right : Option (Grid 12) := box27686_6_gram157_rightRows.map Grid.ofRows
private theorem box27686_6_gram157_right_eq : splitChild? row27686Orientation.signs box27686_6_gram157_run0 0 0 3 7 (-219439702473) true = box27686_6_gram157_right := by decide +kernel

private def box27686_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram157_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a273b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b39887a3879397839873527321739073a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_6_gram158_run0 : Option (Grid 12) := box27686_6_gram158_run0Rows.map Grid.ofRows
private theorem box27686_6_gram158_run0_eq : (box27686_6_gram157_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a273b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b39887a3879397839873527321739073a34140313270974087a3907343717031)) = box27686_6_gram158_run0 := by decide +kernel

private def box27686_6_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram158_run0.bind (run row27686Orientation.signs 8 0xa152a25152b6b265b573b273a273b781))).map Grid.toRows)
private def box27686_6_gram158_run32 : Option (Grid 12) := box27686_6_gram158_run32Rows.map Grid.ofRows
private theorem box27686_6_gram158_run32_eq : (box27686_6_gram158_run0.bind (run row27686Orientation.signs 8 0xa152a25152b6b265b573b273a273b781)) = box27686_6_gram158_run32 := by decide +kernel

private theorem box27686_6_gram158_run : box27686_6_gram157_left.bind (run row27686Orientation.signs 40 0xa152a25152b6b265b573b273a273b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b39887a3879397839873527321739073a34140313270974087a3907343717031) = box27686_6_gram158_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa152a25152b6b265b573b273a273b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b39887a3879397839873527321739073a34140313270974087a3907343717031 box27686_6_gram158_run0_eq (box27686_6_gram158_run32_eq)

def box27686_6_gram158 : Tree 12 := .close 40 0xa152a25152b6b265b573b273a273b781a341a490b3a9a9b8b7a88793ba819740b198b193a97398739173817390739740b39887a3879397839873527321739073a34140313270974087a3907343717031
private theorem box27686_6_gram158_checked : box27686_6_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram158_run (by decide +kernel)

private def box27686_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram157_right.bind (run row27686Orientation.signs 7 0xb39887939873974087a390737031))).map Grid.toRows)
private def box27686_6_gram159_run0 : Option (Grid 12) := box27686_6_gram159_run0Rows.map Grid.ofRows
private theorem box27686_6_gram159_run0_eq : (box27686_6_gram157_right.bind (run row27686Orientation.signs 7 0xb39887939873974087a390737031)) = box27686_6_gram159_run0 := by decide +kernel

private theorem box27686_6_gram159_run : box27686_6_gram157_right.bind (run row27686Orientation.signs 7 0xb39887939873974087a390737031) = box27686_6_gram159_run0 :=
  box27686_6_gram159_run0_eq

private def box27686_6_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram159_run0 0 0 1 7 (-122720377213219) false).map Grid.toRows)
private def box27686_6_gram159_left : Option (Grid 12) := box27686_6_gram159_leftRows.map Grid.ofRows
private theorem box27686_6_gram159_left_eq : splitChild? row27686Orientation.signs box27686_6_gram159_run0 0 0 1 7 (-122720377213219) false = box27686_6_gram159_left := by decide +kernel

private def box27686_6_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram159_run0 0 0 1 7 (-122720377213219) true).map Grid.toRows)
private def box27686_6_gram159_right : Option (Grid 12) := box27686_6_gram159_rightRows.map Grid.ofRows
private theorem box27686_6_gram159_right_eq : splitChild? row27686Orientation.signs box27686_6_gram159_run0 0 0 1 7 (-122720377213219) true = box27686_6_gram159_right := by decide +kernel

private def box27686_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram159_left.bind (run row27686Orientation.signs 21 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031))).map Grid.toRows)
private def box27686_6_gram160_run0 : Option (Grid 12) := box27686_6_gram160_run0Rows.map Grid.ofRows
private theorem box27686_6_gram160_run0_eq : (box27686_6_gram159_left.bind (run row27686Orientation.signs 21 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031)) = box27686_6_gram160_run0 := by decide +kernel

private theorem box27686_6_gram160_run : box27686_6_gram159_left.bind (run row27686Orientation.signs 21 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031) = box27686_6_gram160_run0 :=
  box27686_6_gram160_run0_eq

def box27686_6_gram160 : Tree 12 := .close 21 0x85b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031
private theorem box27686_6_gram160_checked : box27686_6_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram159_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram160_run (by decide +kernel)

private def box27686_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram159_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b573ba32b398b2659873b573a2735273537132709740b7a887a375a3b783a3717031))).map Grid.toRows)
private def box27686_6_gram161_run0 : Option (Grid 12) := box27686_6_gram161_run0Rows.map Grid.ofRows
private theorem box27686_6_gram161_run0_eq : (box27686_6_gram159_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b573ba32b398b2659873b573a2735273537132709740b7a887a375a3b783a3717031)) = box27686_6_gram161_run0 := by decide +kernel

private theorem box27686_6_gram161_run : box27686_6_gram159_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b573ba32b398b2659873b573a2735273537132709740b7a887a375a3b783a3717031) = box27686_6_gram161_run0 :=
  box27686_6_gram161_run0_eq

def box27686_6_gram161 : Tree 12 := .close 19 0x52b6b2a3b573ba32b398b2659873b573a2735273537132709740b7a887a375a3b783a3717031
private theorem box27686_6_gram161_checked : box27686_6_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram161_run (by decide +kernel)

def box27686_6_gram159 : Tree 12 := .split 7 0xb39887939873974087a390737031 1 7 (-122720377213219) box27686_6_gram160 box27686_6_gram161
private theorem box27686_6_gram159_checked : box27686_6_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram157_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram159_run box27686_6_gram159_left_eq box27686_6_gram159_right_eq box27686_6_gram160_checked box27686_6_gram161_checked

def box27686_6_gram157 : Tree 12 := .split 16 0x9840847184a787938493a940984084a780a387938493a341a04175a1a471a051 3 7 (-219439702473) box27686_6_gram158 box27686_6_gram159
private theorem box27686_6_gram157_checked : box27686_6_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram157_run box27686_6_gram157_left_eq box27686_6_gram157_right_eq box27686_6_gram158_checked box27686_6_gram159_checked

private def box27686_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram156_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram162_run0 : Option (Grid 12) := box27686_6_gram162_run0Rows.map Grid.ofRows
private theorem box27686_6_gram162_run0_eq : (box27686_6_gram156_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram162_run0 := by decide +kernel

private theorem box27686_6_gram162_run : box27686_6_gram156_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram162_run0 :=
  box27686_6_gram162_run0_eq

def box27686_6_gram162 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram162_checked : box27686_6_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram162_run (by decide +kernel)

def box27686_6_gram156 : Tree 12 := .split 7 0x9871917397404031437197417031 1 10 (181549328355761) box27686_6_gram157 box27686_6_gram162
private theorem box27686_6_gram156_checked : box27686_6_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram156_run box27686_6_gram156_left_eq box27686_6_gram156_right_eq box27686_6_gram157_checked box27686_6_gram162_checked

def box27686_6_gram154 : Tree 12 := .split 10 0xa95395409541403143755073547187a375a37031 1 7 (-134486167441727) box27686_6_gram155 box27686_6_gram156
private theorem box27686_6_gram154_checked : box27686_6_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram154_run box27686_6_gram154_left_eq box27686_6_gram154_right_eq box27686_6_gram155_checked box27686_6_gram156_checked

def box27686_6_gram144 : Tree 12 := .split 5 0x437575a354a1a451a351 3 7 (-12295930791605) box27686_6_gram145 box27686_6_gram154
theorem box27686_6_gram144_checked : box27686_6_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram112_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram144_run box27686_6_gram144_left_eq box27686_6_gram144_right_eq box27686_6_gram145_checked box27686_6_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
