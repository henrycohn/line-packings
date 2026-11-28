module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_14_gram20_run : box27688_14_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram19_left

private def box27688_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram19_left 0 0 3 7 (47559797576208) false).map Grid.toRows)
private def box27688_14_gram20_left : Option (Grid 12) := box27688_14_gram20_leftRows.map Grid.ofRows
private theorem box27688_14_gram20_left_eq : splitChild? row27688Orientation.signs box27688_14_gram19_left 0 0 3 7 (47559797576208) false = box27688_14_gram20_left := by decide +kernel

private def box27688_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram19_left 0 0 3 7 (47559797576208) true).map Grid.toRows)
private def box27688_14_gram20_right : Option (Grid 12) := box27688_14_gram20_rightRows.map Grid.ofRows
private theorem box27688_14_gram20_right_eq : splitChild? row27688Orientation.signs box27688_14_gram19_left 0 0 3 7 (47559797576208) true = box27688_14_gram20_right := by decide +kernel

private theorem box27688_14_gram21_run : box27688_14_gram20_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram20_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram20_left

private def box27688_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram20_left 0 0 1 7 (-104467474096287) false).map Grid.toRows)
private def box27688_14_gram21_left : Option (Grid 12) := box27688_14_gram21_leftRows.map Grid.ofRows
private theorem box27688_14_gram21_left_eq : splitChild? row27688Orientation.signs box27688_14_gram20_left 0 0 1 7 (-104467474096287) false = box27688_14_gram21_left := by decide +kernel

private def box27688_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram20_left 0 0 1 7 (-104467474096287) true).map Grid.toRows)
private def box27688_14_gram21_right : Option (Grid 12) := box27688_14_gram21_rightRows.map Grid.ofRows
private theorem box27688_14_gram21_right_eq : splitChild? row27688Orientation.signs box27688_14_gram20_left 0 0 1 7 (-104467474096287) true = box27688_14_gram21_right := by decide +kernel

private def box27688_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram21_left.bind (run row27688Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27688_14_gram22_run0 : Option (Grid 12) := box27688_14_gram22_run0Rows.map Grid.ofRows
private theorem box27688_14_gram22_run0_eq : (box27688_14_gram21_left.bind (run row27688Orientation.signs 2 0x32717531)) = box27688_14_gram22_run0 := by decide +kernel

private theorem box27688_14_gram22_run : box27688_14_gram21_left.bind (run row27688Orientation.signs 2 0x32717531) = box27688_14_gram22_run0 :=
  box27688_14_gram22_run0_eq

private def box27688_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram22_run0 0 0 3 7 (38169079917459) false).map Grid.toRows)
private def box27688_14_gram22_left : Option (Grid 12) := box27688_14_gram22_leftRows.map Grid.ofRows
private theorem box27688_14_gram22_left_eq : splitChild? row27688Orientation.signs box27688_14_gram22_run0 0 0 3 7 (38169079917459) false = box27688_14_gram22_left := by decide +kernel

private def box27688_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram22_run0 0 0 3 7 (38169079917459) true).map Grid.toRows)
private def box27688_14_gram22_right : Option (Grid 12) := box27688_14_gram22_rightRows.map Grid.ofRows
private theorem box27688_14_gram22_right_eq : splitChild? row27688Orientation.signs box27688_14_gram22_run0 0 0 3 7 (38169079917459) true = box27688_14_gram22_right := by decide +kernel

private def box27688_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram22_left.bind (run row27688Orientation.signs 29 0x76b2b273b173b371b397b276b1a5b5739740b397b197b19390739740b397917390739740a17375325481974140313270a3878473917343717031))).map Grid.toRows)
private def box27688_14_gram23_run0 : Option (Grid 12) := box27688_14_gram23_run0Rows.map Grid.ofRows
private theorem box27688_14_gram23_run0_eq : (box27688_14_gram22_left.bind (run row27688Orientation.signs 29 0x76b2b273b173b371b397b276b1a5b5739740b397b197b19390739740b397917390739740a17375325481974140313270a3878473917343717031)) = box27688_14_gram23_run0 := by decide +kernel

private theorem box27688_14_gram23_run : box27688_14_gram22_left.bind (run row27688Orientation.signs 29 0x76b2b273b173b371b397b276b1a5b5739740b397b197b19390739740b397917390739740a17375325481974140313270a3878473917343717031) = box27688_14_gram23_run0 :=
  box27688_14_gram23_run0_eq

private def box27688_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram23_run0 0 0 1 7 (-109873839227543) false).map Grid.toRows)
private def box27688_14_gram23_left : Option (Grid 12) := box27688_14_gram23_leftRows.map Grid.ofRows
private theorem box27688_14_gram23_left_eq : splitChild? row27688Orientation.signs box27688_14_gram23_run0 0 0 1 7 (-109873839227543) false = box27688_14_gram23_left := by decide +kernel

private def box27688_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram23_run0 0 0 1 7 (-109873839227543) true).map Grid.toRows)
private def box27688_14_gram23_right : Option (Grid 12) := box27688_14_gram23_rightRows.map Grid.ofRows
private theorem box27688_14_gram23_right_eq : splitChild? row27688Orientation.signs box27688_14_gram23_run0 0 0 1 7 (-109873839227543) true = box27688_14_gram23_right := by decide +kernel

private def box27688_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram23_left.bind (run row27688Orientation.signs 32 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b3716370974063b9b3976097a287b1a575a39673b573b2732173907375a1b371827140316370327097406320b1a5a173817390736072b57163714371327175317031))).map Grid.toRows)
private def box27688_14_gram24_run0 : Option (Grid 12) := box27688_14_gram24_run0Rows.map Grid.ofRows
private theorem box27688_14_gram24_run0_eq : (box27688_14_gram23_left.bind (run row27688Orientation.signs 32 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b3716370974063b9b3976097a287b1a575a39673b573b2732173907375a1b371827140316370327097406320b1a5a173817390736072b57163714371327175317031)) = box27688_14_gram24_run0 := by decide +kernel

private def box27688_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram24_run0.bind (run row27688Orientation.signs 32 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b371))).map Grid.toRows)
private def box27688_14_gram24_run32 : Option (Grid 12) := box27688_14_gram24_run32Rows.map Grid.ofRows
private theorem box27688_14_gram24_run32_eq : (box27688_14_gram24_run0.bind (run row27688Orientation.signs 32 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b371)) = box27688_14_gram24_run32 := by decide +kernel

private def box27688_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram24_run32.bind (run row27688Orientation.signs 32 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571))).map Grid.toRows)
private def box27688_14_gram24_run64 : Option (Grid 12) := box27688_14_gram24_run64Rows.map Grid.ofRows
private theorem box27688_14_gram24_run64_eq : (box27688_14_gram24_run32.bind (run row27688Orientation.signs 32 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571)) = box27688_14_gram24_run64 := by decide +kernel

private def box27688_14_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram24_run64.bind (run row27688Orientation.signs 2 0xa162a152))).map Grid.toRows)
private def box27688_14_gram24_run96 : Option (Grid 12) := box27688_14_gram24_run96Rows.map Grid.ofRows
private theorem box27688_14_gram24_run96_eq : (box27688_14_gram24_run64.bind (run row27688Orientation.signs 2 0xa162a152)) = box27688_14_gram24_run96 := by decide +kernel

private theorem box27688_14_gram24_run : box27688_14_gram23_left.bind (run row27688Orientation.signs 98 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b3716370974063b9b3976097a287b1a575a39673b573b2732173907375a1b371827140316370327097406320b1a5a173817390736072b57163714371327175317031) = box27688_14_gram24_run96 :=
  run_from_eq row27688Orientation.signs 32 66 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b3716370974063b9b3976097a287b1a575a39673b573b2732173907375a1b371827140316370327097406320b1a5a173817390736072b57163714371327175317031 box27688_14_gram24_run0_eq (run_from_eq row27688Orientation.signs 32 34 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b371 box27688_14_gram24_run32_eq (run_from_eq row27688Orientation.signs 32 2 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571 box27688_14_gram24_run64_eq (box27688_14_gram24_run96_eq)))

def box27688_14_gram24 : Tree 12 := .close 98 0xa162a152a6326132a6b1a2b132b152a1b26163b761b7b39752b621b6b1a561a5b7a3a673b273b173b263a1527632637063b7b397a28752b6b276b7a3b27360737632b571b371a371827163b781a7b1a5a1527632753263b9b39752b69673b573b273b17376327532b3716370974063b9b39752b6b1a59673b573b2739073607376b2b3716370974063b9b3976097a287b1a575a39673b573b2732173907375a1b371827140316370327097406320b1a5a173817390736072b57163714371327175317031
private theorem box27688_14_gram24_checked : box27688_14_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram24_run (by decide +kernel)

private def box27688_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram23_right.bind (run row27688Orientation.signs 32 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b2739073607376b2b37196709740632063b9b397a287b1a575a3b573b27382732173907376b275a1b3714031967032709740b1a5b273a17390736072b571b371437175417031))).map Grid.toRows)
private def box27688_14_gram25_run0 : Option (Grid 12) := box27688_14_gram25_run0Rows.map Grid.ofRows
private theorem box27688_14_gram25_run0_eq : (box27688_14_gram23_right.bind (run row27688Orientation.signs 32 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b2739073607376b2b37196709740632063b9b397a287b1a575a3b573b27382732173907376b275a1b3714031967032709740b1a5b273a17390736072b571b371437175417031)) = box27688_14_gram25_run0 := by decide +kernel

private def box27688_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram25_run0.bind (run row27688Orientation.signs 32 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b27390736073))).map Grid.toRows)
private def box27688_14_gram25_run32 : Option (Grid 12) := box27688_14_gram25_run32Rows.map Grid.ofRows
private theorem box27688_14_gram25_run32_eq : (box27688_14_gram25_run0.bind (run row27688Orientation.signs 32 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b27390736073)) = box27688_14_gram25_run32 := by decide +kernel

private def box27688_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram25_run32.bind (run row27688Orientation.signs 32 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276))).map Grid.toRows)
private def box27688_14_gram25_run64 : Option (Grid 12) := box27688_14_gram25_run64Rows.map Grid.ofRows
private theorem box27688_14_gram25_run64_eq : (box27688_14_gram25_run32.bind (run row27688Orientation.signs 32 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276)) = box27688_14_gram25_run64 := by decide +kernel

private def box27688_14_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram25_run64.bind (run row27688Orientation.signs 29 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a1))).map Grid.toRows)
private def box27688_14_gram25_run96 : Option (Grid 12) := box27688_14_gram25_run96Rows.map Grid.ofRows
private theorem box27688_14_gram25_run96_eq : (box27688_14_gram25_run64.bind (run row27688Orientation.signs 29 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a1)) = box27688_14_gram25_run96 := by decide +kernel

private theorem box27688_14_gram25_run : box27688_14_gram23_right.bind (run row27688Orientation.signs 125 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b2739073607376b2b37196709740632063b9b397a287b1a575a3b573b27382732173907376b275a1b3714031967032709740b1a5b273a17390736072b571b371437175417031) = box27688_14_gram25_run96 :=
  run_from_eq row27688Orientation.signs 32 93 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b2739073607376b2b37196709740632063b9b397a287b1a575a3b573b27382732173907376b275a1b3714031967032709740b1a5b273a17390736072b571b371437175417031 box27688_14_gram25_run0_eq (run_from_eq row27688Orientation.signs 32 61 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b27390736073 box27688_14_gram25_run32_eq (run_from_eq row27688Orientation.signs 32 29 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276 box27688_14_gram25_run64_eq (box27688_14_gram25_run96_eq)))

def box27688_14_gram25 : Tree 12 := .close 125 0xa153a3b253b2b5a2a152a2b1b2a152a1b571a371b26132617521532163b761b7b39752b621b6b276b1a561a5b7a3a673b273b173a1527632b7a175a152a1b571b371a3716370974063b7a28752b6b276b1a521a575a3b273b17390736073a15276327532b571b371a37182715321637063b781a7b39752b6b276b1a5b273b173a15276327532b571b371974063b9b39752b6b1a59673b573b273b1739073a15276327532b3716370974063b9b39752b6b1a5b573b2739073607376b2b37196709740632063b9b397a287b1a575a3b573b27382732173907376b275a1b3714031967032709740b1a5b273a17390736072b571b371437175417031
private theorem box27688_14_gram25_checked : box27688_14_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram25_run (by decide +kernel)

def box27688_14_gram23 : Tree 12 := .split 29 0x76b2b273b173b371b397b276b1a5b5739740b397b197b19390739740b397917390739740a17375325481974140313270a3878473917343717031 1 7 (-109873839227543) box27688_14_gram24 box27688_14_gram25
private theorem box27688_14_gram23_checked : box27688_14_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram23_run box27688_14_gram23_left_eq box27688_14_gram23_right_eq box27688_14_gram24_checked box27688_14_gram25_checked

private def box27688_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram22_right.bind (run row27688Orientation.signs 20 0x3270b397b375b5737051974075a3907350735371974075a397414031a38791734371327175317031))).map Grid.toRows)
private def box27688_14_gram26_run0 : Option (Grid 12) := box27688_14_gram26_run0Rows.map Grid.ofRows
private theorem box27688_14_gram26_run0_eq : (box27688_14_gram22_right.bind (run row27688Orientation.signs 20 0x3270b397b375b5737051974075a3907350735371974075a397414031a38791734371327175317031)) = box27688_14_gram26_run0 := by decide +kernel

private theorem box27688_14_gram26_run : box27688_14_gram22_right.bind (run row27688Orientation.signs 20 0x3270b397b375b5737051974075a3907350735371974075a397414031a38791734371327175317031) = box27688_14_gram26_run0 :=
  box27688_14_gram26_run0_eq

private def box27688_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram26_run0 0 0 1 7 (-109873839227543) false).map Grid.toRows)
private def box27688_14_gram26_left : Option (Grid 12) := box27688_14_gram26_leftRows.map Grid.ofRows
private theorem box27688_14_gram26_left_eq : splitChild? row27688Orientation.signs box27688_14_gram26_run0 0 0 1 7 (-109873839227543) false = box27688_14_gram26_left := by decide +kernel

private def box27688_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram26_run0 0 0 1 7 (-109873839227543) true).map Grid.toRows)
private def box27688_14_gram26_right : Option (Grid 12) := box27688_14_gram26_rightRows.map Grid.ofRows
private theorem box27688_14_gram26_right_eq : splitChild? row27688Orientation.signs box27688_14_gram26_run0 0 0 1 7 (-109873839227543) true = box27688_14_gram26_right := by decide +kernel

private def box27688_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram26_left.bind (run row27688Orientation.signs 22 0x528752b6b26575a3b573b273827352735371327085a752b6b37575a3b573b273537182713271705175317031))).map Grid.toRows)
private def box27688_14_gram27_run0 : Option (Grid 12) := box27688_14_gram27_run0Rows.map Grid.ofRows
private theorem box27688_14_gram27_run0_eq : (box27688_14_gram26_left.bind (run row27688Orientation.signs 22 0x528752b6b26575a3b573b273827352735371327085a752b6b37575a3b573b273537182713271705175317031)) = box27688_14_gram27_run0 := by decide +kernel

private theorem box27688_14_gram27_run : box27688_14_gram26_left.bind (run row27688Orientation.signs 22 0x528752b6b26575a3b573b273827352735371327085a752b6b37575a3b573b273537182713271705175317031) = box27688_14_gram27_run0 :=
  box27688_14_gram27_run0_eq

def box27688_14_gram27 : Tree 12 := .close 22 0x528752b6b26575a3b573b273827352735371327085a752b6b37575a3b573b273537182713271705175317031
private theorem box27688_14_gram27_checked : box27688_14_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram27_run (by decide +kernel)

private def box27688_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram26_right.bind (run row27688Orientation.signs 15 0x7052753252b6b26575a3b573b27352735031327052b6b375b57353717031))).map Grid.toRows)
private def box27688_14_gram28_run0 : Option (Grid 12) := box27688_14_gram28_run0Rows.map Grid.ofRows
private theorem box27688_14_gram28_run0_eq : (box27688_14_gram26_right.bind (run row27688Orientation.signs 15 0x7052753252b6b26575a3b573b27352735031327052b6b375b57353717031)) = box27688_14_gram28_run0 := by decide +kernel

private theorem box27688_14_gram28_run : box27688_14_gram26_right.bind (run row27688Orientation.signs 15 0x7052753252b6b26575a3b573b27352735031327052b6b375b57353717031) = box27688_14_gram28_run0 :=
  box27688_14_gram28_run0_eq

def box27688_14_gram28 : Tree 12 := .close 15 0x7052753252b6b26575a3b573b27352735031327052b6b375b57353717031
private theorem box27688_14_gram28_checked : box27688_14_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram28_run (by decide +kernel)

def box27688_14_gram26 : Tree 12 := .split 20 0x3270b397b375b5737051974075a3907350735371974075a397414031a38791734371327175317031 1 7 (-109873839227543) box27688_14_gram27 box27688_14_gram28
private theorem box27688_14_gram26_checked : box27688_14_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram26_run box27688_14_gram26_left_eq box27688_14_gram26_right_eq box27688_14_gram27_checked box27688_14_gram28_checked

def box27688_14_gram22 : Tree 12 := .split 2 0x32717531 3 7 (38169079917459) box27688_14_gram23 box27688_14_gram26
private theorem box27688_14_gram22_checked : box27688_14_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram22_run box27688_14_gram22_left_eq box27688_14_gram22_right_eq box27688_14_gram23_checked box27688_14_gram26_checked

private theorem box27688_14_gram29_run : box27688_14_gram21_right.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram21_right :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram21_right

private def box27688_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram21_right 0 0 3 7 (38169079917459) false).map Grid.toRows)
private def box27688_14_gram29_left : Option (Grid 12) := box27688_14_gram29_leftRows.map Grid.ofRows
private theorem box27688_14_gram29_left_eq : splitChild? row27688Orientation.signs box27688_14_gram21_right 0 0 3 7 (38169079917459) false = box27688_14_gram29_left := by decide +kernel

private def box27688_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram21_right 0 0 3 7 (38169079917459) true).map Grid.toRows)
private def box27688_14_gram29_right : Option (Grid 12) := box27688_14_gram29_rightRows.map Grid.ofRows
private theorem box27688_14_gram29_right_eq : splitChild? row27688Orientation.signs box27688_14_gram21_right 0 0 3 7 (38169079917459) true = box27688_14_gram29_right := by decide +kernel

private def box27688_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram29_left.bind (run row27688Orientation.signs 6 0xa17397314031a387a1874371))).map Grid.toRows)
private def box27688_14_gram30_run0 : Option (Grid 12) := box27688_14_gram30_run0Rows.map Grid.ofRows
private theorem box27688_14_gram30_run0_eq : (box27688_14_gram29_left.bind (run row27688Orientation.signs 6 0xa17397314031a387a1874371)) = box27688_14_gram30_run0 := by decide +kernel

private theorem box27688_14_gram30_run : box27688_14_gram29_left.bind (run row27688Orientation.signs 6 0xa17397314031a387a1874371) = box27688_14_gram30_run0 :=
  box27688_14_gram30_run0_eq

private def box27688_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram30_run0 0 0 1 7 (-99061108965032) false).map Grid.toRows)
private def box27688_14_gram30_left : Option (Grid 12) := box27688_14_gram30_leftRows.map Grid.ofRows
private theorem box27688_14_gram30_left_eq : splitChild? row27688Orientation.signs box27688_14_gram30_run0 0 0 1 7 (-99061108965032) false = box27688_14_gram30_left := by decide +kernel

private def box27688_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram30_run0 0 0 1 7 (-99061108965032) true).map Grid.toRows)
private def box27688_14_gram30_right : Option (Grid 12) := box27688_14_gram30_rightRows.map Grid.ofRows
private theorem box27688_14_gram30_right_eq : splitChild? row27688Orientation.signs box27688_14_gram30_run0 0 0 1 7 (-99061108965032) true = box27688_14_gram30_right := by decide +kernel

private def box27688_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram30_left.bind (run row27688Orientation.signs 32 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b3719740b39752b6b1a5b573b273b1739073b37150419740b397a287b1a5b193b57382732173907363725471403132709740a18775a3a1739143904375a143717031))).map Grid.toRows)
private def box27688_14_gram31_run0 : Option (Grid 12) := box27688_14_gram31_run0Rows.map Grid.ofRows
private theorem box27688_14_gram31_run0_eq : (box27688_14_gram30_left.bind (run row27688Orientation.signs 32 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b3719740b39752b6b1a5b573b273b1739073b37150419740b397a287b1a5b193b57382732173907363725471403132709740a18775a3a1739143904375a143717031)) = box27688_14_gram31_run0 := by decide +kernel

private def box27688_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram31_run0.bind (run row27688Orientation.signs 32 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b371))).map Grid.toRows)
private def box27688_14_gram31_run32 : Option (Grid 12) := box27688_14_gram31_run32Rows.map Grid.ofRows
private theorem box27688_14_gram31_run32_eq : (box27688_14_gram31_run0.bind (run row27688Orientation.signs 32 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b371)) = box27688_14_gram31_run32 := by decide +kernel

private def box27688_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram31_run32.bind (run row27688Orientation.signs 23 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b397))).map Grid.toRows)
private def box27688_14_gram31_run64 : Option (Grid 12) := box27688_14_gram31_run64Rows.map Grid.ofRows
private theorem box27688_14_gram31_run64_eq : (box27688_14_gram31_run32.bind (run row27688Orientation.signs 23 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b397)) = box27688_14_gram31_run64 := by decide +kernel

private theorem box27688_14_gram31_run : box27688_14_gram30_left.bind (run row27688Orientation.signs 87 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b3719740b39752b6b1a5b573b273b1739073b37150419740b397a287b1a5b193b57382732173907363725471403132709740a18775a3a1739143904375a143717031) = box27688_14_gram31_run64 :=
  run_from_eq row27688Orientation.signs 32 55 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b3719740b39752b6b1a5b573b273b1739073b37150419740b397a287b1a5b193b57382732173907363725471403132709740a18775a3a1739143904375a143717031 box27688_14_gram31_run0_eq (run_from_eq row27688Orientation.signs 32 23 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b371 box27688_14_gram31_run32_eq (box27688_14_gram31_run64_eq))

def box27688_14_gram31 : Tree 12 := .close 87 0x71b9b17661a5a6737632b7a1637063b7b3976073a1527632b7a163b752b6b276b1a521a5a1527632b57163b9b39752b675a39673b273b571b37153216370974063b952b6b1a5b273b173a152605276327532b571967063b996b7b397609752b6b573b273b173907376b27532b3719740b39752b6b1a5b573b273b1739073b37150419740b397a287b1a5b193b57382732173907363725471403132709740a18775a3a1739143904375a143717031
private theorem box27688_14_gram31_checked : box27688_14_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram31_run (by decide +kernel)

private def box27688_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram30_right.bind (run row27688Orientation.signs 32 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b1739073607376327532974063b996b7b39752b6b2739073b571b3719740b397b1a5b573b17390739740b39763727581403132709740a18775a3b19381739143904375a143717031))).map Grid.toRows)
private def box27688_14_gram32_run0 : Option (Grid 12) := box27688_14_gram32_run0Rows.map Grid.ofRows
private theorem box27688_14_gram32_run0_eq : (box27688_14_gram30_right.bind (run row27688Orientation.signs 32 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b1739073607376327532974063b996b7b39752b6b2739073b571b3719740b397b1a5b573b17390739740b39763727581403132709740a18775a3b19381739143904375a143717031)) = box27688_14_gram32_run0 := by decide +kernel

private def box27688_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram32_run0.bind (run row27688Orientation.signs 32 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b173907360737632))).map Grid.toRows)
private def box27688_14_gram32_run32 : Option (Grid 12) := box27688_14_gram32_run32Rows.map Grid.ofRows
private theorem box27688_14_gram32_run32_eq : (box27688_14_gram32_run0.bind (run row27688Orientation.signs 32 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b173907360737632)) = box27688_14_gram32_run32 := by decide +kernel

private theorem box27688_14_gram32_run : box27688_14_gram30_right.bind (run row27688Orientation.signs 64 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b1739073607376327532974063b996b7b39752b6b2739073b571b3719740b397b1a5b573b17390739740b39763727581403132709740a18775a3b19381739143904375a143717031) = box27688_14_gram32_run32 :=
  run_from_eq row27688Orientation.signs 32 32 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b1739073607376327532974063b996b7b39752b6b2739073b571b3719740b397b1a5b573b17390739740b39763727581403132709740a18775a3b19381739143904375a143717031 box27688_14_gram32_run0_eq (box27688_14_gram32_run32_eq)

def box27688_14_gram32 : Tree 12 := .close 64 0x71a575637632637163b761a5a67376325341637063b760737632547163b77632753263b9b39752b69673b2737632b5716370974063b99673b1739073607376327532974063b996b7b39752b6b2739073b571b3719740b397b1a5b573b17390739740b39763727581403132709740a18775a3b19381739143904375a143717031
private theorem box27688_14_gram32_checked : box27688_14_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram32_run (by decide +kernel)

def box27688_14_gram30 : Tree 12 := .split 6 0xa17397314031a387a1874371 1 7 (-99061108965032) box27688_14_gram31 box27688_14_gram32
private theorem box27688_14_gram30_checked : box27688_14_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram30_run box27688_14_gram30_left_eq box27688_14_gram30_right_eq box27688_14_gram31_checked box27688_14_gram32_checked

private def box27688_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram29_right.bind (run row27688Orientation.signs 10 0xb397974075a39073974097314031a38743717031))).map Grid.toRows)
private def box27688_14_gram33_run0 : Option (Grid 12) := box27688_14_gram33_run0Rows.map Grid.ofRows
private theorem box27688_14_gram33_run0_eq : (box27688_14_gram29_right.bind (run row27688Orientation.signs 10 0xb397974075a39073974097314031a38743717031)) = box27688_14_gram33_run0 := by decide +kernel

private theorem box27688_14_gram33_run : box27688_14_gram29_right.bind (run row27688Orientation.signs 10 0xb397974075a39073974097314031a38743717031) = box27688_14_gram33_run0 :=
  box27688_14_gram33_run0_eq

private def box27688_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram33_run0 0 0 1 7 (-99061108965032) false).map Grid.toRows)
private def box27688_14_gram33_left : Option (Grid 12) := box27688_14_gram33_leftRows.map Grid.ofRows
private theorem box27688_14_gram33_left_eq : splitChild? row27688Orientation.signs box27688_14_gram33_run0 0 0 1 7 (-99061108965032) false = box27688_14_gram33_left := by decide +kernel

private def box27688_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram33_run0 0 0 1 7 (-99061108965032) true).map Grid.toRows)
private def box27688_14_gram33_right : Option (Grid 12) := box27688_14_gram33_rightRows.map Grid.ofRows
private theorem box27688_14_gram33_right_eq : splitChild? row27688Orientation.signs box27688_14_gram33_run0 0 0 1 7 (-99061108965032) true = box27688_14_gram33_right := by decide +kernel

private def box27688_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram33_left.bind (run row27688Orientation.signs 23 0x71527532325152b6b26575a3b573b273b39752b6b27352732173537132709740b3a575a3b5739073537132717031))).map Grid.toRows)
private def box27688_14_gram34_run0 : Option (Grid 12) := box27688_14_gram34_run0Rows.map Grid.ofRows
private theorem box27688_14_gram34_run0_eq : (box27688_14_gram33_left.bind (run row27688Orientation.signs 23 0x71527532325152b6b26575a3b573b273b39752b6b27352732173537132709740b3a575a3b5739073537132717031)) = box27688_14_gram34_run0 := by decide +kernel

private theorem box27688_14_gram34_run : box27688_14_gram33_left.bind (run row27688Orientation.signs 23 0x71527532325152b6b26575a3b573b273b39752b6b27352732173537132709740b3a575a3b5739073537132717031) = box27688_14_gram34_run0 :=
  box27688_14_gram34_run0_eq

def box27688_14_gram34 : Tree 12 := .close 23 0x71527532325152b6b26575a3b573b273b39752b6b27352732173537132709740b3a575a3b5739073537132717031
private theorem box27688_14_gram34_checked : box27688_14_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram34_run (by decide +kernel)

private def box27688_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram33_right.bind (run row27688Orientation.signs 22 0x321021a5327575a352b6b573b273b397b3a5b573a27352732173537132709740a18775a38173907353717031))).map Grid.toRows)
private def box27688_14_gram35_run0 : Option (Grid 12) := box27688_14_gram35_run0Rows.map Grid.ofRows
private theorem box27688_14_gram35_run0_eq : (box27688_14_gram33_right.bind (run row27688Orientation.signs 22 0x321021a5327575a352b6b573b273b397b3a5b573a27352732173537132709740a18775a38173907353717031)) = box27688_14_gram35_run0 := by decide +kernel

private theorem box27688_14_gram35_run : box27688_14_gram33_right.bind (run row27688Orientation.signs 22 0x321021a5327575a352b6b573b273b397b3a5b573a27352732173537132709740a18775a38173907353717031) = box27688_14_gram35_run0 :=
  box27688_14_gram35_run0_eq

def box27688_14_gram35 : Tree 12 := .close 22 0x321021a5327575a352b6b573b273b397b3a5b573a27352732173537132709740a18775a38173907353717031
private theorem box27688_14_gram35_checked : box27688_14_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram35_run (by decide +kernel)

def box27688_14_gram33 : Tree 12 := .split 10 0xb397974075a39073974097314031a38743717031 1 7 (-99061108965032) box27688_14_gram34 box27688_14_gram35
private theorem box27688_14_gram33_checked : box27688_14_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram33_run box27688_14_gram33_left_eq box27688_14_gram33_right_eq box27688_14_gram34_checked box27688_14_gram35_checked

def box27688_14_gram29 : Tree 12 := .split 0 0x0 3 7 (38169079917459) box27688_14_gram30 box27688_14_gram33
private theorem box27688_14_gram29_checked : box27688_14_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram29_run box27688_14_gram29_left_eq box27688_14_gram29_right_eq box27688_14_gram30_checked box27688_14_gram33_checked

def box27688_14_gram21 : Tree 12 := .split 0 0x0 1 7 (-104467474096287) box27688_14_gram22 box27688_14_gram29
private theorem box27688_14_gram21_checked : box27688_14_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram21_run box27688_14_gram21_left_eq box27688_14_gram21_right_eq box27688_14_gram22_checked box27688_14_gram29_checked

private def box27688_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram20_right.bind (run row27688Orientation.signs 9 0x75a350735371705197a375a3a38732717531))).map Grid.toRows)
private def box27688_14_gram36_run0 : Option (Grid 12) := box27688_14_gram36_run0Rows.map Grid.ofRows
private theorem box27688_14_gram36_run0_eq : (box27688_14_gram20_right.bind (run row27688Orientation.signs 9 0x75a350735371705197a375a3a38732717531)) = box27688_14_gram36_run0 := by decide +kernel

private theorem box27688_14_gram36_run : box27688_14_gram20_right.bind (run row27688Orientation.signs 9 0x75a350735371705197a375a3a38732717531) = box27688_14_gram36_run0 :=
  box27688_14_gram36_run0_eq

private def box27688_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram36_run0 0 0 1 7 (-104467474096287) false).map Grid.toRows)
private def box27688_14_gram36_left : Option (Grid 12) := box27688_14_gram36_leftRows.map Grid.ofRows
private theorem box27688_14_gram36_left_eq : splitChild? row27688Orientation.signs box27688_14_gram36_run0 0 0 1 7 (-104467474096287) false = box27688_14_gram36_left := by decide +kernel

private def box27688_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram36_run0 0 0 1 7 (-104467474096287) true).map Grid.toRows)
private def box27688_14_gram36_right : Option (Grid 12) := box27688_14_gram36_rightRows.map Grid.ofRows
private theorem box27688_14_gram36_right_eq : splitChild? row27688Orientation.signs box27688_14_gram36_run0 0 0 1 7 (-104467474096287) true = box27688_14_gram36_right := by decide +kernel

private def box27688_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram36_left.bind (run row27688Orientation.signs 11 0xa37575a373a853a7a38773a5a37575a3537173517531))).map Grid.toRows)
private def box27688_14_gram37_run0 : Option (Grid 12) := box27688_14_gram37_run0Rows.map Grid.ofRows
private theorem box27688_14_gram37_run0_eq : (box27688_14_gram36_left.bind (run row27688Orientation.signs 11 0xa37575a373a853a7a38773a5a37575a3537173517531)) = box27688_14_gram37_run0 := by decide +kernel

private theorem box27688_14_gram37_run : box27688_14_gram36_left.bind (run row27688Orientation.signs 11 0xa37575a373a853a7a38773a5a37575a3537173517531) = box27688_14_gram37_run0 :=
  box27688_14_gram37_run0_eq

def box27688_14_gram37 : Tree 12 := .close 11 0xa37575a373a853a7a38773a5a37575a3537173517531
private theorem box27688_14_gram37_checked : box27688_14_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram37_run (by decide +kernel)

private def box27688_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram36_right.bind (run row27688Orientation.signs 1 0x6371))).map Grid.toRows)
private def box27688_14_gram38_run0 : Option (Grid 12) := box27688_14_gram38_run0Rows.map Grid.ofRows
private theorem box27688_14_gram38_run0_eq : (box27688_14_gram36_right.bind (run row27688Orientation.signs 1 0x6371)) = box27688_14_gram38_run0 := by decide +kernel

private theorem box27688_14_gram38_run : box27688_14_gram36_right.bind (run row27688Orientation.signs 1 0x6371) = box27688_14_gram38_run0 :=
  box27688_14_gram38_run0_eq

private def box27688_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram38_run0 0 0 3 7 (56950515234957) false).map Grid.toRows)
private def box27688_14_gram38_left : Option (Grid 12) := box27688_14_gram38_leftRows.map Grid.ofRows
private theorem box27688_14_gram38_left_eq : splitChild? row27688Orientation.signs box27688_14_gram38_run0 0 0 3 7 (56950515234957) false = box27688_14_gram38_left := by decide +kernel

private def box27688_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram38_run0 0 0 3 7 (56950515234957) true).map Grid.toRows)
private def box27688_14_gram38_right : Option (Grid 12) := box27688_14_gram38_rightRows.map Grid.ofRows
private theorem box27688_14_gram38_right_eq : splitChild? row27688Orientation.signs box27688_14_gram38_run0 0 0 3 7 (56950515234957) true = box27688_14_gram38_right := by decide +kernel

private def box27688_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram38_left.bind (run row27688Orientation.signs 32 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173907376b26052705150319740b39752b6b3a5b26575a3b57352739073537132709740b39775a39073537170519740b37575a3a97350314031a387537143717031))).map Grid.toRows)
private def box27688_14_gram39_run0 : Option (Grid 12) := box27688_14_gram39_run0Rows.map Grid.ofRows
private theorem box27688_14_gram39_run0_eq : (box27688_14_gram38_left.bind (run row27688Orientation.signs 32 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173907376b26052705150319740b39752b6b3a5b26575a3b57352739073537132709740b39775a39073537170519740b37575a3a97350314031a387537143717031)) = box27688_14_gram39_run0 := by decide +kernel

private def box27688_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram39_run0.bind (run row27688Orientation.signs 32 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173))).map Grid.toRows)
private def box27688_14_gram39_run32 : Option (Grid 12) := box27688_14_gram39_run32Rows.map Grid.ofRows
private theorem box27688_14_gram39_run32_eq : (box27688_14_gram39_run0.bind (run row27688Orientation.signs 32 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173)) = box27688_14_gram39_run32 := by decide +kernel

private def box27688_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram39_run32.bind (run row27688Orientation.signs 9 0x63b996a3a673a65363b9637596a3a673a653))).map Grid.toRows)
private def box27688_14_gram39_run64 : Option (Grid 12) := box27688_14_gram39_run64Rows.map Grid.ofRows
private theorem box27688_14_gram39_run64_eq : (box27688_14_gram39_run32.bind (run row27688Orientation.signs 9 0x63b996a3a673a65363b9637596a3a673a653)) = box27688_14_gram39_run64 := by decide +kernel

private theorem box27688_14_gram39_run : box27688_14_gram38_left.bind (run row27688Orientation.signs 73 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173907376b26052705150319740b39752b6b3a5b26575a3b57352739073537132709740b39775a39073537170519740b37575a3a97350314031a387537143717031) = box27688_14_gram39_run64 :=
  run_from_eq row27688Orientation.signs 32 41 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173907376b26052705150319740b39752b6b3a5b26575a3b57352739073537132709740b39775a39073537170519740b37575a3a97350314031a387537143717031 box27688_14_gram39_run0_eq (run_from_eq row27688Orientation.signs 32 9 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173 box27688_14_gram39_run32_eq (box27688_14_gram39_run64_eq))

private def box27688_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram39_run64 0 0 1 7 (-99061108965032) false).map Grid.toRows)
private def box27688_14_gram39_left : Option (Grid 12) := box27688_14_gram39_leftRows.map Grid.ofRows
private theorem box27688_14_gram39_left_eq : splitChild? row27688Orientation.signs box27688_14_gram39_run64 0 0 1 7 (-99061108965032) false = box27688_14_gram39_left := by decide +kernel

private def box27688_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram39_run64 0 0 1 7 (-99061108965032) true).map Grid.toRows)
private def box27688_14_gram39_right : Option (Grid 12) := box27688_14_gram39_rightRows.map Grid.ofRows
private theorem box27688_14_gram39_right_eq : splitChild? row27688Orientation.signs box27688_14_gram39_run64 0 0 1 7 (-99061108965032) true = box27688_14_gram39_right := by decide +kernel

private def box27688_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram39_left.bind (run row27688Orientation.signs 32 0x528752b6b57675a3b5738573b2738273b372b73276325371b2613270213063b985a7b3a5b1a59675a375a175617575a3b193a173765395439143763254715371437182713271705175317031))).map Grid.toRows)
private def box27688_14_gram40_run0 : Option (Grid 12) := box27688_14_gram40_run0Rows.map Grid.ofRows
private theorem box27688_14_gram40_run0_eq : (box27688_14_gram39_left.bind (run row27688Orientation.signs 32 0x528752b6b57675a3b5738573b2738273b372b73276325371b2613270213063b985a7b3a5b1a59675a375a175617575a3b193a173765395439143763254715371437182713271705175317031)) = box27688_14_gram40_run0 := by decide +kernel

private def box27688_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram40_run0.bind (run row27688Orientation.signs 6 0x528752b6b57675a3b5738573))).map Grid.toRows)
private def box27688_14_gram40_run32 : Option (Grid 12) := box27688_14_gram40_run32Rows.map Grid.ofRows
private theorem box27688_14_gram40_run32_eq : (box27688_14_gram40_run0.bind (run row27688Orientation.signs 6 0x528752b6b57675a3b5738573)) = box27688_14_gram40_run32 := by decide +kernel

private theorem box27688_14_gram40_run : box27688_14_gram39_left.bind (run row27688Orientation.signs 38 0x528752b6b57675a3b5738573b2738273b372b73276325371b2613270213063b985a7b3a5b1a59675a375a175617575a3b193a173765395439143763254715371437182713271705175317031) = box27688_14_gram40_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0x528752b6b57675a3b5738573b2738273b372b73276325371b2613270213063b985a7b3a5b1a59675a375a175617575a3b193a173765395439143763254715371437182713271705175317031 box27688_14_gram40_run0_eq (box27688_14_gram40_run32_eq)

def box27688_14_gram40 : Tree 12 := .close 38 0x528752b6b57675a3b5738573b2738273b372b73276325371b2613270213063b985a7b3a5b1a59675a375a175617575a3b193a173765395439143763254715371437182713271705175317031
private theorem box27688_14_gram40_checked : box27688_14_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram40_run (by decide +kernel)

private def box27688_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram39_right.bind (run row27688Orientation.signs 26 0x6572756276527632753276b163b752b6b576b176617575a3b193b2735273765376325371327063b996a3a6539143437170517031))).map Grid.toRows)
private def box27688_14_gram41_run0 : Option (Grid 12) := box27688_14_gram41_run0Rows.map Grid.ofRows
private theorem box27688_14_gram41_run0_eq : (box27688_14_gram39_right.bind (run row27688Orientation.signs 26 0x6572756276527632753276b163b752b6b576b176617575a3b193b2735273765376325371327063b996a3a6539143437170517031)) = box27688_14_gram41_run0 := by decide +kernel

private theorem box27688_14_gram41_run : box27688_14_gram39_right.bind (run row27688Orientation.signs 26 0x6572756276527632753276b163b752b6b576b176617575a3b193b2735273765376325371327063b996a3a6539143437170517031) = box27688_14_gram41_run0 :=
  box27688_14_gram41_run0_eq

def box27688_14_gram41 : Tree 12 := .close 26 0x6572756276527632753276b163b752b6b576b176617575a3b193b2735273765376325371327063b996a3a6539143437170517031
private theorem box27688_14_gram41_checked : box27688_14_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram41_run (by decide +kernel)

def box27688_14_gram39 : Tree 12 := .split 73 0x63b996a3a673a65363b9637596a3a673a653763263b9637596a3a673a653763263b996a3a653635263b995b7b39752b696a3a65363b99673b57396a363526152327097406320b39752b6a6b5b57352732173907376b26052705150319740b39752b6b3a5b26575a3b57352739073537132709740b39775a39073537170519740b37575a3a97350314031a387537143717031 1 7 (-99061108965032) box27688_14_gram40 box27688_14_gram41
private theorem box27688_14_gram39_checked : box27688_14_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram39_run box27688_14_gram39_left_eq box27688_14_gram39_right_eq box27688_14_gram40_checked box27688_14_gram41_checked

private def box27688_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram38_right.bind (run row27688Orientation.signs 5 0xa37575a353a7a3877531))).map Grid.toRows)
private def box27688_14_gram42_run0 : Option (Grid 12) := box27688_14_gram42_run0Rows.map Grid.ofRows
private theorem box27688_14_gram42_run0_eq : (box27688_14_gram38_right.bind (run row27688Orientation.signs 5 0xa37575a353a7a3877531)) = box27688_14_gram42_run0 := by decide +kernel

private theorem box27688_14_gram42_run : box27688_14_gram38_right.bind (run row27688Orientation.signs 5 0xa37575a353a7a3877531) = box27688_14_gram42_run0 :=
  box27688_14_gram42_run0_eq

def box27688_14_gram42 : Tree 12 := .close 5 0xa37575a353a7a3877531
private theorem box27688_14_gram42_checked : box27688_14_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram42_run (by decide +kernel)

def box27688_14_gram38 : Tree 12 := .split 1 0x6371 3 7 (56950515234957) box27688_14_gram39 box27688_14_gram42
private theorem box27688_14_gram38_checked : box27688_14_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram38_run box27688_14_gram38_left_eq box27688_14_gram38_right_eq box27688_14_gram39_checked box27688_14_gram42_checked

def box27688_14_gram36 : Tree 12 := .split 9 0x75a350735371705197a375a3a38732717531 1 7 (-104467474096287) box27688_14_gram37 box27688_14_gram38
private theorem box27688_14_gram36_checked : box27688_14_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram36_run box27688_14_gram36_left_eq box27688_14_gram36_right_eq box27688_14_gram37_checked box27688_14_gram38_checked

def box27688_14_gram20 : Tree 12 := .split 0 0x0 3 7 (47559797576208) box27688_14_gram21 box27688_14_gram36
theorem box27688_14_gram20_checked : box27688_14_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram20_run box27688_14_gram20_left_eq box27688_14_gram20_right_eq box27688_14_gram21_checked box27688_14_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
