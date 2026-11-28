module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram179_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_1_gram191_run0 : Option (Grid 12) := box27686_1_gram191_run0Rows.map Grid.ofRows
private theorem box27686_1_gram191_run0_eq : (box27686_1_gram179_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_1_gram191_run0 := by decide +kernel

private theorem box27686_1_gram191_run : box27686_1_gram179_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_1_gram191_run0 :=
  box27686_1_gram191_run0_eq

private def box27686_1_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram191_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram191_left : Option (Grid 12) := box27686_1_gram191_leftRows.map Grid.ofRows
private theorem box27686_1_gram191_left_eq : splitChild? row27686Orientation.signs box27686_1_gram191_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram191_left := by decide +kernel

private def box27686_1_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram191_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram191_right : Option (Grid 12) := box27686_1_gram191_rightRows.map Grid.ofRows
private theorem box27686_1_gram191_right_eq : splitChild? row27686Orientation.signs box27686_1_gram191_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram191_right := by decide +kernel

private def box27686_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram191_left.bind (run row27686Orientation.signs 8 0x923084939541a9319831403191434371))).map Grid.toRows)
private def box27686_1_gram192_run0 : Option (Grid 12) := box27686_1_gram192_run0Rows.map Grid.ofRows
private theorem box27686_1_gram192_run0_eq : (box27686_1_gram191_left.bind (run row27686Orientation.signs 8 0x923084939541a9319831403191434371)) = box27686_1_gram192_run0 := by decide +kernel

private theorem box27686_1_gram192_run : box27686_1_gram191_left.bind (run row27686Orientation.signs 8 0x923084939541a9319831403191434371) = box27686_1_gram192_run0 :=
  box27686_1_gram192_run0_eq

private def box27686_1_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram192_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram192_left : Option (Grid 12) := box27686_1_gram192_leftRows.map Grid.ofRows
private theorem box27686_1_gram192_left_eq : splitChild? row27686Orientation.signs box27686_1_gram192_run0 0 0 1 10 (132902723294452) false = box27686_1_gram192_left := by decide +kernel

private def box27686_1_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram192_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram192_right : Option (Grid 12) := box27686_1_gram192_rightRows.map Grid.ofRows
private theorem box27686_1_gram192_right_eq : splitChild? row27686Orientation.signs box27686_1_gram192_run0 0 0 1 10 (132902723294452) true = box27686_1_gram192_right := by decide +kernel

private def box27686_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram192_left.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_1_gram193_run0 : Option (Grid 12) := box27686_1_gram193_run0Rows.map Grid.ofRows
private theorem box27686_1_gram193_run0_eq : (box27686_1_gram192_left.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_1_gram193_run0 := by decide +kernel

private theorem box27686_1_gram193_run : box27686_1_gram192_left.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_1_gram193_run0 :=
  box27686_1_gram193_run0_eq

private def box27686_1_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram193_run0 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram193_left : Option (Grid 12) := box27686_1_gram193_leftRows.map Grid.ofRows
private theorem box27686_1_gram193_left_eq : splitChild? row27686Orientation.signs box27686_1_gram193_run0 0 0 3 7 (-2282539519435) false = box27686_1_gram193_left := by decide +kernel

private def box27686_1_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram193_run0 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram193_right : Option (Grid 12) := box27686_1_gram193_rightRows.map Grid.ofRows
private theorem box27686_1_gram193_right_eq : splitChild? row27686Orientation.signs box27686_1_gram193_run0 0 0 3 7 (-2282539519435) true = box27686_1_gram193_right := by decide +kernel

private def box27686_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram193_left.bind (run row27686Orientation.signs 32 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840b79497a387938493a9839840849380918471984084a787938493917380919871a940974091405273807353719741a0414031327087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_1_gram194_run0 : Option (Grid 12) := box27686_1_gram194_run0Rows.map Grid.ofRows
private theorem box27686_1_gram194_run0_eq : (box27686_1_gram193_left.bind (run row27686Orientation.signs 32 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840b79497a387938493a9839840849380918471984084a787938493917380919871a940974091405273807353719741a0414031327087a3a0739143a37143717031)) = box27686_1_gram194_run0 := by decide +kernel

private def box27686_1_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram194_run0.bind (run row27686Orientation.signs 32 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840))).map Grid.toRows)
private def box27686_1_gram194_run32 : Option (Grid 12) := box27686_1_gram194_run32Rows.map Grid.ofRows
private theorem box27686_1_gram194_run32_eq : (box27686_1_gram194_run0.bind (run row27686Orientation.signs 32 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840)) = box27686_1_gram194_run32 := by decide +kernel

private def box27686_1_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram194_run32.bind (run row27686Orientation.signs 9 0xb753b73275a1b7815371327071a8b398b198))).map Grid.toRows)
private def box27686_1_gram194_run64 : Option (Grid 12) := box27686_1_gram194_run64Rows.map Grid.ofRows
private theorem box27686_1_gram194_run64_eq : (box27686_1_gram194_run32.bind (run row27686Orientation.signs 9 0xb753b73275a1b7815371327071a8b398b198)) = box27686_1_gram194_run64 := by decide +kernel

private theorem box27686_1_gram194_run : box27686_1_gram193_left.bind (run row27686Orientation.signs 73 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840b79497a387938493a9839840849380918471984084a787938493917380919871a940974091405273807353719741a0414031327087a3a0739143a37143717031) = box27686_1_gram194_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840b79497a387938493a9839840849380918471984084a787938493917380919871a940974091405273807353719741a0414031327087a3a0739143a37143717031 box27686_1_gram194_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840 box27686_1_gram194_run32_eq (box27686_1_gram194_run64_eq))

def box27686_1_gram194 : Tree 12 := .close 73 0xb753b73275a1b7815371327071a8b398b19881a7b265b79470949783b18390839873b5738173807387a18741b39884a784939873817387a187a3a341a490a983a341a041a490a983b7839873a341a4909840b79497a387938493a9839840849380918471984084a787938493917380919871a940974091405273807353719741a0414031327087a3a0739143a37143717031
private theorem box27686_1_gram194_checked : box27686_1_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram194_run (by decide +kernel)

private def box27686_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram193_right.bind (run row27686Orientation.signs 8 0x9840849398408430807387a3a3717031))).map Grid.toRows)
private def box27686_1_gram195_run0 : Option (Grid 12) := box27686_1_gram195_run0Rows.map Grid.ofRows
private theorem box27686_1_gram195_run0_eq : (box27686_1_gram193_right.bind (run row27686Orientation.signs 8 0x9840849398408430807387a3a3717031)) = box27686_1_gram195_run0 := by decide +kernel

private theorem box27686_1_gram195_run : box27686_1_gram193_right.bind (run row27686Orientation.signs 8 0x9840849398408430807387a3a3717031) = box27686_1_gram195_run0 :=
  box27686_1_gram195_run0_eq

private def box27686_1_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram195_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram195_left : Option (Grid 12) := box27686_1_gram195_leftRows.map Grid.ofRows
private theorem box27686_1_gram195_left_eq : splitChild? row27686Orientation.signs box27686_1_gram195_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram195_left := by decide +kernel

private def box27686_1_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram195_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram195_right : Option (Grid 12) := box27686_1_gram195_rightRows.map Grid.ofRows
private theorem box27686_1_gram195_right_eq : splitChild? row27686Orientation.signs box27686_1_gram195_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram195_right := by decide +kernel

private def box27686_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram195_left.bind (run row27686Orientation.signs 15 0xa0848493807380919871a09487a3a983a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_1_gram196_run0 : Option (Grid 12) := box27686_1_gram196_run0Rows.map Grid.ofRows
private theorem box27686_1_gram196_run0_eq : (box27686_1_gram195_left.bind (run row27686Orientation.signs 15 0xa0848493807380919871a09487a3a983a0739143a471a371437197417031)) = box27686_1_gram196_run0 := by decide +kernel

private theorem box27686_1_gram196_run : box27686_1_gram195_left.bind (run row27686Orientation.signs 15 0xa0848493807380919871a09487a3a983a0739143a471a371437197417031) = box27686_1_gram196_run0 :=
  box27686_1_gram196_run0_eq

def box27686_1_gram196 : Tree 12 := .close 15 0xa0848493807380919871a09487a3a983a0739143a471a371437197417031
private theorem box27686_1_gram196_checked : box27686_1_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram196_run (by decide +kernel)

private def box27686_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram195_right.bind (run row27686Orientation.signs 17 0x80a4a09480948493a98380739871847187a38473a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_1_gram197_run0 : Option (Grid 12) := box27686_1_gram197_run0Rows.map Grid.ofRows
private theorem box27686_1_gram197_run0_eq : (box27686_1_gram195_right.bind (run row27686Orientation.signs 17 0x80a4a09480948493a98380739871847187a38473a0739143a471a371437197417031)) = box27686_1_gram197_run0 := by decide +kernel

private theorem box27686_1_gram197_run : box27686_1_gram195_right.bind (run row27686Orientation.signs 17 0x80a4a09480948493a98380739871847187a38473a0739143a471a371437197417031) = box27686_1_gram197_run0 :=
  box27686_1_gram197_run0_eq

def box27686_1_gram197 : Tree 12 := .close 17 0x80a4a09480948493a98380739871847187a38473a0739143a471a371437197417031
private theorem box27686_1_gram197_checked : box27686_1_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram197_run (by decide +kernel)

def box27686_1_gram195 : Tree 12 := .split 8 0x9840849398408430807387a3a3717031 1 7 (-97275425418955) box27686_1_gram196 box27686_1_gram197
private theorem box27686_1_gram195_checked : box27686_1_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram193_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram195_run box27686_1_gram195_left_eq box27686_1_gram195_right_eq box27686_1_gram196_checked box27686_1_gram197_checked

def box27686_1_gram193 : Tree 12 := .split 3 0xa34175a1a471 3 7 (-2282539519435) box27686_1_gram194 box27686_1_gram195
private theorem box27686_1_gram193_checked : box27686_1_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram193_run box27686_1_gram193_left_eq box27686_1_gram193_right_eq box27686_1_gram194_checked box27686_1_gram195_checked

private def box27686_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram192_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_1_gram198_run0 : Option (Grid 12) := box27686_1_gram198_run0Rows.map Grid.ofRows
private theorem box27686_1_gram198_run0_eq : (box27686_1_gram192_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_1_gram198_run0 := by decide +kernel

private theorem box27686_1_gram198_run : box27686_1_gram192_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_1_gram198_run0 :=
  box27686_1_gram198_run0_eq

private def box27686_1_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram198_run0 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram198_left : Option (Grid 12) := box27686_1_gram198_leftRows.map Grid.ofRows
private theorem box27686_1_gram198_left_eq : splitChild? row27686Orientation.signs box27686_1_gram198_run0 0 0 3 7 (-2282539519435) false = box27686_1_gram198_left := by decide +kernel

private def box27686_1_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram198_run0 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram198_right : Option (Grid 12) := box27686_1_gram198_rightRows.map Grid.ofRows
private theorem box27686_1_gram198_right_eq : splitChild? row27686Orientation.signs box27686_1_gram198_run0 0 0 3 7 (-2282539519435) true = box27686_1_gram198_right := by decide +kernel

private def box27686_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram198_left.bind (run row27686Orientation.signs 16 0x84938091847184a787939871974097414031327087a375a39143a37143717031))).map Grid.toRows)
private def box27686_1_gram199_run0 : Option (Grid 12) := box27686_1_gram199_run0Rows.map Grid.ofRows
private theorem box27686_1_gram199_run0_eq : (box27686_1_gram198_left.bind (run row27686Orientation.signs 16 0x84938091847184a787939871974097414031327087a375a39143a37143717031)) = box27686_1_gram199_run0 := by decide +kernel

private theorem box27686_1_gram199_run : box27686_1_gram198_left.bind (run row27686Orientation.signs 16 0x84938091847184a787939871974097414031327087a375a39143a37143717031) = box27686_1_gram199_run0 :=
  box27686_1_gram199_run0_eq

private def box27686_1_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram199_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram199_left : Option (Grid 12) := box27686_1_gram199_leftRows.map Grid.ofRows
private theorem box27686_1_gram199_left_eq : splitChild? row27686Orientation.signs box27686_1_gram199_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram199_left := by decide +kernel

private def box27686_1_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram199_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram199_right : Option (Grid 12) := box27686_1_gram199_rightRows.map Grid.ofRows
private theorem box27686_1_gram199_right_eq : splitChild? row27686Orientation.signs box27686_1_gram199_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram199_right := by decide +kernel

private def box27686_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram199_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a952b6b265b2a3b573a940b398b79497a3a983b7839873a273527353718741a04140313270a9409840974087a375a38493a073807375a1a471a371437170319840))).map Grid.toRows)
private def box27686_1_gram200_run0 : Option (Grid 12) := box27686_1_gram200_run0Rows.map Grid.ofRows
private theorem box27686_1_gram200_run0_eq : (box27686_1_gram199_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a952b6b265b2a3b573a940b398b79497a3a983b7839873a273527353718741a04140313270a9409840974087a375a38493a073807375a1a471a371437170319840)) = box27686_1_gram200_run0 := by decide +kernel

private def box27686_1_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram200_run0.bind (run row27686Orientation.signs 5 0xb253b562b352b532b3a9))).map Grid.toRows)
private def box27686_1_gram200_run32 : Option (Grid 12) := box27686_1_gram200_run32Rows.map Grid.ofRows
private theorem box27686_1_gram200_run32_eq : (box27686_1_gram200_run0.bind (run row27686Orientation.signs 5 0xb253b562b352b532b3a9)) = box27686_1_gram200_run32 := by decide +kernel

private theorem box27686_1_gram200_run : box27686_1_gram199_left.bind (run row27686Orientation.signs 37 0xb253b562b352b532b3a952b6b265b2a3b573a940b398b79497a3a983b7839873a273527353718741a04140313270a9409840974087a375a38493a073807375a1a471a371437170319840) = box27686_1_gram200_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb253b562b352b532b3a952b6b265b2a3b573a940b398b79497a3a983b7839873a273527353718741a04140313270a9409840974087a375a38493a073807375a1a471a371437170319840 box27686_1_gram200_run0_eq (box27686_1_gram200_run32_eq)

def box27686_1_gram200 : Tree 12 := .close 37 0xb253b562b352b532b3a952b6b265b2a3b573a940b398b79497a3a983b7839873a273527353718741a04140313270a9409840974087a375a38493a073807375a1a471a371437170319840
private theorem box27686_1_gram200_checked : box27686_1_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram200_run (by decide +kernel)

private def box27686_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram199_right.bind (run row27686Orientation.signs 32 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041504197319740914063203210b39887938493a9839873527321738073605254715031403132709840974087a352738073507375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_1_gram201_run0 : Option (Grid 12) := box27686_1_gram201_run0Rows.map Grid.ofRows
private theorem box27686_1_gram201_run0_eq : (box27686_1_gram199_right.bind (run row27686Orientation.signs 32 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041504197319740914063203210b39887938493a9839873527321738073605254715031403132709840974087a352738073507375a1a4718471a371537143717031)) = box27686_1_gram201_run0 := by decide +kernel

private def box27686_1_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram201_run0.bind (run row27686Orientation.signs 32 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041))).map Grid.toRows)
private def box27686_1_gram201_run32 : Option (Grid 12) := box27686_1_gram201_run32Rows.map Grid.ofRows
private theorem box27686_1_gram201_run32_eq : (box27686_1_gram201_run0.bind (run row27686Orientation.signs 32 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041)) = box27686_1_gram201_run32 := by decide +kernel

private def box27686_1_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram201_run32.bind (run row27686Orientation.signs 4 0x95b696a5b573b762))).map Grid.toRows)
private def box27686_1_gram201_run64 : Option (Grid 12) := box27686_1_gram201_run64Rows.map Grid.ofRows
private theorem box27686_1_gram201_run64_eq : (box27686_1_gram201_run32.bind (run row27686Orientation.signs 4 0x95b696a5b573b762)) = box27686_1_gram201_run64 := by decide +kernel

private theorem box27686_1_gram201_run : box27686_1_gram199_right.bind (run row27686Orientation.signs 68 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041504197319740914063203210b39887938493a9839873527321738073605254715031403132709840974087a352738073507375a1a4718471a371537143717031) = box27686_1_gram201_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041504197319740914063203210b39887938493a9839873527321738073605254715031403132709840974087a352738073507375a1a4718471a371537143717031 box27686_1_gram201_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041 box27686_1_gram201_run32_eq (box27686_1_gram201_run64_eq))

def box27686_1_gram201 : Tree 12 := .close 68 0x95b696a5b573b7627691a621961096b895b661a5b5739573a27321736052a6218621a94096103210b39861a5b794b78390839873a2738273527391732173a65363526052a0518041504197319740914063203210b39887938493a9839873527321738073605254715031403132709840974087a352738073507375a1a4718471a371537143717031
private theorem box27686_1_gram201_checked : box27686_1_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram201_run (by decide +kernel)

def box27686_1_gram199 : Tree 12 := .split 16 0x84938091847184a787939871974097414031327087a375a39143a37143717031 1 7 (-97275425418955) box27686_1_gram200 box27686_1_gram201
private theorem box27686_1_gram199_checked : box27686_1_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram199_run box27686_1_gram199_left_eq box27686_1_gram199_right_eq box27686_1_gram200_checked box27686_1_gram201_checked

private theorem box27686_1_gram202_run : box27686_1_gram198_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram198_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram198_right

private def box27686_1_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram198_right 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram202_left : Option (Grid 12) := box27686_1_gram202_leftRows.map Grid.ofRows
private theorem box27686_1_gram202_left_eq : splitChild? row27686Orientation.signs box27686_1_gram198_right 0 0 1 7 (-97275425418955) false = box27686_1_gram202_left := by decide +kernel

private def box27686_1_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram198_right 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram202_right : Option (Grid 12) := box27686_1_gram202_rightRows.map Grid.ofRows
private theorem box27686_1_gram202_right_eq : splitChild? row27686Orientation.signs box27686_1_gram198_right 0 0 1 7 (-97275425418955) true = box27686_1_gram202_right := by decide +kernel

private def box27686_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram202_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b3a9b7a8b398b7839873a9409740879352739073a051a9839783a27350739871537140313270974087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_1_gram203_run0 : Option (Grid 12) := box27686_1_gram203_run0Rows.map Grid.ofRows
private theorem box27686_1_gram203_run0_eq : (box27686_1_gram202_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b3a9b7a8b398b7839873a9409740879352739073a051a9839783a27350739871537140313270974087a3914375a1a471a371437197417031)) = box27686_1_gram203_run0 := by decide +kernel

private theorem box27686_1_gram203_run : box27686_1_gram202_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b3a9b7a8b398b7839873a9409740879352739073a051a9839783a27350739871537140313270974087a3914375a1a471a371437197417031) = box27686_1_gram203_run0 :=
  box27686_1_gram203_run0_eq

def box27686_1_gram203 : Tree 12 := .close 31 0x52b6b2a3b573b3a9b7a8b398b7839873a9409740879352739073a051a9839783a27350739871537140313270974087a3914375a1a471a371437197417031
private theorem box27686_1_gram203_checked : box27686_1_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram203_run (by decide +kernel)

private def box27686_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram202_right.bind (run row27686Orientation.signs 32 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a38273a621a9408793a983987391736152a0519840974084a78793a27352732173807350739871537140313270974087a3849375a1a471a3716371437197417031))).map Grid.toRows)
private def box27686_1_gram204_run0 : Option (Grid 12) := box27686_1_gram204_run0Rows.map Grid.ofRows
private theorem box27686_1_gram204_run0_eq : (box27686_1_gram202_right.bind (run row27686Orientation.signs 32 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a38273a621a9408793a983987391736152a0519840974084a78793a27352732173807350739871537140313270974087a3849375a1a471a3716371437197417031)) = box27686_1_gram204_run0 := by decide +kernel

private def box27686_1_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram204_run0.bind (run row27686Orientation.signs 16 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a3))).map Grid.toRows)
private def box27686_1_gram204_run32 : Option (Grid 12) := box27686_1_gram204_run32Rows.map Grid.ofRows
private theorem box27686_1_gram204_run32_eq : (box27686_1_gram204_run0.bind (run row27686Orientation.signs 16 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a3)) = box27686_1_gram204_run32 := by decide +kernel

private theorem box27686_1_gram204_run : box27686_1_gram202_right.bind (run row27686Orientation.signs 48 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a38273a621a9408793a983987391736152a0519840974084a78793a27352732173807350739871537140313270974087a3849375a1a471a3716371437197417031) = box27686_1_gram204_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a38273a621a9408793a983987391736152a0519840974084a78793a27352732173807350739871537140313270974087a3849375a1a471a3716371437197417031 box27686_1_gram204_run0_eq (box27686_1_gram204_run32_eq)

def box27686_1_gram204 : Tree 12 := .close 48 0x96737692967263729762769196b861a59671a621862161a576a2a62161a592a38273a621a9408793a983987391736152a0519840974084a78793a27352732173807350739871537140313270974087a3849375a1a471a3716371437197417031
private theorem box27686_1_gram204_checked : box27686_1_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram204_run (by decide +kernel)

def box27686_1_gram202 : Tree 12 := .split 0 0x0 1 7 (-97275425418955) box27686_1_gram203 box27686_1_gram204
private theorem box27686_1_gram202_checked : box27686_1_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram202_run box27686_1_gram202_left_eq box27686_1_gram202_right_eq box27686_1_gram203_checked box27686_1_gram204_checked

def box27686_1_gram198 : Tree 12 := .split 1 0xa471 3 7 (-2282539519435) box27686_1_gram199 box27686_1_gram202
private theorem box27686_1_gram198_checked : box27686_1_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram198_run box27686_1_gram198_left_eq box27686_1_gram198_right_eq box27686_1_gram199_checked box27686_1_gram202_checked

def box27686_1_gram192 : Tree 12 := .split 8 0x923084939541a9319831403191434371 1 10 (132902723294452) box27686_1_gram193 box27686_1_gram198
private theorem box27686_1_gram192_checked : box27686_1_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram191_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram192_run box27686_1_gram192_left_eq box27686_1_gram192_right_eq box27686_1_gram193_checked box27686_1_gram198_checked

private def box27686_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram191_right.bind (run row27686Orientation.signs 17 0x21732130321021732130321021733210217391402130954140313270914343717031))).map Grid.toRows)
private def box27686_1_gram205_run0 : Option (Grid 12) := box27686_1_gram205_run0Rows.map Grid.ofRows
private theorem box27686_1_gram205_run0_eq : (box27686_1_gram191_right.bind (run row27686Orientation.signs 17 0x21732130321021732130321021733210217391402130954140313270914343717031)) = box27686_1_gram205_run0 := by decide +kernel

private theorem box27686_1_gram205_run : box27686_1_gram191_right.bind (run row27686Orientation.signs 17 0x21732130321021732130321021733210217391402130954140313270914343717031) = box27686_1_gram205_run0 :=
  box27686_1_gram205_run0_eq

private def box27686_1_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram205_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram205_left : Option (Grid 12) := box27686_1_gram205_leftRows.map Grid.ofRows
private theorem box27686_1_gram205_left_eq : splitChild? row27686Orientation.signs box27686_1_gram205_run0 0 0 1 10 (132902723294452) false = box27686_1_gram205_left := by decide +kernel

private def box27686_1_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram205_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram205_right : Option (Grid 12) := box27686_1_gram205_rightRows.map Grid.ofRows
private theorem box27686_1_gram205_right_eq : splitChild? row27686Orientation.signs box27686_1_gram205_run0 0 0 1 10 (132902723294452) true = box27686_1_gram205_right := by decide +kernel

private def box27686_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram205_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a653635263203210a273527321736052504150312130321085735273217387a153712130321087a3217375a1a471a371a94121303210))).map Grid.toRows)
private def box27686_1_gram206_run0 : Option (Grid 12) := box27686_1_gram206_run0Rows.map Grid.ofRows
private theorem box27686_1_gram206_run0_eq : (box27686_1_gram205_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a653635263203210a273527321736052504150312130321085735273217387a153712130321087a3217375a1a471a371a94121303210)) = box27686_1_gram206_run0 := by decide +kernel

private def box27686_1_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram206_run0.bind (run row27686Orientation.signs 4 0x61a5a62161a5a621))).map Grid.toRows)
private def box27686_1_gram206_run32 : Option (Grid 12) := box27686_1_gram206_run32Rows.map Grid.ofRows
private theorem box27686_1_gram206_run32_eq : (box27686_1_gram206_run0.bind (run row27686Orientation.signs 4 0x61a5a62161a5a621)) = box27686_1_gram206_run32 := by decide +kernel

private theorem box27686_1_gram206_run : box27686_1_gram205_left.bind (run row27686Orientation.signs 36 0x61a5a62161a5a62161a5a62161a5a62161a5a653635263203210a273527321736052504150312130321085735273217387a153712130321087a3217375a1a471a371a94121303210) = box27686_1_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a62161a5a62161a5a62161a5a62161a5a653635263203210a273527321736052504150312130321085735273217387a153712130321087a3217375a1a471a371a94121303210 box27686_1_gram206_run0_eq (box27686_1_gram206_run32_eq)

private def box27686_1_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram206_run32 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram206_left : Option (Grid 12) := box27686_1_gram206_leftRows.map Grid.ofRows
private theorem box27686_1_gram206_left_eq : splitChild? row27686Orientation.signs box27686_1_gram206_run32 0 0 3 7 (-2282539519435) false = box27686_1_gram206_left := by decide +kernel

private def box27686_1_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram206_run32 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram206_right : Option (Grid 12) := box27686_1_gram206_rightRows.map Grid.ofRows
private theorem box27686_1_gram206_right_eq : splitChild? row27686Orientation.signs box27686_1_gram206_run32 0 0 3 7 (-2282539519435) true = box27686_1_gram206_right := by decide +kernel

private def box27686_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram206_left.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a6216021984091402130321061a58493a2738273217380737032547153714031a62198402130321061a575a384938473a27321738073985395439143a3714371a621))).map Grid.toRows)
private def box27686_1_gram207_run0 : Option (Grid 12) := box27686_1_gram207_run0Rows.map Grid.ofRows
private theorem box27686_1_gram207_run0_eq : (box27686_1_gram206_left.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a6216021984091402130321061a58493a2738273217380737032547153714031a62198402130321061a575a384938473a27321738073985395439143a3714371a621)) = box27686_1_gram207_run0 := by decide +kernel

private def box27686_1_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram207_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a621))).map Grid.toRows)
private def box27686_1_gram207_run32 : Option (Grid 12) := box27686_1_gram207_run32Rows.map Grid.ofRows
private theorem box27686_1_gram207_run32_eq : (box27686_1_gram207_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a621)) = box27686_1_gram207_run32 := by decide +kernel

private def box27686_1_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram207_run32.bind (run row27686Orientation.signs 22 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a94098402130))).map Grid.toRows)
private def box27686_1_gram207_run64 : Option (Grid 12) := box27686_1_gram207_run64Rows.map Grid.ofRows
private theorem box27686_1_gram207_run64_eq : (box27686_1_gram207_run32.bind (run row27686Orientation.signs 22 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a94098402130)) = box27686_1_gram207_run64 := by decide +kernel

private theorem box27686_1_gram207_run : box27686_1_gram206_left.bind (run row27686Orientation.signs 86 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a6216021984091402130321061a58493a2738273217380737032547153714031a62198402130321061a575a384938473a27321738073985395439143a3714371a621) = box27686_1_gram207_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a6216021984091402130321061a58493a2738273217380737032547153714031a62198402130321061a575a384938473a27321738073985395439143a3714371a621 box27686_1_gram207_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a621 box27686_1_gram207_run32_eq (box27686_1_gram207_run64_eq))

def box27686_1_gram207 : Tree 12 := .close 86 0x719696a561a5a6759574917497a395a375a371a3a693a983a173a38263727632826176216321a940984021309610321086b996b898b661a5a2738273217376a28432a6218621a0216021984021309610321061a58493a27382732173a073807384327032809197414231a6216021984091402130321061a58493a2738273217380737032547153714031a62198402130321061a575a384938473a27321738073985395439143a3714371a621
private theorem box27686_1_gram207_checked : box27686_1_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram207_run (by decide +kernel)

private def box27686_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram206_right.bind (run row27686Orientation.signs 32 0x2130321061a59783a27382732173807376a27632843270324231a621632198402130321061a58493a2738273217384324231a6219840213032108493a2738273217321303210213098103210847321738073a3717031))).map Grid.toRows)
private def box27686_1_gram208_run0 : Option (Grid 12) := box27686_1_gram208_run0Rows.map Grid.ofRows
private theorem box27686_1_gram208_run0_eq : (box27686_1_gram206_right.bind (run row27686Orientation.signs 32 0x2130321061a59783a27382732173807376a27632843270324231a621632198402130321061a58493a2738273217384324231a6219840213032108493a2738273217321303210213098103210847321738073a3717031)) = box27686_1_gram208_run0 := by decide +kernel

private def box27686_1_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram208_run0.bind (run row27686Orientation.signs 11 0x2130321061a59783a27382732173807376a276328432))).map Grid.toRows)
private def box27686_1_gram208_run32 : Option (Grid 12) := box27686_1_gram208_run32Rows.map Grid.ofRows
private theorem box27686_1_gram208_run32_eq : (box27686_1_gram208_run0.bind (run row27686Orientation.signs 11 0x2130321061a59783a27382732173807376a276328432)) = box27686_1_gram208_run32 := by decide +kernel

private theorem box27686_1_gram208_run : box27686_1_gram206_right.bind (run row27686Orientation.signs 43 0x2130321061a59783a27382732173807376a27632843270324231a621632198402130321061a58493a2738273217384324231a6219840213032108493a2738273217321303210213098103210847321738073a3717031) = box27686_1_gram208_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x2130321061a59783a27382732173807376a27632843270324231a621632198402130321061a58493a2738273217384324231a6219840213032108493a2738273217321303210213098103210847321738073a3717031 box27686_1_gram208_run0_eq (box27686_1_gram208_run32_eq)

private def box27686_1_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram208_run32 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram208_left : Option (Grid 12) := box27686_1_gram208_leftRows.map Grid.ofRows
private theorem box27686_1_gram208_left_eq : splitChild? row27686Orientation.signs box27686_1_gram208_run32 0 0 1 7 (-73523893501957) false = box27686_1_gram208_left := by decide +kernel

private def box27686_1_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram208_run32 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram208_right : Option (Grid 12) := box27686_1_gram208_rightRows.map Grid.ofRows
private theorem box27686_1_gram208_right_eq : splitChild? row27686Orientation.signs box27686_1_gram208_run32 0 0 1 7 (-73523893501957) true = box27686_1_gram208_right := by decide +kernel

private def box27686_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram208_left.bind (run row27686Orientation.signs 30 0x409898b696a5957495a375a3a983978380738471a6218621a9409810961087a382a3a2732173a0738073914387a175a1a4715471a371437170316021))).map Grid.toRows)
private def box27686_1_gram209_run0 : Option (Grid 12) := box27686_1_gram209_run0Rows.map Grid.ofRows
private theorem box27686_1_gram209_run0_eq : (box27686_1_gram208_left.bind (run row27686Orientation.signs 30 0x409898b696a5957495a375a3a983978380738471a6218621a9409810961087a382a3a2732173a0738073914387a175a1a4715471a371437170316021)) = box27686_1_gram209_run0 := by decide +kernel

private theorem box27686_1_gram209_run : box27686_1_gram208_left.bind (run row27686Orientation.signs 30 0x409898b696a5957495a375a3a983978380738471a6218621a9409810961087a382a3a2732173a0738073914387a175a1a4715471a371437170316021) = box27686_1_gram209_run0 :=
  box27686_1_gram209_run0_eq

def box27686_1_gram209 : Tree 12 := .close 30 0x409898b696a5957495a375a3a983978380738471a6218621a9409810961087a382a3a2732173a0738073914387a175a1a4715471a371437170316021
private theorem box27686_1_gram209_checked : box27686_1_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram209_run (by decide +kernel)

private def box27686_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram208_right.bind (run row27686Orientation.signs 21 0x81738162873282612130321086b996b898b661a587a382a3a27321739671a3719741a621862176219840))).map Grid.toRows)
private def box27686_1_gram210_run0 : Option (Grid 12) := box27686_1_gram210_run0Rows.map Grid.ofRows
private theorem box27686_1_gram210_run0_eq : (box27686_1_gram208_right.bind (run row27686Orientation.signs 21 0x81738162873282612130321086b996b898b661a587a382a3a27321739671a3719741a621862176219840)) = box27686_1_gram210_run0 := by decide +kernel

private theorem box27686_1_gram210_run : box27686_1_gram208_right.bind (run row27686Orientation.signs 21 0x81738162873282612130321086b996b898b661a587a382a3a27321739671a3719741a621862176219840) = box27686_1_gram210_run0 :=
  box27686_1_gram210_run0_eq

def box27686_1_gram210 : Tree 12 := .close 21 0x81738162873282612130321086b996b898b661a587a382a3a27321739671a3719741a621862176219840
private theorem box27686_1_gram210_checked : box27686_1_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram210_run (by decide +kernel)

def box27686_1_gram208 : Tree 12 := .split 43 0x2130321061a59783a27382732173807376a27632843270324231a621632198402130321061a58493a2738273217384324231a6219840213032108493a2738273217321303210213098103210847321738073a3717031 1 7 (-73523893501957) box27686_1_gram209 box27686_1_gram210
private theorem box27686_1_gram208_checked : box27686_1_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram208_run box27686_1_gram208_left_eq box27686_1_gram208_right_eq box27686_1_gram209_checked box27686_1_gram210_checked

def box27686_1_gram206 : Tree 12 := .split 36 0x61a5a62161a5a62161a5a62161a5a62161a5a653635263203210a273527321736052504150312130321085735273217387a153712130321087a3217375a1a471a371a94121303210 3 7 (-2282539519435) box27686_1_gram207 box27686_1_gram208
private theorem box27686_1_gram206_checked : box27686_1_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram206_run box27686_1_gram206_left_eq box27686_1_gram206_right_eq box27686_1_gram207_checked box27686_1_gram208_checked

private def box27686_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram205_right.bind (run row27686Orientation.signs 17 0x61a5a62161a5a6216152547153713210a2735273217387a175a1a371a94121303210))).map Grid.toRows)
private def box27686_1_gram211_run0 : Option (Grid 12) := box27686_1_gram211_run0Rows.map Grid.ofRows
private theorem box27686_1_gram211_run0_eq : (box27686_1_gram205_right.bind (run row27686Orientation.signs 17 0x61a5a62161a5a6216152547153713210a2735273217387a175a1a371a94121303210)) = box27686_1_gram211_run0 := by decide +kernel

private theorem box27686_1_gram211_run : box27686_1_gram205_right.bind (run row27686Orientation.signs 17 0x61a5a62161a5a6216152547153713210a2735273217387a175a1a371a94121303210) = box27686_1_gram211_run0 :=
  box27686_1_gram211_run0_eq

private def box27686_1_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram211_run0 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram211_left : Option (Grid 12) := box27686_1_gram211_leftRows.map Grid.ofRows
private theorem box27686_1_gram211_left_eq : splitChild? row27686Orientation.signs box27686_1_gram211_run0 0 0 3 7 (-2282539519435) false = box27686_1_gram211_left := by decide +kernel

private def box27686_1_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram211_run0 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram211_right : Option (Grid 12) := box27686_1_gram211_rightRows.map Grid.ofRows
private theorem box27686_1_gram211_right_eq : splitChild? row27686Orientation.signs box27686_1_gram211_run0 0 0 3 7 (-2282539519435) true = box27686_1_gram211_right := by decide +kernel

private def box27686_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram211_left.bind (run row27686Orientation.signs 32 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a2738273217380736372607284327032809182614231a6218621762160212130321061a5a2738273217376a29831a6212130321087a3a27321739143a37153714371))).map Grid.toRows)
private def box27686_1_gram212_run0 : Option (Grid 12) := box27686_1_gram212_run0Rows.map Grid.ofRows
private theorem box27686_1_gram212_run0_eq : (box27686_1_gram211_left.bind (run row27686Orientation.signs 32 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a2738273217380736372607284327032809182614231a6218621762160212130321061a5a2738273217376a29831a6212130321087a3a27321739143a37153714371)) = box27686_1_gram212_run0 := by decide +kernel

private def box27686_1_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram212_run0.bind (run row27686Orientation.signs 20 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a273))).map Grid.toRows)
private def box27686_1_gram212_run32 : Option (Grid 12) := box27686_1_gram212_run32Rows.map Grid.ofRows
private theorem box27686_1_gram212_run32_eq : (box27686_1_gram212_run0.bind (run row27686Orientation.signs 20 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a273)) = box27686_1_gram212_run32 := by decide +kernel

private theorem box27686_1_gram212_run : box27686_1_gram211_left.bind (run row27686Orientation.signs 52 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a2738273217380736372607284327032809182614231a6218621762160212130321061a5a2738273217376a29831a6212130321087a3a27321739143a37153714371) = box27686_1_gram212_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a2738273217380736372607284327032809182614231a6218621762160212130321061a5a2738273217376a29831a6212130321087a3a27321739143a37153714371 box27686_1_gram212_run0_eq (box27686_1_gram212_run32_eq)

def box27686_1_gram212 : Tree 12 := .close 52 0x716575a36173a38276328261321086b963b9b39898b686216321984021309610321061a58493a2738273217380736372607284327032809182614231a6218621762160212130321061a5a2738273217376a29831a6212130321087a3a27321739143a37153714371
private theorem box27686_1_gram212_checked : box27686_1_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram212_run (by decide +kernel)

private def box27686_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram211_right.bind (run row27686Orientation.signs 32 0x98b6321061a58573a2738273217363728261a621862121309610321061a5a2738273217382616451a621862160212130321061a5a2738273217376a2a6212130321087a3a2732173a371))).map Grid.toRows)
private def box27686_1_gram213_run0 : Option (Grid 12) := box27686_1_gram213_run0Rows.map Grid.ofRows
private theorem box27686_1_gram213_run0_eq : (box27686_1_gram211_right.bind (run row27686Orientation.signs 32 0x98b6321061a58573a2738273217363728261a621862121309610321061a5a2738273217382616451a621862160212130321061a5a2738273217376a2a6212130321087a3a2732173a371)) = box27686_1_gram213_run0 := by decide +kernel

private def box27686_1_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram213_run0.bind (run row27686Orientation.signs 5 0x98b6321061a58573a273))).map Grid.toRows)
private def box27686_1_gram213_run32 : Option (Grid 12) := box27686_1_gram213_run32Rows.map Grid.ofRows
private theorem box27686_1_gram213_run32_eq : (box27686_1_gram213_run0.bind (run row27686Orientation.signs 5 0x98b6321061a58573a273)) = box27686_1_gram213_run32 := by decide +kernel

private theorem box27686_1_gram213_run : box27686_1_gram211_right.bind (run row27686Orientation.signs 37 0x98b6321061a58573a2738273217363728261a621862121309610321061a5a2738273217382616451a621862160212130321061a5a2738273217376a2a6212130321087a3a2732173a371) = box27686_1_gram213_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6321061a58573a2738273217363728261a621862121309610321061a5a2738273217382616451a621862160212130321061a5a2738273217376a2a6212130321087a3a2732173a371 box27686_1_gram213_run0_eq (box27686_1_gram213_run32_eq)

private def box27686_1_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram213_run32 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram213_left : Option (Grid 12) := box27686_1_gram213_leftRows.map Grid.ofRows
private theorem box27686_1_gram213_left_eq : splitChild? row27686Orientation.signs box27686_1_gram213_run32 0 0 1 7 (-73523893501957) false = box27686_1_gram213_left := by decide +kernel

private def box27686_1_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram213_run32 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram213_right : Option (Grid 12) := box27686_1_gram213_rightRows.map Grid.ofRows
private theorem box27686_1_gram213_right_eq : splitChild? row27686Orientation.signs box27686_1_gram213_run32 0 0 1 7 (-73523893501957) true = box27686_1_gram213_right := by decide +kernel

private def box27686_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram213_left.bind (run row27686Orientation.signs 32 0x769196719761762196b898b661a597a3a693a983217396719741862176216321a9409840321084a798b661a587a384932173a073807398539543914387329671a4715471a3716371537143718261974197317031a62186217621))).map Grid.toRows)
private def box27686_1_gram214_run0 : Option (Grid 12) := box27686_1_gram214_run0Rows.map Grid.ofRows
private theorem box27686_1_gram214_run0_eq : (box27686_1_gram213_left.bind (run row27686Orientation.signs 32 0x769196719761762196b898b661a597a3a693a983217396719741862176216321a9409840321084a798b661a587a384932173a073807398539543914387329671a4715471a3716371537143718261974197317031a62186217621)) = box27686_1_gram214_run0 := by decide +kernel

private def box27686_1_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram214_run0.bind (run row27686Orientation.signs 13 0x769196719761762196b898b661a597a3a693a983217396719741))).map Grid.toRows)
private def box27686_1_gram214_run32 : Option (Grid 12) := box27686_1_gram214_run32Rows.map Grid.ofRows
private theorem box27686_1_gram214_run32_eq : (box27686_1_gram214_run0.bind (run row27686Orientation.signs 13 0x769196719761762196b898b661a597a3a693a983217396719741)) = box27686_1_gram214_run32 := by decide +kernel

private theorem box27686_1_gram214_run : box27686_1_gram213_left.bind (run row27686Orientation.signs 45 0x769196719761762196b898b661a597a3a693a983217396719741862176216321a9409840321084a798b661a587a384932173a073807398539543914387329671a4715471a3716371537143718261974197317031a62186217621) = box27686_1_gram214_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x769196719761762196b898b661a597a3a693a983217396719741862176216321a9409840321084a798b661a587a384932173a073807398539543914387329671a4715471a3716371537143718261974197317031a62186217621 box27686_1_gram214_run0_eq (box27686_1_gram214_run32_eq)

def box27686_1_gram214 : Tree 12 := .close 45 0x769196719761762196b898b661a597a3a693a983217396719741862176216321a9409840321084a798b661a587a384932173a073807398539543914387329671a4715471a3716371537143718261974197317031a62186217621
private theorem box27686_1_gram214_checked : box27686_1_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram214_run (by decide +kernel)

private def box27686_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram213_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a56375a693a98385738732967176216321a94098402130321098b6639487a375a3849384732173a07380739853954391439671a4716471a3715371437197419731703186217621))).map Grid.toRows)
private def box27686_1_gram215_run0 : Option (Grid 12) := box27686_1_gram215_run0Rows.map Grid.ofRows
private theorem box27686_1_gram215_run0_eq : (box27686_1_gram213_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a56375a693a98385738732967176216321a94098402130321098b6639487a375a3849384732173a07380739853954391439671a4716471a3715371437197419731703186217621)) = box27686_1_gram215_run0 := by decide +kernel

private def box27686_1_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram215_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b686a56375a693a983))).map Grid.toRows)
private def box27686_1_gram215_run32 : Option (Grid 12) := box27686_1_gram215_run32Rows.map Grid.ofRows
private theorem box27686_1_gram215_run32_eq : (box27686_1_gram215_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b686a56375a693a983)) = box27686_1_gram215_run32 := by decide +kernel

private theorem box27686_1_gram215_run : box27686_1_gram213_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b686a56375a693a98385738732967176216321a94098402130321098b6639487a375a3849384732173a07380739853954391439671a4716471a3715371437197419731703186217621) = box27686_1_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b686a56375a693a98385738732967176216321a94098402130321098b6639487a375a3849384732173a07380739853954391439671a4716471a3715371437197419731703186217621 box27686_1_gram215_run0_eq (box27686_1_gram215_run32_eq)

def box27686_1_gram215 : Tree 12 := .close 40 0x63b996b8b39898b686a56375a693a98385738732967176216321a94098402130321098b6639487a375a3849384732173a07380739853954391439671a4716471a3715371437197419731703186217621
private theorem box27686_1_gram215_checked : box27686_1_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram215_run (by decide +kernel)

def box27686_1_gram213 : Tree 12 := .split 37 0x98b6321061a58573a2738273217363728261a621862121309610321061a5a2738273217382616451a621862160212130321061a5a2738273217376a2a6212130321087a3a2732173a371 1 7 (-73523893501957) box27686_1_gram214 box27686_1_gram215
private theorem box27686_1_gram213_checked : box27686_1_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram213_run box27686_1_gram213_left_eq box27686_1_gram213_right_eq box27686_1_gram214_checked box27686_1_gram215_checked

def box27686_1_gram211 : Tree 12 := .split 17 0x61a5a62161a5a6216152547153713210a2735273217387a175a1a371a94121303210 3 7 (-2282539519435) box27686_1_gram212 box27686_1_gram213
private theorem box27686_1_gram211_checked : box27686_1_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram211_run box27686_1_gram211_left_eq box27686_1_gram211_right_eq box27686_1_gram212_checked box27686_1_gram213_checked

def box27686_1_gram205 : Tree 12 := .split 17 0x21732130321021732130321021733210217391402130954140313270914343717031 1 10 (132902723294452) box27686_1_gram206 box27686_1_gram211
private theorem box27686_1_gram205_checked : box27686_1_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram191_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram205_run box27686_1_gram205_left_eq box27686_1_gram205_right_eq box27686_1_gram206_checked box27686_1_gram211_checked

def box27686_1_gram191 : Tree 12 := .split 1 0x4375 1 7 (-85399659460456) box27686_1_gram192 box27686_1_gram205
theorem box27686_1_gram191_checked : box27686_1_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram179_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram191_run box27686_1_gram191_left_eq box27686_1_gram191_right_eq box27686_1_gram192_checked box27686_1_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
