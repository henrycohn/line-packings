module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.Bounds

/-! # Gram checks for row 22839 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_9_gram43_run : box22839_9_gram41_right.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram41_right :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram41_right

private def box22839_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram41_right 0 0 4 5 (139357653408281) false).map Grid.toRows)
private def box22839_9_gram43_left : Option (Grid 12) := box22839_9_gram43_leftRows.map Grid.ofRows
private theorem box22839_9_gram43_left_eq : splitChild? row22839Orientation.signs box22839_9_gram41_right 0 0 4 5 (139357653408281) false = box22839_9_gram43_left := by decide +kernel

private def box22839_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram41_right 0 0 4 5 (139357653408281) true).map Grid.toRows)
private def box22839_9_gram43_right : Option (Grid 12) := box22839_9_gram43_rightRows.map Grid.ofRows
private theorem box22839_9_gram43_right_eq : splitChild? row22839Orientation.signs box22839_9_gram41_right 0 0 4 5 (139357653408281) true = box22839_9_gram43_right := by decide +kernel

private theorem box22839_9_gram44_run : box22839_9_gram43_left.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram43_left :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram43_left

private def box22839_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram43_left 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22839_9_gram44_left : Option (Grid 12) := box22839_9_gram44_leftRows.map Grid.ofRows
private theorem box22839_9_gram44_left_eq : splitChild? row22839Orientation.signs box22839_9_gram43_left 0 0 0 5 (187138265336244) false = box22839_9_gram44_left := by decide +kernel

private def box22839_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram43_left 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22839_9_gram44_right : Option (Grid 12) := box22839_9_gram44_rightRows.map Grid.ofRows
private theorem box22839_9_gram44_right_eq : splitChild? row22839Orientation.signs box22839_9_gram43_left 0 0 0 5 (187138265336244) true = box22839_9_gram44_right := by decide +kernel

private def box22839_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram44_left.bind (run row22839Orientation.signs 9 0x6490b0626052753273514051853165405310))).map Grid.toRows)
private def box22839_9_gram45_run0 : Option (Grid 12) := box22839_9_gram45_run0Rows.map Grid.ofRows
private theorem box22839_9_gram45_run0_eq : (box22839_9_gram44_left.bind (run row22839Orientation.signs 9 0x6490b0626052753273514051853165405310)) = box22839_9_gram45_run0 := by decide +kernel

private theorem box22839_9_gram45_run : box22839_9_gram44_left.bind (run row22839Orientation.signs 9 0x6490b0626052753273514051853165405310) = box22839_9_gram45_run0 :=
  box22839_9_gram45_run0_eq

private def box22839_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram45_run0 0 0 4 5 (128179377662662) false).map Grid.toRows)
private def box22839_9_gram45_left : Option (Grid 12) := box22839_9_gram45_leftRows.map Grid.ofRows
private theorem box22839_9_gram45_left_eq : splitChild? row22839Orientation.signs box22839_9_gram45_run0 0 0 4 5 (128179377662662) false = box22839_9_gram45_left := by decide +kernel

private def box22839_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram45_run0 0 0 4 5 (128179377662662) true).map Grid.toRows)
private def box22839_9_gram45_right : Option (Grid 12) := box22839_9_gram45_rightRows.map Grid.ofRows
private theorem box22839_9_gram45_right_eq : splitChild? row22839Orientation.signs box22839_9_gram45_run0 0 0 4 5 (128179377662662) true = box22839_9_gram45_right := by decide +kernel

private def box22839_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram45_left.bind (run row22839Orientation.signs 29 0x8754854184ba8475b8a4b8548541b46084bab854b054b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540))).map Grid.toRows)
private def box22839_9_gram46_run0 : Option (Grid 12) := box22839_9_gram46_run0Rows.map Grid.ofRows
private theorem box22839_9_gram46_run0_eq : (box22839_9_gram45_left.bind (run row22839Orientation.signs 29 0x8754854184ba8475b8a4b8548541b46084bab854b054b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540)) = box22839_9_gram46_run0 := by decide +kernel

private theorem box22839_9_gram46_run : box22839_9_gram45_left.bind (run row22839Orientation.signs 29 0x8754854184ba8475b8a4b8548541b46084bab854b054b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540) = box22839_9_gram46_run0 :=
  box22839_9_gram46_run0_eq

def box22839_9_gram46 : Tree 12 := .close 29 0x8754854184ba8475b8a4b8548541b46084bab854b054b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540
private theorem box22839_9_gram46_checked : box22839_9_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram46_run (by decide +kernel)

private def box22839_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram45_right.bind (run row22839Orientation.signs 3 0xb1548051b460))).map Grid.toRows)
private def box22839_9_gram47_run0 : Option (Grid 12) := box22839_9_gram47_run0Rows.map Grid.ofRows
private theorem box22839_9_gram47_run0_eq : (box22839_9_gram45_right.bind (run row22839Orientation.signs 3 0xb1548051b460)) = box22839_9_gram47_run0 := by decide +kernel

private theorem box22839_9_gram47_run : box22839_9_gram45_right.bind (run row22839Orientation.signs 3 0xb1548051b460) = box22839_9_gram47_run0 :=
  box22839_9_gram47_run0_eq

private def box22839_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram47_run0 0 0 0 5 (176966276900445) false).map Grid.toRows)
private def box22839_9_gram47_left : Option (Grid 12) := box22839_9_gram47_leftRows.map Grid.ofRows
private theorem box22839_9_gram47_left_eq : splitChild? row22839Orientation.signs box22839_9_gram47_run0 0 0 0 5 (176966276900445) false = box22839_9_gram47_left := by decide +kernel

private def box22839_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram47_run0 0 0 0 5 (176966276900445) true).map Grid.toRows)
private def box22839_9_gram47_right : Option (Grid 12) := box22839_9_gram47_rightRows.map Grid.ofRows
private theorem box22839_9_gram47_right_eq : splitChild? row22839Orientation.signs box22839_9_gram47_run0 0 0 0 5 (176966276900445) true = box22839_9_gram47_right := by decide +kernel

private def box22839_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram47_left.bind (run row22839Orientation.signs 16 0x84bab895b8a49853b960b460954084308475b05460524351b051405185315310))).map Grid.toRows)
private def box22839_9_gram48_run0 : Option (Grid 12) := box22839_9_gram48_run0Rows.map Grid.ofRows
private theorem box22839_9_gram48_run0_eq : (box22839_9_gram47_left.bind (run row22839Orientation.signs 16 0x84bab895b8a49853b960b460954084308475b05460524351b051405185315310)) = box22839_9_gram48_run0 := by decide +kernel

private theorem box22839_9_gram48_run : box22839_9_gram47_left.bind (run row22839Orientation.signs 16 0x84bab895b8a49853b960b460954084308475b05460524351b051405185315310) = box22839_9_gram48_run0 :=
  box22839_9_gram48_run0_eq

def box22839_9_gram48 : Tree 12 := .close 16 0x84bab895b8a49853b960b460954084308475b05460524351b051405185315310
private theorem box22839_9_gram48_checked : box22839_9_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram48_run (by decide +kernel)

private def box22839_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram47_right.bind (run row22839Orientation.signs 32 0x8053804380428541824084bab895b8a4b960b460b9a6b054b052b4608430b2959853b05285719240b2958475b2657154925342537532425095406540924032104253827173514351405185314250325021505310))).map Grid.toRows)
private def box22839_9_gram49_run0 : Option (Grid 12) := box22839_9_gram49_run0Rows.map Grid.ofRows
private theorem box22839_9_gram49_run0_eq : (box22839_9_gram47_right.bind (run row22839Orientation.signs 32 0x8053804380428541824084bab895b8a4b960b460b9a6b054b052b4608430b2959853b05285719240b2958475b2657154925342537532425095406540924032104253827173514351405185314250325021505310)) = box22839_9_gram49_run0 := by decide +kernel

private def box22839_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram49_run0.bind (run row22839Orientation.signs 10 0x8053804380428541824084bab895b8a4b960b460))).map Grid.toRows)
private def box22839_9_gram49_run32 : Option (Grid 12) := box22839_9_gram49_run32Rows.map Grid.ofRows
private theorem box22839_9_gram49_run32_eq : (box22839_9_gram49_run0.bind (run row22839Orientation.signs 10 0x8053804380428541824084bab895b8a4b960b460)) = box22839_9_gram49_run32 := by decide +kernel

private theorem box22839_9_gram49_run : box22839_9_gram47_right.bind (run row22839Orientation.signs 42 0x8053804380428541824084bab895b8a4b960b460b9a6b054b052b4608430b2959853b05285719240b2958475b2657154925342537532425095406540924032104253827173514351405185314250325021505310) = box22839_9_gram49_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0x8053804380428541824084bab895b8a4b960b460b9a6b054b052b4608430b2959853b05285719240b2958475b2657154925342537532425095406540924032104253827173514351405185314250325021505310 box22839_9_gram49_run0_eq (box22839_9_gram49_run32_eq)

def box22839_9_gram49 : Tree 12 := .close 42 0x8053804380428541824084bab895b8a4b960b460b9a6b054b052b4608430b2959853b05285719240b2958475b2657154925342537532425095406540924032104253827173514351405185314250325021505310
private theorem box22839_9_gram49_checked : box22839_9_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram49_run (by decide +kernel)

def box22839_9_gram47 : Tree 12 := .split 3 0xb1548051b460 0 5 (176966276900445) box22839_9_gram48 box22839_9_gram49
private theorem box22839_9_gram47_checked : box22839_9_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram47_run box22839_9_gram47_left_eq box22839_9_gram47_right_eq box22839_9_gram48_checked box22839_9_gram49_checked

def box22839_9_gram45 : Tree 12 := .split 9 0x6490b0626052753273514051853165405310 4 5 (128179377662662) box22839_9_gram46 box22839_9_gram47
private theorem box22839_9_gram45_checked : box22839_9_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram45_run box22839_9_gram45_left_eq box22839_9_gram45_right_eq box22839_9_gram46_checked box22839_9_gram47_checked

private def box22839_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram44_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_9_gram50_run0 : Option (Grid 12) := box22839_9_gram50_run0Rows.map Grid.ofRows
private theorem box22839_9_gram50_run0_eq : (box22839_9_gram44_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_9_gram50_run0 := by decide +kernel

private theorem box22839_9_gram50_run : box22839_9_gram44_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_9_gram50_run0 :=
  box22839_9_gram50_run0_eq

private def box22839_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram50_run0 0 0 4 5 (128179377662662) false).map Grid.toRows)
private def box22839_9_gram50_left : Option (Grid 12) := box22839_9_gram50_leftRows.map Grid.ofRows
private theorem box22839_9_gram50_left_eq : splitChild? row22839Orientation.signs box22839_9_gram50_run0 0 0 4 5 (128179377662662) false = box22839_9_gram50_left := by decide +kernel

private def box22839_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram50_run0 0 0 4 5 (128179377662662) true).map Grid.toRows)
private def box22839_9_gram50_right : Option (Grid 12) := box22839_9_gram50_rightRows.map Grid.ofRows
private theorem box22839_9_gram50_right_eq : splitChild? row22839Orientation.signs box22839_9_gram50_run0 0 0 4 5 (128179377662662) true = box22839_9_gram50_right := by decide +kernel

private theorem box22839_9_gram51_run : box22839_9_gram50_left.bind (run row22839Orientation.signs 0 0x0) = box22839_9_gram50_left :=
  run_from_zero row22839Orientation.signs 0 box22839_9_gram50_left

private def box22839_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram50_left 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22839_9_gram51_left : Option (Grid 12) := box22839_9_gram51_leftRows.map Grid.ofRows
private theorem box22839_9_gram51_left_eq : splitChild? row22839Orientation.signs box22839_9_gram50_left 0 0 0 5 (197310253772042) false = box22839_9_gram51_left := by decide +kernel

private def box22839_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram50_left 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22839_9_gram51_right : Option (Grid 12) := box22839_9_gram51_rightRows.map Grid.ofRows
private theorem box22839_9_gram51_right_eq : splitChild? row22839Orientation.signs box22839_9_gram50_left 0 0 0 5 (197310253772042) true = box22839_9_gram51_right := by decide +kernel

private def box22839_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram51_left.bind (run row22839Orientation.signs 8 0x3210b354605243518531215065405310))).map Grid.toRows)
private def box22839_9_gram52_run0 : Option (Grid 12) := box22839_9_gram52_run0Rows.map Grid.ofRows
private theorem box22839_9_gram52_run0_eq : (box22839_9_gram51_left.bind (run row22839Orientation.signs 8 0x3210b354605243518531215065405310)) = box22839_9_gram52_run0 := by decide +kernel

private theorem box22839_9_gram52_run : box22839_9_gram51_left.bind (run row22839Orientation.signs 8 0x3210b354605243518531215065405310) = box22839_9_gram52_run0 :=
  box22839_9_gram52_run0_eq

private def box22839_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram52_run0 0 0 4 5 (122590239789853) false).map Grid.toRows)
private def box22839_9_gram52_left : Option (Grid 12) := box22839_9_gram52_leftRows.map Grid.ofRows
private theorem box22839_9_gram52_left_eq : splitChild? row22839Orientation.signs box22839_9_gram52_run0 0 0 4 5 (122590239789853) false = box22839_9_gram52_left := by decide +kernel

private def box22839_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram52_run0 0 0 4 5 (122590239789853) true).map Grid.toRows)
private def box22839_9_gram52_right : Option (Grid 12) := box22839_9_gram52_rightRows.map Grid.ofRows
private theorem box22839_9_gram52_right_eq : splitChild? row22839Orientation.signs box22839_9_gram52_run0 0 0 4 5 (122590239789853) true = box22839_9_gram52_right := by decide +kernel

private def box22839_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram52_left.bind (run row22839Orientation.signs 5 0xb3546490b460b0434051))).map Grid.toRows)
private def box22839_9_gram53_run0 : Option (Grid 12) := box22839_9_gram53_run0Rows.map Grid.ofRows
private theorem box22839_9_gram53_run0_eq : (box22839_9_gram52_left.bind (run row22839Orientation.signs 5 0xb3546490b460b0434051)) = box22839_9_gram53_run0 := by decide +kernel

private theorem box22839_9_gram53_run : box22839_9_gram52_left.bind (run row22839Orientation.signs 5 0xb3546490b460b0434051) = box22839_9_gram53_run0 :=
  box22839_9_gram53_run0_eq

private def box22839_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram53_run0 0 0 0 5 (192224259554143) false).map Grid.toRows)
private def box22839_9_gram53_left : Option (Grid 12) := box22839_9_gram53_leftRows.map Grid.ofRows
private theorem box22839_9_gram53_left_eq : splitChild? row22839Orientation.signs box22839_9_gram53_run0 0 0 0 5 (192224259554143) false = box22839_9_gram53_left := by decide +kernel

private def box22839_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram53_run0 0 0 0 5 (192224259554143) true).map Grid.toRows)
private def box22839_9_gram53_right : Option (Grid 12) := box22839_9_gram53_rightRows.map Grid.ofRows
private theorem box22839_9_gram53_right_eq : splitChild? row22839Orientation.signs box22839_9_gram53_run0 0 0 0 5 (192224259554143) true = box22839_9_gram53_right := by decide +kernel

private def box22839_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram53_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a5749853764285327532827195416490b960b4604250954084303210a587b9a6a795847597547154b054805395439143b04360528532753280328271735143514051853132502150954065405310))).map Grid.toRows)
private def box22839_9_gram54_run0 : Option (Grid 12) := box22839_9_gram54_run0Rows.map Grid.ofRows
private theorem box22839_9_gram54_run0_eq : (box22839_9_gram53_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a5749853764285327532827195416490b960b4604250954084303210a587b9a6a795847597547154b054805395439143b04360528532753280328271735143514051853132502150954065405310)) = box22839_9_gram54_run0 := by decide +kernel

private def box22839_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram54_run0.bind (run row22839Orientation.signs 16 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a574985376428532753282719541))).map Grid.toRows)
private def box22839_9_gram54_run32 : Option (Grid 12) := box22839_9_gram54_run32Rows.map Grid.ofRows
private theorem box22839_9_gram54_run32_eq : (box22839_9_gram54_run0.bind (run row22839Orientation.signs 16 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a574985376428532753282719541)) = box22839_9_gram54_run32 := by decide +kernel

private theorem box22839_9_gram54_run : box22839_9_gram53_left.bind (run row22839Orientation.signs 48 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a5749853764285327532827195416490b960b4604250954084303210a587b9a6a795847597547154b054805395439143b04360528532753280328271735143514051853132502150954065405310) = box22839_9_gram54_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a5749853764285327532827195416490b960b4604250954084303210a587b9a6a795847597547154b054805395439143b04360528532753280328271735143514051853132502150954065405310 box22839_9_gram54_run0_eq (box22839_9_gram54_run32_eq)

def box22839_9_gram54 : Tree 12 := .close 48 0x854185ba84baa5b9a5b6a6b5b895b8a4a674a5749853764285327532827195416490b960b4604250954084303210a587b9a6a795847597547154b054805395439143b04360528532753280328271735143514051853132502150954065405310
private theorem box22839_9_gram54_checked : box22839_9_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram54_run (by decide +kernel)

private def box22839_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram53_right.bind (run row22839Orientation.signs 24 0x8432824184bab89598534253853282719541b960b46095403210b9a684757154b0549143b04343514051853121505310))).map Grid.toRows)
private def box22839_9_gram55_run0 : Option (Grid 12) := box22839_9_gram55_run0Rows.map Grid.ofRows
private theorem box22839_9_gram55_run0_eq : (box22839_9_gram53_right.bind (run row22839Orientation.signs 24 0x8432824184bab89598534253853282719541b960b46095403210b9a684757154b0549143b04343514051853121505310)) = box22839_9_gram55_run0 := by decide +kernel

private theorem box22839_9_gram55_run : box22839_9_gram53_right.bind (run row22839Orientation.signs 24 0x8432824184bab89598534253853282719541b960b46095403210b9a684757154b0549143b04343514051853121505310) = box22839_9_gram55_run0 :=
  box22839_9_gram55_run0_eq

def box22839_9_gram55 : Tree 12 := .close 24 0x8432824184bab89598534253853282719541b960b46095403210b9a684757154b0549143b04343514051853121505310
private theorem box22839_9_gram55_checked : box22839_9_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram55_run (by decide +kernel)

def box22839_9_gram53 : Tree 12 := .split 5 0xb3546490b460b0434051 0 5 (192224259554143) box22839_9_gram54 box22839_9_gram55
private theorem box22839_9_gram53_checked : box22839_9_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram53_run box22839_9_gram53_left_eq box22839_9_gram53_right_eq box22839_9_gram54_checked box22839_9_gram55_checked

private def box22839_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram52_right.bind (run row22839Orientation.signs 27 0x825385438243854184bab895b960b460b054b043b460b9a6b3549853b043827195416490b46095408475b35442539143b04343514051))).map Grid.toRows)
private def box22839_9_gram56_run0 : Option (Grid 12) := box22839_9_gram56_run0Rows.map Grid.ofRows
private theorem box22839_9_gram56_run0_eq : (box22839_9_gram52_right.bind (run row22839Orientation.signs 27 0x825385438243854184bab895b960b460b054b043b460b9a6b3549853b043827195416490b46095408475b35442539143b04343514051)) = box22839_9_gram56_run0 := by decide +kernel

private theorem box22839_9_gram56_run : box22839_9_gram52_right.bind (run row22839Orientation.signs 27 0x825385438243854184bab895b960b460b054b043b460b9a6b3549853b043827195416490b46095408475b35442539143b04343514051) = box22839_9_gram56_run0 :=
  box22839_9_gram56_run0_eq

def box22839_9_gram56 : Tree 12 := .close 27 0x825385438243854184bab895b960b460b054b043b460b9a6b3549853b043827195416490b46095408475b35442539143b04343514051
private theorem box22839_9_gram56_checked : box22839_9_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram56_run (by decide +kernel)

def box22839_9_gram52 : Tree 12 := .split 8 0x3210b354605243518531215065405310 4 5 (122590239789853) box22839_9_gram53 box22839_9_gram56
private theorem box22839_9_gram52_checked : box22839_9_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram52_run box22839_9_gram52_left_eq box22839_9_gram52_right_eq box22839_9_gram53_checked box22839_9_gram56_checked

private def box22839_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram51_right.bind (run row22839Orientation.signs 5 0x91437532435132505310))).map Grid.toRows)
private def box22839_9_gram57_run0 : Option (Grid 12) := box22839_9_gram57_run0Rows.map Grid.ofRows
private theorem box22839_9_gram57_run0_eq : (box22839_9_gram51_right.bind (run row22839Orientation.signs 5 0x91437532435132505310)) = box22839_9_gram57_run0 := by decide +kernel

private theorem box22839_9_gram57_run : box22839_9_gram51_right.bind (run row22839Orientation.signs 5 0x91437532435132505310) = box22839_9_gram57_run0 :=
  box22839_9_gram57_run0_eq

private def box22839_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram57_run0 0 0 4 5 (122590239789853) false).map Grid.toRows)
private def box22839_9_gram57_left : Option (Grid 12) := box22839_9_gram57_leftRows.map Grid.ofRows
private theorem box22839_9_gram57_left_eq : splitChild? row22839Orientation.signs box22839_9_gram57_run0 0 0 4 5 (122590239789853) false = box22839_9_gram57_left := by decide +kernel

private def box22839_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram57_run0 0 0 4 5 (122590239789853) true).map Grid.toRows)
private def box22839_9_gram57_right : Option (Grid 12) := box22839_9_gram57_rightRows.map Grid.ofRows
private theorem box22839_9_gram57_right_eq : splitChild? row22839Orientation.signs box22839_9_gram57_run0 0 0 4 5 (122590239789853) true = box22839_9_gram57_right := by decide +kernel

private def box22839_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram57_left.bind (run row22839Orientation.signs 29 0x43855384857484538543854184bab895b960b460b095b054b043b9a6b495b35498538571954164909540b4958475715491439043435140519541))).map Grid.toRows)
private def box22839_9_gram58_run0 : Option (Grid 12) := box22839_9_gram58_run0Rows.map Grid.ofRows
private theorem box22839_9_gram58_run0_eq : (box22839_9_gram57_left.bind (run row22839Orientation.signs 29 0x43855384857484538543854184bab895b960b460b095b054b043b9a6b495b35498538571954164909540b4958475715491439043435140519541)) = box22839_9_gram58_run0 := by decide +kernel

private theorem box22839_9_gram58_run : box22839_9_gram57_left.bind (run row22839Orientation.signs 29 0x43855384857484538543854184bab895b960b460b095b054b043b9a6b495b35498538571954164909540b4958475715491439043435140519541) = box22839_9_gram58_run0 :=
  box22839_9_gram58_run0_eq

def box22839_9_gram58 : Tree 12 := .close 29 0x43855384857484538543854184bab895b960b460b095b054b043b9a6b495b35498538571954164909540b4958475715491439043435140519541
private theorem box22839_9_gram58_checked : box22839_9_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram58_run (by decide +kernel)

private def box22839_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram57_right.bind (run row22839Orientation.signs 28 0x8253854382438271854184bab895b960b460b9a6b054985342532153b043857164903240b4958475b3547154425395439043435140519541))).map Grid.toRows)
private def box22839_9_gram59_run0 : Option (Grid 12) := box22839_9_gram59_run0Rows.map Grid.ofRows
private theorem box22839_9_gram59_run0_eq : (box22839_9_gram57_right.bind (run row22839Orientation.signs 28 0x8253854382438271854184bab895b960b460b9a6b054985342532153b043857164903240b4958475b3547154425395439043435140519541)) = box22839_9_gram59_run0 := by decide +kernel

private theorem box22839_9_gram59_run : box22839_9_gram57_right.bind (run row22839Orientation.signs 28 0x8253854382438271854184bab895b960b460b9a6b054985342532153b043857164903240b4958475b3547154425395439043435140519541) = box22839_9_gram59_run0 :=
  box22839_9_gram59_run0_eq

def box22839_9_gram59 : Tree 12 := .close 28 0x8253854382438271854184bab895b960b460b9a6b054985342532153b043857164903240b4958475b3547154425395439043435140519541
private theorem box22839_9_gram59_checked : box22839_9_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram59_run (by decide +kernel)

def box22839_9_gram57 : Tree 12 := .split 5 0x91437532435132505310 4 5 (122590239789853) box22839_9_gram58 box22839_9_gram59
private theorem box22839_9_gram57_checked : box22839_9_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram57_run box22839_9_gram57_left_eq box22839_9_gram57_right_eq box22839_9_gram58_checked box22839_9_gram59_checked

def box22839_9_gram51 : Tree 12 := .split 0 0x0 0 5 (197310253772042) box22839_9_gram52 box22839_9_gram57
private theorem box22839_9_gram51_checked : box22839_9_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram51_run box22839_9_gram51_left_eq box22839_9_gram51_right_eq box22839_9_gram52_checked box22839_9_gram57_checked

private def box22839_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram50_right.bind (run row22839Orientation.signs 3 0x954191434351))).map Grid.toRows)
private def box22839_9_gram60_run0 : Option (Grid 12) := box22839_9_gram60_run0Rows.map Grid.ofRows
private theorem box22839_9_gram60_run0_eq : (box22839_9_gram50_right.bind (run row22839Orientation.signs 3 0x954191434351)) = box22839_9_gram60_run0 := by decide +kernel

private theorem box22839_9_gram60_run : box22839_9_gram50_right.bind (run row22839Orientation.signs 3 0x954191434351) = box22839_9_gram60_run0 :=
  box22839_9_gram60_run0_eq

private def box22839_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram60_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22839_9_gram60_left : Option (Grid 12) := box22839_9_gram60_leftRows.map Grid.ofRows
private theorem box22839_9_gram60_left_eq : splitChild? row22839Orientation.signs box22839_9_gram60_run0 0 0 0 5 (197310253772042) false = box22839_9_gram60_left := by decide +kernel

private def box22839_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram60_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22839_9_gram60_right : Option (Grid 12) := box22839_9_gram60_rightRows.map Grid.ofRows
private theorem box22839_9_gram60_right_eq : splitChild? row22839Orientation.signs box22839_9_gram60_run0 0 0 0 5 (197310253772042) true = box22839_9_gram60_right := by decide +kernel

private def box22839_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram60_left.bind (run row22839Orientation.signs 8 0x3210b354605243518531215065405310))).map Grid.toRows)
private def box22839_9_gram61_run0 : Option (Grid 12) := box22839_9_gram61_run0Rows.map Grid.ofRows
private theorem box22839_9_gram61_run0_eq : (box22839_9_gram60_left.bind (run row22839Orientation.signs 8 0x3210b354605243518531215065405310)) = box22839_9_gram61_run0 := by decide +kernel

private theorem box22839_9_gram61_run : box22839_9_gram60_left.bind (run row22839Orientation.signs 8 0x3210b354605243518531215065405310) = box22839_9_gram61_run0 :=
  box22839_9_gram61_run0_eq

private def box22839_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram61_run0 0 0 4 5 (133768515535471) false).map Grid.toRows)
private def box22839_9_gram61_left : Option (Grid 12) := box22839_9_gram61_leftRows.map Grid.ofRows
private theorem box22839_9_gram61_left_eq : splitChild? row22839Orientation.signs box22839_9_gram61_run0 0 0 4 5 (133768515535471) false = box22839_9_gram61_left := by decide +kernel

private def box22839_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram61_run0 0 0 4 5 (133768515535471) true).map Grid.toRows)
private def box22839_9_gram61_right : Option (Grid 12) := box22839_9_gram61_rightRows.map Grid.ofRows
private theorem box22839_9_gram61_right_eq : splitChild? row22839Orientation.signs box22839_9_gram61_run0 0 0 4 5 (133768515535471) true = box22839_9_gram61_right := by decide +kernel

private def box22839_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram61_left.bind (run row22839Orientation.signs 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051))).map Grid.toRows)
private def box22839_9_gram62_run0 : Option (Grid 12) := box22839_9_gram62_run0Rows.map Grid.ofRows
private theorem box22839_9_gram62_run0_eq : (box22839_9_gram61_left.bind (run row22839Orientation.signs 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051)) = box22839_9_gram62_run0 := by decide +kernel

private theorem box22839_9_gram62_run : box22839_9_gram61_left.bind (run row22839Orientation.signs 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051) = box22839_9_gram62_run0 :=
  box22839_9_gram62_run0_eq

def box22839_9_gram62 : Tree 12 := .close 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051
private theorem box22839_9_gram62_checked : box22839_9_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram62_run (by decide +kernel)

private def box22839_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram61_right.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b4608430b9a68095b054b052827195416490b295985392534253954343514051))).map Grid.toRows)
private def box22839_9_gram63_run0 : Option (Grid 12) := box22839_9_gram63_run0Rows.map Grid.ofRows
private theorem box22839_9_gram63_run0_eq : (box22839_9_gram61_right.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b4608430b9a68095b054b052827195416490b295985392534253954343514051)) = box22839_9_gram63_run0 := by decide +kernel

private theorem box22839_9_gram63_run : box22839_9_gram61_right.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b4608430b9a68095b054b052827195416490b295985392534253954343514051) = box22839_9_gram63_run0 :=
  box22839_9_gram63_run0_eq

def box22839_9_gram63 : Tree 12 := .close 22 0x80438042824084bab895b960b4608430b9a68095b054b052827195416490b295985392534253954343514051
private theorem box22839_9_gram63_checked : box22839_9_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram63_run (by decide +kernel)

def box22839_9_gram61 : Tree 12 := .split 8 0x3210b354605243518531215065405310 4 5 (133768515535471) box22839_9_gram62 box22839_9_gram63
private theorem box22839_9_gram61_checked : box22839_9_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram61_run box22839_9_gram61_left_eq box22839_9_gram61_right_eq box22839_9_gram62_checked box22839_9_gram63_checked

private def box22839_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram60_right.bind (run row22839Orientation.signs 10 0x3210b9a6b3546490b49595434351405121505310))).map Grid.toRows)
private def box22839_9_gram64_run0 : Option (Grid 12) := box22839_9_gram64_run0Rows.map Grid.ofRows
private theorem box22839_9_gram64_run0_eq : (box22839_9_gram60_right.bind (run row22839Orientation.signs 10 0x3210b9a6b3546490b49595434351405121505310)) = box22839_9_gram64_run0 := by decide +kernel

private theorem box22839_9_gram64_run : box22839_9_gram60_right.bind (run row22839Orientation.signs 10 0x3210b9a6b3546490b49595434351405121505310) = box22839_9_gram64_run0 :=
  box22839_9_gram64_run0_eq

private def box22839_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram64_run0 0 0 4 5 (133768515535471) false).map Grid.toRows)
private def box22839_9_gram64_left : Option (Grid 12) := box22839_9_gram64_leftRows.map Grid.ofRows
private theorem box22839_9_gram64_left_eq : splitChild? row22839Orientation.signs box22839_9_gram64_run0 0 0 4 5 (133768515535471) false = box22839_9_gram64_left := by decide +kernel

private def box22839_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram64_run0 0 0 4 5 (133768515535471) true).map Grid.toRows)
private def box22839_9_gram64_right : Option (Grid 12) := box22839_9_gram64_rightRows.map Grid.ofRows
private theorem box22839_9_gram64_right_eq : splitChild? row22839Orientation.signs box22839_9_gram64_run0 0 0 4 5 (133768515535471) true = box22839_9_gram64_right := by decide +kernel

private def box22839_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram64_left.bind (run row22839Orientation.signs 27 0x8043804284328271824084bab895809398534253215385718271b960b4603240b09571949754b054975342539543b043435140519541))).map Grid.toRows)
private def box22839_9_gram65_run0 : Option (Grid 12) := box22839_9_gram65_run0Rows.map Grid.ofRows
private theorem box22839_9_gram65_run0_eq : (box22839_9_gram64_left.bind (run row22839Orientation.signs 27 0x8043804284328271824084bab895809398534253215385718271b960b4603240b09571949754b054975342539543b043435140519541)) = box22839_9_gram65_run0 := by decide +kernel

private theorem box22839_9_gram65_run : box22839_9_gram64_left.bind (run row22839Orientation.signs 27 0x8043804284328271824084bab895809398534253215385718271b960b4603240b09571949754b054975342539543b043435140519541) = box22839_9_gram65_run0 :=
  box22839_9_gram65_run0_eq

def box22839_9_gram65 : Tree 12 := .close 27 0x8043804284328271824084bab895809398534253215385718271b960b4603240b09571949754b054975342539543b043435140519541
private theorem box22839_9_gram65_checked : box22839_9_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram65_run (by decide +kernel)

private def box22839_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram64_right.bind (run row22839Orientation.signs 15 0x80438042827184bab895b960b460b095b054985342539543b04343514051))).map Grid.toRows)
private def box22839_9_gram66_run0 : Option (Grid 12) := box22839_9_gram66_run0Rows.map Grid.ofRows
private theorem box22839_9_gram66_run0_eq : (box22839_9_gram64_right.bind (run row22839Orientation.signs 15 0x80438042827184bab895b960b460b095b054985342539543b04343514051)) = box22839_9_gram66_run0 := by decide +kernel

private theorem box22839_9_gram66_run : box22839_9_gram64_right.bind (run row22839Orientation.signs 15 0x80438042827184bab895b960b460b095b054985342539543b04343514051) = box22839_9_gram66_run0 :=
  box22839_9_gram66_run0_eq

def box22839_9_gram66 : Tree 12 := .close 15 0x80438042827184bab895b960b460b095b054985342539543b04343514051
private theorem box22839_9_gram66_checked : box22839_9_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram66_run (by decide +kernel)

def box22839_9_gram64 : Tree 12 := .split 10 0x3210b9a6b3546490b49595434351405121505310 4 5 (133768515535471) box22839_9_gram65 box22839_9_gram66
private theorem box22839_9_gram64_checked : box22839_9_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram64_run box22839_9_gram64_left_eq box22839_9_gram64_right_eq box22839_9_gram65_checked box22839_9_gram66_checked

def box22839_9_gram60 : Tree 12 := .split 3 0x954191434351 0 5 (197310253772042) box22839_9_gram61 box22839_9_gram64
private theorem box22839_9_gram60_checked : box22839_9_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram60_run box22839_9_gram60_left_eq box22839_9_gram60_right_eq box22839_9_gram61_checked box22839_9_gram64_checked

def box22839_9_gram50 : Tree 12 := .split 1 0x5310 4 5 (128179377662662) box22839_9_gram51 box22839_9_gram60
private theorem box22839_9_gram50_checked : box22839_9_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram50_run box22839_9_gram50_left_eq box22839_9_gram50_right_eq box22839_9_gram51_checked box22839_9_gram60_checked

def box22839_9_gram44 : Tree 12 := .split 0 0x0 0 5 (187138265336244) box22839_9_gram45 box22839_9_gram50
private theorem box22839_9_gram44_checked : box22839_9_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram44_run box22839_9_gram44_left_eq box22839_9_gram44_right_eq box22839_9_gram45_checked box22839_9_gram50_checked

private def box22839_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram43_right.bind (run row22839Orientation.signs 3 0x4375a1544051))).map Grid.toRows)
private def box22839_9_gram67_run0 : Option (Grid 12) := box22839_9_gram67_run0Rows.map Grid.ofRows
private theorem box22839_9_gram67_run0_eq : (box22839_9_gram43_right.bind (run row22839Orientation.signs 3 0x4375a1544051)) = box22839_9_gram67_run0 := by decide +kernel

private theorem box22839_9_gram67_run : box22839_9_gram43_right.bind (run row22839Orientation.signs 3 0x4375a1544051) = box22839_9_gram67_run0 :=
  box22839_9_gram67_run0_eq

private def box22839_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram67_run0 0 0 0 5 (187138265336244) false).map Grid.toRows)
private def box22839_9_gram67_left : Option (Grid 12) := box22839_9_gram67_leftRows.map Grid.ofRows
private theorem box22839_9_gram67_left_eq : splitChild? row22839Orientation.signs box22839_9_gram67_run0 0 0 0 5 (187138265336244) false = box22839_9_gram67_left := by decide +kernel

private def box22839_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram67_run0 0 0 0 5 (187138265336244) true).map Grid.toRows)
private def box22839_9_gram67_right : Option (Grid 12) := box22839_9_gram67_rightRows.map Grid.ofRows
private theorem box22839_9_gram67_right_eq : splitChild? row22839Orientation.signs box22839_9_gram67_run0 0 0 0 5 (187138265336244) true = box22839_9_gram67_right := by decide +kernel

private def box22839_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram67_left.bind (run row22839Orientation.signs 28 0xa587a798a5739853753285713210a398719497549853975375329541a0416490954021303210914360527351435140518531215065405310))).map Grid.toRows)
private def box22839_9_gram68_run0 : Option (Grid 12) := box22839_9_gram68_run0Rows.map Grid.ofRows
private theorem box22839_9_gram68_run0_eq : (box22839_9_gram67_left.bind (run row22839Orientation.signs 28 0xa587a798a5739853753285713210a398719497549853975375329541a0416490954021303210914360527351435140518531215065405310)) = box22839_9_gram68_run0 := by decide +kernel

private theorem box22839_9_gram68_run : box22839_9_gram67_left.bind (run row22839Orientation.signs 28 0xa587a798a5739853753285713210a398719497549853975375329541a0416490954021303210914360527351435140518531215065405310) = box22839_9_gram68_run0 :=
  box22839_9_gram68_run0_eq

private def box22839_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram68_run0 0 0 4 5 (150535929153899) false).map Grid.toRows)
private def box22839_9_gram68_left : Option (Grid 12) := box22839_9_gram68_leftRows.map Grid.ofRows
private theorem box22839_9_gram68_left_eq : splitChild? row22839Orientation.signs box22839_9_gram68_run0 0 0 4 5 (150535929153899) false = box22839_9_gram68_left := by decide +kernel

private def box22839_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram68_run0 0 0 4 5 (150535929153899) true).map Grid.toRows)
private def box22839_9_gram68_right : Option (Grid 12) := box22839_9_gram68_rightRows.map Grid.ofRows
private theorem box22839_9_gram68_right_eq : splitChild? row22839Orientation.signs box22839_9_gram68_run0 0 0 4 5 (150535929153899) true = box22839_9_gram68_right := by decide +kernel

private def box22839_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram68_left.bind (run row22839Orientation.signs 5 0xb051b154b460b051b154))).map Grid.toRows)
private def box22839_9_gram69_run0 : Option (Grid 12) := box22839_9_gram69_run0Rows.map Grid.ofRows
private theorem box22839_9_gram69_run0_eq : (box22839_9_gram68_left.bind (run row22839Orientation.signs 5 0xb051b154b460b051b154)) = box22839_9_gram69_run0 := by decide +kernel

private theorem box22839_9_gram69_run : box22839_9_gram68_left.bind (run row22839Orientation.signs 5 0xb051b154b460b051b154) = box22839_9_gram69_run0 :=
  box22839_9_gram69_run0_eq

private def box22839_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram69_run0 0 0 0 5 (176966276900445) false).map Grid.toRows)
private def box22839_9_gram69_left : Option (Grid 12) := box22839_9_gram69_leftRows.map Grid.ofRows
private theorem box22839_9_gram69_left_eq : splitChild? row22839Orientation.signs box22839_9_gram69_run0 0 0 0 5 (176966276900445) false = box22839_9_gram69_left := by decide +kernel

private def box22839_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram69_run0 0 0 0 5 (176966276900445) true).map Grid.toRows)
private def box22839_9_gram69_right : Option (Grid 12) := box22839_9_gram69_rightRows.map Grid.ofRows
private theorem box22839_9_gram69_right_eq : splitChild? row22839Orientation.signs box22839_9_gram69_run0 0 0 0 5 (176966276900445) true = box22839_9_gram69_right := by decide +kernel

private def box22839_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram69_left.bind (run row22839Orientation.signs 14 0x84bab895b960b4608475b0546052b05140518531b460954065405310))).map Grid.toRows)
private def box22839_9_gram70_run0 : Option (Grid 12) := box22839_9_gram70_run0Rows.map Grid.ofRows
private theorem box22839_9_gram70_run0_eq : (box22839_9_gram69_left.bind (run row22839Orientation.signs 14 0x84bab895b960b4608475b0546052b05140518531b460954065405310)) = box22839_9_gram70_run0 := by decide +kernel

private theorem box22839_9_gram70_run : box22839_9_gram69_left.bind (run row22839Orientation.signs 14 0x84bab895b960b4608475b0546052b05140518531b460954065405310) = box22839_9_gram70_run0 :=
  box22839_9_gram70_run0_eq

def box22839_9_gram70 : Tree 12 := .close 14 0x84bab895b960b4608475b0546052b05140518531b460954065405310
private theorem box22839_9_gram70_checked : box22839_9_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram70_run (by decide +kernel)

private def box22839_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram69_right.bind (run row22839Orientation.signs 24 0x8043804284bab895b960b460b9a68475b054985382534253b0439541b4604250b3548271435140518531215095405310))).map Grid.toRows)
private def box22839_9_gram71_run0 : Option (Grid 12) := box22839_9_gram71_run0Rows.map Grid.ofRows
private theorem box22839_9_gram71_run0_eq : (box22839_9_gram69_right.bind (run row22839Orientation.signs 24 0x8043804284bab895b960b460b9a68475b054985382534253b0439541b4604250b3548271435140518531215095405310)) = box22839_9_gram71_run0 := by decide +kernel

private theorem box22839_9_gram71_run : box22839_9_gram69_right.bind (run row22839Orientation.signs 24 0x8043804284bab895b960b460b9a68475b054985382534253b0439541b4604250b3548271435140518531215095405310) = box22839_9_gram71_run0 :=
  box22839_9_gram71_run0_eq

def box22839_9_gram71 : Tree 12 := .close 24 0x8043804284bab895b960b460b9a68475b054985382534253b0439541b4604250b3548271435140518531215095405310
private theorem box22839_9_gram71_checked : box22839_9_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram71_run (by decide +kernel)

def box22839_9_gram69 : Tree 12 := .split 5 0xb051b154b460b051b154 0 5 (176966276900445) box22839_9_gram70 box22839_9_gram71
private theorem box22839_9_gram69_checked : box22839_9_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram69_run box22839_9_gram69_left_eq box22839_9_gram69_right_eq box22839_9_gram70_checked box22839_9_gram71_checked

private def box22839_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram68_right.bind (run row22839Orientation.signs 32 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640a5403240a798a0989875a9749754a0839753805391437532857195414390954065403240a7988095987571949754a354a0549753425391434351405195419540))).map Grid.toRows)
private def box22839_9_gram72_run0 : Option (Grid 12) := box22839_9_gram72_run0Rows.map Grid.ofRows
private theorem box22839_9_gram72_run0_eq : (box22839_9_gram68_right.bind (run row22839Orientation.signs 32 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640a5403240a798a0989875a9749754a0839753805391437532857195414390954065403240a7988095987571949754a354a0549753425391434351405195419540)) = box22839_9_gram72_run0 := by decide +kernel

private def box22839_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram72_run0.bind (run row22839Orientation.signs 25 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640))).map Grid.toRows)
private def box22839_9_gram72_run32 : Option (Grid 12) := box22839_9_gram72_run32Rows.map Grid.ofRows
private theorem box22839_9_gram72_run32_eq : (box22839_9_gram72_run0.bind (run row22839Orientation.signs 25 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640)) = box22839_9_gram72_run32 := by decide +kernel

private theorem box22839_9_gram72_run : box22839_9_gram68_right.bind (run row22839Orientation.signs 57 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640a5403240a798a0989875a9749754a0839753805391437532857195414390954065403240a7988095987571949754a354a0549753425391434351405195419540) = box22839_9_gram72_run32 :=
  run_from_eq row22839Orientation.signs 32 25 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640a5403240a798a0989875a9749754a0839753805391437532857195414390954065403240a7988095987571949754a354a0549753425391434351405195419540 box22839_9_gram72_run0_eq (box22839_9_gram72_run32_eq)

def box22839_9_gram72 : Tree 12 := .close 57 0x956065ba95a8a5b6a6b5987585a4a97497536052a640a540843065baa798a098a5b6a6b598758475a974975475329541a640a5403240a798a0989875a9749754a0839753805391437532857195414390954065403240a7988095987571949754a354a0549753425391434351405195419540
private theorem box22839_9_gram72_checked : box22839_9_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram72_run (by decide +kernel)

def box22839_9_gram68 : Tree 12 := .split 28 0xa587a798a5739853753285713210a398719497549853975375329541a0416490954021303210914360527351435140518531215065405310 4 5 (150535929153899) box22839_9_gram69 box22839_9_gram72
private theorem box22839_9_gram68_checked : box22839_9_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram68_run box22839_9_gram68_left_eq box22839_9_gram68_right_eq box22839_9_gram69_checked box22839_9_gram72_checked

private def box22839_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram67_right.bind (run row22839Orientation.signs 10 0x6340324075324390324042539143904343515310))).map Grid.toRows)
private def box22839_9_gram73_run0 : Option (Grid 12) := box22839_9_gram73_run0Rows.map Grid.ofRows
private theorem box22839_9_gram73_run0_eq : (box22839_9_gram67_right.bind (run row22839Orientation.signs 10 0x6340324075324390324042539143904343515310)) = box22839_9_gram73_run0 := by decide +kernel

private theorem box22839_9_gram73_run : box22839_9_gram67_right.bind (run row22839Orientation.signs 10 0x6340324075324390324042539143904343515310) = box22839_9_gram73_run0 :=
  box22839_9_gram73_run0_eq

private def box22839_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram73_run0 0 0 4 5 (150535929153899) false).map Grid.toRows)
private def box22839_9_gram73_left : Option (Grid 12) := box22839_9_gram73_leftRows.map Grid.ofRows
private theorem box22839_9_gram73_left_eq : splitChild? row22839Orientation.signs box22839_9_gram73_run0 0 0 4 5 (150535929153899) false = box22839_9_gram73_left := by decide +kernel

private def box22839_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram73_run0 0 0 4 5 (150535929153899) true).map Grid.toRows)
private def box22839_9_gram73_right : Option (Grid 12) := box22839_9_gram73_rightRows.map Grid.ofRows
private theorem box22839_9_gram73_right_eq : splitChild? row22839Orientation.signs box22839_9_gram73_run0 0 0 4 5 (150535929153899) true = box22839_9_gram73_right := by decide +kernel

private def box22839_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram73_left.bind (run row22839Orientation.signs 13 0xb9a6a64063403240a04164909754a15465934253435140519541))).map Grid.toRows)
private def box22839_9_gram74_run0 : Option (Grid 12) := box22839_9_gram74_run0Rows.map Grid.ofRows
private theorem box22839_9_gram74_run0_eq : (box22839_9_gram73_left.bind (run row22839Orientation.signs 13 0xb9a6a64063403240a04164909754a15465934253435140519541)) = box22839_9_gram74_run0 := by decide +kernel

private theorem box22839_9_gram74_run : box22839_9_gram73_left.bind (run row22839Orientation.signs 13 0xb9a6a64063403240a04164909754a15465934253435140519541) = box22839_9_gram74_run0 :=
  box22839_9_gram74_run0_eq

private def box22839_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram74_run0 0 0 0 5 (197310253772042) false).map Grid.toRows)
private def box22839_9_gram74_left : Option (Grid 12) := box22839_9_gram74_leftRows.map Grid.ofRows
private theorem box22839_9_gram74_left_eq : splitChild? row22839Orientation.signs box22839_9_gram74_run0 0 0 0 5 (197310253772042) false = box22839_9_gram74_left := by decide +kernel

private def box22839_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_9_gram74_run0 0 0 0 5 (197310253772042) true).map Grid.toRows)
private def box22839_9_gram74_right : Option (Grid 12) := box22839_9_gram74_rightRows.map Grid.ofRows
private theorem box22839_9_gram74_right_eq : splitChild? row22839Orientation.signs box22839_9_gram74_run0 0 0 0 5 (197310253772042) true = box22839_9_gram74_right := by decide +kernel

private def box22839_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram74_left.bind (run row22839Orientation.signs 30 0x804380428432824084bab895985385718271b960b460b0957194b054b052b29597859541649092404253914390436052435180514051853121505310))).map Grid.toRows)
private def box22839_9_gram75_run0 : Option (Grid 12) := box22839_9_gram75_run0Rows.map Grid.ofRows
private theorem box22839_9_gram75_run0_eq : (box22839_9_gram74_left.bind (run row22839Orientation.signs 30 0x804380428432824084bab895985385718271b960b460b0957194b054b052b29597859541649092404253914390436052435180514051853121505310)) = box22839_9_gram75_run0 := by decide +kernel

private theorem box22839_9_gram75_run : box22839_9_gram74_left.bind (run row22839Orientation.signs 30 0x804380428432824084bab895985385718271b960b460b0957194b054b052b29597859541649092404253914390436052435180514051853121505310) = box22839_9_gram75_run0 :=
  box22839_9_gram75_run0_eq

def box22839_9_gram75 : Tree 12 := .close 30 0x804380428432824084bab895985385718271b960b460b0957194b054b052b29597859541649092404253914390436052435180514051853121505310
private theorem box22839_9_gram75_checked : box22839_9_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box22839_9_gram75_run (by decide +kernel)

private def box22839_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram74_right.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a0839853975342539543914390436352b0526042753285716490439063403240a598a398b4954395b2957194a354659380939853975392534253954390436352435140515310))).map Grid.toRows)
private def box22839_9_gram76_run0 : Option (Grid 12) := box22839_9_gram76_run0Rows.map Grid.ofRows
private theorem box22839_9_gram76_run0_eq : (box22839_9_gram74_right.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a0839853975342539543914390436352b0526042753285716490439063403240a598a398b4954395b2957194a354659380939853975392534253954390436352435140515310)) = box22839_9_gram76_run0 := by decide +kernel

private def box22839_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram76_run0.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a08398539753))).map Grid.toRows)
private def box22839_9_gram76_run32 : Option (Grid 12) := box22839_9_gram76_run32Rows.map Grid.ofRows
private theorem box22839_9_gram76_run32_eq : (box22839_9_gram76_run0.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a08398539753)) = box22839_9_gram76_run32 := by decide +kernel

private def box22839_9_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram76_run32.bind (run row22839Orientation.signs 3 0x843084bab8a9))).map Grid.toRows)
private def box22839_9_gram76_run64 : Option (Grid 12) := box22839_9_gram76_run64Rows.map Grid.ofRows
private theorem box22839_9_gram76_run64_eq : (box22839_9_gram76_run32.bind (run row22839Orientation.signs 3 0x843084bab8a9)) = box22839_9_gram76_run64 := by decide +kernel

private theorem box22839_9_gram76_run : box22839_9_gram74_right.bind (run row22839Orientation.signs 67 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a0839853975342539543914390436352b0526042753285716490439063403240a598a398b4954395b2957194a354659380939853975392534253954390436352435140515310) = box22839_9_gram76_run64 :=
  run_from_eq row22839Orientation.signs 32 35 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a0839853975342539543914390436352b0526042753285716490439063403240a598a398b4954395b2957194a354659380939853975392534253954390436352435140515310 box22839_9_gram76_run0_eq (run_from_eq row22839Orientation.signs 32 3 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a08398539753 box22839_9_gram76_run32_eq (box22839_9_gram76_run64_eq))

def box22839_9_gram76 : Tree 12 := .close 67 0x843084bab8a980a9a098a0b6a6b5b895b095b0a46593985395439043635260428571a54164904390b960b460a6406340a198a098b0957194b054a05465938093a0839853975342539543914390436352b0526042753285716490439063403240a598a398b4954395b2957194a354659380939853975392534253954390436352435140515310
private theorem box22839_9_gram76_checked : box22839_9_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram76_run (by decide +kernel)

def box22839_9_gram74 : Tree 12 := .split 13 0xb9a6a64063403240a04164909754a15465934253435140519541 0 5 (197310253772042) box22839_9_gram75 box22839_9_gram76
private theorem box22839_9_gram74_checked : box22839_9_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram74_run box22839_9_gram74_left_eq box22839_9_gram74_right_eq box22839_9_gram75_checked box22839_9_gram76_checked

private def box22839_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram73_right.bind (run row22839Orientation.signs 32 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a97497546593809397534253914390436352634260427532a051a54195415341649043903240a798a19873959875975465934253954391439043435140519541))).map Grid.toRows)
private def box22839_9_gram77_run0 : Option (Grid 12) := box22839_9_gram77_run0Rows.map Grid.ofRows
private theorem box22839_9_gram77_run0_eq : (box22839_9_gram73_right.bind (run row22839Orientation.signs 32 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a97497546593809397534253914390436352634260427532a051a54195415341649043903240a798a19873959875975465934253954391439043435140519541)) = box22839_9_gram77_run0 := by decide +kernel

private def box22839_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram77_run0.bind (run row22839Orientation.signs 32 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875))).map Grid.toRows)
private def box22839_9_gram77_run32 : Option (Grid 12) := box22839_9_gram77_run32Rows.map Grid.ofRows
private theorem box22839_9_gram77_run32_eq : (box22839_9_gram77_run0.bind (run row22839Orientation.signs 32 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875)) = box22839_9_gram77_run32 := by decide +kernel

private def box22839_9_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_9_gram77_run32.bind (run row22839Orientation.signs 10 0x40a6a096a6b5659363526052a541954153416490))).map Grid.toRows)
private def box22839_9_gram77_run64 : Option (Grid 12) := box22839_9_gram77_run64Rows.map Grid.ofRows
private theorem box22839_9_gram77_run64_eq : (box22839_9_gram77_run32.bind (run row22839Orientation.signs 10 0x40a6a096a6b5659363526052a541954153416490)) = box22839_9_gram77_run64 := by decide +kernel

private theorem box22839_9_gram77_run : box22839_9_gram73_right.bind (run row22839Orientation.signs 74 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a97497546593809397534253914390436352634260427532a051a54195415341649043903240a798a19873959875975465934253954391439043435140519541) = box22839_9_gram77_run64 :=
  run_from_eq row22839Orientation.signs 32 42 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a97497546593809397534253914390436352634260427532a051a54195415341649043903240a798a19873959875975465934253954391439043435140519541 box22839_9_gram77_run0_eq (run_from_eq row22839Orientation.signs 32 10 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875 box22839_9_gram77_run32_eq (box22839_9_gram77_run64_eq))

def box22839_9_gram77 : Tree 12 := .close 74 0x40a6a096a6b5659363526052a5419541534164904390a64065baa198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a97497546593809397534253914390436352634260427532a051a54195415341649043903240a798a19873959875975465934253954391439043435140519541
private theorem box22839_9_gram77_checked : box22839_9_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box22839_9_gram77_run (by decide +kernel)

def box22839_9_gram73 : Tree 12 := .split 10 0x6340324075324390324042539143904343515310 4 5 (150535929153899) box22839_9_gram74 box22839_9_gram77
private theorem box22839_9_gram73_checked : box22839_9_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram73_run box22839_9_gram73_left_eq box22839_9_gram73_right_eq box22839_9_gram74_checked box22839_9_gram77_checked

def box22839_9_gram67 : Tree 12 := .split 3 0x4375a1544051 0 5 (187138265336244) box22839_9_gram68 box22839_9_gram73
private theorem box22839_9_gram67_checked : box22839_9_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram67_run box22839_9_gram67_left_eq box22839_9_gram67_right_eq box22839_9_gram68_checked box22839_9_gram73_checked

def box22839_9_gram43 : Tree 12 := .split 0 0x0 4 5 (139357653408281) box22839_9_gram44 box22839_9_gram67
theorem box22839_9_gram43_checked : box22839_9_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram43_run box22839_9_gram43_left_eq box22839_9_gram43_right_eq box22839_9_gram44_checked box22839_9_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
