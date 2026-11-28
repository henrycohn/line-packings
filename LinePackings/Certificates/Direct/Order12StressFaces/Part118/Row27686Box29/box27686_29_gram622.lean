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
private def box27686_29_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram592_right.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_29_gram622_run0 : Option (Grid 12) := box27686_29_gram622_run0Rows.map Grid.ofRows
private theorem box27686_29_gram622_run0_eq : (box27686_29_gram592_right.bind (run row27686Orientation.signs 1 0xa931)) = box27686_29_gram622_run0 := by decide +kernel

private theorem box27686_29_gram622_run : box27686_29_gram592_right.bind (run row27686Orientation.signs 1 0xa931) = box27686_29_gram622_run0 :=
  box27686_29_gram622_run0_eq

private def box27686_29_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram622_run0 0 0 1 7 (-101034979370407) false).map Grid.toRows)
private def box27686_29_gram622_left : Option (Grid 12) := box27686_29_gram622_leftRows.map Grid.ofRows
private theorem box27686_29_gram622_left_eq : splitChild? row27686Orientation.signs box27686_29_gram622_run0 0 0 1 7 (-101034979370407) false = box27686_29_gram622_left := by decide +kernel

private def box27686_29_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram622_run0 0 0 1 7 (-101034979370407) true).map Grid.toRows)
private def box27686_29_gram622_right : Option (Grid 12) := box27686_29_gram622_rightRows.map Grid.ofRows
private theorem box27686_29_gram622_right_eq : splitChild? row27686Orientation.signs box27686_29_gram622_run0 0 0 1 7 (-101034979370407) true = box27686_29_gram622_right := by decide +kernel

private def box27686_29_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram622_left.bind (run row27686Orientation.signs 12 0x804184938471974198318431403187a39143a37143717341))).map Grid.toRows)
private def box27686_29_gram623_run0 : Option (Grid 12) := box27686_29_gram623_run0Rows.map Grid.ofRows
private theorem box27686_29_gram623_run0_eq : (box27686_29_gram622_left.bind (run row27686Orientation.signs 12 0x804184938471974198318431403187a39143a37143717341)) = box27686_29_gram623_run0 := by decide +kernel

private theorem box27686_29_gram623_run : box27686_29_gram622_left.bind (run row27686Orientation.signs 12 0x804184938471974198318431403187a39143a37143717341) = box27686_29_gram623_run0 :=
  box27686_29_gram623_run0_eq

private def box27686_29_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram623_run0 0 0 1 10 (148993320850642) false).map Grid.toRows)
private def box27686_29_gram623_left : Option (Grid 12) := box27686_29_gram623_leftRows.map Grid.ofRows
private theorem box27686_29_gram623_left_eq : splitChild? row27686Orientation.signs box27686_29_gram623_run0 0 0 1 10 (148993320850642) false = box27686_29_gram623_left := by decide +kernel

private def box27686_29_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram623_run0 0 0 1 10 (148993320850642) true).map Grid.toRows)
private def box27686_29_gram623_right : Option (Grid 12) := box27686_29_gram623_rightRows.map Grid.ofRows
private theorem box27686_29_gram623_right_eq : splitChild? row27686Orientation.signs box27686_29_gram623_run0 0 0 1 10 (148993320850642) true = box27686_29_gram623_right := by decide +kernel

private def box27686_29_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram623_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471))).map Grid.toRows)
private def box27686_29_gram624_run0 : Option (Grid 12) := box27686_29_gram624_run0Rows.map Grid.ofRows
private theorem box27686_29_gram624_run0_eq : (box27686_29_gram623_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471)) = box27686_29_gram624_run0 := by decide +kernel

private theorem box27686_29_gram624_run : box27686_29_gram623_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471) = box27686_29_gram624_run0 :=
  box27686_29_gram624_run0_eq

private def box27686_29_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram624_run0 0 0 3 7 (-34813508160812) false).map Grid.toRows)
private def box27686_29_gram624_left : Option (Grid 12) := box27686_29_gram624_leftRows.map Grid.ofRows
private theorem box27686_29_gram624_left_eq : splitChild? row27686Orientation.signs box27686_29_gram624_run0 0 0 3 7 (-34813508160812) false = box27686_29_gram624_left := by decide +kernel

private def box27686_29_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram624_run0 0 0 3 7 (-34813508160812) true).map Grid.toRows)
private def box27686_29_gram624_right : Option (Grid 12) := box27686_29_gram624_rightRows.map Grid.ofRows
private theorem box27686_29_gram624_right_eq : splitChild? row27686Orientation.signs box27686_29_gram624_run0 0 0 3 7 (-34813508160812) true = box27686_29_gram624_right := by decide +kernel

private def box27686_29_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram624_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_29_gram625_run0 : Option (Grid 12) := box27686_29_gram625_run0Rows.map Grid.ofRows
private theorem box27686_29_gram625_run0_eq : (box27686_29_gram624_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_29_gram625_run0 := by decide +kernel

private theorem box27686_29_gram625_run : box27686_29_gram624_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_29_gram625_run0 :=
  box27686_29_gram625_run0_eq

def box27686_29_gram625 : Tree 12 := .close 3 0x417371434371
private theorem box27686_29_gram625_checked : box27686_29_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram624_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram625_run (by decide +kernel)

private def box27686_29_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram624_right.bind (run row27686Orientation.signs 12 0xb783b398879398739731a9409740914087a3a073a3717031))).map Grid.toRows)
private def box27686_29_gram626_run0 : Option (Grid 12) := box27686_29_gram626_run0Rows.map Grid.ofRows
private theorem box27686_29_gram626_run0_eq : (box27686_29_gram624_right.bind (run row27686Orientation.signs 12 0xb783b398879398739731a9409740914087a3a073a3717031)) = box27686_29_gram626_run0 := by decide +kernel

private theorem box27686_29_gram626_run : box27686_29_gram624_right.bind (run row27686Orientation.signs 12 0xb783b398879398739731a9409740914087a3a073a3717031) = box27686_29_gram626_run0 :=
  box27686_29_gram626_run0_eq

private def box27686_29_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram626_run0 0 0 1 7 (-110181626286790) false).map Grid.toRows)
private def box27686_29_gram626_left : Option (Grid 12) := box27686_29_gram626_leftRows.map Grid.ofRows
private theorem box27686_29_gram626_left_eq : splitChild? row27686Orientation.signs box27686_29_gram626_run0 0 0 1 7 (-110181626286790) false = box27686_29_gram626_left := by decide +kernel

private def box27686_29_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram626_run0 0 0 1 7 (-110181626286790) true).map Grid.toRows)
private def box27686_29_gram626_right : Option (Grid 12) := box27686_29_gram626_rightRows.map Grid.ofRows
private theorem box27686_29_gram626_right_eq : splitChild? row27686Orientation.signs box27686_29_gram626_run0 0 0 1 7 (-110181626286790) true = box27686_29_gram626_right := by decide +kernel

private def box27686_29_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram626_left.bind (run row27686Orientation.signs 32 0x52b6b273b753b3a9a9b8b7a8b5735273ba81b7815371a940b398b19875a38793b19398739173817390435371a041403132709740b79487a3a07375a1a471a371437197317031))).map Grid.toRows)
private def box27686_29_gram627_run0 : Option (Grid 12) := box27686_29_gram627_run0Rows.map Grid.ofRows
private theorem box27686_29_gram627_run0_eq : (box27686_29_gram626_left.bind (run row27686Orientation.signs 32 0x52b6b273b753b3a9a9b8b7a8b5735273ba81b7815371a940b398b19875a38793b19398739173817390435371a041403132709740b79487a3a07375a1a471a371437197317031)) = box27686_29_gram627_run0 := by decide +kernel

private def box27686_29_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram627_run0.bind (run row27686Orientation.signs 3 0x52b6b273b753))).map Grid.toRows)
private def box27686_29_gram627_run32 : Option (Grid 12) := box27686_29_gram627_run32Rows.map Grid.ofRows
private theorem box27686_29_gram627_run32_eq : (box27686_29_gram627_run0.bind (run row27686Orientation.signs 3 0x52b6b273b753)) = box27686_29_gram627_run32 := by decide +kernel

private theorem box27686_29_gram627_run : box27686_29_gram626_left.bind (run row27686Orientation.signs 35 0x52b6b273b753b3a9a9b8b7a8b5735273ba81b7815371a940b398b19875a38793b19398739173817390435371a041403132709740b79487a3a07375a1a471a371437197317031) = box27686_29_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b273b753b3a9a9b8b7a8b5735273ba81b7815371a940b398b19875a38793b19398739173817390435371a041403132709740b79487a3a07375a1a471a371437197317031 box27686_29_gram627_run0_eq (box27686_29_gram627_run32_eq)

def box27686_29_gram627 : Tree 12 := .close 35 0x52b6b273b753b3a9a9b8b7a8b5735273ba81b7815371a940b398b19875a38793b19398739173817390435371a041403132709740b79487a3a07375a1a471a371437197317031
private theorem box27686_29_gram627_checked : box27686_29_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram627_run (by decide +kernel)

private def box27686_29_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram626_right.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a940974091406320b398b79475a390a380a387939873a273527391735371a0419731503140313270a9409740914087a390a3a983a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram628_run0 : Option (Grid 12) := box27686_29_gram628_run0Rows.map Grid.ofRows
private theorem box27686_29_gram628_run0_eq : (box27686_29_gram626_right.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a940974091406320b398b79475a390a380a387939873a273527391735371a0419731503140313270a9409740914087a390a3a983a07375a1a471a3716371537143717031)) = box27686_29_gram628_run0 := by decide +kernel

private def box27686_29_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram628_run0.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a9409740))).map Grid.toRows)
private def box27686_29_gram628_run32 : Option (Grid 12) := box27686_29_gram628_run32Rows.map Grid.ofRows
private theorem box27686_29_gram628_run32_eq : (box27686_29_gram628_run0.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a9409740)) = box27686_29_gram628_run32 := by decide +kernel

private def box27686_29_gram628_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram628_run32.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b7926352))).map Grid.toRows)
private def box27686_29_gram628_run64 : Option (Grid 12) := box27686_29_gram628_run64Rows.map Grid.ofRows
private theorem box27686_29_gram628_run64_eq : (box27686_29_gram628_run32.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b7926352)) = box27686_29_gram628_run64 := by decide +kernel

private theorem box27686_29_gram628_run : box27686_29_gram626_right.bind (run row27686Orientation.signs 96 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a940974091406320b398b79475a390a380a387939873a273527391735371a0419731503140313270a9409740914087a390a3a983a07375a1a471a3716371537143717031) = box27686_29_gram628_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a940974091406320b398b79475a390a380a387939873a273527391735371a0419731503140313270a9409740914087a390a3a983a07375a1a471a3716371537143717031 box27686_29_gram628_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a9409740 box27686_29_gram628_run32_eq (box27686_29_gram628_run64_eq))

def box27686_29_gram628 : Tree 12 := .close 96 0x7165758484936173985376536352763285b963b995b65296b37596a3b793b573b352b73296a1a62063b9a9b895b8b7a861a5b375b265b5738573a653b79263526052ba819731503192a0967091406320b7a8b398b198b26592a38793b193ba8390839873b57395739273527391738173765360528091857154715371a940974091406320b398b79475a390a380a387939873a273527391735371a0419731503140313270a9409740914087a390a3a983a07375a1a471a3716371537143717031
private theorem box27686_29_gram628_checked : box27686_29_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram628_run (by decide +kernel)

def box27686_29_gram626 : Tree 12 := .split 12 0xb783b398879398739731a9409740914087a3a073a3717031 1 7 (-110181626286790) box27686_29_gram627 box27686_29_gram628
private theorem box27686_29_gram626_checked : box27686_29_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram624_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram626_run box27686_29_gram626_left_eq box27686_29_gram626_right_eq box27686_29_gram627_checked box27686_29_gram628_checked

def box27686_29_gram624 : Tree 12 := .split 4 0x984080a3a041a471 3 7 (-34813508160812) box27686_29_gram625 box27686_29_gram626
private theorem box27686_29_gram624_checked : box27686_29_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram623_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram624_run box27686_29_gram624_left_eq box27686_29_gram624_right_eq box27686_29_gram625_checked box27686_29_gram626_checked

private def box27686_29_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram623_right.bind (run row27686Orientation.signs 3 0x984080a3a031))).map Grid.toRows)
private def box27686_29_gram629_run0 : Option (Grid 12) := box27686_29_gram629_run0Rows.map Grid.ofRows
private theorem box27686_29_gram629_run0_eq : (box27686_29_gram623_right.bind (run row27686Orientation.signs 3 0x984080a3a031)) = box27686_29_gram629_run0 := by decide +kernel

private theorem box27686_29_gram629_run : box27686_29_gram623_right.bind (run row27686Orientation.signs 3 0x984080a3a031) = box27686_29_gram629_run0 :=
  box27686_29_gram629_run0_eq

private def box27686_29_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram629_run0 0 0 3 7 (-34813508160812) false).map Grid.toRows)
private def box27686_29_gram629_left : Option (Grid 12) := box27686_29_gram629_leftRows.map Grid.ofRows
private theorem box27686_29_gram629_left_eq : splitChild? row27686Orientation.signs box27686_29_gram629_run0 0 0 3 7 (-34813508160812) false = box27686_29_gram629_left := by decide +kernel

private def box27686_29_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram629_run0 0 0 3 7 (-34813508160812) true).map Grid.toRows)
private def box27686_29_gram629_right : Option (Grid 12) := box27686_29_gram629_rightRows.map Grid.ofRows
private theorem box27686_29_gram629_right_eq : splitChild? row27686Orientation.signs box27686_29_gram629_run0 0 0 3 7 (-34813508160812) true = box27686_29_gram629_right := by decide +kernel

private def box27686_29_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram629_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_29_gram630_run0 : Option (Grid 12) := box27686_29_gram630_run0Rows.map Grid.ofRows
private theorem box27686_29_gram630_run0_eq : (box27686_29_gram629_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_29_gram630_run0 := by decide +kernel

private theorem box27686_29_gram630_run : box27686_29_gram629_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_29_gram630_run0 :=
  box27686_29_gram630_run0_eq

def box27686_29_gram630 : Tree 12 := .close 3 0x417371434371
private theorem box27686_29_gram630_checked : box27686_29_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram630_run (by decide +kernel)

private def box27686_29_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram629_right.bind (run row27686Orientation.signs 6 0xb3989873974087a3a3717031))).map Grid.toRows)
private def box27686_29_gram631_run0 : Option (Grid 12) := box27686_29_gram631_run0Rows.map Grid.ofRows
private theorem box27686_29_gram631_run0_eq : (box27686_29_gram629_right.bind (run row27686Orientation.signs 6 0xb3989873974087a3a3717031)) = box27686_29_gram631_run0 := by decide +kernel

private theorem box27686_29_gram631_run : box27686_29_gram629_right.bind (run row27686Orientation.signs 6 0xb3989873974087a3a3717031) = box27686_29_gram631_run0 :=
  box27686_29_gram631_run0_eq

private def box27686_29_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram631_run0 0 0 1 7 (-110181626286790) false).map Grid.toRows)
private def box27686_29_gram631_left : Option (Grid 12) := box27686_29_gram631_leftRows.map Grid.ofRows
private theorem box27686_29_gram631_left_eq : splitChild? row27686Orientation.signs box27686_29_gram631_run0 0 0 1 7 (-110181626286790) false = box27686_29_gram631_left := by decide +kernel

private def box27686_29_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram631_run0 0 0 1 7 (-110181626286790) true).map Grid.toRows)
private def box27686_29_gram631_right : Option (Grid 12) := box27686_29_gram631_rightRows.map Grid.ofRows
private theorem box27686_29_gram631_right_eq : splitChild? row27686Orientation.signs box27686_29_gram631_run0 0 0 1 7 (-110181626286790) true = box27686_29_gram631_right := by decide +kernel

private def box27686_29_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram631_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b3a9a9b8b7a8b375b7a3a973b573ba81b781547153719740b7a8b398b19875a390a38793b193ba83a973987391735371a041a940974087a381a375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram632_run0 : Option (Grid 12) := box27686_29_gram632_run0Rows.map Grid.ofRows
private theorem box27686_29_gram632_run0_eq : (box27686_29_gram631_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b3a9a9b8b7a8b375b7a3a973b573ba81b781547153719740b7a8b398b19875a390a38793b193ba83a973987391735371a041a940974087a381a375a1a471a37143717031)) = box27686_29_gram632_run0 := by decide +kernel

private def box27686_29_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram632_run0.bind (run row27686Orientation.signs 7 0xb75475b3b793b493b753b3a9a9b8))).map Grid.toRows)
private def box27686_29_gram632_run32 : Option (Grid 12) := box27686_29_gram632_run32Rows.map Grid.ofRows
private theorem box27686_29_gram632_run32_eq : (box27686_29_gram632_run0.bind (run row27686Orientation.signs 7 0xb75475b3b793b493b753b3a9a9b8)) = box27686_29_gram632_run32 := by decide +kernel

private theorem box27686_29_gram632_run : box27686_29_gram631_left.bind (run row27686Orientation.signs 39 0xb75475b3b793b493b753b3a9a9b8b7a8b375b7a3a973b573ba81b781547153719740b7a8b398b19875a390a38793b193ba83a973987391735371a041a940974087a381a375a1a471a37143717031) = box27686_29_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb75475b3b793b493b753b3a9a9b8b7a8b375b7a3a973b573ba81b781547153719740b7a8b398b19875a390a38793b193ba83a973987391735371a041a940974087a381a375a1a471a37143717031 box27686_29_gram632_run0_eq (box27686_29_gram632_run32_eq)

def box27686_29_gram632 : Tree 12 := .close 39 0xb75475b3b793b493b753b3a9a9b8b7a8b375b7a3a973b573ba81b781547153719740b7a8b398b19875a390a38793b193ba83a973987391735371a041a940974087a381a375a1a471a37143717031
private theorem box27686_29_gram632_checked : box27686_29_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram632_run (by decide +kernel)

private def box27686_29_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram631_right.bind (run row27686Orientation.signs 32 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1ba81b781537132a0b398b198b2659873b573a27352732173a03132709740b7a8b3a887a381a390a3b193ba83a983b783a073914387a175a1a371537143717031))).map Grid.toRows)
private def box27686_29_gram633_run0 : Option (Grid 12) := box27686_29_gram633_run0Rows.map Grid.ofRows
private theorem box27686_29_gram633_run0_eq : (box27686_29_gram631_right.bind (run row27686Orientation.signs 32 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1ba81b781537132a0b398b198b2659873b573a27352732173a03132709740b7a8b3a887a381a390a3b193ba83a983b783a073914387a175a1a371537143717031)) = box27686_29_gram633_run0 := by decide +kernel

private def box27686_29_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram633_run0.bind (run row27686Orientation.signs 13 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1))).map Grid.toRows)
private def box27686_29_gram633_run32 : Option (Grid 12) := box27686_29_gram633_run32Rows.map Grid.ofRows
private theorem box27686_29_gram633_run32_eq : (box27686_29_gram633_run0.bind (run row27686Orientation.signs 13 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1)) = box27686_29_gram633_run32 := by decide +kernel

private theorem box27686_29_gram633_run : box27686_29_gram631_right.bind (run row27686Orientation.signs 45 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1ba81b781537132a0b398b198b2659873b573a27352732173a03132709740b7a8b3a887a381a390a3b193ba83a983b783a073914387a175a1a371537143717031) = box27686_29_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1ba81b781537132a0b398b198b2659873b573a27352732173a03132709740b7a8b3a887a381a390a3b193ba83a983b783a073914387a175a1a371537143717031 box27686_29_gram633_run0_eq (box27686_29_gram633_run32_eq)

def box27686_29_gram633 : Tree 12 := .close 45 0xb253b56232a0b2a8b375b265b573a27382735273b352b73282a1ba81b781537132a0b398b198b2659873b573a27352732173a03132709740b7a8b3a887a381a390a3b193ba83a983b783a073914387a175a1a371537143717031
private theorem box27686_29_gram633_checked : box27686_29_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram633_run (by decide +kernel)

def box27686_29_gram631 : Tree 12 := .split 6 0xb3989873974087a3a3717031 1 7 (-110181626286790) box27686_29_gram632 box27686_29_gram633
private theorem box27686_29_gram631_checked : box27686_29_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram631_run box27686_29_gram631_left_eq box27686_29_gram631_right_eq box27686_29_gram632_checked box27686_29_gram633_checked

def box27686_29_gram629 : Tree 12 := .split 3 0x984080a3a031 3 7 (-34813508160812) box27686_29_gram630 box27686_29_gram631
private theorem box27686_29_gram629_checked : box27686_29_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram623_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram629_run box27686_29_gram629_left_eq box27686_29_gram629_right_eq box27686_29_gram630_checked box27686_29_gram631_checked

def box27686_29_gram623 : Tree 12 := .split 12 0x804184938471974198318431403187a39143a37143717341 1 10 (148993320850642) box27686_29_gram624 box27686_29_gram629
private theorem box27686_29_gram623_checked : box27686_29_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram623_run box27686_29_gram623_left_eq box27686_29_gram623_right_eq box27686_29_gram624_checked box27686_29_gram629_checked

private def box27686_29_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram622_right.bind (run row27686Orientation.signs 23 0x5031984080a38493928382739853954385718471547153718431a0314031327087a3914375a1a371437173417031))).map Grid.toRows)
private def box27686_29_gram634_run0 : Option (Grid 12) := box27686_29_gram634_run0Rows.map Grid.ofRows
private theorem box27686_29_gram634_run0_eq : (box27686_29_gram622_right.bind (run row27686Orientation.signs 23 0x5031984080a38493928382739853954385718471547153718431a0314031327087a3914375a1a371437173417031)) = box27686_29_gram634_run0 := by decide +kernel

private theorem box27686_29_gram634_run : box27686_29_gram622_right.bind (run row27686Orientation.signs 23 0x5031984080a38493928382739853954385718471547153718431a0314031327087a3914375a1a371437173417031) = box27686_29_gram634_run0 :=
  box27686_29_gram634_run0_eq

private def box27686_29_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram634_run0 0 0 3 7 (-35792630975661) false).map Grid.toRows)
private def box27686_29_gram634_left : Option (Grid 12) := box27686_29_gram634_leftRows.map Grid.ofRows
private theorem box27686_29_gram634_left_eq : splitChild? row27686Orientation.signs box27686_29_gram634_run0 0 0 3 7 (-35792630975661) false = box27686_29_gram634_left := by decide +kernel

private def box27686_29_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram634_run0 0 0 3 7 (-35792630975661) true).map Grid.toRows)
private def box27686_29_gram634_right : Option (Grid 12) := box27686_29_gram634_rightRows.map Grid.ofRows
private theorem box27686_29_gram634_right_eq : splitChild? row27686Orientation.signs box27686_29_gram634_run0 0 0 3 7 (-35792630975661) true = box27686_29_gram634_right := by decide +kernel

private def box27686_29_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram634_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_29_gram635_run0 : Option (Grid 12) := box27686_29_gram635_run0Rows.map Grid.ofRows
private theorem box27686_29_gram635_run0_eq : (box27686_29_gram634_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_29_gram635_run0 := by decide +kernel

private theorem box27686_29_gram635_run : box27686_29_gram634_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_29_gram635_run0 :=
  box27686_29_gram635_run0_eq

def box27686_29_gram635 : Tree 12 := .close 1 0x3174
private theorem box27686_29_gram635_checked : box27686_29_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram635_run (by decide +kernel)

private def box27686_29_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram634_right.bind (run row27686Orientation.signs 17 0x527332a0a27332a0a27332a0a27332a0a27332a0a273a031327075a3a073a3717031))).map Grid.toRows)
private def box27686_29_gram636_run0 : Option (Grid 12) := box27686_29_gram636_run0Rows.map Grid.ofRows
private theorem box27686_29_gram636_run0_eq : (box27686_29_gram634_right.bind (run row27686Orientation.signs 17 0x527332a0a27332a0a27332a0a27332a0a27332a0a273a031327075a3a073a3717031)) = box27686_29_gram636_run0 := by decide +kernel

private theorem box27686_29_gram636_run : box27686_29_gram634_right.bind (run row27686Orientation.signs 17 0x527332a0a27332a0a27332a0a27332a0a27332a0a273a031327075a3a073a3717031) = box27686_29_gram636_run0 :=
  box27686_29_gram636_run0_eq

private def box27686_29_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram636_run0 0 0 1 10 (148993320850642) false).map Grid.toRows)
private def box27686_29_gram636_left : Option (Grid 12) := box27686_29_gram636_leftRows.map Grid.ofRows
private theorem box27686_29_gram636_left_eq : splitChild? row27686Orientation.signs box27686_29_gram636_run0 0 0 1 10 (148993320850642) false = box27686_29_gram636_left := by decide +kernel

private def box27686_29_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram636_run0 0 0 1 10 (148993320850642) true).map Grid.toRows)
private def box27686_29_gram636_right : Option (Grid 12) := box27686_29_gram636_rightRows.map Grid.ofRows
private theorem box27686_29_gram636_right_eq : splitChild? row27686Orientation.signs box27686_29_gram636_run0 0 0 1 10 (148993320850642) true = box27686_29_gram636_right := by decide +kernel

private def box27686_29_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram636_left.bind (run row27686Orientation.signs 9 0xa94091406320b7835273605287a175a1a471))).map Grid.toRows)
private def box27686_29_gram637_run0 : Option (Grid 12) := box27686_29_gram637_run0Rows.map Grid.ofRows
private theorem box27686_29_gram637_run0_eq : (box27686_29_gram636_left.bind (run row27686Orientation.signs 9 0xa94091406320b7835273605287a175a1a471)) = box27686_29_gram637_run0 := by decide +kernel

private theorem box27686_29_gram637_run : box27686_29_gram636_left.bind (run row27686Orientation.signs 9 0xa94091406320b7835273605287a175a1a471) = box27686_29_gram637_run0 :=
  box27686_29_gram637_run0_eq

private def box27686_29_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram637_run0 0 0 1 7 (-91888332454024) false).map Grid.toRows)
private def box27686_29_gram637_left : Option (Grid 12) := box27686_29_gram637_leftRows.map Grid.ofRows
private theorem box27686_29_gram637_left_eq : splitChild? row27686Orientation.signs box27686_29_gram637_run0 0 0 1 7 (-91888332454024) false = box27686_29_gram637_left := by decide +kernel

private def box27686_29_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram637_run0 0 0 1 7 (-91888332454024) true).map Grid.toRows)
private def box27686_29_gram637_right : Option (Grid 12) := box27686_29_gram637_rightRows.map Grid.ofRows
private theorem box27686_29_gram637_right_eq : splitChild? row27686Orientation.signs box27686_29_gram637_run0 0 0 1 7 (-91888332454024) true = box27686_29_gram637_right := by decide +kernel

private def box27686_29_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram637_left.bind (run row27686Orientation.signs 32 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a39873a273527391738173a6536352605276325471a0419731503140313270a94097409140b3a8b79487a390a35273a073635275a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_29_gram638_run0 : Option (Grid 12) := box27686_29_gram638_run0Rows.map Grid.ofRows
private theorem box27686_29_gram638_run0_eq : (box27686_29_gram637_left.bind (run row27686Orientation.signs 32 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a39873a273527391738173a6536352605276325471a0419731503140313270a94097409140b3a8b79487a390a35273a073635275a1a471a3715371437197317031)) = box27686_29_gram638_run0 := by decide +kernel

private def box27686_29_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram638_run0.bind (run row27686Orientation.signs 32 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a3))).map Grid.toRows)
private def box27686_29_gram638_run32 : Option (Grid 12) := box27686_29_gram638_run32Rows.map Grid.ofRows
private theorem box27686_29_gram638_run32_eq : (box27686_29_gram638_run0.bind (run row27686Orientation.signs 32 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a3)) = box27686_29_gram638_run32 := by decide +kernel

private def box27686_29_gram638_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram638_run32.bind (run row27686Orientation.signs 7 0x905490a35493a953a053507295b6))).map Grid.toRows)
private def box27686_29_gram638_run64 : Option (Grid 12) := box27686_29_gram638_run64Rows.map Grid.ofRows
private theorem box27686_29_gram638_run64_eq : (box27686_29_gram638_run32.bind (run row27686Orientation.signs 7 0x905490a35493a953a053507295b6)) = box27686_29_gram638_run64 := by decide +kernel

private theorem box27686_29_gram638_run : box27686_29_gram637_left.bind (run row27686Orientation.signs 71 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a39873a273527391738173a6536352605276325471a0419731503140313270a94097409140b3a8b79487a390a35273a073635275a1a471a3715371437197317031) = box27686_29_gram638_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a39873a273527391738173a6536352605276325471a0419731503140313270a94097409140b3a8b79487a390a35273a073635275a1a471a3715371437197317031 box27686_29_gram638_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a3 box27686_29_gram638_run32_eq (box27686_29_gram638_run64_eq))

def box27686_29_gram638 : Tree 12 := .close 71 0x905490a35493a953a053507295b65296b5739652b781b19895b65296b79496a392a3b193b5739573a273527391738173a653635287a195716371973132a0a940974091409610b39861a5a67590a39873a273527391738173a6536352605276325471a0419731503140313270a94097409140b3a8b79487a390a35273a073635275a1a471a3715371437197317031
private theorem box27686_29_gram638_checked : box27686_29_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram638_run (by decide +kernel)

private def box27686_29_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram637_right.bind (run row27686Orientation.signs 32 0x9265957492a3527397539562965295719731962132a0a9409140961061a592a390a39573a27352732173a653635260525471a031403132a0a940974090a3a983a2735273a073914375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_29_gram639_run0 : Option (Grid 12) := box27686_29_gram639_run0Rows.map Grid.ofRows
private theorem box27686_29_gram639_run0_eq : (box27686_29_gram637_right.bind (run row27686Orientation.signs 32 0x9265957492a3527397539562965295719731962132a0a9409140961061a592a390a39573a27352732173a653635260525471a031403132a0a940974090a3a983a2735273a073914375a1a471a3715371437197417031)) = box27686_29_gram639_run0 := by decide +kernel

private def box27686_29_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram639_run0.bind (run row27686Orientation.signs 11 0x9265957492a3527397539562965295719731962132a0))).map Grid.toRows)
private def box27686_29_gram639_run32 : Option (Grid 12) := box27686_29_gram639_run32Rows.map Grid.ofRows
private theorem box27686_29_gram639_run32_eq : (box27686_29_gram639_run0.bind (run row27686Orientation.signs 11 0x9265957492a3527397539562965295719731962132a0)) = box27686_29_gram639_run32 := by decide +kernel

private theorem box27686_29_gram639_run : box27686_29_gram637_right.bind (run row27686Orientation.signs 43 0x9265957492a3527397539562965295719731962132a0a9409140961061a592a390a39573a27352732173a653635260525471a031403132a0a940974090a3a983a2735273a073914375a1a471a3715371437197417031) = box27686_29_gram639_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9265957492a3527397539562965295719731962132a0a9409140961061a592a390a39573a27352732173a653635260525471a031403132a0a940974090a3a983a2735273a073914375a1a471a3715371437197417031 box27686_29_gram639_run0_eq (box27686_29_gram639_run32_eq)

def box27686_29_gram639 : Tree 12 := .close 43 0x9265957492a3527397539562965295719731962132a0a9409140961061a592a390a39573a27352732173a653635260525471a031403132a0a940974090a3a983a2735273a073914375a1a471a3715371437197417031
private theorem box27686_29_gram639_checked : box27686_29_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram639_run (by decide +kernel)

def box27686_29_gram637 : Tree 12 := .split 9 0xa94091406320b7835273605287a175a1a471 1 7 (-91888332454024) box27686_29_gram638 box27686_29_gram639
private theorem box27686_29_gram637_checked : box27686_29_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram636_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram637_run box27686_29_gram637_left_eq box27686_29_gram637_right_eq box27686_29_gram638_checked box27686_29_gram639_checked

private def box27686_29_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram636_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a273a653a94395436352a4715471a37163715371437196a032a0a940a620632071a390a3a983a2735273a173605275a173a1a471a371a931a431a031))).map Grid.toRows)
private def box27686_29_gram640_run0 : Option (Grid 12) := box27686_29_gram640_run0Rows.map Grid.ofRows
private theorem box27686_29_gram640_run0_eq : (box27686_29_gram636_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a273a653a94395436352a4715471a37163715371437196a032a0a940a620632071a390a3a983a2735273a173605275a173a1a471a371a931a431a031)) = box27686_29_gram640_run0 := by decide +kernel

private def box27686_29_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram640_run0.bind (run row27686Orientation.signs 2 0x926596a3))).map Grid.toRows)
private def box27686_29_gram640_run32 : Option (Grid 12) := box27686_29_gram640_run32Rows.map Grid.ofRows
private theorem box27686_29_gram640_run32_eq : (box27686_29_gram640_run0.bind (run row27686Orientation.signs 2 0x926596a3)) = box27686_29_gram640_run32 := by decide +kernel

private theorem box27686_29_gram640_run : box27686_29_gram636_right.bind (run row27686Orientation.signs 34 0x926596a392a352a3a273a653a94395436352a4715471a37163715371437196a032a0a940a620632071a390a3a983a2735273a173605275a173a1a471a371a931a431a031) = box27686_29_gram640_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x926596a392a352a3a273a653a94395436352a4715471a37163715371437196a032a0a940a620632071a390a3a983a2735273a173605275a173a1a471a371a931a431a031 box27686_29_gram640_run0_eq (box27686_29_gram640_run32_eq)

def box27686_29_gram640 : Tree 12 := .close 34 0x926596a392a352a3a273a653a94395436352a4715471a37163715371437196a032a0a940a620632071a390a3a983a2735273a173605275a173a1a471a371a931a431a031
private theorem box27686_29_gram640_checked : box27686_29_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram640_run (by decide +kernel)

def box27686_29_gram636 : Tree 12 := .split 17 0x527332a0a27332a0a27332a0a27332a0a27332a0a273a031327075a3a073a3717031 1 10 (148993320850642) box27686_29_gram637 box27686_29_gram640
private theorem box27686_29_gram636_checked : box27686_29_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram636_run box27686_29_gram636_left_eq box27686_29_gram636_right_eq box27686_29_gram637_checked box27686_29_gram640_checked

def box27686_29_gram634 : Tree 12 := .split 23 0x5031984080a38493928382739853954385718471547153718431a0314031327087a3914375a1a371437173417031 3 7 (-35792630975661) box27686_29_gram635 box27686_29_gram636
private theorem box27686_29_gram634_checked : box27686_29_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram634_run box27686_29_gram634_left_eq box27686_29_gram634_right_eq box27686_29_gram635_checked box27686_29_gram636_checked

def box27686_29_gram622 : Tree 12 := .split 1 0xa931 1 7 (-101034979370407) box27686_29_gram623 box27686_29_gram634
theorem box27686_29_gram622_checked : box27686_29_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram592_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram622_run box27686_29_gram622_left_eq box27686_29_gram622_right_eq box27686_29_gram623_checked box27686_29_gram634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
