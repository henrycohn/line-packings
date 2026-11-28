module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram620_run : box27686_3_gram619_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram619_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram619_left

private def box27686_3_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram619_left 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram620_left : Option (Grid 12) := box27686_3_gram620_leftRows.map Grid.ofRows
private theorem box27686_3_gram620_left_eq : splitChild? row27686Orientation.signs box27686_3_gram619_left 0 0 1 7 (-86208089128673) false = box27686_3_gram620_left := by decide +kernel

private def box27686_3_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram619_left 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram620_right : Option (Grid 12) := box27686_3_gram620_rightRows.map Grid.ofRows
private theorem box27686_3_gram620_right_eq : splitChild? row27686Orientation.signs box27686_3_gram619_left 0 0 1 7 (-86208089128673) true = box27686_3_gram620_right := by decide +kernel

private def box27686_3_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram620_left.bind (run row27686Orientation.signs 7 0x92309541a9319143547143717031))).map Grid.toRows)
private def box27686_3_gram621_run0 : Option (Grid 12) := box27686_3_gram621_run0Rows.map Grid.ofRows
private theorem box27686_3_gram621_run0_eq : (box27686_3_gram620_left.bind (run row27686Orientation.signs 7 0x92309541a9319143547143717031)) = box27686_3_gram621_run0 := by decide +kernel

private theorem box27686_3_gram621_run : box27686_3_gram620_left.bind (run row27686Orientation.signs 7 0x92309541a9319143547143717031) = box27686_3_gram621_run0 :=
  box27686_3_gram621_run0_eq

private def box27686_3_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram621_run0 0 0 1 10 (180863021787637) false).map Grid.toRows)
private def box27686_3_gram621_left : Option (Grid 12) := box27686_3_gram621_leftRows.map Grid.ofRows
private theorem box27686_3_gram621_left_eq : splitChild? row27686Orientation.signs box27686_3_gram621_run0 0 0 1 10 (180863021787637) false = box27686_3_gram621_left := by decide +kernel

private def box27686_3_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram621_run0 0 0 1 10 (180863021787637) true).map Grid.toRows)
private def box27686_3_gram621_right : Option (Grid 12) := box27686_3_gram621_rightRows.map Grid.ofRows
private theorem box27686_3_gram621_right_eq : splitChild? row27686Orientation.signs box27686_3_gram621_run0 0 0 1 10 (180863021787637) true = box27686_3_gram621_right := by decide +kernel

private def box27686_3_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram621_left.bind (run row27686Orientation.signs 7 0x98a3a940a051a341507375a1a471))).map Grid.toRows)
private def box27686_3_gram622_run0 : Option (Grid 12) := box27686_3_gram622_run0Rows.map Grid.ofRows
private theorem box27686_3_gram622_run0_eq : (box27686_3_gram621_left.bind (run row27686Orientation.signs 7 0x98a3a940a051a341507375a1a471)) = box27686_3_gram622_run0 := by decide +kernel

private theorem box27686_3_gram622_run : box27686_3_gram621_left.bind (run row27686Orientation.signs 7 0x98a3a940a051a341507375a1a471) = box27686_3_gram622_run0 :=
  box27686_3_gram622_run0_eq

private def box27686_3_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram622_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram622_left : Option (Grid 12) := box27686_3_gram622_leftRows.map Grid.ofRows
private theorem box27686_3_gram622_left_eq : splitChild? row27686Orientation.signs box27686_3_gram622_run0 0 0 3 7 (22773149462196) false = box27686_3_gram622_left := by decide +kernel

private def box27686_3_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram622_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram622_right : Option (Grid 12) := box27686_3_gram622_rightRows.map Grid.ofRows
private theorem box27686_3_gram622_right_eq : splitChild? row27686Orientation.signs box27686_3_gram622_run0 0 0 3 7 (22773149462196) true = box27686_3_gram622_right := by decide +kernel

private def box27686_3_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram622_left.bind (run row27686Orientation.signs 9 0x9840849398408073403184a787a384934371))).map Grid.toRows)
private def box27686_3_gram623_run0 : Option (Grid 12) := box27686_3_gram623_run0Rows.map Grid.ofRows
private theorem box27686_3_gram623_run0_eq : (box27686_3_gram622_left.bind (run row27686Orientation.signs 9 0x9840849398408073403184a787a384934371)) = box27686_3_gram623_run0 := by decide +kernel

private theorem box27686_3_gram623_run : box27686_3_gram622_left.bind (run row27686Orientation.signs 9 0x9840849398408073403184a787a384934371) = box27686_3_gram623_run0 :=
  box27686_3_gram623_run0_eq

private def box27686_3_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram623_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram623_left : Option (Grid 12) := box27686_3_gram623_leftRows.map Grid.ofRows
private theorem box27686_3_gram623_left_eq : splitChild? row27686Orientation.signs box27686_3_gram623_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram623_left := by decide +kernel

private def box27686_3_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram623_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram623_right : Option (Grid 12) := box27686_3_gram623_rightRows.map Grid.ofRows
private theorem box27686_3_gram623_right_eq : splitChild? row27686Orientation.signs box27686_3_gram623_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram623_right := by decide +kernel

private def box27686_3_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram623_left.bind (run row27686Orientation.signs 32 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a38793b783978398739740b39887a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031))).map Grid.toRows)
private def box27686_3_gram624_run0 : Option (Grid 12) := box27686_3_gram624_run0Rows.map Grid.ofRows
private theorem box27686_3_gram624_run0_eq : (box27686_3_gram623_left.bind (run row27686Orientation.signs 32 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a38793b783978398739740b39887a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031)) = box27686_3_gram624_run0 := by decide +kernel

private def box27686_3_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram624_run0.bind (run row27686Orientation.signs 8 0xb265b573b253b762b56252b6b265b2a3))).map Grid.toRows)
private def box27686_3_gram624_run32 : Option (Grid 12) := box27686_3_gram624_run32Rows.map Grid.ofRows
private theorem box27686_3_gram624_run32_eq : (box27686_3_gram624_run0.bind (run row27686Orientation.signs 8 0xb265b573b253b762b56252b6b265b2a3)) = box27686_3_gram624_run32 := by decide +kernel

private theorem box27686_3_gram624_run : box27686_3_gram623_left.bind (run row27686Orientation.signs 40 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a38793b783978398739740b39887a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031) = box27686_3_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a38793b783978398739740b39887a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031 box27686_3_gram624_run0_eq (box27686_3_gram624_run32_eq)

def box27686_3_gram624 : Tree 12 := .close 40 0xb265b573b253b762b56252b6b265b2a3b783b5735273b398b79475a38793b783978398739740b39887a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031
private theorem box27686_3_gram624_checked : box27686_3_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram624_run (by decide +kernel)

private def box27686_3_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram623_right.bind (run row27686Orientation.signs 32 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173637284715371a34197314031327084a775a3a073914387a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_3_gram625_run0 : Option (Grid 12) := box27686_3_gram625_run0Rows.map Grid.ofRows
private theorem box27686_3_gram625_run0_eq : (box27686_3_gram623_right.bind (run row27686Orientation.signs 32 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173637284715371a34197314031327084a775a3a073914387a1a471a3716371537143717031)) = box27686_3_gram625_run0 := by decide +kernel

private def box27686_3_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram625_run0.bind (run row27686Orientation.signs 31 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a621))).map Grid.toRows)
private def box27686_3_gram625_run32 : Option (Grid 12) := box27686_3_gram625_run32Rows.map Grid.ofRows
private theorem box27686_3_gram625_run32_eq : (box27686_3_gram625_run0.bind (run row27686Orientation.signs 31 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a621)) = box27686_3_gram625_run32 := by decide +kernel

private theorem box27686_3_gram625_run : box27686_3_gram623_right.bind (run row27686Orientation.signs 63 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173637284715371a34197314031327084a775a3a073914387a1a471a3716371537143717031) = box27686_3_gram625_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173637284715371a34197314031327084a775a3a073914387a1a471a3716371537143717031 box27686_3_gram625_run0_eq (box27686_3_gram625_run32_eq)

def box27686_3_gram625 : Tree 12 := .close 63 0xa965a693968395736372956276919681a651862192a0a94086b996b861a592a39671a651a0515031a6218621a94061a58273527376a25371a0515031a62161a5a67575a3879397839873a65363529840974087a3a27352732173637284715371a34197314031327084a775a3a073914387a1a471a3716371537143717031
private theorem box27686_3_gram625_checked : box27686_3_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram625_run (by decide +kernel)

def box27686_3_gram623 : Tree 12 := .split 9 0x9840849398408073403184a787a384934371 1 7 (-98039955711044) box27686_3_gram624 box27686_3_gram625
private theorem box27686_3_gram623_checked : box27686_3_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram623_run box27686_3_gram623_left_eq box27686_3_gram623_right_eq box27686_3_gram624_checked box27686_3_gram625_checked

private def box27686_3_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram622_right.bind (run row27686Orientation.signs 2 0x97a387a3))).map Grid.toRows)
private def box27686_3_gram626_run0 : Option (Grid 12) := box27686_3_gram626_run0Rows.map Grid.ofRows
private theorem box27686_3_gram626_run0_eq : (box27686_3_gram622_right.bind (run row27686Orientation.signs 2 0x97a387a3)) = box27686_3_gram626_run0 := by decide +kernel

private theorem box27686_3_gram626_run : box27686_3_gram622_right.bind (run row27686Orientation.signs 2 0x97a387a3) = box27686_3_gram626_run0 :=
  box27686_3_gram626_run0_eq

private def box27686_3_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram626_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram626_left : Option (Grid 12) := box27686_3_gram626_leftRows.map Grid.ofRows
private theorem box27686_3_gram626_left_eq : splitChild? row27686Orientation.signs box27686_3_gram626_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram626_left := by decide +kernel

private def box27686_3_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram626_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram626_right : Option (Grid 12) := box27686_3_gram626_rightRows.map Grid.ofRows
private theorem box27686_3_gram626_right_eq : splitChild? row27686Orientation.signs box27686_3_gram626_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram626_right := by decide +kernel

private def box27686_3_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram626_left.bind (run row27686Orientation.signs 31 0xb265b573b253b762b56252b6b265b2a3b783b5735273b781b7a8b39875a38793b1939873974087a3a273a34140313270981080739143a471537143717031))).map Grid.toRows)
private def box27686_3_gram627_run0 : Option (Grid 12) := box27686_3_gram627_run0Rows.map Grid.ofRows
private theorem box27686_3_gram627_run0_eq : (box27686_3_gram626_left.bind (run row27686Orientation.signs 31 0xb265b573b253b762b56252b6b265b2a3b783b5735273b781b7a8b39875a38793b1939873974087a3a273a34140313270981080739143a471537143717031)) = box27686_3_gram627_run0 := by decide +kernel

private theorem box27686_3_gram627_run : box27686_3_gram626_left.bind (run row27686Orientation.signs 31 0xb265b573b253b762b56252b6b265b2a3b783b5735273b781b7a8b39875a38793b1939873974087a3a273a34140313270981080739143a471537143717031) = box27686_3_gram627_run0 :=
  box27686_3_gram627_run0_eq

def box27686_3_gram627 : Tree 12 := .close 31 0xb265b573b253b762b56252b6b265b2a3b783b5735273b781b7a8b39875a38793b1939873974087a3a273a34140313270981080739143a471537143717031
private theorem box27686_3_gram627_checked : box27686_3_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram627_run (by decide +kernel)

private def box27686_3_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram626_right.bind (run row27686Orientation.signs 32 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5879398738273a65376a26352537198409740a67587a375a3a2735273217380736372809184715371a3414031327084a775a39143a471a3716371537143717031))).map Grid.toRows)
private def box27686_3_gram628_run0 : Option (Grid 12) := box27686_3_gram628_run0Rows.map Grid.ofRows
private theorem box27686_3_gram628_run0_eq : (box27686_3_gram626_right.bind (run row27686Orientation.signs 32 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5879398738273a65376a26352537198409740a67587a375a3a2735273217380736372809184715371a3414031327084a775a39143a471a3716371537143717031)) = box27686_3_gram628_run0 := by decide +kernel

private def box27686_3_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram628_run0.bind (run row27686Orientation.signs 19 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5))).map Grid.toRows)
private def box27686_3_gram628_run32 : Option (Grid 12) := box27686_3_gram628_run32Rows.map Grid.ofRows
private theorem box27686_3_gram628_run32_eq : (box27686_3_gram628_run0.bind (run row27686Orientation.signs 19 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5)) = box27686_3_gram628_run32 := by decide +kernel

private theorem box27686_3_gram628_run : box27686_3_gram626_right.bind (run row27686Orientation.signs 51 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5879398738273a65376a26352537198409740a67587a375a3a2735273217380736372809184715371a3414031327084a775a39143a471a3716371537143717031) = box27686_3_gram628_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5879398738273a65376a26352537198409740a67587a375a3a2735273217380736372809184715371a3414031327084a775a39143a471a3716371537143717031 box27686_3_gram628_run0_eq (box27686_3_gram628_run32_eq)

def box27686_3_gram628 : Tree 12 := .close 51 0x7693967363727691967197617621914096b861a576a29671a651a621862161a5a62182a761a5879398738273a65376a26352537198409740a67587a375a3a2735273217380736372809184715371a3414031327084a775a39143a471a3716371537143717031
private theorem box27686_3_gram628_checked : box27686_3_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram628_run (by decide +kernel)

def box27686_3_gram626 : Tree 12 := .split 2 0x97a387a3 1 7 (-98039955711044) box27686_3_gram627 box27686_3_gram628
private theorem box27686_3_gram626_checked : box27686_3_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram626_run box27686_3_gram626_left_eq box27686_3_gram626_right_eq box27686_3_gram627_checked box27686_3_gram628_checked

def box27686_3_gram622 : Tree 12 := .split 7 0x98a3a940a051a341507375a1a471 3 7 (22773149462196) box27686_3_gram623 box27686_3_gram626
private theorem box27686_3_gram622_checked : box27686_3_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram621_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram622_run box27686_3_gram622_left_eq box27686_3_gram622_right_eq box27686_3_gram623_checked box27686_3_gram626_checked

private def box27686_3_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram621_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram629_run0 : Option (Grid 12) := box27686_3_gram629_run0Rows.map Grid.ofRows
private theorem box27686_3_gram629_run0_eq : (box27686_3_gram621_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram629_run0 := by decide +kernel

private theorem box27686_3_gram629_run : box27686_3_gram621_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram629_run0 :=
  box27686_3_gram629_run0_eq

def box27686_3_gram629 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram629_checked : box27686_3_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram629_run (by decide +kernel)

def box27686_3_gram621 : Tree 12 := .split 7 0x92309541a9319143547143717031 1 10 (180863021787637) box27686_3_gram622 box27686_3_gram629
private theorem box27686_3_gram621_checked : box27686_3_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram621_run box27686_3_gram621_left_eq box27686_3_gram621_right_eq box27686_3_gram622_checked box27686_3_gram629_checked

private def box27686_3_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram620_right.bind (run row27686Orientation.signs 17 0x5041403143a7923054719541a931327075a3a1739143a072a4715471a37143717031))).map Grid.toRows)
private def box27686_3_gram630_run0 : Option (Grid 12) := box27686_3_gram630_run0Rows.map Grid.ofRows
private theorem box27686_3_gram630_run0_eq : (box27686_3_gram620_right.bind (run row27686Orientation.signs 17 0x5041403143a7923054719541a931327075a3a1739143a072a4715471a37143717031)) = box27686_3_gram630_run0 := by decide +kernel

private theorem box27686_3_gram630_run : box27686_3_gram620_right.bind (run row27686Orientation.signs 17 0x5041403143a7923054719541a931327075a3a1739143a072a4715471a37143717031) = box27686_3_gram630_run0 :=
  box27686_3_gram630_run0_eq

private def box27686_3_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram630_run0 0 0 1 10 (177017079037174) false).map Grid.toRows)
private def box27686_3_gram630_left : Option (Grid 12) := box27686_3_gram630_leftRows.map Grid.ofRows
private theorem box27686_3_gram630_left_eq : splitChild? row27686Orientation.signs box27686_3_gram630_run0 0 0 1 10 (177017079037174) false = box27686_3_gram630_left := by decide +kernel

private def box27686_3_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram630_run0 0 0 1 10 (177017079037174) true).map Grid.toRows)
private def box27686_3_gram630_right : Option (Grid 12) := box27686_3_gram630_rightRows.map Grid.ofRows
private theorem box27686_3_gram630_right_eq : splitChild? row27686Orientation.signs box27686_3_gram630_run0 0 0 1 10 (177017079037174) true = box27686_3_gram630_right := by decide +kernel

private def box27686_3_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram630_left.bind (run row27686Orientation.signs 15 0xa34132a043a775a3a27332a0a273a341a03132a0a27387a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram631_run0 : Option (Grid 12) := box27686_3_gram631_run0Rows.map Grid.ofRows
private theorem box27686_3_gram631_run0_eq : (box27686_3_gram630_left.bind (run row27686Orientation.signs 15 0xa34132a043a775a3a27332a0a273a341a03132a0a27387a1a471a051a341)) = box27686_3_gram631_run0 := by decide +kernel

private theorem box27686_3_gram631_run : box27686_3_gram630_left.bind (run row27686Orientation.signs 15 0xa34132a043a775a3a27332a0a273a341a03132a0a27387a1a471a051a341) = box27686_3_gram631_run0 :=
  box27686_3_gram631_run0_eq

private def box27686_3_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram631_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram631_left : Option (Grid 12) := box27686_3_gram631_leftRows.map Grid.ofRows
private theorem box27686_3_gram631_left_eq : splitChild? row27686Orientation.signs box27686_3_gram631_run0 0 0 3 7 (22773149462196) false = box27686_3_gram631_left := by decide +kernel

private def box27686_3_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram631_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram631_right : Option (Grid 12) := box27686_3_gram631_rightRows.map Grid.ofRows
private theorem box27686_3_gram631_right_eq : splitChild? row27686Orientation.signs box27686_3_gram631_run0 0 0 3 7 (22773149462196) true = box27686_3_gram631_right := by decide +kernel

private def box27686_3_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram631_left.bind (run row27686Orientation.signs 32 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a62132a0213061a5984080a38493a2732173a6536352a031403132a09840632084a787a375a380a3a273605282a1a051a34150315273217380735073537143717031))).map Grid.toRows)
private def box27686_3_gram632_run0 : Option (Grid 12) := box27686_3_gram632_run0Rows.map Grid.ofRows
private theorem box27686_3_gram632_run0_eq : (box27686_3_gram631_left.bind (run row27686Orientation.signs 32 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a62132a0213061a5984080a38493a2732173a6536352a031403132a09840632084a787a375a380a3a273605282a1a051a34150315273217380735073537143717031)) = box27686_3_gram632_run0 := by decide +kernel

private def box27686_3_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram632_run0.bind (run row27686Orientation.signs 19 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a621))).map Grid.toRows)
private def box27686_3_gram632_run32 : Option (Grid 12) := box27686_3_gram632_run32Rows.map Grid.ofRows
private theorem box27686_3_gram632_run32_eq : (box27686_3_gram632_run0.bind (run row27686Orientation.signs 19 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a621)) = box27686_3_gram632_run32 := by decide +kernel

private theorem box27686_3_gram632_run : box27686_3_gram631_left.bind (run row27686Orientation.signs 51 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a62132a0213061a5984080a38493a2732173a6536352a031403132a09840632084a787a375a380a3a273605282a1a051a34150315273217380735073537143717031) = box27686_3_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a62132a0213061a5984080a38493a2732173a6536352a031403132a09840632084a787a375a380a3a273605282a1a051a34150315273217380735073537143717031 box27686_3_gram632_run0_eq (box27686_3_gram632_run32_eq)

private def box27686_3_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram632_run32 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram632_left : Option (Grid 12) := box27686_3_gram632_leftRows.map Grid.ofRows
private theorem box27686_3_gram632_left_eq : splitChild? row27686Orientation.signs box27686_3_gram632_run32 0 0 1 7 (-74376222546302) false = box27686_3_gram632_left := by decide +kernel

private def box27686_3_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram632_run32 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram632_right : Option (Grid 12) := box27686_3_gram632_rightRows.map Grid.ofRows
private theorem box27686_3_gram632_right_eq : splitChild? row27686Orientation.signs box27686_3_gram632_run32 0 0 1 7 (-74376222546302) true = box27686_3_gram632_right := by decide +kernel

private def box27686_3_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram632_left.bind (run row27686Orientation.signs 32 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a575a392a390a3a2735273217391435371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031))).map Grid.toRows)
private def box27686_3_gram633_run0 : Option (Grid 12) := box27686_3_gram633_run0Rows.map Grid.ofRows
private theorem box27686_3_gram633_run0_eq : (box27686_3_gram632_left.bind (run row27686Orientation.signs 32 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a575a392a390a3a2735273217391435371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031)) = box27686_3_gram633_run0 := by decide +kernel

private def box27686_3_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram633_run0.bind (run row27686Orientation.signs 20 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a5))).map Grid.toRows)
private def box27686_3_gram633_run32 : Option (Grid 12) := box27686_3_gram633_run32Rows.map Grid.ofRows
private theorem box27686_3_gram633_run32_eq : (box27686_3_gram633_run0.bind (run row27686Orientation.signs 20 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a5)) = box27686_3_gram633_run32 := by decide +kernel

private theorem box27686_3_gram633_run : box27686_3_gram632_left.bind (run row27686Orientation.signs 52 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a575a392a390a3a2735273217391435371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031) = box27686_3_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a575a392a390a3a2735273217391435371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031 box27686_3_gram633_run0_eq (box27686_3_gram633_run32_eq)

def box27686_3_gram633 : Tree 12 := .close 52 0xa9659574a693a953975395626352967195715471a6517621632192a032a0a9409740914096b861a575a392a390a3a2735273217391435371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031
private theorem box27686_3_gram633_checked : box27686_3_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram633_run (by decide +kernel)

private def box27686_3_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram632_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671647154716451a05197315031403186217621a940984091402130321043a76375617575a38493827352732173a07380739143a4718471a3715371437170317621))).map Grid.toRows)
private def box27686_3_gram634_run0 : Option (Grid 12) := box27686_3_gram634_run0Rows.map Grid.ofRows
private theorem box27686_3_gram634_run0_eq : (box27686_3_gram632_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671647154716451a05197315031403186217621a940984091402130321043a76375617575a38493827352732173a07380739143a4718471a3715371437170317621)) = box27686_3_gram634_run0 := by decide +kernel

private def box27686_3_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram634_run0.bind (run row27686Orientation.signs 15 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671))).map Grid.toRows)
private def box27686_3_gram634_run32 : Option (Grid 12) := box27686_3_gram634_run32Rows.map Grid.ofRows
private theorem box27686_3_gram634_run32_eq : (box27686_3_gram634_run0.bind (run row27686Orientation.signs 15 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671)) = box27686_3_gram634_run32 := by decide +kernel

private theorem box27686_3_gram634_run : box27686_3_gram632_right.bind (run row27686Orientation.signs 47 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671647154716451a05197315031403186217621a940984091402130321043a76375617575a38493827352732173a07380739143a4718471a3715371437170317621) = box27686_3_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671647154716451a05197315031403186217621a940984091402130321043a76375617575a38493827352732173a07380739143a4718471a3715371437170317621 box27686_3_gram634_run0_eq (box27686_3_gram634_run32_eq)

def box27686_3_gram634 : Tree 12 := .close 47 0x64a0a6906490a940961096b898b661a56475609490a3a693914360529671647154716451a05197315031403186217621a940984091402130321043a76375617575a38493827352732173a07380739143a4718471a3715371437170317621
private theorem box27686_3_gram634_checked : box27686_3_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram632_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram634_run (by decide +kernel)

def box27686_3_gram632 : Tree 12 := .split 51 0x61a5a65161a5217376a2a651a62132a0213061a5a2738273a651a62132a0213061a5a273a62132a0213061a5984080a38493a2732173a6536352a031403132a09840632084a787a375a380a3a273605282a1a051a34150315273217380735073537143717031 1 7 (-74376222546302) box27686_3_gram633 box27686_3_gram634
private theorem box27686_3_gram632_checked : box27686_3_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram632_run box27686_3_gram632_left_eq box27686_3_gram632_right_eq box27686_3_gram633_checked box27686_3_gram634_checked

private def box27686_3_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram631_right.bind (run row27686Orientation.signs 32 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a375a3a27321739143a05150414031a62132a061a5a675a2732173a653635254715371a34132a043a775a3a2735273a34132a043a775a3a2736372a07253717031))).map Grid.toRows)
private def box27686_3_gram635_run0 : Option (Grid 12) := box27686_3_gram635_run0Rows.map Grid.ofRows
private theorem box27686_3_gram635_run0_eq : (box27686_3_gram631_right.bind (run row27686Orientation.signs 32 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a375a3a27321739143a05150414031a62132a061a5a675a2732173a653635254715371a34132a043a775a3a2735273a34132a043a775a3a2736372a07253717031)) = box27686_3_gram635_run0 := by decide +kernel

private def box27686_3_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram635_run0.bind (run row27686Orientation.signs 28 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a3))).map Grid.toRows)
private def box27686_3_gram635_run32 : Option (Grid 12) := box27686_3_gram635_run32Rows.map Grid.ofRows
private theorem box27686_3_gram635_run32_eq : (box27686_3_gram635_run0.bind (run row27686Orientation.signs 28 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a3)) = box27686_3_gram635_run32 := by decide +kernel

private theorem box27686_3_gram635_run : box27686_3_gram631_right.bind (run row27686Orientation.signs 60 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a375a3a27321739143a05150414031a62132a061a5a675a2732173a653635254715371a34132a043a775a3a2735273a34132a043a775a3a2736372a07253717031) = box27686_3_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a375a3a27321739143a05150414031a62132a061a5a675a2732173a653635254715371a34132a043a775a3a2735273a34132a043a775a3a2736372a07253717031 box27686_3_gram635_run0_eq (box27686_3_gram635_run32_eq)

private def box27686_3_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram635_run32 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram635_left : Option (Grid 12) := box27686_3_gram635_leftRows.map Grid.ofRows
private theorem box27686_3_gram635_left_eq : splitChild? row27686Orientation.signs box27686_3_gram635_run32 0 0 1 7 (-74376222546302) false = box27686_3_gram635_left := by decide +kernel

private def box27686_3_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram635_run32 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram635_right : Option (Grid 12) := box27686_3_gram635_rightRows.map Grid.ofRows
private theorem box27686_3_gram635_right_eq : splitChild? row27686Orientation.signs box27686_3_gram635_run32 0 0 1 7 (-74376222546302) true = box27686_3_gram635_right := by decide +kernel

private def box27686_3_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram635_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671762192a032a0a9409740914096b861a592a390a39873a27321739143a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031))).map Grid.toRows)
private def box27686_3_gram636_run0 : Option (Grid 12) := box27686_3_gram636_run0Rows.map Grid.ofRows
private theorem box27686_3_gram636_run0_eq : (box27686_3_gram635_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671762192a032a0a9409740914096b861a592a390a39873a27321739143a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031)) = box27686_3_gram636_run0 := by decide +kernel

private def box27686_3_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram636_run0.bind (run row27686Orientation.signs 14 0x7693967376926372976276919671762192a032a0a9409740914096b8))).map Grid.toRows)
private def box27686_3_gram636_run32 : Option (Grid 12) := box27686_3_gram636_run32Rows.map Grid.ofRows
private theorem box27686_3_gram636_run32_eq : (box27686_3_gram636_run0.bind (run row27686Orientation.signs 14 0x7693967376926372976276919671762192a032a0a9409740914096b8)) = box27686_3_gram636_run32 := by decide +kernel

private theorem box27686_3_gram636_run : box27686_3_gram635_left.bind (run row27686Orientation.signs 46 0x7693967376926372976276919671762192a032a0a9409740914096b861a592a390a39873a27321739143a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031) = box27686_3_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x7693967376926372976276919671762192a032a0a9409740914096b861a592a390a39873a27321739143a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031 box27686_3_gram636_run0_eq (box27686_3_gram636_run32_eq)

def box27686_3_gram636 : Tree 12 := .close 46 0x7693967376926372976276919671762192a032a0a9409740914096b861a592a390a39873a27321739143a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031
private theorem box27686_3_gram636_checked : box27686_3_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram635_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram636_run (by decide +kernel)

private def box27686_3_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram635_right.bind (run row27686Orientation.signs 32 0x97659574975497539562967154719731762192a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a352739143a072a471a3716371537143717031))).map Grid.toRows)
private def box27686_3_gram637_run0 : Option (Grid 12) := box27686_3_gram637_run0Rows.map Grid.ofRows
private theorem box27686_3_gram637_run0_eq : (box27686_3_gram635_right.bind (run row27686Orientation.signs 32 0x97659574975497539562967154719731762192a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a352739143a072a471a3716371537143717031)) = box27686_3_gram637_run0 := by decide +kernel

private def box27686_3_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram637_run0.bind (run row27686Orientation.signs 14 0x97659574975497539562967154719731762192a0a9409740914061a5))).map Grid.toRows)
private def box27686_3_gram637_run32 : Option (Grid 12) := box27686_3_gram637_run32Rows.map Grid.ofRows
private theorem box27686_3_gram637_run32_eq : (box27686_3_gram637_run0.bind (run row27686Orientation.signs 14 0x97659574975497539562967154719731762192a0a9409740914061a5)) = box27686_3_gram637_run32 := by decide +kernel

private theorem box27686_3_gram637_run : box27686_3_gram635_right.bind (run row27686Orientation.signs 46 0x97659574975497539562967154719731762192a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a352739143a072a471a3716371537143717031) = box27686_3_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x97659574975497539562967154719731762192a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a352739143a072a471a3716371537143717031 box27686_3_gram637_run0_eq (box27686_3_gram637_run32_eq)

def box27686_3_gram637 : Tree 12 := .close 46 0x97659574975497539562967154719731762192a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a352739143a072a471a3716371537143717031
private theorem box27686_3_gram637_checked : box27686_3_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram635_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram637_run (by decide +kernel)

def box27686_3_gram635 : Tree 12 := .split 60 0x61a5a65161a576a2a62161a5a2738273217382a1a651a62132a061a5a273a62132a061a5a273a62132a0a94061a5a62184a761a5a67587a375a3a27321739143a05150414031a62132a061a5a675a2732173a653635254715371a34132a043a775a3a2735273a34132a043a775a3a2736372a07253717031 1 7 (-74376222546302) box27686_3_gram636 box27686_3_gram637
private theorem box27686_3_gram635_checked : box27686_3_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram631_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram635_run box27686_3_gram635_left_eq box27686_3_gram635_right_eq box27686_3_gram636_checked box27686_3_gram637_checked

def box27686_3_gram631 : Tree 12 := .split 15 0xa34132a043a775a3a27332a0a273a341a03132a0a27387a1a471a051a341 3 7 (22773149462196) box27686_3_gram632 box27686_3_gram635
private theorem box27686_3_gram631_checked : box27686_3_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram630_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram631_run box27686_3_gram631_left_eq box27686_3_gram631_right_eq box27686_3_gram632_checked box27686_3_gram635_checked

private def box27686_3_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram630_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a0726052a4715371a341a0317031403132a0a94043a775a352a371a3a273a17373a1a471a341a431a031))).map Grid.toRows)
private def box27686_3_gram638_run0 : Option (Grid 12) := box27686_3_gram638_run0Rows.map Grid.ofRows
private theorem box27686_3_gram638_run0_eq : (box27686_3_gram630_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a0726052a4715371a341a0317031403132a0a94043a775a352a371a3a273a17373a1a471a341a431a031)) = box27686_3_gram638_run0 := by decide +kernel

private def box27686_3_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram638_run0.bind (run row27686Orientation.signs 19 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740))).map Grid.toRows)
private def box27686_3_gram638_run32 : Option (Grid 12) := box27686_3_gram638_run32Rows.map Grid.ofRows
private theorem box27686_3_gram638_run32_eq : (box27686_3_gram638_run0.bind (run row27686Orientation.signs 19 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740)) = box27686_3_gram638_run32 := by decide +kernel

private theorem box27686_3_gram638_run : box27686_3_gram630_right.bind (run row27686Orientation.signs 51 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a0726052a4715371a341a0317031403132a0a94043a775a352a371a3a273a17373a1a471a341a431a031) = box27686_3_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a0726052a4715371a341a0317031403132a0a94043a775a352a371a3a273a17373a1a471a341a431a031 box27686_3_gram638_run0_eq (box27686_3_gram638_run32_eq)

def box27686_3_gram638 : Tree 12 := .close 51 0x926596a392a352a3a693a9739573a2739562635273a163715371a34196a092a032a0a9409740a67597a375a352a371a390a3a2735273a17370a26372a0726052a4715371a341a0317031403132a0a94043a775a352a371a3a273a17373a1a471a341a431a031
private theorem box27686_3_gram638_checked : box27686_3_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram630_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram638_run (by decide +kernel)

def box27686_3_gram630 : Tree 12 := .split 17 0x5041403143a7923054719541a931327075a3a1739143a072a4715471a37143717031 1 10 (177017079037174) box27686_3_gram631 box27686_3_gram638
private theorem box27686_3_gram630_checked : box27686_3_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram630_run box27686_3_gram630_left_eq box27686_3_gram630_right_eq box27686_3_gram631_checked box27686_3_gram638_checked

def box27686_3_gram620 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram621 box27686_3_gram630
theorem box27686_3_gram620_checked : box27686_3_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram619_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram620_run box27686_3_gram620_left_eq box27686_3_gram620_right_eq box27686_3_gram621_checked box27686_3_gram630_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
