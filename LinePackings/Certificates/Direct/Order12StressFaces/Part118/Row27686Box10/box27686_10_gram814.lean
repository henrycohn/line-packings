module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram813_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_10_gram814_run0 : Option (Grid 12) := box27686_10_gram814_run0Rows.map Grid.ofRows
private theorem box27686_10_gram814_run0_eq : (box27686_10_gram813_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_10_gram814_run0 := by decide +kernel

private theorem box27686_10_gram814_run : box27686_10_gram813_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_10_gram814_run0 :=
  box27686_10_gram814_run0_eq

private def box27686_10_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram814_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram814_left : Option (Grid 12) := box27686_10_gram814_leftRows.map Grid.ofRows
private theorem box27686_10_gram814_left_eq : splitChild? row27686Orientation.signs box27686_10_gram814_run0 0 0 1 10 (182465252328023) false = box27686_10_gram814_left := by decide +kernel

private def box27686_10_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram814_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram814_right : Option (Grid 12) := box27686_10_gram814_rightRows.map Grid.ofRows
private theorem box27686_10_gram814_right_eq : splitChild? row27686Orientation.signs box27686_10_gram814_run0 0 0 1 10 (182465252328023) true = box27686_10_gram814_right := by decide +kernel

private def box27686_10_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram814_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_10_gram815_run0 : Option (Grid 12) := box27686_10_gram815_run0Rows.map Grid.ofRows
private theorem box27686_10_gram815_run0_eq : (box27686_10_gram814_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_10_gram815_run0 := by decide +kernel

private theorem box27686_10_gram815_run : box27686_10_gram814_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_10_gram815_run0 :=
  box27686_10_gram815_run0_eq

private def box27686_10_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram815_run0 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram815_left : Option (Grid 12) := box27686_10_gram815_leftRows.map Grid.ofRows
private theorem box27686_10_gram815_left_eq : splitChild? row27686Orientation.signs box27686_10_gram815_run0 0 0 1 7 (-89047139133546) false = box27686_10_gram815_left := by decide +kernel

private def box27686_10_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram815_run0 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram815_right : Option (Grid 12) := box27686_10_gram815_rightRows.map Grid.ofRows
private theorem box27686_10_gram815_right_eq : splitChild? row27686Orientation.signs box27686_10_gram815_run0 0 0 1 7 (-89047139133546) true = box27686_10_gram815_right := by decide +kernel

private def box27686_10_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram815_left.bind (run row27686Orientation.signs 10 0x98a3a9409230a0519541a3415073a47143717031))).map Grid.toRows)
private def box27686_10_gram816_run0 : Option (Grid 12) := box27686_10_gram816_run0Rows.map Grid.ofRows
private theorem box27686_10_gram816_run0_eq : (box27686_10_gram815_left.bind (run row27686Orientation.signs 10 0x98a3a9409230a0519541a3415073a47143717031)) = box27686_10_gram816_run0 := by decide +kernel

private theorem box27686_10_gram816_run : box27686_10_gram815_left.bind (run row27686Orientation.signs 10 0x98a3a9409230a0519541a3415073a47143717031) = box27686_10_gram816_run0 :=
  box27686_10_gram816_run0_eq

private def box27686_10_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram816_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram816_left : Option (Grid 12) := box27686_10_gram816_leftRows.map Grid.ofRows
private theorem box27686_10_gram816_left_eq : splitChild? row27686Orientation.signs box27686_10_gram816_run0 0 0 3 7 (25494626666839) false = box27686_10_gram816_left := by decide +kernel

private def box27686_10_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram816_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram816_right : Option (Grid 12) := box27686_10_gram816_rightRows.map Grid.ofRows
private theorem box27686_10_gram816_right_eq : splitChild? row27686Orientation.signs box27686_10_gram816_run0 0 0 3 7 (25494626666839) true = box27686_10_gram816_right := by decide +kernel

private def box27686_10_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram816_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_10_gram817_run0 : Option (Grid 12) := box27686_10_gram817_run0Rows.map Grid.ofRows
private theorem box27686_10_gram817_run0_eq : (box27686_10_gram816_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram817_run0 := by decide +kernel

private theorem box27686_10_gram817_run : box27686_10_gram816_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram817_run0 :=
  box27686_10_gram817_run0_eq

private def box27686_10_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram817_run0 0 0 1 10 (170787988178713) false).map Grid.toRows)
private def box27686_10_gram817_left : Option (Grid 12) := box27686_10_gram817_leftRows.map Grid.ofRows
private theorem box27686_10_gram817_left_eq : splitChild? row27686Orientation.signs box27686_10_gram817_run0 0 0 1 10 (170787988178713) false = box27686_10_gram817_left := by decide +kernel

private def box27686_10_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram817_run0 0 0 1 10 (170787988178713) true).map Grid.toRows)
private def box27686_10_gram817_right : Option (Grid 12) := box27686_10_gram817_rightRows.map Grid.ofRows
private theorem box27686_10_gram817_right_eq : splitChild? row27686Orientation.signs box27686_10_gram817_run0 0 0 1 10 (170787988178713) true = box27686_10_gram817_right := by decide +kernel

private def box27686_10_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram817_left.bind (run row27686Orientation.signs 25 0xa273a34132a0984043a78493a27332a098408493a27380738471a341403132a084a743a797a387a375a3a273a471a051a341))).map Grid.toRows)
private def box27686_10_gram818_run0 : Option (Grid 12) := box27686_10_gram818_run0Rows.map Grid.ofRows
private theorem box27686_10_gram818_run0_eq : (box27686_10_gram817_left.bind (run row27686Orientation.signs 25 0xa273a34132a0984043a78493a27332a098408493a27380738471a341403132a084a743a797a387a375a3a273a471a051a341)) = box27686_10_gram818_run0 := by decide +kernel

private theorem box27686_10_gram818_run : box27686_10_gram817_left.bind (run row27686Orientation.signs 25 0xa273a34132a0984043a78493a27332a098408493a27380738471a341403132a084a743a797a387a375a3a273a471a051a341) = box27686_10_gram818_run0 :=
  box27686_10_gram818_run0_eq

private def box27686_10_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram818_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram818_left : Option (Grid 12) := box27686_10_gram818_leftRows.map Grid.ofRows
private theorem box27686_10_gram818_left_eq : splitChild? row27686Orientation.signs box27686_10_gram818_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram818_left := by decide +kernel

private def box27686_10_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram818_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram818_right : Option (Grid 12) := box27686_10_gram818_rightRows.map Grid.ofRows
private theorem box27686_10_gram818_right_eq : splitChild? row27686Orientation.signs box27686_10_gram818_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram818_right := by decide +kernel

private def box27686_10_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram818_left.bind (run row27686Orientation.signs 32 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a27382735273917321735371a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a3414031a621a940974061a5a6752173a07375a1a4714371703132a0))).map Grid.toRows)
private def box27686_10_gram819_run0 : Option (Grid 12) := box27686_10_gram819_run0Rows.map Grid.ofRows
private theorem box27686_10_gram819_run0_eq : (box27686_10_gram818_left.bind (run row27686Orientation.signs 32 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a27382735273917321735371a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a3414031a621a940974061a5a6752173a07375a1a4714371703132a0)) = box27686_10_gram819_run0 := by decide +kernel

private def box27686_10_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram819_run0.bind (run row27686Orientation.signs 32 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a273827352739173))).map Grid.toRows)
private def box27686_10_gram819_run32 : Option (Grid 12) := box27686_10_gram819_run32Rows.map Grid.ofRows
private theorem box27686_10_gram819_run32_eq : (box27686_10_gram819_run0.bind (run row27686Orientation.signs 32 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a273827352739173)) = box27686_10_gram819_run32 := by decide +kernel

private def box27686_10_gram819_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram819_run32.bind (run row27686Orientation.signs 14 0x9562967197619261762192a09670a940974060a996b852b661a5b2a3))).map Grid.toRows)
private def box27686_10_gram819_run64 : Option (Grid 12) := box27686_10_gram819_run64Rows.map Grid.ofRows
private theorem box27686_10_gram819_run64_eq : (box27686_10_gram819_run32.bind (run row27686Orientation.signs 14 0x9562967197619261762192a09670a940974060a996b852b661a5b2a3)) = box27686_10_gram819_run64 := by decide +kernel

private theorem box27686_10_gram819_run : box27686_10_gram818_left.bind (run row27686Orientation.signs 78 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a27382735273917321735371a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a3414031a621a940974061a5a6752173a07375a1a4714371703132a0) = box27686_10_gram819_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a27382735273917321735371a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a3414031a621a940974061a5a6752173a07375a1a4714371703132a0 box27686_10_gram819_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a273827352739173 box27686_10_gram819_run32_eq (box27686_10_gram819_run64_eq))

def box27686_10_gram819 : Tree 12 := .close 78 0x9562967197619261762192a09670a940974060a996b852b661a5b2a390a3ba839873b5739573a2735273217376a26052a651a0515031a621862132a09740b7a8b39861a5a67575a390a387938193b78397839873a27382735273917321735371a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a3414031a621a940974061a5a6752173a07375a1a4714371703132a0
private theorem box27686_10_gram819_checked : box27686_10_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram819_run (by decide +kernel)

private def box27686_10_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram818_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a390a387939873a2732173a65363525371a051503132a0a940974075a390a3a983a273527363725371a051a34140313270a940a073507375a1a471537143717031))).map Grid.toRows)
private def box27686_10_gram820_run0 : Option (Grid 12) := box27686_10_gram820_run0Rows.map Grid.ofRows
private theorem box27686_10_gram820_run0_eq : (box27686_10_gram818_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a390a387939873a2732173a65363525371a051503132a0a940974075a390a3a983a273527363725371a051a34140313270a940a073507375a1a471537143717031)) = box27686_10_gram820_run0 := by decide +kernel

private def box27686_10_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram820_run0.bind (run row27686Orientation.signs 25 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a3))).map Grid.toRows)
private def box27686_10_gram820_run32 : Option (Grid 12) := box27686_10_gram820_run32Rows.map Grid.ofRows
private theorem box27686_10_gram820_run32_eq : (box27686_10_gram820_run0.bind (run row27686Orientation.signs 25 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a3)) = box27686_10_gram820_run32 := by decide +kernel

private theorem box27686_10_gram820_run : box27686_10_gram818_right.bind (run row27686Orientation.signs 57 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a390a387939873a2732173a65363525371a051503132a0a940974075a390a3a983a273527363725371a051a34140313270a940a073507375a1a471537143717031) = box27686_10_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a390a387939873a2732173a65363525371a051503132a0a940974075a390a3a983a273527363725371a051a34140313270a940a073507375a1a471537143717031 box27686_10_gram820_run0_eq (box27686_10_gram820_run32_eq)

def box27686_10_gram820 : Tree 12 := .close 57 0x86b996b898b698739671862176219740914061a590a3827391738173217376a24031a62132a0a940974043a761a5a67587a390a387939873a2732173a65363525371a051503132a0a940974075a390a3a983a273527363725371a051a34140313270a940a073507375a1a471537143717031
private theorem box27686_10_gram820_checked : box27686_10_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram818_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram820_run (by decide +kernel)

def box27686_10_gram818 : Tree 12 := .split 25 0xa273a34132a0984043a78493a27332a098408493a27380738471a341403132a084a743a797a387a375a3a273a471a051a341 1 7 (-100724403282856) box27686_10_gram819 box27686_10_gram820
private theorem box27686_10_gram818_checked : box27686_10_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram817_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram818_run box27686_10_gram818_left_eq box27686_10_gram818_right_eq box27686_10_gram819_checked box27686_10_gram820_checked

private def box27686_10_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram817_right.bind (run row27686Orientation.signs 32 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a3a2735371a341a031403132a084a743a787a375a3a983a273a471a051a341))).map Grid.toRows)
private def box27686_10_gram821_run0 : Option (Grid 12) := box27686_10_gram821_run0Rows.map Grid.ofRows
private theorem box27686_10_gram821_run0_eq : (box27686_10_gram817_right.bind (run row27686Orientation.signs 32 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a3a2735371a341a031403132a084a743a787a375a3a983a273a471a051a341)) = box27686_10_gram821_run0 := by decide +kernel

private def box27686_10_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram821_run0.bind (run row27686Orientation.signs 32 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a3))).map Grid.toRows)
private def box27686_10_gram821_run32 : Option (Grid 12) := box27686_10_gram821_run32Rows.map Grid.ofRows
private theorem box27686_10_gram821_run32_eq : (box27686_10_gram821_run0.bind (run row27686Orientation.signs 32 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a3)) = box27686_10_gram821_run32 := by decide +kernel

private def box27686_10_gram821_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram821_run32.bind (run row27686Orientation.signs 20 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273))).map Grid.toRows)
private def box27686_10_gram821_run64 : Option (Grid 12) := box27686_10_gram821_run64Rows.map Grid.ofRows
private theorem box27686_10_gram821_run64_eq : (box27686_10_gram821_run32.bind (run row27686Orientation.signs 20 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273)) = box27686_10_gram821_run64 := by decide +kernel

private theorem box27686_10_gram821_run : box27686_10_gram817_right.bind (run row27686Orientation.signs 84 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a3a2735371a341a031403132a084a743a787a375a3a983a273a471a051a341) = box27686_10_gram821_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a3a2735371a341a031403132a084a743a787a375a3a983a273a471a051a341 box27686_10_gram821_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a3 box27686_10_gram821_run32_eq (box27686_10_gram821_run64_eq))

def box27686_10_gram821 : Tree 12 := .close 84 0x61909160961060a996b898b661a590a36052a651a621862196a086b996b861a59873a27382735273217391436052a621862196a032a0a9409740914061a5a67587a375a381a390a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a3a2735371a341a031403132a084a743a787a375a3a983a273a471a051a341
private theorem box27686_10_gram821_checked : box27686_10_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram817_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram821_run (by decide +kernel)

def box27686_10_gram817 : Tree 12 := .split 2 0x32707031 1 10 (170787988178713) box27686_10_gram818 box27686_10_gram821
private theorem box27686_10_gram817_checked : box27686_10_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram816_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram817_run box27686_10_gram817_left_eq box27686_10_gram817_right_eq box27686_10_gram818_checked box27686_10_gram821_checked

private def box27686_10_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram816_right.bind (run row27686Orientation.signs 25 0x43a78493a27332a09840a27380735371a341403132a0a27332a084a743a797a387a375a3a273a34132a0a273637143717031))).map Grid.toRows)
private def box27686_10_gram822_run0 : Option (Grid 12) := box27686_10_gram822_run0Rows.map Grid.ofRows
private theorem box27686_10_gram822_run0_eq : (box27686_10_gram816_right.bind (run row27686Orientation.signs 25 0x43a78493a27332a09840a27380735371a341403132a0a27332a084a743a797a387a375a3a273a34132a0a273637143717031)) = box27686_10_gram822_run0 := by decide +kernel

private theorem box27686_10_gram822_run : box27686_10_gram816_right.bind (run row27686Orientation.signs 25 0x43a78493a27332a09840a27380735371a341403132a0a27332a084a743a797a387a375a3a273a34132a0a273637143717031) = box27686_10_gram822_run0 :=
  box27686_10_gram822_run0_eq

private def box27686_10_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram822_run0 0 0 1 10 (170787988178713) false).map Grid.toRows)
private def box27686_10_gram822_left : Option (Grid 12) := box27686_10_gram822_leftRows.map Grid.ofRows
private theorem box27686_10_gram822_left_eq : splitChild? row27686Orientation.signs box27686_10_gram822_run0 0 0 1 10 (170787988178713) false = box27686_10_gram822_left := by decide +kernel

private def box27686_10_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram822_run0 0 0 1 10 (170787988178713) true).map Grid.toRows)
private def box27686_10_gram822_right : Option (Grid 12) := box27686_10_gram822_rightRows.map Grid.ofRows
private theorem box27686_10_gram822_right_eq : splitChild? row27686Orientation.signs box27686_10_gram822_run0 0 0 1 10 (170787988178713) true = box27686_10_gram822_right := by decide +kernel

private def box27686_10_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram822_left.bind (run row27686Orientation.signs 32 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a94043a761a5a67587a3a2732173a65363525371a051a341503132a043a775a3a273527363725371a34132a0984084a743a775a3a983a27382a1a471a051a34132a0))).map Grid.toRows)
private def box27686_10_gram823_run0 : Option (Grid 12) := box27686_10_gram823_run0Rows.map Grid.ofRows
private theorem box27686_10_gram823_run0_eq : (box27686_10_gram822_left.bind (run row27686Orientation.signs 32 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a94043a761a5a67587a3a2732173a65363525371a051a341503132a043a775a3a273527363725371a34132a0984084a743a775a3a983a27382a1a471a051a34132a0)) = box27686_10_gram823_run0 := by decide +kernel

private def box27686_10_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram823_run0.bind (run row27686Orientation.signs 32 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a940))).map Grid.toRows)
private def box27686_10_gram823_run32 : Option (Grid 12) := box27686_10_gram823_run32Rows.map Grid.ofRows
private theorem box27686_10_gram823_run32_eq : (box27686_10_gram823_run0.bind (run row27686Orientation.signs 32 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a940)) = box27686_10_gram823_run32 := by decide +kernel

private def box27686_10_gram823_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram823_run32.bind (run row27686Orientation.signs 8 0x529696a5a965a693957395629671a651))).map Grid.toRows)
private def box27686_10_gram823_run64 : Option (Grid 12) := box27686_10_gram823_run64Rows.map Grid.ofRows
private theorem box27686_10_gram823_run64_eq : (box27686_10_gram823_run32.bind (run row27686Orientation.signs 8 0x529696a5a965a693957395629671a651)) = box27686_10_gram823_run64 := by decide +kernel

private theorem box27686_10_gram823_run : box27686_10_gram822_left.bind (run row27686Orientation.signs 72 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a94043a761a5a67587a3a2732173a65363525371a051a341503132a043a775a3a273527363725371a34132a0984084a743a775a3a983a27382a1a471a051a34132a0) = box27686_10_gram823_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a94043a761a5a67587a3a2732173a65363525371a051a341503132a043a775a3a273527363725371a34132a0984084a743a775a3a983a27382a1a471a051a34132a0 box27686_10_gram823_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a940 box27686_10_gram823_run32_eq (box27686_10_gram823_run64_eq))

def box27686_10_gram823 : Tree 12 := .close 72 0x529696a5a965a693957395629671a6517621632192a0a9409740914096b861a575a392a390a3a9839873527391732173a651a621862132a0a940974061a590a3a2738273217376a24031a62132a0a94043a761a5a67587a3a2732173a65363525371a051a341503132a043a775a3a273527363725371a34132a0984084a743a775a3a983a27382a1a471a051a34132a0
private theorem box27686_10_gram823_checked : box27686_10_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram822_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram823_run (by decide +kernel)

private def box27686_10_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram822_right.bind (run row27686Orientation.signs 32 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a3a273527363725371a341a031403132a0984084a743a775a3a273a471a051a34132a0))).map Grid.toRows)
private def box27686_10_gram824_run0 : Option (Grid 12) := box27686_10_gram824_run0Rows.map Grid.ofRows
private theorem box27686_10_gram824_run0_eq : (box27686_10_gram822_right.bind (run row27686Orientation.signs 32 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a3a273527363725371a341a031403132a0984084a743a775a3a273a471a051a34132a0)) = box27686_10_gram824_run0 := by decide +kernel

private def box27686_10_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram824_run0.bind (run row27686Orientation.signs 32 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273))).map Grid.toRows)
private def box27686_10_gram824_run32 : Option (Grid 12) := box27686_10_gram824_run32Rows.map Grid.ofRows
private theorem box27686_10_gram824_run32_eq : (box27686_10_gram824_run0.bind (run row27686Orientation.signs 32 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273)) = box27686_10_gram824_run32 := by decide +kernel

private def box27686_10_gram824_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram824_run32.bind (run row27686Orientation.signs 2 0x81628691))).map Grid.toRows)
private def box27686_10_gram824_run64 : Option (Grid 12) := box27686_10_gram824_run64Rows.map Grid.ofRows
private theorem box27686_10_gram824_run64_eq : (box27686_10_gram824_run32.bind (run row27686Orientation.signs 2 0x81628691)) = box27686_10_gram824_run64 := by decide +kernel

private theorem box27686_10_gram824_run : box27686_10_gram822_right.bind (run row27686Orientation.signs 66 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a3a273527363725371a341a031403132a0984084a743a775a3a273a471a051a34132a0) = box27686_10_gram824_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a3a273527363725371a341a031403132a0984084a743a775a3a273a471a051a34132a0 box27686_10_gram824_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273 box27686_10_gram824_run32_eq (box27686_10_gram824_run64_eq))

def box27686_10_gram824 : Tree 12 := .close 66 0x816286919681986182618621914086b996b898b661a596a3987382732173914363524031a621862196a032a0a940974043a761a5a67587a375a381a390a370a3a983a273827352732173a653635260525371a341a031403132a0a94043a787a375a3a273527363725371a341a031403132a0984084a743a775a3a273a471a051a34132a0
private theorem box27686_10_gram824_checked : box27686_10_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram822_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram824_run (by decide +kernel)

def box27686_10_gram822 : Tree 12 := .split 25 0x43a78493a27332a09840a27380735371a341403132a0a27332a084a743a797a387a375a3a273a34132a0a273637143717031 1 10 (170787988178713) box27686_10_gram823 box27686_10_gram824
private theorem box27686_10_gram822_checked : box27686_10_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram816_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram822_run box27686_10_gram822_left_eq box27686_10_gram822_right_eq box27686_10_gram823_checked box27686_10_gram824_checked

def box27686_10_gram816 : Tree 12 := .split 10 0x98a3a9409230a0519541a3415073a47143717031 3 7 (25494626666839) box27686_10_gram817 box27686_10_gram822
private theorem box27686_10_gram816_checked : box27686_10_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram815_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram816_run box27686_10_gram816_left_eq box27686_10_gram816_right_eq box27686_10_gram817_checked box27686_10_gram822_checked

private def box27686_10_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram815_right.bind (run row27686Orientation.signs 5 0x9230a34187a1a4714371))).map Grid.toRows)
private def box27686_10_gram825_run0 : Option (Grid 12) := box27686_10_gram825_run0Rows.map Grid.ofRows
private theorem box27686_10_gram825_run0_eq : (box27686_10_gram815_right.bind (run row27686Orientation.signs 5 0x9230a34187a1a4714371)) = box27686_10_gram825_run0 := by decide +kernel

private theorem box27686_10_gram825_run : box27686_10_gram815_right.bind (run row27686Orientation.signs 5 0x9230a34187a1a4714371) = box27686_10_gram825_run0 :=
  box27686_10_gram825_run0_eq

private def box27686_10_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram825_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram825_left : Option (Grid 12) := box27686_10_gram825_leftRows.map Grid.ofRows
private theorem box27686_10_gram825_left_eq : splitChild? row27686Orientation.signs box27686_10_gram825_run0 0 0 3 7 (25494626666839) false = box27686_10_gram825_left := by decide +kernel

private def box27686_10_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram825_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram825_right : Option (Grid 12) := box27686_10_gram825_rightRows.map Grid.ofRows
private theorem box27686_10_gram825_right_eq : splitChild? row27686Orientation.signs box27686_10_gram825_run0 0 0 3 7 (25494626666839) true = box27686_10_gram825_right := by decide +kernel

private def box27686_10_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram825_left.bind (run row27686Orientation.signs 24 0xa27382a132a0a2735273217332a084a787a375a3a27363725371a341a031403132a043a7a273a073a341327043717031))).map Grid.toRows)
private def box27686_10_gram826_run0 : Option (Grid 12) := box27686_10_gram826_run0Rows.map Grid.ofRows
private theorem box27686_10_gram826_run0_eq : (box27686_10_gram825_left.bind (run row27686Orientation.signs 24 0xa27382a132a0a2735273217332a084a787a375a3a27363725371a341a031403132a043a7a273a073a341327043717031)) = box27686_10_gram826_run0 := by decide +kernel

private theorem box27686_10_gram826_run : box27686_10_gram825_left.bind (run row27686Orientation.signs 24 0xa27382a132a0a2735273217332a084a787a375a3a27363725371a341a031403132a043a7a273a073a341327043717031) = box27686_10_gram826_run0 :=
  box27686_10_gram826_run0_eq

private def box27686_10_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram826_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram826_left : Option (Grid 12) := box27686_10_gram826_leftRows.map Grid.ofRows
private theorem box27686_10_gram826_left_eq : splitChild? row27686Orientation.signs box27686_10_gram826_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram826_left := by decide +kernel

private def box27686_10_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram826_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram826_right : Option (Grid 12) := box27686_10_gram826_rightRows.map Grid.ofRows
private theorem box27686_10_gram826_right_eq : splitChild? row27686Orientation.signs box27686_10_gram826_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram826_right := by decide +kernel

private def box27686_10_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram826_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a375a392a390a3a27382732173a073914376a2a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031))).map Grid.toRows)
private def box27686_10_gram827_run0 : Option (Grid 12) := box27686_10_gram827_run0Rows.map Grid.ofRows
private theorem box27686_10_gram827_run0_eq : (box27686_10_gram826_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a375a392a390a3a27382732173a073914376a2a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031)) = box27686_10_gram827_run0 := by decide +kernel

private def box27686_10_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram827_run0.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a3))).map Grid.toRows)
private def box27686_10_gram827_run32 : Option (Grid 12) := box27686_10_gram827_run32Rows.map Grid.ofRows
private theorem box27686_10_gram827_run32_eq : (box27686_10_gram827_run0.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a3)) = box27686_10_gram827_run32 := by decide +kernel

private def box27686_10_gram827_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram827_run32.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_10_gram827_run64 : Option (Grid 12) := box27686_10_gram827_run64Rows.map Grid.ofRows
private theorem box27686_10_gram827_run64_eq : (box27686_10_gram827_run32.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_10_gram827_run64 := by decide +kernel

private theorem box27686_10_gram827_run : box27686_10_gram826_left.bind (run row27686Orientation.signs 66 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a375a392a390a3a27382732173a073914376a2a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031) = box27686_10_gram827_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a375a392a390a3a27382732173a073914376a2a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031 box27686_10_gram827_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a3 box27686_10_gram827_run32_eq (box27686_10_gram827_run64_eq))

def box27686_10_gram827 : Tree 12 := .close 66 0x96b898b698739671862176219740914086b996b861a5a67575a390a39873827321739143769282a1967153714031a621862132a0a9409740914043a761a5a67597a387a375a392a390a3a27382732173a073914376a2a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031
private theorem box27686_10_gram827_checked : box27686_10_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram826_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram827_run (by decide +kernel)

private def box27686_10_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram826_right.bind (run row27686Orientation.signs 32 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a675957475a392a390a3a27352736052a471547153719741a341a0315031403132a0a940914043a775a352a3a2735273a173a07350739143a471a3716371537143717031))).map Grid.toRows)
private def box27686_10_gram828_run0 : Option (Grid 12) := box27686_10_gram828_run0Rows.map Grid.ofRows
private theorem box27686_10_gram828_run0_eq : (box27686_10_gram826_right.bind (run row27686Orientation.signs 32 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a675957475a392a390a3a27352736052a471547153719741a341a0315031403132a0a940914043a775a352a3a2735273a173a07350739143a471a3716371537143717031)) = box27686_10_gram828_run0 := by decide +kernel

private def box27686_10_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram828_run0.bind (run row27686Orientation.signs 23 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a6759574))).map Grid.toRows)
private def box27686_10_gram828_run32 : Option (Grid 12) := box27686_10_gram828_run32Rows.map Grid.ofRows
private theorem box27686_10_gram828_run32_eq : (box27686_10_gram828_run0.bind (run row27686Orientation.signs 23 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a6759574)) = box27686_10_gram828_run32 := by decide +kernel

private theorem box27686_10_gram828_run : box27686_10_gram826_right.bind (run row27686Orientation.signs 55 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a675957475a392a390a3a27352736052a471547153719741a341a0315031403132a0a940914043a775a352a3a2735273a173a07350739143a471a3716371537143717031) = box27686_10_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a675957475a392a390a3a27352736052a471547153719741a341a0315031403132a0a940914043a775a352a3a2735273a173a07350739143a471a3716371537143717031 box27686_10_gram828_run0_eq (box27686_10_gram828_run32_eq)

def box27686_10_gram828 : Tree 12 := .close 55 0x76a5a6957695a9659574a693a953975395629652635295715471973196a092a032a0a940974095409140a675957475a392a390a3a27352736052a471547153719741a341a0315031403132a0a940914043a775a352a3a2735273a173a07350739143a471a3716371537143717031
private theorem box27686_10_gram828_checked : box27686_10_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram826_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram828_run (by decide +kernel)

def box27686_10_gram826 : Tree 12 := .split 24 0xa27382a132a0a2735273217332a084a787a375a3a27363725371a341a031403132a043a7a273a073a341327043717031 1 7 (-77369874984236) box27686_10_gram827 box27686_10_gram828
private theorem box27686_10_gram826_checked : box27686_10_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram826_run box27686_10_gram826_left_eq box27686_10_gram826_right_eq box27686_10_gram827_checked box27686_10_gram828_checked

private def box27686_10_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram825_right.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273403132a043a787a375a3a273a0737031))).map Grid.toRows)
private def box27686_10_gram829_run0 : Option (Grid 12) := box27686_10_gram829_run0Rows.map Grid.ofRows
private theorem box27686_10_gram829_run0_eq : (box27686_10_gram825_right.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273403132a043a787a375a3a273a0737031)) = box27686_10_gram829_run0 := by decide +kernel

private theorem box27686_10_gram829_run : box27686_10_gram825_right.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273403132a043a787a375a3a273a0737031) = box27686_10_gram829_run0 :=
  box27686_10_gram829_run0_eq

private def box27686_10_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram829_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram829_left : Option (Grid 12) := box27686_10_gram829_leftRows.map Grid.ofRows
private theorem box27686_10_gram829_left_eq : splitChild? row27686Orientation.signs box27686_10_gram829_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram829_left := by decide +kernel

private def box27686_10_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram829_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram829_right : Option (Grid 12) := box27686_10_gram829_rightRows.map Grid.ofRows
private theorem box27686_10_gram829_right_eq : splitChild? row27686Orientation.signs box27686_10_gram829_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram829_right := by decide +kernel

private def box27686_10_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram829_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a761a5a675a65363525371a051a341503143a797a375a390a3a27352732173a07363725371a34140313270a940984084a775a3a07380735073a471537143717031))).map Grid.toRows)
private def box27686_10_gram830_run0 : Option (Grid 12) := box27686_10_gram830_run0Rows.map Grid.ofRows
private theorem box27686_10_gram830_run0_eq : (box27686_10_gram829_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a761a5a675a65363525371a051a341503143a797a375a390a3a27352732173a07363725371a34140313270a940984084a775a3a07380735073a471537143717031)) = box27686_10_gram830_run0 := by decide +kernel

private def box27686_10_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram830_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a7))).map Grid.toRows)
private def box27686_10_gram830_run32 : Option (Grid 12) := box27686_10_gram830_run32Rows.map Grid.ofRows
private theorem box27686_10_gram830_run32_eq : (box27686_10_gram830_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a7)) = box27686_10_gram830_run32 := by decide +kernel

private def box27686_10_gram830_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram830_run32.bind (run row27686Orientation.signs 19 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a097409140))).map Grid.toRows)
private def box27686_10_gram830_run64 : Option (Grid 12) := box27686_10_gram830_run64Rows.map Grid.ofRows
private theorem box27686_10_gram830_run64_eq : (box27686_10_gram830_run32.bind (run row27686Orientation.signs 19 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a097409140)) = box27686_10_gram830_run64 := by decide +kernel

private theorem box27686_10_gram830_run : box27686_10_gram829_left.bind (run row27686Orientation.signs 83 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a761a5a675a65363525371a051a341503143a797a375a390a3a27352732173a07363725371a34140313270a940984084a775a3a07380735073a471537143717031) = box27686_10_gram830_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a761a5a675a65363525371a051a341503143a797a375a390a3a27352732173a07363725371a34140313270a940984084a775a3a07380735073a471537143717031 box27686_10_gram830_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a7 box27686_10_gram830_run32_eq (box27686_10_gram830_run64_eq))

def box27686_10_gram830 : Tree 12 := .close 83 0x8691862186b996b898b661a5819398738273217396718261a651a6218621762132a09740914086b961a582a390a381939873a2738273217376929671a62132a0a9409740914061a5a67587a375a392a390a3a2732173a073914376a24031a62132a0a94043a761a5a675a65363525371a051a341503143a797a375a390a3a27352732173a07363725371a34140313270a940984084a775a3a07380735073a471537143717031
private theorem box27686_10_gram830_checked : box27686_10_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram830_run (by decide +kernel)

private def box27686_10_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram829_right.bind (run row27686Orientation.signs 32 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a2736052a051a3415031403132a0a94084a743a7a273527321735073a07287a1a471a371537143717031))).map Grid.toRows)
private def box27686_10_gram831_run0 : Option (Grid 12) := box27686_10_gram831_run0Rows.map Grid.ofRows
private theorem box27686_10_gram831_run0_eq : (box27686_10_gram829_right.bind (run row27686Orientation.signs 32 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a2736052a051a3415031403132a0a94084a743a7a273527321735073a07287a1a471a371537143717031)) = box27686_10_gram831_run0 := by decide +kernel

private def box27686_10_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram831_run0.bind (run row27686Orientation.signs 32 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a9409840))).map Grid.toRows)
private def box27686_10_gram831_run32 : Option (Grid 12) := box27686_10_gram831_run32Rows.map Grid.ofRows
private theorem box27686_10_gram831_run32_eq : (box27686_10_gram831_run0.bind (run row27686Orientation.signs 32 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a9409840)) = box27686_10_gram831_run32 := by decide +kernel

private def box27686_10_gram831_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram831_run32.bind (run row27686Orientation.signs 4 0x96b898b696759873))).map Grid.toRows)
private def box27686_10_gram831_run64 : Option (Grid 12) := box27686_10_gram831_run64Rows.map Grid.ofRows
private theorem box27686_10_gram831_run64_eq : (box27686_10_gram831_run32.bind (run row27686Orientation.signs 4 0x96b898b696759873)) = box27686_10_gram831_run64 := by decide +kernel

private theorem box27686_10_gram831_run : box27686_10_gram829_right.bind (run row27686Orientation.signs 68 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a2736052a051a3415031403132a0a94084a743a7a273527321735073a07287a1a471a371537143717031) = box27686_10_gram831_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a2736052a051a3415031403132a0a94084a743a7a273527321735073a07287a1a471a371537143717031 box27686_10_gram831_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a9409840 box27686_10_gram831_run32_eq (box27686_10_gram831_run64_eq))

def box27686_10_gram831 : Tree 12 := .close 68 0x96b898b696759873975395629671957197318621762192a0a94097409140617575a392a390a3a273827352738173217391437692956282a153719731403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a2736052a051a3415031403132a0a94084a743a7a273527321735073a07287a1a471a371537143717031
private theorem box27686_10_gram831_checked : box27686_10_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram829_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram831_run (by decide +kernel)

def box27686_10_gram829 : Tree 12 := .split 12 0x32a0a27332a0a273403132a043a787a375a3a273a0737031 1 7 (-77369874984236) box27686_10_gram830 box27686_10_gram831
private theorem box27686_10_gram829_checked : box27686_10_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram825_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram829_run box27686_10_gram829_left_eq box27686_10_gram829_right_eq box27686_10_gram830_checked box27686_10_gram831_checked

def box27686_10_gram825 : Tree 12 := .split 5 0x9230a34187a1a4714371 3 7 (25494626666839) box27686_10_gram826 box27686_10_gram829
private theorem box27686_10_gram825_checked : box27686_10_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram815_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram825_run box27686_10_gram825_left_eq box27686_10_gram825_right_eq box27686_10_gram826_checked box27686_10_gram829_checked

def box27686_10_gram815 : Tree 12 := .split 1 0xa931 1 7 (-89047139133546) box27686_10_gram816 box27686_10_gram825
private theorem box27686_10_gram815_checked : box27686_10_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram814_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram815_run box27686_10_gram815_left_eq box27686_10_gram815_right_eq box27686_10_gram816_checked box27686_10_gram825_checked

private def box27686_10_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram814_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram832_run0 : Option (Grid 12) := box27686_10_gram832_run0Rows.map Grid.ofRows
private theorem box27686_10_gram832_run0_eq : (box27686_10_gram814_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram832_run0 := by decide +kernel

private theorem box27686_10_gram832_run : box27686_10_gram814_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram832_run0 :=
  box27686_10_gram832_run0_eq

def box27686_10_gram832 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram832_checked : box27686_10_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram814_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram832_run (by decide +kernel)

def box27686_10_gram814 : Tree 12 := .split 2 0x437575a3 1 10 (182465252328023) box27686_10_gram815 box27686_10_gram832
theorem box27686_10_gram814_checked : box27686_10_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram813_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram814_run box27686_10_gram814_left_eq box27686_10_gram814_right_eq box27686_10_gram815_checked box27686_10_gram832_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
