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
private def box27686_30_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram948_left.bind (run row27686Orientation.signs 6 0x973140319143a37143717031))).map Grid.toRows)
private def box27686_30_gram949_run0 : Option (Grid 12) := box27686_30_gram949_run0Rows.map Grid.ofRows
private theorem box27686_30_gram949_run0_eq : (box27686_30_gram948_left.bind (run row27686Orientation.signs 6 0x973140319143a37143717031)) = box27686_30_gram949_run0 := by decide +kernel

private theorem box27686_30_gram949_run : box27686_30_gram948_left.bind (run row27686Orientation.signs 6 0x973140319143a37143717031) = box27686_30_gram949_run0 :=
  box27686_30_gram949_run0_eq

private def box27686_30_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram949_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram949_left : Option (Grid 12) := box27686_30_gram949_leftRows.map Grid.ofRows
private theorem box27686_30_gram949_left_eq : splitChild? row27686Orientation.signs box27686_30_gram949_run0 0 0 1 10 (130499680364681) false = box27686_30_gram949_left := by decide +kernel

private def box27686_30_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram949_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram949_right : Option (Grid 12) := box27686_30_gram949_rightRows.map Grid.ofRows
private theorem box27686_30_gram949_right_eq : splitChild? row27686Orientation.signs box27686_30_gram949_run0 0 0 1 10 (130499680364681) true = box27686_30_gram949_right := by decide +kernel

private def box27686_30_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram949_left.bind (run row27686Orientation.signs 27 0x8741b3989873a940974090a3a05170515031a94087a38493a983a0735073987184715371a3419740914084a787a375a1a471a371a341))).map Grid.toRows)
private def box27686_30_gram950_run0 : Option (Grid 12) := box27686_30_gram950_run0Rows.map Grid.ofRows
private theorem box27686_30_gram950_run0_eq : (box27686_30_gram949_left.bind (run row27686Orientation.signs 27 0x8741b3989873a940974090a3a05170515031a94087a38493a983a0735073987184715371a3419740914084a787a375a1a471a371a341)) = box27686_30_gram950_run0 := by decide +kernel

private theorem box27686_30_gram950_run : box27686_30_gram949_left.bind (run row27686Orientation.signs 27 0x8741b3989873a940974090a3a05170515031a94087a38493a983a0735073987184715371a3419740914084a787a375a1a471a371a341) = box27686_30_gram950_run0 :=
  box27686_30_gram950_run0_eq

private def box27686_30_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram950_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram950_left : Option (Grid 12) := box27686_30_gram950_leftRows.map Grid.ofRows
private theorem box27686_30_gram950_left_eq : splitChild? row27686Orientation.signs box27686_30_gram950_run0 0 0 3 7 (15942756206754) false = box27686_30_gram950_left := by decide +kernel

private def box27686_30_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram950_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram950_right : Option (Grid 12) := box27686_30_gram950_rightRows.map Grid.ofRows
private theorem box27686_30_gram950_right_eq : splitChild? row27686Orientation.signs box27686_30_gram950_run0 0 0 3 7 (15942756206754) true = box27686_30_gram950_right := by decide +kernel

private def box27686_30_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram950_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b7a8b398b198b265917498a387a3b2a39783b573a2735273ba81b7818741a3413270a940b398b198b794917498a397a387a390a38493b193a9838173a0739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram951_run0 : Option (Grid 12) := box27686_30_gram951_run0Rows.map Grid.ofRows
private theorem box27686_30_gram951_run0_eq : (box27686_30_gram950_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b7a8b398b198b265917498a387a3b2a39783b573a2735273ba81b7818741a3413270a940b398b198b794917498a397a387a390a38493b193a9838173a0739143a371537143717031)) = box27686_30_gram951_run0 := by decide +kernel

private def box27686_30_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram951_run0.bind (run row27686Orientation.signs 10 0x52b6b265b573b273b732b781b7a8b398b198b265))).map Grid.toRows)
private def box27686_30_gram951_run32 : Option (Grid 12) := box27686_30_gram951_run32Rows.map Grid.ofRows
private theorem box27686_30_gram951_run32_eq : (box27686_30_gram951_run0.bind (run row27686Orientation.signs 10 0x52b6b265b573b273b732b781b7a8b398b198b265)) = box27686_30_gram951_run32 := by decide +kernel

private theorem box27686_30_gram951_run : box27686_30_gram950_left.bind (run row27686Orientation.signs 42 0x52b6b265b573b273b732b781b7a8b398b198b265917498a387a3b2a39783b573a2735273ba81b7818741a3413270a940b398b198b794917498a397a387a390a38493b193a9838173a0739143a371537143717031) = box27686_30_gram951_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b265b573b273b732b781b7a8b398b198b265917498a387a3b2a39783b573a2735273ba81b7818741a3413270a940b398b198b794917498a397a387a390a38493b193a9838173a0739143a371537143717031 box27686_30_gram951_run0_eq (box27686_30_gram951_run32_eq)

def box27686_30_gram951 : Tree 12 := .close 42 0x52b6b265b573b273b732b781b7a8b398b198b265917498a387a3b2a39783b573a2735273ba81b7818741a3413270a940b398b198b794917498a397a387a390a38493b193a9838173a0739143a371537143717031
private theorem box27686_30_gram951_checked : box27686_30_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram950_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram951_run (by decide +kernel)

private def box27686_30_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram950_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b265b7a3b2a3b7939783b573a2735273ba81b78187413270b398b198b794917498a397a387a38493b193a98381739143a37143717031))).map Grid.toRows)
private def box27686_30_gram952_run0 : Option (Grid 12) := box27686_30_gram952_run0Rows.map Grid.ofRows
private theorem box27686_30_gram952_run0_eq : (box27686_30_gram950_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b265b7a3b2a3b7939783b573a2735273ba81b78187413270b398b198b794917498a397a387a38493b193a98381739143a37143717031)) = box27686_30_gram952_run0 := by decide +kernel

private theorem box27686_30_gram952_run : box27686_30_gram950_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b265b7a3b2a3b7939783b573a2735273ba81b78187413270b398b198b794917498a397a387a38493b193a98381739143a37143717031) = box27686_30_gram952_run0 :=
  box27686_30_gram952_run0_eq

def box27686_30_gram952 : Tree 12 := .close 32 0x52b6b265b573b273b732b265b7a3b2a3b7939783b573a2735273ba81b78187413270b398b198b794917498a397a387a38493b193a98381739143a37143717031
private theorem box27686_30_gram952_checked : box27686_30_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram950_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram952_run (by decide +kernel)

def box27686_30_gram950 : Tree 12 := .split 27 0x8741b3989873a940974090a3a05170515031a94087a38493a983a0735073987184715371a3419740914084a787a375a1a471a371a341 3 7 (15942756206754) box27686_30_gram951 box27686_30_gram952
private theorem box27686_30_gram950_checked : box27686_30_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram949_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram950_run box27686_30_gram950_left_eq box27686_30_gram950_right_eq box27686_30_gram951_checked box27686_30_gram952_checked

private def box27686_30_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram949_right.bind (run row27686Orientation.signs 12 0x98408493984080738471a34184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_30_gram953_run0 : Option (Grid 12) := box27686_30_gram953_run0Rows.map Grid.ofRows
private theorem box27686_30_gram953_run0_eq : (box27686_30_gram949_right.bind (run row27686Orientation.signs 12 0x98408493984080738471a34184a787a387a175a1a471a341)) = box27686_30_gram953_run0 := by decide +kernel

private theorem box27686_30_gram953_run : box27686_30_gram949_right.bind (run row27686Orientation.signs 12 0x98408493984080738471a34184a787a387a175a1a471a341) = box27686_30_gram953_run0 :=
  box27686_30_gram953_run0_eq

private def box27686_30_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram953_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram953_left : Option (Grid 12) := box27686_30_gram953_leftRows.map Grid.ofRows
private theorem box27686_30_gram953_left_eq : splitChild? row27686Orientation.signs box27686_30_gram953_run0 0 0 3 7 (15942756206754) false = box27686_30_gram953_left := by decide +kernel

private def box27686_30_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram953_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram953_right : Option (Grid 12) := box27686_30_gram953_rightRows.map Grid.ofRows
private theorem box27686_30_gram953_right_eq : splitChild? row27686Orientation.signs box27686_30_gram953_run0 0 0 3 7 (15942756206754) true = box27686_30_gram953_right := by decide +kernel

private def box27686_30_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram953_left.bind (run row27686Orientation.signs 20 0x6320879382736052a9409740879398735273a073a341503140313270974087a3a371537143717031))).map Grid.toRows)
private def box27686_30_gram954_run0 : Option (Grid 12) := box27686_30_gram954_run0Rows.map Grid.ofRows
private theorem box27686_30_gram954_run0_eq : (box27686_30_gram953_left.bind (run row27686Orientation.signs 20 0x6320879382736052a9409740879398735273a073a341503140313270974087a3a371537143717031)) = box27686_30_gram954_run0 := by decide +kernel

private theorem box27686_30_gram954_run : box27686_30_gram953_left.bind (run row27686Orientation.signs 20 0x6320879382736052a9409740879398735273a073a341503140313270974087a3a371537143717031) = box27686_30_gram954_run0 :=
  box27686_30_gram954_run0_eq

private def box27686_30_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram954_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram954_left : Option (Grid 12) := box27686_30_gram954_leftRows.map Grid.ofRows
private theorem box27686_30_gram954_left_eq : splitChild? row27686Orientation.signs box27686_30_gram954_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram954_left := by decide +kernel

private def box27686_30_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram954_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram954_right : Option (Grid 12) := box27686_30_gram954_rightRows.map Grid.ofRows
private theorem box27686_30_gram954_right_eq : splitChild? row27686Orientation.signs box27686_30_gram954_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram954_right := by decide +kernel

private def box27686_30_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram954_left.bind (run row27686Orientation.signs 32 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741a341862192a082703270a940974084a761a597a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram955_run0 : Option (Grid 12) := box27686_30_gram955_run0Rows.map Grid.ofRows
private theorem box27686_30_gram955_run0_eq : (box27686_30_gram954_left.bind (run row27686Orientation.signs 32 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741a341862192a082703270a940974084a761a597a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a3716371537143717031)) = box27686_30_gram955_run0 := by decide +kernel

private def box27686_30_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram955_run0.bind (run row27686Orientation.signs 22 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741))).map Grid.toRows)
private def box27686_30_gram955_run32 : Option (Grid 12) := box27686_30_gram955_run32Rows.map Grid.ofRows
private theorem box27686_30_gram955_run32_eq : (box27686_30_gram955_run0.bind (run row27686Orientation.signs 22 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741)) = box27686_30_gram955_run32 := by decide +kernel

private theorem box27686_30_gram955_run : box27686_30_gram954_left.bind (run row27686Orientation.signs 54 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741a341862192a082703270a940974084a761a597a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a3716371537143717031) = box27686_30_gram955_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741a341862192a082703270a940974084a761a597a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a3716371537143717031 box27686_30_gram955_run0_eq (box27686_30_gram955_run32_eq)

def box27686_30_gram955 : Tree 12 := .close 54 0x8062605260818261503186b996b861a598a39873967382735273817321738073a65376926352967153718741a341862192a082703270a940974084a761a597a387a392a390a380a38493a983a273527381732173a0738073a6537653635275a1a471a3716371537143717031
private theorem box27686_30_gram955_checked : box27686_30_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram955_run (by decide +kernel)

private def box27686_30_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram954_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873a2738273527381732173a653635253718741a34196703270a940974084a7a67587a390a38493a98352738173a0737653635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram956_run0 : Option (Grid 12) := box27686_30_gram956_run0Rows.map Grid.ofRows
private theorem box27686_30_gram956_run0_eq : (box27686_30_gram954_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873a2738273527381732173a653635253718741a34196703270a940974084a7a67587a390a38493a98352738173a0737653635275a1a471a3716371537143717031)) = box27686_30_gram956_run0 := by decide +kernel

private def box27686_30_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram956_run0.bind (run row27686Orientation.signs 18 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873))).map Grid.toRows)
private def box27686_30_gram956_run32 : Option (Grid 12) := box27686_30_gram956_run32Rows.map Grid.ofRows
private theorem box27686_30_gram956_run32_eq : (box27686_30_gram956_run0.bind (run row27686Orientation.signs 18 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873)) = box27686_30_gram956_run32 := by decide +kernel

private theorem box27686_30_gram956_run : box27686_30_gram954_right.bind (run row27686Orientation.signs 50 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873a2738273527381732173a653635253718741a34196703270a940974084a7a67587a390a38493a98352738173a0737653635275a1a471a3716371537143717031) = box27686_30_gram956_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873a2738273527381732173a653635253718741a34196703270a940974084a7a67587a390a38493a98352738173a0737653635275a1a471a3716371537143717031 box27686_30_gram956_run0_eq (box27686_30_gram956_run32_eq)

def box27686_30_gram956 : Tree 12 := .close 50 0x218661a5216582a3a2738173a382618282618741a621862186b961a587a396a382a39873a2738273527381732173a653635253718741a34196703270a940974084a7a67587a390a38493a98352738173a0737653635275a1a471a3716371537143717031
private theorem box27686_30_gram956_checked : box27686_30_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram954_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram956_run (by decide +kernel)

def box27686_30_gram954 : Tree 12 := .split 20 0x6320879382736052a9409740879398735273a073a341503140313270974087a3a371537143717031 1 7 (-91626854615042) box27686_30_gram955 box27686_30_gram956
private theorem box27686_30_gram954_checked : box27686_30_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram953_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram954_run box27686_30_gram954_left_eq box27686_30_gram954_right_eq box27686_30_gram955_checked box27686_30_gram956_checked

private def box27686_30_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram953_right.bind (run row27686Orientation.signs 14 0xb39887939873a94097404031327087a3a0736372a371437170313270))).map Grid.toRows)
private def box27686_30_gram957_run0 : Option (Grid 12) := box27686_30_gram957_run0Rows.map Grid.ofRows
private theorem box27686_30_gram957_run0_eq : (box27686_30_gram953_right.bind (run row27686Orientation.signs 14 0xb39887939873a94097404031327087a3a0736372a371437170313270)) = box27686_30_gram957_run0 := by decide +kernel

private theorem box27686_30_gram957_run : box27686_30_gram953_right.bind (run row27686Orientation.signs 14 0xb39887939873a94097404031327087a3a0736372a371437170313270) = box27686_30_gram957_run0 :=
  box27686_30_gram957_run0_eq

private def box27686_30_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram957_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram957_left : Option (Grid 12) := box27686_30_gram957_leftRows.map Grid.ofRows
private theorem box27686_30_gram957_left_eq : splitChild? row27686Orientation.signs box27686_30_gram957_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram957_left := by decide +kernel

private def box27686_30_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram957_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram957_right : Option (Grid 12) := box27686_30_gram957_rightRows.map Grid.ofRows
private theorem box27686_30_gram957_right_eq : splitChild? row27686Orientation.signs box27686_30_gram957_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram957_right := by decide +kernel

private def box27686_30_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram957_left.bind (run row27686Orientation.signs 32 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692967263529571857153718741a34192a03270a940974084a7b79497a387a392a390a38493a983a273527381732173a073914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram958_run0 : Option (Grid 12) := box27686_30_gram958_run0Rows.map Grid.ofRows
private theorem box27686_30_gram958_run0_eq : (box27686_30_gram957_left.bind (run row27686Orientation.signs 32 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692967263529571857153718741a34192a03270a940974084a7b79497a387a392a390a38493a983a273527381732173a073914375a1a471a3716371537143717031)) = box27686_30_gram958_run0 := by decide +kernel

private def box27686_30_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram958_run0.bind (run row27686Orientation.signs 21 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692))).map Grid.toRows)
private def box27686_30_gram958_run32 : Option (Grid 12) := box27686_30_gram958_run32Rows.map Grid.ofRows
private theorem box27686_30_gram958_run32_eq : (box27686_30_gram958_run0.bind (run row27686Orientation.signs 21 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692)) = box27686_30_gram958_run32 := by decide +kernel

private theorem box27686_30_gram958_run : box27686_30_gram957_left.bind (run row27686Orientation.signs 53 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692967263529571857153718741a34192a03270a940974084a7b79497a387a392a390a38493a983a273527381732173a073914375a1a471a3716371537143717031) = box27686_30_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692967263529571857153718741a34192a03270a940974084a7b79497a387a392a390a38493a983a273527381732173a073914375a1a471a3716371537143717031 box27686_30_gram958_run0_eq (box27686_30_gram958_run32_eq)

def box27686_30_gram958 : Tree 12 := .close 53 0x87328261875186b985b996b895b8b59896a561a598a398738673b5739573857382738173a653b7927692967263529571857153718741a34192a03270a940974084a7b79497a387a392a390a38493a983a273527381732173a073914375a1a471a3716371537143717031
private theorem box27686_30_gram958_checked : box27686_30_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram958_run (by decide +kernel)

private def box27686_30_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram957_right.bind (run row27686Orientation.signs 28 0x21656182826186b961a596a398738273527381732173a653635253713270a9409740a67587a390a3a983527375a1a471a371637153717031))).map Grid.toRows)
private def box27686_30_gram959_run0 : Option (Grid 12) := box27686_30_gram959_run0Rows.map Grid.ofRows
private theorem box27686_30_gram959_run0_eq : (box27686_30_gram957_right.bind (run row27686Orientation.signs 28 0x21656182826186b961a596a398738273527381732173a653635253713270a9409740a67587a390a3a983527375a1a471a371637153717031)) = box27686_30_gram959_run0 := by decide +kernel

private theorem box27686_30_gram959_run : box27686_30_gram957_right.bind (run row27686Orientation.signs 28 0x21656182826186b961a596a398738273527381732173a653635253713270a9409740a67587a390a3a983527375a1a471a371637153717031) = box27686_30_gram959_run0 :=
  box27686_30_gram959_run0_eq

def box27686_30_gram959 : Tree 12 := .close 28 0x21656182826186b961a596a398738273527381732173a653635253713270a9409740a67587a390a3a983527375a1a471a371637153717031
private theorem box27686_30_gram959_checked : box27686_30_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram959_run (by decide +kernel)

def box27686_30_gram957 : Tree 12 := .split 14 0xb39887939873a94097404031327087a3a0736372a371437170313270 1 7 (-91626854615042) box27686_30_gram958 box27686_30_gram959
private theorem box27686_30_gram957_checked : box27686_30_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram953_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram957_run box27686_30_gram957_left_eq box27686_30_gram957_right_eq box27686_30_gram958_checked box27686_30_gram959_checked

def box27686_30_gram953 : Tree 12 := .split 12 0x98408493984080738471a34184a787a387a175a1a471a341 3 7 (15942756206754) box27686_30_gram954 box27686_30_gram957
private theorem box27686_30_gram953_checked : box27686_30_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram949_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram953_run box27686_30_gram953_left_eq box27686_30_gram953_right_eq box27686_30_gram954_checked box27686_30_gram957_checked

def box27686_30_gram949 : Tree 12 := .split 6 0x973140319143a37143717031 1 10 (130499680364681) box27686_30_gram950 box27686_30_gram953
theorem box27686_30_gram949_checked : box27686_30_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram948_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram949_run box27686_30_gram949_left_eq box27686_30_gram949_right_eq box27686_30_gram950_checked box27686_30_gram953_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
