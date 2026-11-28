module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram719_run : box27686_31_gram718_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram718_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram718_left

private def box27686_31_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram718_left 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram719_left : Option (Grid 12) := box27686_31_gram719_leftRows.map Grid.ofRows
private theorem box27686_31_gram719_left_eq : splitChild? row27686Orientation.signs box27686_31_gram718_left 0 0 1 7 (-108857933793625) false = box27686_31_gram719_left := by decide +kernel

private def box27686_31_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram718_left 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram719_right : Option (Grid 12) := box27686_31_gram719_rightRows.map Grid.ofRows
private theorem box27686_31_gram719_right_eq : splitChild? row27686Orientation.signs box27686_31_gram718_left 0 0 1 7 (-108857933793625) true = box27686_31_gram719_right := by decide +kernel

private def box27686_31_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram719_left.bind (run row27686Orientation.signs 18 0x8091849398408493917380739871847184314031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram720_run0 : Option (Grid 12) := box27686_31_gram720_run0Rows.map Grid.ofRows
private theorem box27686_31_gram720_run0_eq : (box27686_31_gram719_left.bind (run row27686Orientation.signs 18 0x8091849398408493917380739871847184314031974087a3a073a471a371437197417031)) = box27686_31_gram720_run0 := by decide +kernel

private theorem box27686_31_gram720_run : box27686_31_gram719_left.bind (run row27686Orientation.signs 18 0x8091849398408493917380739871847184314031974087a3a073a471a371437197417031) = box27686_31_gram720_run0 :=
  box27686_31_gram720_run0_eq

private def box27686_31_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram720_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram720_left : Option (Grid 12) := box27686_31_gram720_leftRows.map Grid.ofRows
private theorem box27686_31_gram720_left_eq : splitChild? row27686Orientation.signs box27686_31_gram720_run0 0 0 1 10 (130764448847996) false = box27686_31_gram720_left := by decide +kernel

private def box27686_31_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram720_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram720_right : Option (Grid 12) := box27686_31_gram720_rightRows.map Grid.ofRows
private theorem box27686_31_gram720_right_eq : splitChild? row27686Orientation.signs box27686_31_gram720_run0 0 0 1 10 (130764448847996) true = box27686_31_gram720_right := by decide +kernel

private def box27686_31_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram720_left.bind (run row27686Orientation.signs 32 0xb7a8ba81b198b78381738793b193987391739740b3a9b398987370515031a94087a390a3a9835371a341a0415041a9409840974080a375a154a1a471a371a341a041))).map Grid.toRows)
private def box27686_31_gram721_run0 : Option (Grid 12) := box27686_31_gram721_run0Rows.map Grid.ofRows
private theorem box27686_31_gram721_run0_eq : (box27686_31_gram720_left.bind (run row27686Orientation.signs 32 0xb7a8ba81b198b78381738793b193987391739740b3a9b398987370515031a94087a390a3a9835371a341a0415041a9409840974080a375a154a1a471a371a341a041)) = box27686_31_gram721_run0 := by decide +kernel

private def box27686_31_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram721_run0.bind (run row27686Orientation.signs 1 0xb7a8))).map Grid.toRows)
private def box27686_31_gram721_run32 : Option (Grid 12) := box27686_31_gram721_run32Rows.map Grid.ofRows
private theorem box27686_31_gram721_run32_eq : (box27686_31_gram721_run0.bind (run row27686Orientation.signs 1 0xb7a8)) = box27686_31_gram721_run32 := by decide +kernel

private theorem box27686_31_gram721_run : box27686_31_gram720_left.bind (run row27686Orientation.signs 33 0xb7a8ba81b198b78381738793b193987391739740b3a9b398987370515031a94087a390a3a9835371a341a0415041a9409840974080a375a154a1a471a371a341a041) = box27686_31_gram721_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb7a8ba81b198b78381738793b193987391739740b3a9b398987370515031a94087a390a3a9835371a341a0415041a9409840974080a375a154a1a471a371a341a041 box27686_31_gram721_run0_eq (box27686_31_gram721_run32_eq)

private def box27686_31_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram721_run32 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram721_left : Option (Grid 12) := box27686_31_gram721_leftRows.map Grid.ofRows
private theorem box27686_31_gram721_left_eq : splitChild? row27686Orientation.signs box27686_31_gram721_run32 0 0 3 7 (-18770738986534) false = box27686_31_gram721_left := by decide +kernel

private def box27686_31_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram721_run32 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram721_right : Option (Grid 12) := box27686_31_gram721_rightRows.map Grid.ofRows
private theorem box27686_31_gram721_right_eq : splitChild? row27686Orientation.signs box27686_31_gram721_run32 0 0 3 7 (-18770738986534) true = box27686_31_gram721_right := by decide +kernel

private def box27686_31_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram721_left.bind (run row27686Orientation.signs 31 0x845185b995b89873b57395738573b732b781857132709740b3a9b7a8b198b265917497a387a387938493a9839873b57352738173a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram722_run0 : Option (Grid 12) := box27686_31_gram722_run0Rows.map Grid.ofRows
private theorem box27686_31_gram722_run0_eq : (box27686_31_gram721_left.bind (run row27686Orientation.signs 31 0x845185b995b89873b57395738573b732b781857132709740b3a9b7a8b198b265917497a387a387938493a9839873b57352738173a3715371437170313270)) = box27686_31_gram722_run0 := by decide +kernel

private theorem box27686_31_gram722_run : box27686_31_gram721_left.bind (run row27686Orientation.signs 31 0x845185b995b89873b57395738573b732b781857132709740b3a9b7a8b198b265917497a387a387938493a9839873b57352738173a3715371437170313270) = box27686_31_gram722_run0 :=
  box27686_31_gram722_run0_eq

def box27686_31_gram722 : Tree 12 := .close 31 0x845185b995b89873b57395738573b732b781857132709740b3a9b7a8b198b265917497a387a387938493a9839873b57352738173a3715371437170313270
private theorem box27686_31_gram722_checked : box27686_31_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram722_run (by decide +kernel)

private def box27686_31_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram721_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b753b7a8b3988793b7839873b573ba819740b198917497a387a3a9839873a37170313270))).map Grid.toRows)
private def box27686_31_gram723_run0 : Option (Grid 12) := box27686_31_gram723_run0Rows.map Grid.ofRows
private theorem box27686_31_gram723_run0_eq : (box27686_31_gram721_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b753b7a8b3988793b7839873b573ba819740b198917497a387a3a9839873a37170313270)) = box27686_31_gram723_run0 := by decide +kernel

private theorem box27686_31_gram723_run : box27686_31_gram721_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b753b7a8b3988793b7839873b573ba819740b198917497a387a3a9839873a37170313270) = box27686_31_gram723_run0 :=
  box27686_31_gram723_run0_eq

def box27686_31_gram723 : Tree 12 := .close 23 0x52b6b265b573b2735273b753b7a8b3988793b7839873b573ba819740b198917497a387a3a9839873a37170313270
private theorem box27686_31_gram723_checked : box27686_31_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram723_run (by decide +kernel)

def box27686_31_gram721 : Tree 12 := .split 33 0xb7a8ba81b198b78381738793b193987391739740b3a9b398987370515031a94087a390a3a9835371a341a0415041a9409840974080a375a154a1a471a371a341a041 3 7 (-18770738986534) box27686_31_gram722 box27686_31_gram723
private theorem box27686_31_gram721_checked : box27686_31_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram720_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram721_run box27686_31_gram721_left_eq box27686_31_gram721_right_eq box27686_31_gram722_checked box27686_31_gram723_checked

private def box27686_31_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram720_right.bind (run row27686Orientation.signs 5 0x984080a375a1a471a041))).map Grid.toRows)
private def box27686_31_gram724_run0 : Option (Grid 12) := box27686_31_gram724_run0Rows.map Grid.ofRows
private theorem box27686_31_gram724_run0_eq : (box27686_31_gram720_right.bind (run row27686Orientation.signs 5 0x984080a375a1a471a041)) = box27686_31_gram724_run0 := by decide +kernel

private theorem box27686_31_gram724_run : box27686_31_gram720_right.bind (run row27686Orientation.signs 5 0x984080a375a1a471a041) = box27686_31_gram724_run0 :=
  box27686_31_gram724_run0_eq

private def box27686_31_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram724_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram724_left : Option (Grid 12) := box27686_31_gram724_leftRows.map Grid.ofRows
private theorem box27686_31_gram724_left_eq : splitChild? row27686Orientation.signs box27686_31_gram724_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram724_left := by decide +kernel

private def box27686_31_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram724_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram724_right : Option (Grid 12) := box27686_31_gram724_rightRows.map Grid.ofRows
private theorem box27686_31_gram724_right_eq : splitChild? row27686Orientation.signs box27686_31_gram724_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram724_right := by decide +kernel

private def box27686_31_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram724_left.bind (run row27686Orientation.signs 24 0xa940b7a8ba81b198b1939083987391738173807397406320b39887939873a04140313270974087a39073a37143717031))).map Grid.toRows)
private def box27686_31_gram725_run0 : Option (Grid 12) := box27686_31_gram725_run0Rows.map Grid.ofRows
private theorem box27686_31_gram725_run0_eq : (box27686_31_gram724_left.bind (run row27686Orientation.signs 24 0xa940b7a8ba81b198b1939083987391738173807397406320b39887939873a04140313270974087a39073a37143717031)) = box27686_31_gram725_run0 := by decide +kernel

private theorem box27686_31_gram725_run : box27686_31_gram724_left.bind (run row27686Orientation.signs 24 0xa940b7a8ba81b198b1939083987391738173807397406320b39887939873a04140313270974087a39073a37143717031) = box27686_31_gram725_run0 :=
  box27686_31_gram725_run0_eq

private def box27686_31_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram725_run0 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram725_left : Option (Grid 12) := box27686_31_gram725_leftRows.map Grid.ofRows
private theorem box27686_31_gram725_left_eq : splitChild? row27686Orientation.signs box27686_31_gram725_run0 0 0 1 7 (-114460207341170) false = box27686_31_gram725_left := by decide +kernel

private def box27686_31_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram725_run0 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram725_right : Option (Grid 12) := box27686_31_gram725_rightRows.map Grid.ofRows
private theorem box27686_31_gram725_right_eq : splitChild? row27686Orientation.signs box27686_31_gram725_run0 0 0 1 7 (-114460207341170) true = box27686_31_gram725_right := by decide +kernel

private def box27686_31_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram725_left.bind (run row27686Orientation.signs 32 0x53b9b5a9a9b895b8b3a8ba98b37585a49873b5738573ba32b73295718471547153713270a9409740b3a9b7a8b265917497a387a390a38493a983b573a2735273a07375a1b781a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram726_run0 : Option (Grid 12) := box27686_31_gram726_run0Rows.map Grid.ofRows
private theorem box27686_31_gram726_run0_eq : (box27686_31_gram725_left.bind (run row27686Orientation.signs 32 0x53b9b5a9a9b895b8b3a8ba98b37585a49873b5738573ba32b73295718471547153713270a9409740b3a9b7a8b265917497a387a390a38493a983b573a2735273a07375a1b781a471a371537143717031)) = box27686_31_gram726_run0 := by decide +kernel

private def box27686_31_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram726_run0.bind (run row27686Orientation.signs 8 0x53b9b5a9a9b895b8b3a8ba98b37585a4))).map Grid.toRows)
private def box27686_31_gram726_run32 : Option (Grid 12) := box27686_31_gram726_run32Rows.map Grid.ofRows
private theorem box27686_31_gram726_run32_eq : (box27686_31_gram726_run0.bind (run row27686Orientation.signs 8 0x53b9b5a9a9b895b8b3a8ba98b37585a4)) = box27686_31_gram726_run32 := by decide +kernel

private theorem box27686_31_gram726_run : box27686_31_gram725_left.bind (run row27686Orientation.signs 40 0x53b9b5a9a9b895b8b3a8ba98b37585a49873b5738573ba32b73295718471547153713270a9409740b3a9b7a8b265917497a387a390a38493a983b573a2735273a07375a1b781a471a371537143717031) = box27686_31_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x53b9b5a9a9b895b8b3a8ba98b37585a49873b5738573ba32b73295718471547153713270a9409740b3a9b7a8b265917497a387a390a38493a983b573a2735273a07375a1b781a471a371537143717031 box27686_31_gram726_run0_eq (box27686_31_gram726_run32_eq)

def box27686_31_gram726 : Tree 12 := .close 40 0x53b9b5a9a9b895b8b3a8ba98b37585a49873b5738573ba32b73295718471547153713270a9409740b3a9b7a8b265917497a387a390a38493a983b573a2735273a07375a1b781a471a371537143717031
private theorem box27686_31_gram726_checked : box27686_31_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram726_run (by decide +kernel)

private def box27686_31_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram725_right.bind (run row27686Orientation.signs 32 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173217350736072b3526052b73285715371a041503140313270a9409740b7a8b1a5b26587a390a3a983b5735273a073765375a1b781a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram727_run0 : Option (Grid 12) := box27686_31_gram727_run0Rows.map Grid.ofRows
private theorem box27686_31_gram727_run0_eq : (box27686_31_gram725_right.bind (run row27686Orientation.signs 32 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173217350736072b3526052b73285715371a041503140313270a9409740b7a8b1a5b26587a390a3a983b5735273a073765375a1b781a471a3716371537143717031)) = box27686_31_gram727_run0 := by decide +kernel

private def box27686_31_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram727_run0.bind (run row27686Orientation.signs 30 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173))).map Grid.toRows)
private def box27686_31_gram727_run32 : Option (Grid 12) := box27686_31_gram727_run32Rows.map Grid.ofRows
private theorem box27686_31_gram727_run32_eq : (box27686_31_gram727_run0.bind (run row27686Orientation.signs 30 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173)) = box27686_31_gram727_run32 := by decide +kernel

private theorem box27686_31_gram727_run : box27686_31_gram725_right.bind (run row27686Orientation.signs 62 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173217350736072b3526052b73285715371a041503140313270a9409740b7a8b1a5b26587a390a3a983b5735273a073765375a1b781a471a3716371537143717031) = box27686_31_gram727_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173217350736072b3526052b73285715371a041503140313270a9409740b7a8b1a5b26587a390a3a983b5735273a073765375a1b781a471a3716371537143717031 box27686_31_gram727_run0_eq (box27686_31_gram727_run32_eq)

def box27686_31_gram727 : Tree 12 := .close 62 0xb253b5625281b571b790974085b995b8b7a8b2a8b0a8b398b198b375b175b265b06590a3ba93b79387939873b57395738573a2738273527391738173217350736072b3526052b73285715371a041503140313270a9409740b7a8b1a5b26587a390a3a983b5735273a073765375a1b781a471a3716371537143717031
private theorem box27686_31_gram727_checked : box27686_31_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram727_run (by decide +kernel)

def box27686_31_gram725 : Tree 12 := .split 24 0xa940b7a8ba81b198b1939083987391738173807397406320b39887939873a04140313270974087a39073a37143717031 1 7 (-114460207341170) box27686_31_gram726 box27686_31_gram727
private theorem box27686_31_gram725_checked : box27686_31_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram725_run box27686_31_gram725_left_eq box27686_31_gram725_right_eq box27686_31_gram726_checked box27686_31_gram727_checked

private def box27686_31_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram724_right.bind (run row27686Orientation.signs 7 0xb783a940b398987387a38793a371))).map Grid.toRows)
private def box27686_31_gram728_run0 : Option (Grid 12) := box27686_31_gram728_run0Rows.map Grid.ofRows
private theorem box27686_31_gram728_run0_eq : (box27686_31_gram724_right.bind (run row27686Orientation.signs 7 0xb783a940b398987387a38793a371)) = box27686_31_gram728_run0 := by decide +kernel

private theorem box27686_31_gram728_run : box27686_31_gram724_right.bind (run row27686Orientation.signs 7 0xb783a940b398987387a38793a371) = box27686_31_gram728_run0 :=
  box27686_31_gram728_run0_eq

private def box27686_31_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram728_run0 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram728_left : Option (Grid 12) := box27686_31_gram728_leftRows.map Grid.ofRows
private theorem box27686_31_gram728_left_eq : splitChild? row27686Orientation.signs box27686_31_gram728_run0 0 0 1 7 (-114460207341170) false = box27686_31_gram728_left := by decide +kernel

private def box27686_31_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram728_run0 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram728_right : Option (Grid 12) := box27686_31_gram728_rightRows.map Grid.ofRows
private theorem box27686_31_gram728_right_eq : splitChild? row27686Orientation.signs box27686_31_gram728_run0 0 0 1 7 (-114460207341170) true = box27686_31_gram728_right := by decide +kernel

private def box27686_31_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram728_left.bind (run row27686Orientation.signs 16 0x93a8a9839873a341a490a9409740a09487a390a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram729_run0 : Option (Grid 12) := box27686_31_gram729_run0Rows.map Grid.ofRows
private theorem box27686_31_gram729_run0_eq : (box27686_31_gram728_left.bind (run row27686Orientation.signs 16 0x93a8a9839873a341a490a9409740a09487a390a3a983a073a471a37143717031)) = box27686_31_gram729_run0 := by decide +kernel

private theorem box27686_31_gram729_run : box27686_31_gram728_left.bind (run row27686Orientation.signs 16 0x93a8a9839873a341a490a9409740a09487a390a3a983a073a471a37143717031) = box27686_31_gram729_run0 :=
  box27686_31_gram729_run0_eq

def box27686_31_gram729 : Tree 12 := .close 16 0x93a8a9839873a341a490a9409740a09487a390a3a983a073a471a37143717031
private theorem box27686_31_gram729_checked : box27686_31_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram729_run (by decide +kernel)

private def box27686_31_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram728_right.bind (run row27686Orientation.signs 17 0x85b995b8b5989873b57395738573857153719740b79497a387a3a98375a1a3717031))).map Grid.toRows)
private def box27686_31_gram730_run0 : Option (Grid 12) := box27686_31_gram730_run0Rows.map Grid.ofRows
private theorem box27686_31_gram730_run0_eq : (box27686_31_gram728_right.bind (run row27686Orientation.signs 17 0x85b995b8b5989873b57395738573857153719740b79497a387a3a98375a1a3717031)) = box27686_31_gram730_run0 := by decide +kernel

private theorem box27686_31_gram730_run : box27686_31_gram728_right.bind (run row27686Orientation.signs 17 0x85b995b8b5989873b57395738573857153719740b79497a387a3a98375a1a3717031) = box27686_31_gram730_run0 :=
  box27686_31_gram730_run0_eq

def box27686_31_gram730 : Tree 12 := .close 17 0x85b995b8b5989873b57395738573857153719740b79497a387a3a98375a1a3717031
private theorem box27686_31_gram730_checked : box27686_31_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram730_run (by decide +kernel)

def box27686_31_gram728 : Tree 12 := .split 7 0xb783a940b398987387a38793a371 1 7 (-114460207341170) box27686_31_gram729 box27686_31_gram730
private theorem box27686_31_gram728_checked : box27686_31_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram724_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram728_run box27686_31_gram728_left_eq box27686_31_gram728_right_eq box27686_31_gram729_checked box27686_31_gram730_checked

def box27686_31_gram724 : Tree 12 := .split 5 0x984080a375a1a471a041 3 7 (-18770738986534) box27686_31_gram725 box27686_31_gram728
private theorem box27686_31_gram724_checked : box27686_31_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram720_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram724_run box27686_31_gram724_left_eq box27686_31_gram724_right_eq box27686_31_gram725_checked box27686_31_gram728_checked

def box27686_31_gram720 : Tree 12 := .split 18 0x8091849398408493917380739871847184314031974087a3a073a471a371437197417031 1 10 (130764448847996) box27686_31_gram721 box27686_31_gram724
private theorem box27686_31_gram720_checked : box27686_31_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram720_run box27686_31_gram720_left_eq box27686_31_gram720_right_eq box27686_31_gram721_checked box27686_31_gram724_checked

private def box27686_31_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram719_right.bind (run row27686Orientation.signs 5 0x98314031a07391434371))).map Grid.toRows)
private def box27686_31_gram731_run0 : Option (Grid 12) := box27686_31_gram731_run0Rows.map Grid.ofRows
private theorem box27686_31_gram731_run0_eq : (box27686_31_gram719_right.bind (run row27686Orientation.signs 5 0x98314031a07391434371)) = box27686_31_gram731_run0 := by decide +kernel

private theorem box27686_31_gram731_run : box27686_31_gram719_right.bind (run row27686Orientation.signs 5 0x98314031a07391434371) = box27686_31_gram731_run0 :=
  box27686_31_gram731_run0_eq

private def box27686_31_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram731_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram731_left : Option (Grid 12) := box27686_31_gram731_leftRows.map Grid.ofRows
private theorem box27686_31_gram731_left_eq : splitChild? row27686Orientation.signs box27686_31_gram731_run0 0 0 1 10 (130764448847996) false = box27686_31_gram731_left := by decide +kernel

private def box27686_31_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram731_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram731_right : Option (Grid 12) := box27686_31_gram731_rightRows.map Grid.ofRows
private theorem box27686_31_gram731_right_eq : splitChild? row27686Orientation.signs box27686_31_gram731_run0 0 0 1 10 (130764448847996) true = box27686_31_gram731_right := by decide +kernel

private def box27686_31_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram731_left.bind (run row27686Orientation.signs 26 0x97a38793a9839840974097a390a384938073705150415031a940984080738471547153717051a04187a38493a98375a1a471a371))).map Grid.toRows)
private def box27686_31_gram732_run0 : Option (Grid 12) := box27686_31_gram732_run0Rows.map Grid.ofRows
private theorem box27686_31_gram732_run0_eq : (box27686_31_gram731_left.bind (run row27686Orientation.signs 26 0x97a38793a9839840974097a390a384938073705150415031a940984080738471547153717051a04187a38493a98375a1a471a371)) = box27686_31_gram732_run0 := by decide +kernel

private theorem box27686_31_gram732_run : box27686_31_gram731_left.bind (run row27686Orientation.signs 26 0x97a38793a9839840974097a390a384938073705150415031a940984080738471547153717051a04187a38493a98375a1a471a371) = box27686_31_gram732_run0 :=
  box27686_31_gram732_run0_eq

private def box27686_31_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram732_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram732_left : Option (Grid 12) := box27686_31_gram732_leftRows.map Grid.ofRows
private theorem box27686_31_gram732_left_eq : splitChild? row27686Orientation.signs box27686_31_gram732_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram732_left := by decide +kernel

private def box27686_31_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram732_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram732_right : Option (Grid 12) := box27686_31_gram732_rightRows.map Grid.ofRows
private theorem box27686_31_gram732_right_eq : splitChild? row27686Orientation.signs box27686_31_gram732_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram732_right := by decide +kernel

private def box27686_31_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram732_left.bind (run row27686Orientation.signs 32 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81b7816320b398b1988793b193987391738173605292a0a9409740b39892a387939873a2735273a0415031403132709740b79497a387a3a983a371537143717031))).map Grid.toRows)
private def box27686_31_gram733_run0 : Option (Grid 12) := box27686_31_gram733_run0Rows.map Grid.ofRows
private theorem box27686_31_gram733_run0_eq : (box27686_31_gram732_left.bind (run row27686Orientation.signs 32 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81b7816320b398b1988793b193987391738173605292a0a9409740b39892a387939873a2735273a0415031403132709740b79497a387a3a983a371537143717031)) = box27686_31_gram733_run0 := by decide +kernel

private def box27686_31_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram733_run0.bind (run row27686Orientation.signs 27 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81))).map Grid.toRows)
private def box27686_31_gram733_run32 : Option (Grid 12) := box27686_31_gram733_run32Rows.map Grid.ofRows
private theorem box27686_31_gram733_run32_eq : (box27686_31_gram733_run0.bind (run row27686Orientation.signs 27 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81)) = box27686_31_gram733_run32 := by decide +kernel

private theorem box27686_31_gram733_run : box27686_31_gram732_left.bind (run row27686Orientation.signs 59 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81b7816320b398b1988793b193987391738173605292a0a9409740b39892a387939873a2735273a0415031403132709740b79497a387a3a983a371537143717031) = box27686_31_gram733_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81b7816320b398b1988793b193987391738173605292a0a9409740b39892a387939873a2735273a0415031403132709740b79497a387a3a983a371537143717031 box27686_31_gram733_run0_eq (box27686_31_gram733_run32_eq)

def box27686_31_gram733 : Tree 12 := .close 59 0x71656173763263b9b3a8b37596a3ba93b793b783a65363b9b375b573b73296a1a620b265b573b792b7a861a5b265b573a6536352ba81b7816320b398b1988793b193987391738173605292a0a9409740b39892a387939873a2735273a0415031403132709740b79497a387a3a983a371537143717031
private theorem box27686_31_gram733_checked : box27686_31_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram732_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram733_run (by decide +kernel)

private def box27686_31_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram732_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81b781b398b1988793b1939873527391738173217332709740b398b79492a3879397839873a273705192a03270a940974087a390a3a9839873a2735073a3717031))).map Grid.toRows)
private def box27686_31_gram734_run0 : Option (Grid 12) := box27686_31_gram734_run0Rows.map Grid.ofRows
private theorem box27686_31_gram734_run0_eq : (box27686_31_gram732_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81b781b398b1988793b1939873527391738173217332709740b398b79492a3879397839873a273705192a03270a940974087a390a3a9839873a2735073a3717031)) = box27686_31_gram734_run0 := by decide +kernel

private def box27686_31_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram734_run0.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81))).map Grid.toRows)
private def box27686_31_gram734_run32 : Option (Grid 12) := box27686_31_gram734_run32Rows.map Grid.ofRows
private theorem box27686_31_gram734_run32_eq : (box27686_31_gram734_run0.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81)) = box27686_31_gram734_run32 := by decide +kernel

private theorem box27686_31_gram734_run : box27686_31_gram732_right.bind (run row27686Orientation.signs 59 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81b781b398b1988793b1939873527391738173217332709740b398b79492a3879397839873a273705192a03270a940974087a390a3a9839873a2735073a3717031) = box27686_31_gram734_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81b781b398b1988793b1939873527391738173217332709740b398b79492a3879397839873a273705192a03270a940974087a390a3a9839873a2735073a3717031 box27686_31_gram734_run0_eq (box27686_31_gram734_run32_eq)

def box27686_31_gram734 : Tree 12 := .close 59 0xb265b573b273b753b562b732b781b281b375b175b265b573b173b352b732b7a8b265b573b792b352ba32b7a8b265b57382738173ba81b781b398b1988793b1939873527391738173217332709740b398b79492a3879397839873a273705192a03270a940974087a390a3a9839873a2735073a3717031
private theorem box27686_31_gram734_checked : box27686_31_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram732_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram734_run (by decide +kernel)

def box27686_31_gram732 : Tree 12 := .split 26 0x97a38793a9839840974097a390a384938073705150415031a940984080738471547153717051a04187a38493a98375a1a471a371 3 7 (-18770738986534) box27686_31_gram733 box27686_31_gram734
private theorem box27686_31_gram732_checked : box27686_31_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram731_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram732_run box27686_31_gram732_left_eq box27686_31_gram732_right_eq box27686_31_gram733_checked box27686_31_gram734_checked

private def box27686_31_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram731_right.bind (run row27686Orientation.signs 12 0x9840804184939840847187a380a38493a341a04175a1a471))).map Grid.toRows)
private def box27686_31_gram735_run0 : Option (Grid 12) := box27686_31_gram735_run0Rows.map Grid.ofRows
private theorem box27686_31_gram735_run0_eq : (box27686_31_gram731_right.bind (run row27686Orientation.signs 12 0x9840804184939840847187a380a38493a341a04175a1a471)) = box27686_31_gram735_run0 := by decide +kernel

private theorem box27686_31_gram735_run : box27686_31_gram731_right.bind (run row27686Orientation.signs 12 0x9840804184939840847187a380a38493a341a04175a1a471) = box27686_31_gram735_run0 :=
  box27686_31_gram735_run0_eq

private def box27686_31_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram735_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram735_left : Option (Grid 12) := box27686_31_gram735_leftRows.map Grid.ofRows
private theorem box27686_31_gram735_left_eq : splitChild? row27686Orientation.signs box27686_31_gram735_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram735_left := by decide +kernel

private def box27686_31_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram735_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram735_right : Option (Grid 12) := box27686_31_gram735_rightRows.map Grid.ofRows
private theorem box27686_31_gram735_right_eq : splitChild? row27686Orientation.signs box27686_31_gram735_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram735_right := by decide +kernel

private def box27686_31_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram735_left.bind (run row27686Orientation.signs 18 0x6320b7836052b398879398735273503140313270a940974087a3a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram736_run0 : Option (Grid 12) := box27686_31_gram736_run0Rows.map Grid.ofRows
private theorem box27686_31_gram736_run0_eq : (box27686_31_gram735_left.bind (run row27686Orientation.signs 18 0x6320b7836052b398879398735273503140313270a940974087a3a3715371437197317031)) = box27686_31_gram736_run0 := by decide +kernel

private theorem box27686_31_gram736_run : box27686_31_gram735_left.bind (run row27686Orientation.signs 18 0x6320b7836052b398879398735273503140313270a940974087a3a3715371437197317031) = box27686_31_gram736_run0 :=
  box27686_31_gram736_run0_eq

private def box27686_31_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram736_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram736_left : Option (Grid 12) := box27686_31_gram736_leftRows.map Grid.ofRows
private theorem box27686_31_gram736_left_eq : splitChild? row27686Orientation.signs box27686_31_gram736_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram736_left := by decide +kernel

private def box27686_31_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram736_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram736_right : Option (Grid 12) := box27686_31_gram736_rightRows.map Grid.ofRows
private theorem box27686_31_gram736_right_eq : splitChild? row27686Orientation.signs box27686_31_gram736_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram736_right := by decide +kernel

private def box27686_31_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram736_left.bind (run row27686Orientation.signs 32 0x8573875353827532825185b995b6529698739673b5739573857382738173b792769263528571632192a09670a9409740b398b26592a390a387939873b573a2735273217376535371a041403132709740b79497a387a3a983635275a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram737_run0 : Option (Grid 12) := box27686_31_gram737_run0Rows.map Grid.ofRows
private theorem box27686_31_gram737_run0_eq : (box27686_31_gram736_left.bind (run row27686Orientation.signs 32 0x8573875353827532825185b995b6529698739673b5739573857382738173b792769263528571632192a09670a9409740b398b26592a390a387939873b573a2735273217376535371a041403132709740b79497a387a3a983635275a1a471a37143717031)) = box27686_31_gram737_run0 := by decide +kernel

private def box27686_31_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram737_run0.bind (run row27686Orientation.signs 18 0x8573875353827532825185b995b6529698739673b5739573857382738173b79276926352))).map Grid.toRows)
private def box27686_31_gram737_run32 : Option (Grid 12) := box27686_31_gram737_run32Rows.map Grid.ofRows
private theorem box27686_31_gram737_run32_eq : (box27686_31_gram737_run0.bind (run row27686Orientation.signs 18 0x8573875353827532825185b995b6529698739673b5739573857382738173b79276926352)) = box27686_31_gram737_run32 := by decide +kernel

private theorem box27686_31_gram737_run : box27686_31_gram736_left.bind (run row27686Orientation.signs 50 0x8573875353827532825185b995b6529698739673b5739573857382738173b792769263528571632192a09670a9409740b398b26592a390a387939873b573a2735273217376535371a041403132709740b79497a387a3a983635275a1a471a37143717031) = box27686_31_gram737_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8573875353827532825185b995b6529698739673b5739573857382738173b792769263528571632192a09670a9409740b398b26592a390a387939873b573a2735273217376535371a041403132709740b79497a387a3a983635275a1a471a37143717031 box27686_31_gram737_run0_eq (box27686_31_gram737_run32_eq)

def box27686_31_gram737 : Tree 12 := .close 50 0x8573875353827532825185b995b6529698739673b5739573857382738173b792769263528571632192a09670a9409740b398b26592a390a387939873b573a2735273217376535371a041403132709740b79497a387a3a983635275a1a471a37143717031
private theorem box27686_31_gram737_checked : box27686_31_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram737_run (by decide +kernel)

private def box27686_31_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram736_right.bind (run row27686Orientation.signs 32 0x926595749273527397539652753295b6529692a39673b57395737653635276325471537163219610b39861a5b7949873a273527391732173a6536352605250313270a940974087a390a3a9835273a07375a1a37153717031))).map Grid.toRows)
private def box27686_31_gram738_run0 : Option (Grid 12) := box27686_31_gram738_run0Rows.map Grid.ofRows
private theorem box27686_31_gram738_run0_eq : (box27686_31_gram736_right.bind (run row27686Orientation.signs 32 0x926595749273527397539652753295b6529692a39673b57395737653635276325471537163219610b39861a5b7949873a273527391732173a6536352605250313270a940974087a390a3a9835273a07375a1a37153717031)) = box27686_31_gram738_run0 := by decide +kernel

private def box27686_31_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram738_run0.bind (run row27686Orientation.signs 12 0x926595749273527397539652753295b6529692a39673b573))).map Grid.toRows)
private def box27686_31_gram738_run32 : Option (Grid 12) := box27686_31_gram738_run32Rows.map Grid.ofRows
private theorem box27686_31_gram738_run32_eq : (box27686_31_gram738_run0.bind (run row27686Orientation.signs 12 0x926595749273527397539652753295b6529692a39673b573)) = box27686_31_gram738_run32 := by decide +kernel

private theorem box27686_31_gram738_run : box27686_31_gram736_right.bind (run row27686Orientation.signs 44 0x926595749273527397539652753295b6529692a39673b57395737653635276325471537163219610b39861a5b7949873a273527391732173a6536352605250313270a940974087a390a3a9835273a07375a1a37153717031) = box27686_31_gram738_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x926595749273527397539652753295b6529692a39673b57395737653635276325471537163219610b39861a5b7949873a273527391732173a6536352605250313270a940974087a390a3a9835273a07375a1a37153717031 box27686_31_gram738_run0_eq (box27686_31_gram738_run32_eq)

def box27686_31_gram738 : Tree 12 := .close 44 0x926595749273527397539652753295b6529692a39673b57395737653635276325471537163219610b39861a5b7949873a273527391732173a6536352605250313270a940974087a390a3a9835273a07375a1a37153717031
private theorem box27686_31_gram738_checked : box27686_31_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram738_run (by decide +kernel)

def box27686_31_gram736 : Tree 12 := .split 18 0x6320b7836052b398879398735273503140313270a940974087a3a3715371437197317031 1 7 (-103255660246080) box27686_31_gram737 box27686_31_gram738
private theorem box27686_31_gram736_checked : box27686_31_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram735_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram736_run box27686_31_gram736_left_eq box27686_31_gram736_right_eq box27686_31_gram737_checked box27686_31_gram738_checked

private def box27686_31_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram735_right.bind (run row27686Orientation.signs 8 0x6320605252733270a940507353717031))).map Grid.toRows)
private def box27686_31_gram739_run0 : Option (Grid 12) := box27686_31_gram739_run0Rows.map Grid.ofRows
private theorem box27686_31_gram739_run0_eq : (box27686_31_gram735_right.bind (run row27686Orientation.signs 8 0x6320605252733270a940507353717031)) = box27686_31_gram739_run0 := by decide +kernel

private theorem box27686_31_gram739_run : box27686_31_gram735_right.bind (run row27686Orientation.signs 8 0x6320605252733270a940507353717031) = box27686_31_gram739_run0 :=
  box27686_31_gram739_run0_eq

private def box27686_31_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram739_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram739_left : Option (Grid 12) := box27686_31_gram739_leftRows.map Grid.ofRows
private theorem box27686_31_gram739_left_eq : splitChild? row27686Orientation.signs box27686_31_gram739_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram739_left := by decide +kernel

private def box27686_31_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram739_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram739_right : Option (Grid 12) := box27686_31_gram739_rightRows.map Grid.ofRows
private theorem box27686_31_gram739_right_eq : splitChild? row27686Orientation.signs box27686_31_gram739_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram739_right := by decide +kernel

private def box27686_31_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram739_left.bind (run row27686Orientation.signs 32 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b39861a592a3b7839873a2738273527381732173a653769263525371874140313270974097a387a392a390a38493a983a2735273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram740_run0 : Option (Grid 12) := box27686_31_gram740_run0Rows.map Grid.ofRows
private theorem box27686_31_gram740_run0_eq : (box27686_31_gram739_left.bind (run row27686Orientation.signs 32 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b39861a592a3b7839873a2738273527381732173a653769263525371874140313270974097a387a392a390a38493a983a2735273a07375a1a471a371537143717031)) = box27686_31_gram740_run0 := by decide +kernel

private def box27686_31_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram740_run0.bind (run row27686Orientation.signs 19 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b398))).map Grid.toRows)
private def box27686_31_gram740_run32 : Option (Grid 12) := box27686_31_gram740_run32Rows.map Grid.ofRows
private theorem box27686_31_gram740_run32_eq : (box27686_31_gram740_run0.bind (run row27686Orientation.signs 19 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b398)) = box27686_31_gram740_run32 := by decide +kernel

private theorem box27686_31_gram740_run : box27686_31_gram739_left.bind (run row27686Orientation.signs 51 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b39861a592a3b7839873a2738273527381732173a653769263525371874140313270974097a387a392a390a38493a983a2735273a07375a1a471a371537143717031) = box27686_31_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b39861a592a3b7839873a2738273527381732173a653769263525371874140313270974097a387a392a390a38493a983a2735273a07375a1a471a371537143717031 box27686_31_gram740_run0_eq (box27686_31_gram740_run32_eq)

def box27686_31_gram740 : Tree 12 := .close 51 0x9562965296b895b6529698739673b57395737692635276328621632192a09670a9409740b39861a592a3b7839873a2738273527381732173a653769263525371874140313270974097a387a392a390a38493a983a2735273a07375a1a471a371537143717031
private theorem box27686_31_gram740_checked : box27686_31_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram740_run (by decide +kernel)

private def box27686_31_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram739_right.bind (run row27686Orientation.signs 32 0x219696a561a5a6959265a693a653956296526352529696739573917376926352632192a09670a940974092a3a273527321737653635260524031327090a3a9835273a07375a1a471a37163715371437197417031))).map Grid.toRows)
private def box27686_31_gram741_run0 : Option (Grid 12) := box27686_31_gram741_run0Rows.map Grid.ofRows
private theorem box27686_31_gram741_run0_eq : (box27686_31_gram739_right.bind (run row27686Orientation.signs 32 0x219696a561a5a6959265a693a653956296526352529696739573917376926352632192a09670a940974092a3a273527321737653635260524031327090a3a9835273a07375a1a471a37163715371437197417031)) = box27686_31_gram741_run0 := by decide +kernel

private def box27686_31_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram741_run0.bind (run row27686Orientation.signs 10 0x219696a561a5a6959265a693a653956296526352))).map Grid.toRows)
private def box27686_31_gram741_run32 : Option (Grid 12) := box27686_31_gram741_run32Rows.map Grid.ofRows
private theorem box27686_31_gram741_run32_eq : (box27686_31_gram741_run0.bind (run row27686Orientation.signs 10 0x219696a561a5a6959265a693a653956296526352)) = box27686_31_gram741_run32 := by decide +kernel

private theorem box27686_31_gram741_run : box27686_31_gram739_right.bind (run row27686Orientation.signs 42 0x219696a561a5a6959265a693a653956296526352529696739573917376926352632192a09670a940974092a3a273527321737653635260524031327090a3a9835273a07375a1a471a37163715371437197417031) = box27686_31_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x219696a561a5a6959265a693a653956296526352529696739573917376926352632192a09670a940974092a3a273527321737653635260524031327090a3a9835273a07375a1a471a37163715371437197417031 box27686_31_gram741_run0_eq (box27686_31_gram741_run32_eq)

def box27686_31_gram741 : Tree 12 := .close 42 0x219696a561a5a6959265a693a653956296526352529696739573917376926352632192a09670a940974092a3a273527321737653635260524031327090a3a9835273a07375a1a471a37163715371437197417031
private theorem box27686_31_gram741_checked : box27686_31_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram741_run (by decide +kernel)

def box27686_31_gram739 : Tree 12 := .split 8 0x6320605252733270a940507353717031 1 7 (-103255660246080) box27686_31_gram740 box27686_31_gram741
private theorem box27686_31_gram739_checked : box27686_31_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram735_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram739_run box27686_31_gram739_left_eq box27686_31_gram739_right_eq box27686_31_gram740_checked box27686_31_gram741_checked

def box27686_31_gram735 : Tree 12 := .split 12 0x9840804184939840847187a380a38493a341a04175a1a471 3 7 (-18770738986534) box27686_31_gram736 box27686_31_gram739
private theorem box27686_31_gram735_checked : box27686_31_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram735_run box27686_31_gram735_left_eq box27686_31_gram735_right_eq box27686_31_gram736_checked box27686_31_gram739_checked

def box27686_31_gram731 : Tree 12 := .split 5 0x98314031a07391434371 1 10 (130764448847996) box27686_31_gram732 box27686_31_gram735
private theorem box27686_31_gram731_checked : box27686_31_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram731_run box27686_31_gram731_left_eq box27686_31_gram731_right_eq box27686_31_gram732_checked box27686_31_gram735_checked

def box27686_31_gram719 : Tree 12 := .split 0 0x0 1 7 (-108857933793625) box27686_31_gram720 box27686_31_gram731
theorem box27686_31_gram719_checked : box27686_31_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram719_run box27686_31_gram719_left_eq box27686_31_gram719_right_eq box27686_31_gram720_checked box27686_31_gram731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
