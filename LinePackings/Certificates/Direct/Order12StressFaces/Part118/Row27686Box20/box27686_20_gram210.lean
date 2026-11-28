module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram138_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_20_gram210_run0 : Option (Grid 12) := box27686_20_gram210_run0Rows.map Grid.ofRows
private theorem box27686_20_gram210_run0_eq : (box27686_20_gram138_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_20_gram210_run0 := by decide +kernel

private theorem box27686_20_gram210_run : box27686_20_gram138_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_20_gram210_run0 :=
  box27686_20_gram210_run0_eq

private def box27686_20_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram210_run0 0 0 1 7 (-161851649837043) false).map Grid.toRows)
private def box27686_20_gram210_left : Option (Grid 12) := box27686_20_gram210_leftRows.map Grid.ofRows
private theorem box27686_20_gram210_left_eq : splitChild? row27686Orientation.signs box27686_20_gram210_run0 0 0 1 7 (-161851649837043) false = box27686_20_gram210_left := by decide +kernel

private def box27686_20_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram210_run0 0 0 1 7 (-161851649837043) true).map Grid.toRows)
private def box27686_20_gram210_right : Option (Grid 12) := box27686_20_gram210_rightRows.map Grid.ofRows
private theorem box27686_20_gram210_right_eq : splitChild? row27686Orientation.signs box27686_20_gram210_run0 0 0 1 7 (-161851649837043) true = box27686_20_gram210_right := by decide +kernel

private def box27686_20_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram210_left.bind (run row27686Orientation.signs 25 0x73212130321073a871a5a375a17575a387935371a3519870974071302130321053a787a380a32173a0733271735170417531))).map Grid.toRows)
private def box27686_20_gram211_run0 : Option (Grid 12) := box27686_20_gram211_run0Rows.map Grid.ofRows
private theorem box27686_20_gram211_run0_eq : (box27686_20_gram210_left.bind (run row27686Orientation.signs 25 0x73212130321073a871a5a375a17575a387935371a3519870974071302130321053a787a380a32173a0733271735170417531)) = box27686_20_gram211_run0 := by decide +kernel

private theorem box27686_20_gram211_run : box27686_20_gram210_left.bind (run row27686Orientation.signs 25 0x73212130321073a871a5a375a17575a387935371a3519870974071302130321053a787a380a32173a0733271735170417531) = box27686_20_gram211_run0 :=
  box27686_20_gram211_run0_eq

def box27686_20_gram211 : Tree 12 := .close 25 0x73212130321073a871a5a375a17575a387935371a3519870974071302130321053a787a380a32173a0733271735170417531
private theorem box27686_20_gram211_checked : box27686_20_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram211_run (by decide +kernel)

private def box27686_20_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram210_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_20_gram212_run0 : Option (Grid 12) := box27686_20_gram212_run0Rows.map Grid.ofRows
private theorem box27686_20_gram212_run0_eq : (box27686_20_gram210_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_20_gram212_run0 := by decide +kernel

private theorem box27686_20_gram212_run : box27686_20_gram210_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_20_gram212_run0 :=
  box27686_20_gram212_run0_eq

private def box27686_20_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram212_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
private def box27686_20_gram212_left : Option (Grid 12) := box27686_20_gram212_leftRows.map Grid.ofRows
private theorem box27686_20_gram212_left_eq : splitChild? row27686Orientation.signs box27686_20_gram212_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram212_left := by decide +kernel

private def box27686_20_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram212_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
private def box27686_20_gram212_right : Option (Grid 12) := box27686_20_gram212_rightRows.map Grid.ofRows
private theorem box27686_20_gram212_right_eq : splitChild? row27686Orientation.signs box27686_20_gram212_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram212_right := by decide +kernel

private theorem box27686_20_gram213_run : box27686_20_gram212_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram212_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram212_left

private def box27686_20_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram212_left 0 0 1 10 (184759304999174) false).map Grid.toRows)
private def box27686_20_gram213_left : Option (Grid 12) := box27686_20_gram213_leftRows.map Grid.ofRows
private theorem box27686_20_gram213_left_eq : splitChild? row27686Orientation.signs box27686_20_gram212_left 0 0 1 10 (184759304999174) false = box27686_20_gram213_left := by decide +kernel

private def box27686_20_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram212_left 0 0 1 10 (184759304999174) true).map Grid.toRows)
private def box27686_20_gram213_right : Option (Grid 12) := box27686_20_gram213_rightRows.map Grid.ofRows
private theorem box27686_20_gram213_right_eq : splitChild? row27686Orientation.signs box27686_20_gram212_left 0 0 1 10 (184759304999174) true = box27686_20_gram213_right := by decide +kernel

private def box27686_20_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram213_left.bind (run row27686Orientation.signs 4 0x87a380a3a451a031))).map Grid.toRows)
private def box27686_20_gram214_run0 : Option (Grid 12) := box27686_20_gram214_run0Rows.map Grid.ofRows
private theorem box27686_20_gram214_run0_eq : (box27686_20_gram213_left.bind (run row27686Orientation.signs 4 0x87a380a3a451a031)) = box27686_20_gram214_run0 := by decide +kernel

private theorem box27686_20_gram214_run : box27686_20_gram213_left.bind (run row27686Orientation.signs 4 0x87a380a3a451a031) = box27686_20_gram214_run0 :=
  box27686_20_gram214_run0_eq

private def box27686_20_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram214_run0 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram214_left : Option (Grid 12) := box27686_20_gram214_leftRows.map Grid.ofRows
private theorem box27686_20_gram214_left_eq : splitChild? row27686Orientation.signs box27686_20_gram214_run0 0 0 1 7 (-138943994674911) false = box27686_20_gram214_left := by decide +kernel

private def box27686_20_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram214_run0 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram214_right : Option (Grid 12) := box27686_20_gram214_rightRows.map Grid.ofRows
private theorem box27686_20_gram214_right_eq : splitChild? row27686Orientation.signs box27686_20_gram214_run0 0 0 1 7 (-138943994674911) true = box27686_20_gram214_right := by decide +kernel

private def box27686_20_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram214_left.bind (run row27686Orientation.signs 24 0xb398987387939840974084a787a380a387938493907380a1a051a341a041403198709740507375a1a471437197417031))).map Grid.toRows)
private def box27686_20_gram215_run0 : Option (Grid 12) := box27686_20_gram215_run0Rows.map Grid.ofRows
private theorem box27686_20_gram215_run0_eq : (box27686_20_gram214_left.bind (run row27686Orientation.signs 24 0xb398987387939840974084a787a380a387938493907380a1a051a341a041403198709740507375a1a471437197417031)) = box27686_20_gram215_run0 := by decide +kernel

private theorem box27686_20_gram215_run : box27686_20_gram214_left.bind (run row27686Orientation.signs 24 0xb398987387939840974084a787a380a387938493907380a1a051a341a041403198709740507375a1a471437197417031) = box27686_20_gram215_run0 :=
  box27686_20_gram215_run0_eq

private def box27686_20_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram215_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram215_left : Option (Grid 12) := box27686_20_gram215_leftRows.map Grid.ofRows
private theorem box27686_20_gram215_left_eq : splitChild? row27686Orientation.signs box27686_20_gram215_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram215_left := by decide +kernel

private def box27686_20_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram215_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram215_right : Option (Grid 12) := box27686_20_gram215_rightRows.map Grid.ofRows
private theorem box27686_20_gram215_right_eq : splitChild? row27686Orientation.signs box27686_20_gram215_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram215_right := by decide +kernel

private def box27686_20_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram215_left.bind (run row27686Orientation.signs 30 0xb783b7535371b3a973a9a9b8b375b7a38793b783a9739873ba819740b7a8b398b19887a38793a9839873ba81a3414031974087a3b193917343717031))).map Grid.toRows)
private def box27686_20_gram216_run0 : Option (Grid 12) := box27686_20_gram216_run0Rows.map Grid.ofRows
private theorem box27686_20_gram216_run0_eq : (box27686_20_gram215_left.bind (run row27686Orientation.signs 30 0xb783b7535371b3a973a9a9b8b375b7a38793b783a9739873ba819740b7a8b398b19887a38793a9839873ba81a3414031974087a3b193917343717031)) = box27686_20_gram216_run0 := by decide +kernel

private theorem box27686_20_gram216_run : box27686_20_gram215_left.bind (run row27686Orientation.signs 30 0xb783b7535371b3a973a9a9b8b375b7a38793b783a9739873ba819740b7a8b398b19887a38793a9839873ba81a3414031974087a3b193917343717031) = box27686_20_gram216_run0 :=
  box27686_20_gram216_run0_eq

def box27686_20_gram216 : Tree 12 := .close 30 0xb783b7535371b3a973a9a9b8b375b7a38793b783a9739873ba819740b7a8b398b19887a38793a9839873ba81a3414031974087a3b193917343717031
private theorem box27686_20_gram216_checked : box27686_20_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram216_run (by decide +kernel)

private def box27686_20_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram215_right.bind (run row27686Orientation.signs 23 0xb793b753b397b375b7a375a3b783ba81b7a8b398b1988793b193ba839873a3519740b39887a39873917353717031))).map Grid.toRows)
private def box27686_20_gram217_run0 : Option (Grid 12) := box27686_20_gram217_run0Rows.map Grid.ofRows
private theorem box27686_20_gram217_run0_eq : (box27686_20_gram215_right.bind (run row27686Orientation.signs 23 0xb793b753b397b375b7a375a3b783ba81b7a8b398b1988793b193ba839873a3519740b39887a39873917353717031)) = box27686_20_gram217_run0 := by decide +kernel

private theorem box27686_20_gram217_run : box27686_20_gram215_right.bind (run row27686Orientation.signs 23 0xb793b753b397b375b7a375a3b783ba81b7a8b398b1988793b193ba839873a3519740b39887a39873917353717031) = box27686_20_gram217_run0 :=
  box27686_20_gram217_run0_eq

def box27686_20_gram217 : Tree 12 := .close 23 0xb793b753b397b375b7a375a3b783ba81b7a8b398b1988793b193ba839873a3519740b39887a39873917353717031
private theorem box27686_20_gram217_checked : box27686_20_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram215_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram217_run (by decide +kernel)

def box27686_20_gram215 : Tree 12 := .split 24 0xb398987387939840974084a787a380a387938493907380a1a051a341a041403198709740507375a1a471437197417031 3 7 (-18052787215374) box27686_20_gram216 box27686_20_gram217
private theorem box27686_20_gram215_checked : box27686_20_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram215_run box27686_20_gram215_left_eq box27686_20_gram215_right_eq box27686_20_gram216_checked box27686_20_gram217_checked

private def box27686_20_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram214_right.bind (run row27686Orientation.signs 13 0x9840849384714031a940981084a7914387a175a1a47143719741))).map Grid.toRows)
private def box27686_20_gram218_run0 : Option (Grid 12) := box27686_20_gram218_run0Rows.map Grid.ofRows
private theorem box27686_20_gram218_run0_eq : (box27686_20_gram214_right.bind (run row27686Orientation.signs 13 0x9840849384714031a940981084a7914387a175a1a47143719741)) = box27686_20_gram218_run0 := by decide +kernel

private theorem box27686_20_gram218_run : box27686_20_gram214_right.bind (run row27686Orientation.signs 13 0x9840849384714031a940981084a7914387a175a1a47143719741) = box27686_20_gram218_run0 :=
  box27686_20_gram218_run0_eq

private def box27686_20_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram218_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram218_left : Option (Grid 12) := box27686_20_gram218_leftRows.map Grid.ofRows
private theorem box27686_20_gram218_left_eq : splitChild? row27686Orientation.signs box27686_20_gram218_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram218_left := by decide +kernel

private def box27686_20_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram218_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram218_right : Option (Grid 12) := box27686_20_gram218_rightRows.map Grid.ofRows
private theorem box27686_20_gram218_right_eq : splitChild? row27686Orientation.signs box27686_20_gram218_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram218_right := by decide +kernel

private def box27686_20_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram218_left.bind (run row27686Orientation.signs 32 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a9739873917381738091ba8197409140b19880a38793b19390838091a031b398987352739173403132709740914087a375a3a073a37143717031))).map Grid.toRows)
private def box27686_20_gram219_run0 : Option (Grid 12) := box27686_20_gram219_run0Rows.map Grid.ofRows
private theorem box27686_20_gram219_run0_eq : (box27686_20_gram218_left.bind (run row27686Orientation.signs 32 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a9739873917381738091ba8197409140b19880a38793b19390838091a031b398987352739173403132709740914087a375a3a073a37143717031)) = box27686_20_gram219_run0 := by decide +kernel

private def box27686_20_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram219_run0.bind (run row27686Orientation.signs 32 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b198))).map Grid.toRows)
private def box27686_20_gram219_run32 : Option (Grid 12) := box27686_20_gram219_run32Rows.map Grid.ofRows
private theorem box27686_20_gram219_run32_eq : (box27686_20_gram219_run0.bind (run row27686Orientation.signs 32 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b198)) = box27686_20_gram219_run32 := by decide +kernel

private def box27686_20_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram219_run32.bind (run row27686Orientation.signs 14 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573))).map Grid.toRows)
private def box27686_20_gram219_run64 : Option (Grid 12) := box27686_20_gram219_run64Rows.map Grid.ofRows
private theorem box27686_20_gram219_run64_eq : (box27686_20_gram219_run32.bind (run row27686Orientation.signs 14 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573)) = box27686_20_gram219_run64 := by decide +kernel

private theorem box27686_20_gram219_run : box27686_20_gram218_left.bind (run row27686Orientation.signs 78 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a9739873917381738091ba8197409140b19880a38793b19390838091a031b398987352739173403132709740914087a375a3a073a37143717031) = box27686_20_gram219_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a9739873917381738091ba8197409140b19880a38793b19390838091a031b398987352739173403132709740914087a375a3a073a37143717031 box27686_20_gram219_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b198 box27686_20_gram219_run32_eq (box27686_20_gram219_run64_eq))

def box27686_20_gram219 : Tree 12 := .close 78 0x53a25372a251a341a4903270a9b852b6b265709497a390839873b573b273a27352732173a0738091a341a031a49032709740b3a9b7a8ba9852b6b375b2657094917497a387a390a3b783a973b573ba81a341a490b3a9a9b8b7a8b1988793b7839083a9739873917381738091ba8197409140b19880a38793b19390838091a031b398987352739173403132709740914087a375a3a073a37143717031
private theorem box27686_20_gram219_checked : box27686_20_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram219_run (by decide +kernel)

private def box27686_20_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram218_right.bind (run row27686Orientation.signs 6 0xb193b3989873974087a37031))).map Grid.toRows)
private def box27686_20_gram220_run0 : Option (Grid 12) := box27686_20_gram220_run0Rows.map Grid.ofRows
private theorem box27686_20_gram220_run0_eq : (box27686_20_gram218_right.bind (run row27686Orientation.signs 6 0xb193b3989873974087a37031)) = box27686_20_gram220_run0 := by decide +kernel

private theorem box27686_20_gram220_run : box27686_20_gram218_right.bind (run row27686Orientation.signs 6 0xb193b3989873974087a37031) = box27686_20_gram220_run0 :=
  box27686_20_gram220_run0_eq

private def box27686_20_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram220_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram220_left : Option (Grid 12) := box27686_20_gram220_leftRows.map Grid.ofRows
private theorem box27686_20_gram220_left_eq : splitChild? row27686Orientation.signs box27686_20_gram220_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram220_left := by decide +kernel

private def box27686_20_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram220_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram220_right : Option (Grid 12) := box27686_20_gram220_rightRows.map Grid.ofRows
private theorem box27686_20_gram220_right_eq : splitChild? row27686Orientation.signs box27686_20_gram220_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram220_right := by decide +kernel

private def box27686_20_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram220_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19875a38793b193a973987391739073ba81974081a3a37153717031))).map Grid.toRows)
private def box27686_20_gram221_run0 : Option (Grid 12) := box27686_20_gram221_run0Rows.map Grid.ofRows
private theorem box27686_20_gram221_run0_eq : (box27686_20_gram220_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19875a38793b193a973987391739073ba81974081a3a37153717031)) = box27686_20_gram221_run0 := by decide +kernel

private theorem box27686_20_gram221_run : box27686_20_gram220_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19875a38793b193a973987391739073ba81974081a3a37153717031) = box27686_20_gram221_run0 :=
  box27686_20_gram221_run0_eq

def box27686_20_gram221 : Tree 12 := .close 26 0xb793b753b3a9a9b8b7a8b375b573ba81b7819740b7a8b398b19875a38793b193a973987391739073ba81974081a3a37153717031
private theorem box27686_20_gram221_checked : box27686_20_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram221_run (by decide +kernel)

private def box27686_20_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram220_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a38793a973b5735273ba81b7819740b7a8b398b1988793b1939873a2739173907340313270974087a375a381a3ba83a37143717031))).map Grid.toRows)
private def box27686_20_gram222_run0 : Option (Grid 12) := box27686_20_gram222_run0Rows.map Grid.ofRows
private theorem box27686_20_gram222_run0_eq : (box27686_20_gram220_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a38793a973b5735273ba81b7819740b7a8b398b1988793b1939873a2739173907340313270974087a375a381a3ba83a37143717031)) = box27686_20_gram222_run0 := by decide +kernel

private def box27686_20_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram222_run0.bind (run row27686Orientation.signs 5 0xb265b573b273b753b732))).map Grid.toRows)
private def box27686_20_gram222_run32 : Option (Grid 12) := box27686_20_gram222_run32Rows.map Grid.ofRows
private theorem box27686_20_gram222_run32_eq : (box27686_20_gram222_run0.bind (run row27686Orientation.signs 5 0xb265b573b273b753b732)) = box27686_20_gram222_run32 := by decide +kernel

private theorem box27686_20_gram222_run : box27686_20_gram220_right.bind (run row27686Orientation.signs 37 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a38793a973b5735273ba81b7819740b7a8b398b1988793b1939873a2739173907340313270974087a375a381a3ba83a37143717031) = box27686_20_gram222_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a38793a973b5735273ba81b7819740b7a8b398b1988793b1939873a2739173907340313270974087a375a381a3ba83a37143717031 box27686_20_gram222_run0_eq (box27686_20_gram222_run32_eq)

def box27686_20_gram222 : Tree 12 := .close 37 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a38793a973b5735273ba81b7819740b7a8b398b1988793b1939873a2739173907340313270974087a375a381a3ba83a37143717031
private theorem box27686_20_gram222_checked : box27686_20_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram222_run (by decide +kernel)

def box27686_20_gram220 : Tree 12 := .split 6 0xb193b3989873974087a37031 1 7 (-127490167093845) box27686_20_gram221 box27686_20_gram222
private theorem box27686_20_gram220_checked : box27686_20_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram220_run box27686_20_gram220_left_eq box27686_20_gram220_right_eq box27686_20_gram221_checked box27686_20_gram222_checked

def box27686_20_gram218 : Tree 12 := .split 13 0x9840849384714031a940981084a7914387a175a1a47143719741 3 7 (-18052787215374) box27686_20_gram219 box27686_20_gram220
private theorem box27686_20_gram218_checked : box27686_20_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram218_run box27686_20_gram218_left_eq box27686_20_gram218_right_eq box27686_20_gram219_checked box27686_20_gram220_checked

def box27686_20_gram214 : Tree 12 := .split 4 0x87a380a3a451a031 1 7 (-138943994674911) box27686_20_gram215 box27686_20_gram218
private theorem box27686_20_gram214_checked : box27686_20_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram214_run box27686_20_gram214_left_eq box27686_20_gram214_right_eq box27686_20_gram215_checked box27686_20_gram218_checked

private def box27686_20_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram213_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram223_run0 : Option (Grid 12) := box27686_20_gram223_run0Rows.map Grid.ofRows
private theorem box27686_20_gram223_run0_eq : (box27686_20_gram213_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram223_run0 := by decide +kernel

private theorem box27686_20_gram223_run : box27686_20_gram213_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram223_run0 :=
  box27686_20_gram223_run0_eq

def box27686_20_gram223 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram223_checked : box27686_20_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram223_run (by decide +kernel)

def box27686_20_gram213 : Tree 12 := .split 0 0x0 1 10 (184759304999174) box27686_20_gram214 box27686_20_gram223
private theorem box27686_20_gram213_checked : box27686_20_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram213_run box27686_20_gram213_left_eq box27686_20_gram213_right_eq box27686_20_gram214_checked box27686_20_gram223_checked

private def box27686_20_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram212_right.bind (run row27686Orientation.signs 3 0x917350737031))).map Grid.toRows)
private def box27686_20_gram224_run0 : Option (Grid 12) := box27686_20_gram224_run0Rows.map Grid.ofRows
private theorem box27686_20_gram224_run0_eq : (box27686_20_gram212_right.bind (run row27686Orientation.signs 3 0x917350737031)) = box27686_20_gram224_run0 := by decide +kernel

private theorem box27686_20_gram224_run : box27686_20_gram212_right.bind (run row27686Orientation.signs 3 0x917350737031) = box27686_20_gram224_run0 :=
  box27686_20_gram224_run0_eq

private def box27686_20_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram224_run0 0 0 1 10 (184759304999174) false).map Grid.toRows)
private def box27686_20_gram224_left : Option (Grid 12) := box27686_20_gram224_leftRows.map Grid.ofRows
private theorem box27686_20_gram224_left_eq : splitChild? row27686Orientation.signs box27686_20_gram224_run0 0 0 1 10 (184759304999174) false = box27686_20_gram224_left := by decide +kernel

private def box27686_20_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram224_run0 0 0 1 10 (184759304999174) true).map Grid.toRows)
private def box27686_20_gram224_right : Option (Grid 12) := box27686_20_gram224_rightRows.map Grid.ofRows
private theorem box27686_20_gram224_right_eq : splitChild? row27686Orientation.signs box27686_20_gram224_run0 0 0 1 10 (184759304999174) true = box27686_20_gram224_right := by decide +kernel

private def box27686_20_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram224_left.bind (run row27686Orientation.signs 7 0x75a39541a34180a1a471a451a051))).map Grid.toRows)
private def box27686_20_gram225_run0 : Option (Grid 12) := box27686_20_gram225_run0Rows.map Grid.ofRows
private theorem box27686_20_gram225_run0_eq : (box27686_20_gram224_left.bind (run row27686Orientation.signs 7 0x75a39541a34180a1a471a451a051)) = box27686_20_gram225_run0 := by decide +kernel

private theorem box27686_20_gram225_run : box27686_20_gram224_left.bind (run row27686Orientation.signs 7 0x75a39541a34180a1a471a451a051) = box27686_20_gram225_run0 :=
  box27686_20_gram225_run0_eq

private def box27686_20_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram225_run0 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram225_left : Option (Grid 12) := box27686_20_gram225_leftRows.map Grid.ofRows
private theorem box27686_20_gram225_left_eq : splitChild? row27686Orientation.signs box27686_20_gram225_run0 0 0 1 7 (-138943994674911) false = box27686_20_gram225_left := by decide +kernel

private def box27686_20_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram225_run0 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram225_right : Option (Grid 12) := box27686_20_gram225_rightRows.map Grid.ofRows
private theorem box27686_20_gram225_right_eq : splitChild? row27686Orientation.signs box27686_20_gram225_run0 0 0 1 7 (-138943994674911) true = box27686_20_gram225_right := by decide +kernel

private def box27686_20_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram225_left.bind (run row27686Orientation.signs 28 0x71a971a5a1757194917497a3a9839873917373517531974071a5a375a17598a387a375a3a9739073a351a940974053717351974175317031))).map Grid.toRows)
private def box27686_20_gram226_run0 : Option (Grid 12) := box27686_20_gram226_run0Rows.map Grid.ofRows
private theorem box27686_20_gram226_run0_eq : (box27686_20_gram225_left.bind (run row27686Orientation.signs 28 0x71a971a5a1757194917497a3a9839873917373517531974071a5a375a17598a387a375a3a9739073a351a940974053717351974175317031)) = box27686_20_gram226_run0 := by decide +kernel

private theorem box27686_20_gram226_run : box27686_20_gram225_left.bind (run row27686Orientation.signs 28 0x71a971a5a1757194917497a3a9839873917373517531974071a5a375a17598a387a375a3a9739073a351a940974053717351974175317031) = box27686_20_gram226_run0 :=
  box27686_20_gram226_run0_eq

def box27686_20_gram226 : Tree 12 := .close 28 0x71a971a5a1757194917497a3a9839873917373517531974071a5a375a17598a387a375a3a9739073a351a940974053717351974175317031
private theorem box27686_20_gram226_checked : box27686_20_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram226_run (by decide +kernel)

private def box27686_20_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram225_right.bind (run row27686Orientation.signs 18 0x8493984080a38493a031974084a798a387a375a3a3414031a94087a1a471437197417031))).map Grid.toRows)
private def box27686_20_gram227_run0 : Option (Grid 12) := box27686_20_gram227_run0Rows.map Grid.ofRows
private theorem box27686_20_gram227_run0_eq : (box27686_20_gram225_right.bind (run row27686Orientation.signs 18 0x8493984080a38493a031974084a798a387a375a3a3414031a94087a1a471437197417031)) = box27686_20_gram227_run0 := by decide +kernel

private theorem box27686_20_gram227_run : box27686_20_gram225_right.bind (run row27686Orientation.signs 18 0x8493984080a38493a031974084a798a387a375a3a3414031a94087a1a471437197417031) = box27686_20_gram227_run0 :=
  box27686_20_gram227_run0_eq

private def box27686_20_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram227_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram227_left : Option (Grid 12) := box27686_20_gram227_leftRows.map Grid.ofRows
private theorem box27686_20_gram227_left_eq : splitChild? row27686Orientation.signs box27686_20_gram227_run0 0 0 3 7 (5707186192698) false = box27686_20_gram227_left := by decide +kernel

private def box27686_20_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram227_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram227_right : Option (Grid 12) := box27686_20_gram227_rightRows.map Grid.ofRows
private theorem box27686_20_gram227_right_eq : splitChild? row27686Orientation.signs box27686_20_gram227_run0 0 0 3 7 (5707186192698) true = box27686_20_gram227_right := by decide +kernel

private def box27686_20_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram227_left.bind (run row27686Orientation.signs 15 0xb783b398879398739840847184a7879384939840974084a787a343717031))).map Grid.toRows)
private def box27686_20_gram228_run0 : Option (Grid 12) := box27686_20_gram228_run0Rows.map Grid.ofRows
private theorem box27686_20_gram228_run0_eq : (box27686_20_gram227_left.bind (run row27686Orientation.signs 15 0xb783b398879398739840847184a7879384939840974084a787a343717031)) = box27686_20_gram228_run0 := by decide +kernel

private theorem box27686_20_gram228_run : box27686_20_gram227_left.bind (run row27686Orientation.signs 15 0xb783b398879398739840847184a7879384939840974084a787a343717031) = box27686_20_gram228_run0 :=
  box27686_20_gram228_run0_eq

private def box27686_20_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram228_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram228_left : Option (Grid 12) := box27686_20_gram228_leftRows.map Grid.ofRows
private theorem box27686_20_gram228_left_eq : splitChild? row27686Orientation.signs box27686_20_gram228_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram228_left := by decide +kernel

private def box27686_20_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram228_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram228_right : Option (Grid 12) := box27686_20_gram228_rightRows.map Grid.ofRows
private theorem box27686_20_gram228_right_eq : splitChild? row27686Orientation.signs box27686_20_gram228_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram228_right := by decide +kernel

private def box27686_20_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram228_left.bind (run row27686Orientation.signs 32 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598b198b193ba83a9739873b5739573857391738571a3519740b7a8b39887a375a387939783987390735371a3514031974087a375a39073a3715371437175317031))).map Grid.toRows)
private def box27686_20_gram229_run0 : Option (Grid 12) := box27686_20_gram229_run0Rows.map Grid.ofRows
private theorem box27686_20_gram229_run0_eq : (box27686_20_gram228_left.bind (run row27686Orientation.signs 32 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598b198b193ba83a9739873b5739573857391738571a3519740b7a8b39887a375a387939783987390735371a3514031974087a375a39073a3715371437175317031)) = box27686_20_gram229_run0 := by decide +kernel

private def box27686_20_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram229_run0.bind (run row27686Orientation.signs 20 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598))).map Grid.toRows)
private def box27686_20_gram229_run32 : Option (Grid 12) := box27686_20_gram229_run32Rows.map Grid.ofRows
private theorem box27686_20_gram229_run32_eq : (box27686_20_gram229_run0.bind (run row27686Orientation.signs 20 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598)) = box27686_20_gram229_run32 := by decide +kernel

private theorem box27686_20_gram229_run : box27686_20_gram228_left.bind (run row27686Orientation.signs 52 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598b198b193ba83a9739873b5739573857391738571a3519740b7a8b39887a375a387939783987390735371a3514031974087a375a39073a3715371437175317031) = box27686_20_gram229_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598b198b193ba83a9739873b5739573857391738571a3519740b7a8b39887a375a387939783987390735371a3514031974087a375a39073a3715371437175317031 box27686_20_gram229_run0_eq (box27686_20_gram229_run32_eq)

def box27686_20_gram229 : Tree 12 := .close 52 0x53b9b5a9a9b895b8ba98b397b375b7a375a3b783b57385738753ba8185b9b3a9a9b895b8b7a8b598b198b193ba83a9739873b5739573857391738571a3519740b7a8b39887a375a387939783987390735371a3514031974087a375a39073a3715371437175317031
private theorem box27686_20_gram229_checked : box27686_20_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram229_run (by decide +kernel)

private def box27686_20_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram228_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193a9739873527391739740b3989873907340313270974087a3a37143717031))).map Grid.toRows)
private def box27686_20_gram230_run0 : Option (Grid 12) := box27686_20_gram230_run0Rows.map Grid.ofRows
private theorem box27686_20_gram230_run0_eq : (box27686_20_gram228_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193a9739873527391739740b3989873907340313270974087a3a37143717031)) = box27686_20_gram230_run0 := by decide +kernel

private theorem box27686_20_gram230_run : box27686_20_gram228_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193a9739873527391739740b3989873907340313270974087a3a37143717031) = box27686_20_gram230_run0 :=
  box27686_20_gram230_run0_eq

def box27686_20_gram230 : Tree 12 := .close 28 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193a9739873527391739740b3989873907340313270974087a3a37143717031
private theorem box27686_20_gram230_checked : box27686_20_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram230_run (by decide +kernel)

def box27686_20_gram228 : Tree 12 := .split 15 0xb783b398879398739840847184a7879384939840974084a787a343717031 1 7 (-127490167093845) box27686_20_gram229 box27686_20_gram230
private theorem box27686_20_gram228_checked : box27686_20_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram228_run box27686_20_gram228_left_eq box27686_20_gram228_right_eq box27686_20_gram229_checked box27686_20_gram230_checked

private def box27686_20_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram227_right.bind (run row27686Orientation.signs 24 0x537175a3a35198408471537184a787a375a381a38793a35140319840974084a787a38493907380735371437170319840))).map Grid.toRows)
private def box27686_20_gram231_run0 : Option (Grid 12) := box27686_20_gram231_run0Rows.map Grid.ofRows
private theorem box27686_20_gram231_run0_eq : (box27686_20_gram227_right.bind (run row27686Orientation.signs 24 0x537175a3a35198408471537184a787a375a381a38793a35140319840974084a787a38493907380735371437170319840)) = box27686_20_gram231_run0 := by decide +kernel

private theorem box27686_20_gram231_run : box27686_20_gram227_right.bind (run row27686Orientation.signs 24 0x537175a3a35198408471537184a787a375a381a38793a35140319840974084a787a38493907380735371437170319840) = box27686_20_gram231_run0 :=
  box27686_20_gram231_run0_eq

private def box27686_20_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram231_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram231_left : Option (Grid 12) := box27686_20_gram231_leftRows.map Grid.ofRows
private theorem box27686_20_gram231_left_eq : splitChild? row27686Orientation.signs box27686_20_gram231_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram231_left := by decide +kernel

private def box27686_20_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram231_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram231_right : Option (Grid 12) := box27686_20_gram231_rightRows.map Grid.ofRows
private theorem box27686_20_gram231_right_eq : splitChild? row27686Orientation.signs box27686_20_gram231_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram231_right := by decide +kernel

private def box27686_20_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram231_left.bind (run row27686Orientation.signs 30 0x319791a5a1759574917497a395a3a983a973987354715371a35173519740a37575a390735371a351705150314031974075a353714371a35175317031))).map Grid.toRows)
private def box27686_20_gram232_run0 : Option (Grid 12) := box27686_20_gram232_run0Rows.map Grid.ofRows
private theorem box27686_20_gram232_run0_eq : (box27686_20_gram231_left.bind (run row27686Orientation.signs 30 0x319791a5a1759574917497a395a3a983a973987354715371a35173519740a37575a390735371a351705150314031974075a353714371a35175317031)) = box27686_20_gram232_run0 := by decide +kernel

private theorem box27686_20_gram232_run : box27686_20_gram231_left.bind (run row27686Orientation.signs 30 0x319791a5a1759574917497a395a3a983a973987354715371a35173519740a37575a390735371a351705150314031974075a353714371a35175317031) = box27686_20_gram232_run0 :=
  box27686_20_gram232_run0_eq

def box27686_20_gram232 : Tree 12 := .close 30 0x319791a5a1759574917497a395a3a983a973987354715371a35173519740a37575a390735371a351705150314031974075a353714371a35175317031
private theorem box27686_20_gram232_checked : box27686_20_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram232_run (by decide +kernel)

private def box27686_20_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram231_right.bind (run row27686Orientation.signs 32 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6b375b193ba83b783b573b7a8b39875a38793ba83b783987352739173907353719740b39887a375a381a3879398739073a3414031327097409073a47143717031))).map Grid.toRows)
private def box27686_20_gram233_run0 : Option (Grid 12) := box27686_20_gram233_run0Rows.map Grid.ofRows
private theorem box27686_20_gram233_run0_eq : (box27686_20_gram231_right.bind (run row27686Orientation.signs 32 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6b375b193ba83b783b573b7a8b39875a38793ba83b783987352739173907353719740b39887a375a381a3879398739073a3414031327097409073a47143717031)) = box27686_20_gram233_run0 := by decide +kernel

private def box27686_20_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram233_run0.bind (run row27686Orientation.signs 17 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6))).map Grid.toRows)
private def box27686_20_gram233_run32 : Option (Grid 12) := box27686_20_gram233_run32Rows.map Grid.ofRows
private theorem box27686_20_gram233_run32_eq : (box27686_20_gram233_run0.bind (run row27686Orientation.signs 17 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6)) = box27686_20_gram233_run32 := by decide +kernel

private theorem box27686_20_gram233_run : box27686_20_gram231_right.bind (run row27686Orientation.signs 49 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6b375b193ba83b783b573b7a8b39875a38793ba83b783987352739173907353719740b39887a375a381a3879398739073a3414031327097409073a47143717031) = box27686_20_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6b375b193ba83b783b573b7a8b39875a38793ba83b783987352739173907353719740b39887a375a381a3879398739073a3414031327097409073a47143717031 box27686_20_gram233_run0_eq (box27686_20_gram233_run32_eq)

def box27686_20_gram233 : Tree 12 := .close 49 0xb973b753b732b3a9a9b8b7a8b375b265b793a973b573ba81b7819740b7a8b19852b6b375b193ba83b783b573b7a8b39875a38793ba83b783987352739173907353719740b39887a375a381a3879398739073a3414031327097409073a47143717031
private theorem box27686_20_gram233_checked : box27686_20_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram233_run (by decide +kernel)

def box27686_20_gram231 : Tree 12 := .split 24 0x537175a3a35198408471537184a787a375a381a38793a35140319840974084a787a38493907380735371437170319840 1 7 (-127490167093845) box27686_20_gram232 box27686_20_gram233
private theorem box27686_20_gram231_checked : box27686_20_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram231_run box27686_20_gram231_left_eq box27686_20_gram231_right_eq box27686_20_gram232_checked box27686_20_gram233_checked

def box27686_20_gram227 : Tree 12 := .split 18 0x8493984080a38493a031974084a798a387a375a3a3414031a94087a1a471437197417031 3 7 (5707186192698) box27686_20_gram228 box27686_20_gram231
private theorem box27686_20_gram227_checked : box27686_20_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram227_run box27686_20_gram227_left_eq box27686_20_gram227_right_eq box27686_20_gram228_checked box27686_20_gram231_checked

def box27686_20_gram225 : Tree 12 := .split 7 0x75a39541a34180a1a471a451a051 1 7 (-138943994674911) box27686_20_gram226 box27686_20_gram227
private theorem box27686_20_gram225_checked : box27686_20_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram225_run box27686_20_gram225_left_eq box27686_20_gram225_right_eq box27686_20_gram226_checked box27686_20_gram227_checked

private def box27686_20_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram224_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram234_run0 : Option (Grid 12) := box27686_20_gram234_run0Rows.map Grid.ofRows
private theorem box27686_20_gram234_run0_eq : (box27686_20_gram224_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram234_run0 := by decide +kernel

private theorem box27686_20_gram234_run : box27686_20_gram224_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram234_run0 :=
  box27686_20_gram234_run0_eq

def box27686_20_gram234 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram234_checked : box27686_20_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram234_run (by decide +kernel)

def box27686_20_gram224 : Tree 12 := .split 3 0x917350737031 1 10 (184759304999174) box27686_20_gram225 box27686_20_gram234
private theorem box27686_20_gram224_checked : box27686_20_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram212_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram224_run box27686_20_gram224_left_eq box27686_20_gram224_right_eq box27686_20_gram225_checked box27686_20_gram234_checked

def box27686_20_gram212 : Tree 12 := .split 2 0x43755471 3 7 (-6172800511338) box27686_20_gram213 box27686_20_gram224
private theorem box27686_20_gram212_checked : box27686_20_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram212_run box27686_20_gram212_left_eq box27686_20_gram212_right_eq box27686_20_gram213_checked box27686_20_gram224_checked

def box27686_20_gram210 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-161851649837043) box27686_20_gram211 box27686_20_gram212
theorem box27686_20_gram210_checked : box27686_20_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram210_run box27686_20_gram210_left_eq box27686_20_gram210_right_eq box27686_20_gram211_checked box27686_20_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
